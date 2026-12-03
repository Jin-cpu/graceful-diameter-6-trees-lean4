"""Independent adversarial audit runner for @prover's constructive labeling script.

Usage:
    python audit/run_audit.py [--script PATH] [--func NAME] [--max-n 16] [--limit-failures 20]
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
from pathlib import Path
import sys
import time
from typing import Any, Callable, Mapping

from adversarial_generator import (
    TestCase,
    enumerate_diameter6_trees,
    generate_adversarial_suite,
    permute_vertex_ids,
)
from novelty_classifier import classify_diameter6_novelty
from verify_graceful import (
    analyze_diameter6_tree,
    audit_script_integrity,
    verify_graceful_labeling,
)


DEFAULT_SCRIPT = (
    Path(__file__).resolve().parent.parent / "proofs" / "construct_labeling.py"
)

CANDIDATE_ENTRYPOINTS = (
    "construct_graceful_labeling",
    "graceful_labeling",
    "label_diameter6_tree",
    "label_tree",
    "construct_labeling",
    "solve",
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_module_from_path(script_path: Path):
    spec = importlib.util.spec_from_file_location("prover_construct_labeling", script_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load Python module from {script_path}")
    mod = importlib.util.module_from_spec(spec)
    parent_dir = str(script_path.parent)
    added = False
    if parent_dir not in sys.path:
        sys.path.insert(0, parent_dir)
        added = True
    try:
        spec.loader.exec_module(mod)
    finally:
        if added and sys.path and sys.path[0] == parent_dir:
            sys.path.pop(0)
    return mod


def find_entrypoint(mod: Any, func_name: str | None) -> tuple[str, Callable[[Any], Any]]:
    if func_name is not None:
        fn = getattr(mod, func_name, None)
        if not callable(fn):
            raise RuntimeError(f"Requested entrypoint '{func_name}' not found or not callable")
        return func_name, fn
    for name in CANDIDATE_ENTRYPOINTS:
        fn = getattr(mod, name, None)
        if callable(fn):
            return name, fn
    raise RuntimeError(
        f"No standard entrypoint found in module. Tried: {CANDIDATE_ENTRYPOINTS}"
    )


def evaluate_case(
    fn: Callable[[Any], Any],
    edges: tuple[tuple[int, int], ...],
    *,
    expected_diameter: int = 6,
) -> tuple[bool, tuple[str, ...], float, Any]:
    """Invoke prover function on a fresh copy of edges and independently verify."""
    edges_copy = [(u, v) for (u, v) in edges]
    t0 = time.perf_counter()
    try:
        result = fn(edges_copy)
    except Exception as exc:
        dt = time.perf_counter() - t0
        return False, (f"Raised {type(exc).__name__}: {exc}",), dt, None
    dt = time.perf_counter() - t0

    # Check if prover mutated the passed list in-place (not fatal, just good hygiene check)
    # Extract labeling dict or labeled edge list
    labeling = None
    labeled_edges = None
    if isinstance(result, Mapping):
        labeling = result
    elif isinstance(result, tuple) and len(result) >= 1 and isinstance(result[0], Mapping):
        labeling = result[0]
    elif isinstance(result, (list, tuple)):
        labeled_edges = result
    else:
        return (
            False,
            (f"Unsupported return type from prover script: {type(result).__name__}",),
            dt,
            None,
        )

    vres = verify_graceful_labeling(
        edges,
        labeling=labeling,
        expected_diameter=expected_diameter,
        labeled_edges_output=labeled_edges,
    )
    return vres.valid, vres.errors, dt, vres


def run_suite(
    script_path: Path,
    *,
    func_name: str | None = None,
    max_exhaustive_n: int = 16,
    limit_failures: int = 20,
    slow_threshold_sec: float = 0.5,
) -> int:
    if not script_path.exists():
        print(f"ERROR: Script does not exist: {script_path}")
        return 2

    print("=" * 72)
    print(f"ADVERSARIAL AUDIT OF: {script_path}")
    print(f"SHA-256: {sha256_file(script_path)}")
    print("=" * 72)

    # 1. Static AST integrity audit (script + any sibling .py files in proofs/)
    proofs_dir = script_path.parent
    py_files = sorted(proofs_dir.glob("*.py"))
    integrity_errors = 0
    print(f"\n[1/5] Static AST Integrity Audit ({len(py_files)} file(s) in {proofs_dir}):")
    for pf in py_files:
        rep = audit_script_integrity(pf)
        status = "CLEAN" if rep.clean else "FAILED"
        print(f"  {pf.name}: {status} ({len(rep.findings)} finding(s))")
        for f in rep.findings:
            print(f"    [{f.severity}] line {f.line} ({f.category}): {f.detail}")
            if f.severity == "ERROR":
                integrity_errors += 1

    # Load module
    mod = load_module_from_path(script_path)
    ep_name, fn = find_entrypoint(mod, func_name)
    print(f"\nLoaded entrypoint: {ep_name}")

    failures: list[tuple[str, str, int, tuple[str, ...], str]] = []
    slow_cases: list[tuple[str, int, float]] = []
    stats = Counter()
    center_lbl_kinds = Counter()
    alpha_counts = Counter()

    def record_result(tc: TestCase, ok: bool, errs: tuple[str, ...], dt: float, vres: Any) -> None:
        stats["total"] += 1
        if dt > slow_threshold_sec:
            slow_cases.append((tc.case_id, tc.n_edges, dt))
        if ok:
            stats["passed"] += 1
            if vres is not None:
                if vres.is_alpha_labeling:
                    alpha_counts["alpha"] += 1
                else:
                    alpha_counts["non_alpha"] += 1
                cl = vres.center_label
                if cl == 0:
                    center_lbl_kinds["0"] += 1
                elif cl == tc.n_edges:
                    center_lbl_kinds["n"] += 1
                else:
                    center_lbl_kinds["interior"] += 1
        else:
            stats["failed"] += 1
            if len(failures) < limit_failures:
                failures.append((tc.case_id, tc.family, tc.n_edges, errs, tc.description))

    # 2. Exhaustive non-isomorphic diameter-6 trees for n = 6..max_exhaustive_n
    print(f"\n[2/5] Exhaustive Non-Isomorphic Diameter-6 Suite (n=6..{max_exhaustive_n}):")
    t_exh_start = time.perf_counter()
    for n in range(6, max_exhaustive_n + 1):
        n_total = 0
        n_fail = 0
        t_n0 = time.perf_counter()
        for tc in enumerate_diameter6_trees(n):
            n_total += 1
            ok, errs, dt, vres = evaluate_case(fn, tc.edges)
            if not ok:
                n_fail += 1
            record_result(tc, ok, errs, dt, vres)
        t_n = time.perf_counter() - t_n0
        print(f"  n={n:2d}: {n_total - n_fail:5d}/{n_total:5d} passed ({n_fail} failed) [{t_n:.2f}s]")
    print(f"  Exhaustive elapsed: {time.perf_counter() - t_exh_start:.2f}s")

    # 3. Adversarial extremal suite (with K1-K10 novelty & open-gap breakdown)
    print("\n[3/5] Adversarial Extremal Families Suite:")
    adv_cases = generate_adversarial_suite()
    fam_pass = Counter()
    fam_total = Counter()
    fam_max_dt: dict[str, float] = {}
    novelty_pass = Counter()
    novelty_total = Counter()
    gap_pass = Counter()
    gap_total = Counter()
    t_adv_start = time.perf_counter()
    for tc in adv_cases:
        fam_total[tc.family] += 1
        nov = classify_diameter6_novelty(tc.edges)
        ok, errs, dt, vres = evaluate_case(fn, tc.edges)
        fam_max_dt[tc.family] = max(fam_max_dt.get(tc.family, 0.0), dt)
        if nov.is_strictly_open:
            novelty_total["strictly_open_outside_K1..K10"] += 1
            if ok:
                novelty_pass["strictly_open_outside_K1..K10"] += 1
        if nov.is_structurally_open:
            novelty_total["structurally_open_outside_K2..K10"] += 1
            if ok:
                novelty_pass["structurally_open_outside_K2..K10"] += 1
        for g in nov.open_gap_tags:
            gap_total[g] += 1
            if ok:
                gap_pass[g] += 1
        if ok:
            fam_pass[tc.family] += 1
        record_result(tc, ok, errs, dt, vres)
    for fam in sorted(fam_total):
        p = fam_pass[fam]
        tot = fam_total[fam]
        print(
            f"  {fam:22s}: {p:4d}/{tot:4d} passed ({tot - p:3d} failed) "
            f"[max {fam_max_dt[fam]*1000:6.2f} ms]"
        )
    print("\n  Novelty & Open-Gap Coverage (within Adversarial Suite):")
    for k_nov in ("structurally_open_outside_K2..K10", "strictly_open_outside_K1..K10"):
        print(f"    {k_nov:36s}: {novelty_pass[k_nov]:4d}/{novelty_total[k_nov]:4d} passed")
    for g in sorted(gap_total):
        print(f"    {g:36s}: {gap_pass[g]:4d}/{gap_total[g]:4d} passed")
    print(f"  Adversarial elapsed: {time.perf_counter() - t_adv_start:.2f}s")

    # 4. Vertex-ID permutation invariance (center != 0, shuffled edges/orientations)
    print("\n[4/5] Vertex-ID Permutation Invariance Suite:")
    perm_cases: list[TestCase] = []
    # Include all n=6..9 exhaustive + sample of adversarial cases
    for n in (6, 7, 8, 9):
        for tc in enumerate_diameter6_trees(n):
            perm_cases.append(tc)
    perm_cases.extend(adv_cases[::15])  # ~75 diverse adversarial trees including large ones
    perm_pass = 0
    perm_fail = 0
    for idx, tc in enumerate(perm_cases):
        p_edges = permute_vertex_ids(tc.edges, seed=9000 + idx, shift=0)
        ok, errs, dt, _ = evaluate_case(fn, p_edges)
        if ok:
            perm_pass += 1
        else:
            perm_fail += 1
            if len(failures) < limit_failures:
                failures.append(
                    (f"perm_{tc.case_id}", "vertex_permutation", tc.n_edges, errs, tc.description)
                )
    print(f"  Permuted 0..n vertex IDs: {perm_pass}/{len(perm_cases)} passed ({perm_fail} failed)")

    # 5. Determinism check
    print("\n[5/5] Determinism Check (20 diverse trees x 2 runs):")
    det_sample = list(enumerate_diameter6_trees(9))[:10] + adv_cases[::110][:10]
    det_mismatches = 0
    for tc in det_sample:
        r1 = fn([(u, v) for (u, v) in tc.edges])
        r2 = fn([(u, v) for (u, v) in tc.edges])
        if r1 != r2:
            det_mismatches += 1
    print(f"  Determinism mismatches: {det_mismatches}/{len(det_sample)}")

    # Summary
    print("\n" + "=" * 72)
    print("AUDIT SUMMARY")
    print("=" * 72)
    print(f"  AST integrity errors : {integrity_errors}")
    print(f"  Total trees tested   : {stats['total']} (+ {len(perm_cases)} permuted)")
    print(f"  Passed               : {stats['passed']}")
    print(f"  Failed               : {stats['failed']} (permuted failed: {perm_fail})")
    print(f"  Slow cases (>{slow_threshold_sec}s)   : {len(slow_cases)}")
    print(f"  Determinism errors   : {det_mismatches}")
    print(f"  Alpha vs Non-Alpha   : {dict(alpha_counts)}")
    print(f"  Center label kinds   : {dict(center_lbl_kinds)}")

    if slow_cases:
        print("\nSlowest cases:")
        for cid, n_e, dt in sorted(slow_cases, key=lambda x: -x[2])[:10]:
            print(f"  {cid} (n={n_e}): {dt:.3f}s")

    if failures:
        print(f"\nFirst {len(failures)} failure(s):")
        for cid, fam, n_e, errs, desc in failures:
            print(f"  - [{fam}] {cid} (n={n_e}) {desc}")
            for e in errs[:3]:
                print(f"      ERROR: {e}")

    ok_overall = (
        integrity_errors == 0
        and stats["failed"] == 0
        and perm_fail == 0
        and det_mismatches == 0
    )
    print("\nFINAL HARNESS VERDICT:", "PASS" if ok_overall else "FAIL")
    return 0 if ok_overall else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent adversarial audit runner")
    parser.add_argument("--script", type=Path, default=DEFAULT_SCRIPT)
    parser.add_argument("--func", type=str, default=None)
    parser.add_argument("--max-n", type=int, default=16)
    parser.add_argument("--limit-failures", type=int, default=20)
    parser.add_argument("--slow-threshold", type=float, default=0.5)
    args = parser.parse_args()
    return run_suite(
        args.script,
        func_name=args.func,
        max_exhaustive_n=args.max_n,
        limit_failures=args.limit_failures,
        slow_threshold_sec=args.slow_threshold,
    )


if __name__ == "__main__":
    raise SystemExit(main())
