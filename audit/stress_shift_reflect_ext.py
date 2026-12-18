"""Deterministic stress and regression suite for ShiftReflectExt (`proofs/shift_reflect_ext.py`).

Verifies:
  1. AST anti-cheat gate (`audit_script_integrity` + strict zero-`while` / zero-recursion
     check) on `proofs/shift_reflect_ext.py`, plus `scan_banned_tokens` on
     `lean/GracefulDiam6/ShiftReflectExt.lean`.
  2. Theorem S3 parametric sweeps: `t = 0..6` (`D = 2, 6, 10, 14, 18, 22, 26`),
     `r = 2..5`, distinct-arm instances `S3_odd_6_3..13` and `S3_odd_10_3..21`,
     optional `p_0` `L_2`-leaves on any arm, `wrap_starB` (even and odd shallow stars),
     `wrap_cat` (caterpillar branches), `(p_0, p_1)` at `r = 2`, and `EndpointLift` at `r = 2`.
  3. Lemma S2.1 (`apply_twin_adjacent_cut`) direct verification on synthetic adjacent cuts.
  4. Out-of-scope rejection (`r < 2`, `D = 4t`) raises `ValueError` cleanly.
  5. Permutation determinism (shuffled/shifted integer IDs, string IDs, and uncomparable
     custom hashable vertex IDs), labeled-edge verification, and cache-cleared reversed
     call-order independence.
"""
from __future__ import annotations

import ast
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "audit"))

from adversarial_generator import permute_vertex_ids
from audit_lean import scan_banned_tokens
from proofs import kcut_closure as kc
from proofs import shift_reflect_ext as sre
from verify_graceful import audit_script_integrity, verify_graceful_labeling


class _OpaqueNode:
    """Hashable vertex ID without `<` ordering support."""

    def __init__(self, idx: int) -> None:
        self.idx = idx

    def __hash__(self) -> int:
        return hash(("opaque", self.idx))

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _OpaqueNode) and self.idx == other.idx

    def __repr__(self) -> str:
        return f"N({self.idx})"


def _check_no_while_or_try(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.While):
            raise ValueError(f"{path.name}: unexpected `while` loop at line {node.lineno}")
        if isinstance(node, ast.Try):
            raise ValueError(f"{path.name}: unexpected `try/except` at line {node.lineno}")


def _check_case(
    tag: str,
    r: int,
    bs: tuple[tuple[int, ...], ...],
    seed: int,
    expected_prefix: str | None = None,
) -> dict[int, int]:
    edges = kc.build_canonical_edges(r, bs)
    plan = sre.select(bs, r)
    if plan is None:
        raise ValueError(f"{tag}: shift_reflect_ext.select returned None for r={r}, bs={bs}")
    if expected_prefix is not None and not plan[0].startswith(expected_prefix):
        raise ValueError(f"{tag}: expected route prefix {expected_prefix!r}, got {plan[0]!r}")

    f = sre.construct_graceful_labeling(edges)
    chk = verify_graceful_labeling(edges, f, expected_diameter=6)
    if not chk.valid:
        raise ValueError(f"{tag}: invalid labeling: {chk.errors}")
    mapped = [(f[u], f[v]) for u, v in edges]
    chk_m = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not chk_m.valid:
        raise ValueError(f"{tag}: labeled_edges_output invalid: {chk_m.errors}")

    # Permutation invariance (shifted/permuted integer IDs)
    perm = permute_vertex_ids(edges, seed, shift=401)
    f_p = sre.construct_graceful_labeling(perm)
    if not verify_graceful_labeling(perm, f_p, expected_diameter=6).valid:
        raise ValueError(f"{tag}: permuted labeling invalid")
    if sorted(f_p.values()) != sorted(f.values()):
        raise ValueError(f"{tag}: permuted label multiset mismatch")

    # String IDs
    str_edges = [(f"v_{u}", f"v_{v}") for u, v in edges]
    f_s = sre.construct_graceful_labeling(str_edges)
    if not verify_graceful_labeling(str_edges, f_s, expected_diameter=6).valid:
        raise ValueError(f"{tag}: string-ID labeling invalid")

    # Check list-of-lists / generator input to select() matches tuple plan
    if sre.select([list(b) for b in bs], r) != plan:
        raise ValueError(f"{tag}: list-of-lists select() mismatch")
    return f


def main() -> int:
    t0 = time.perf_counter()

    # 1. AST & Lean banned-token purity gates
    py_path = ROOT / "proofs" / "shift_reflect_ext.py"
    rep = audit_script_integrity(py_path)
    if rep.findings:
        raise ValueError(f"shift_reflect_ext.py AST findings: {rep.findings}")
    _check_no_while_or_try(py_path)
    print("[PASS] proofs/shift_reflect_ext.py AST clean (0 findings, 0 while, 0 try)")

    lean_path = ROOT / "lean" / "GracefulDiam6" / "ShiftReflectExt.lean"
    findings = scan_banned_tokens(lean_path)
    if findings:
        raise ValueError(f"ShiftReflectExt.lean banned tokens: {findings}")
    print("[PASS] lean/GracefulDiam6/ShiftReflectExt.lean banned-token scan clean")

    # 2. Parametric Theorem S3 sweeps
    sweep: list[tuple[str, int, tuple[tuple[int, ...], ...], str | None]] = []

    # 2a. t = 0..6 (D = 4t + 2), r = 2..5
    for t in range(0, 7):
        d_cnt = 4 * t + 2
        arms = tuple((1,) * (1 + 2 * ((i + t) % 4)) for i in range(d_cnt))
        for r in range(2, 6):
            sweep.append((f"s3_t{t}_D{d_cnt}_r{r}", r, arms, "s3_odd_d4t2"))

    # 2b. Distinct-arm v6-uncovered spot witnesses
    sweep.append(("S3_odd_6_3..13", 2, tuple((1,) * x for x in (3, 5, 7, 9, 11, 13)), "s3_odd_d4t2"))
    sweep.append(("S3_odd_10_3..21", 2, tuple((1,) * x for x in (3, 5, 7, 9, 11, 13, 15, 17, 19, 21)), "s3_odd_d4t2"))
    sweep.append(("S3_odd_14_3..29", 3, tuple((1,) * x for x in range(3, 31, 2)), "s3_odd_d4t2"))

    # 2c. Optional p_0 on any chosen arm (even & odd p_0)
    for p0 in (1, 2, 3, 6):
        for r in (2, 4):
            arms_p1 = ((1,) * 3 + (0,) * p0,) + tuple((1,) * x for x in (5, 7, 9, 11, 13))
            sweep.append((f"s3_p1_p{p0}_r{r}", r, arms_p1, "s3_odd_d4t2_p1"))

    # 2d. Single shallow star wrap (even & odd t_sh) and caterpillar wrap
    for t_sh in (1, 2, 3, 4):
        arms_sh = tuple((1,) * x for x in (3, 5, 7, 9, 11, 13)) + ((0,) * t_sh,)
        sweep.append((f"s3_wrap_sh{t_sh}", 2 + (t_sh % 2), arms_sh, "s3_odd_d4t2_wrap_starB"))
        arms_shp = ((1,) * 3 + (0,) * 3,) + tuple((1,) * x for x in (5, 7, 9, 11, 13)) + ((0,) * t_sh,)
        sweep.append((f"s3_p1_wrap_sh{t_sh}", 2, arms_shp, "s3_odd_d4t2_p1_wrap_starB"))

    for p_c, s_c in ((0, 2), (1, 3), (2, 4), (3, 1)):
        arms_cat = tuple((1,) * x for x in (3, 5, 7, 9, 11, 13)) + ((s_c,) + (0,) * p_c,)
        sweep.append((f"s3_wrap_cat_p{p_c}_s{s_c}", 2, arms_cat, "s3_odd_d4t2_wrap_cat"))

    # 2e. Bilateral (p_0, p_1) at r = 2 and single-star EndpointLift at r = 2
    for p0, p1 in ((1, 1), (2, 5), (4, 3)):
        arms_p2 = ((1,) * 3 + (0,) * p0, (1,) * 5 + (0,) * p1) + tuple((1,) * x for x in (7, 9, 11, 13))
        sweep.append((f"s3_p2_{p0}_{p1}", 2, arms_p2, "s3_odd_d4t2_p2"))

    for s_ex in (2, 3, 5):
        for p0, pl in ((0, 0), (2, 3)):
            arms_lift = ((s_ex,) + (1,) * 5 + (0,) * pl, (1,) * 3 + (0,) * p0) + tuple(
                (1,) * x for x in (7, 9, 11, 13)
            )
            sweep.append((f"s3_lift_s{s_ex}_p{p0}_{pl}", 2, arms_lift, "s3_odd_d4t2_lift"))

    forward: dict[str, dict[int, int]] = {}
    for idx, (tag, r, bs, pref) in enumerate(sweep):
        forward[tag] = _check_case(tag, r, bs, 7000 + idx, expected_prefix=pref)

    # 3. Uncomparable custom hashable vertex IDs check (via extended_labeling._parse)
    raw_edges = kc.build_canonical_edges(2, tuple((1,) * x for x in (3, 5, 7, 9, 11, 13)))
    nodes = {u: _OpaqueNode(u) for e in raw_edges for u in e}
    opaque_edges = [(nodes[u], nodes[v]) for u, v in raw_edges]
    f_op = sre.construct_graceful_labeling(opaque_edges)
    if not verify_graceful_labeling(opaque_edges, f_op, expected_diameter=6).valid:
        raise ValueError("Opaque hashable vertex-ID labeling invalid")
    print("[PASS] Uncomparable custom hashable vertex IDs accepted and valid")

    # 4. Out-of-scope rejection checks
    for r_bad, bs_bad in [
        (0, tuple((1,) * 3 for _ in range(6))),
        (1, tuple((1,) * 3 for _ in range(6))),
        (2, tuple((1,) * 3 for _ in range(4))),
    ]:
        if sre.select(bs_bad, r_bad) is not None:
            raise ValueError(f"Expected None for out-of-scope r={r_bad}, bs={bs_bad}")
        try:
            sre.construct_graceful_labeling(kc.build_canonical_edges(r_bad, bs_bad))
            raise AssertionError(f"Expected ValueError for r={r_bad}, bs={bs_bad}")
        except ValueError:
            pass
    print("[PASS] Out-of-scope trees rejected cleanly with None / ValueError")

    # 5. Cache-cleared reversed call-order determinism
    sre.clear_cache()
    for tag, r, bs, _ in reversed(sweep):
        edges = kc.build_canonical_edges(r, bs)
        if sre.construct_graceful_labeling(edges) != forward[tag]:
            raise ValueError(f"Order-dependent ShiftReflectExt output on {tag}")
    print(f"[PASS] Cache-cleared reversed call-order determinism ({len(sweep)}/{len(sweep)})")

    # 6. Lemma S2.1 (apply_twin_adjacent_cut) sanity check on exact adjacent cuts
    # Path P_6 = 2-0-5-1-4-3 (m=5) has exact adjacent cuts (g=2, k=2) and (g=3, k=3)
    # with anchors R_1 = g+k-1 = 3 and R_2 = g+k+1 = 5.
    p6 = [(0, 2), (0, 5), (1, 5), (1, 4), (3, 4)]
    for q in (0, 1, 2, 3, 5):
        out = sre.apply_twin_adjacent_cut(p6, 2, 2, q)
        m_new = 5 + 4 * q
        if len(out) != m_new:
            raise ValueError(f"S2.1 q={q}: wrong edge count {len(out)}")
        diffs = sorted(abs(u - v) for u, v in out)
        if diffs != list(range(1, m_new + 1)):
            raise ValueError(f"S2.1 q={q}: bad diffs {diffs}")
    print("[PASS] Lemma S2.1 (apply_twin_adjacent_cut) verified for q in {0, 1, 2, 3, 5}")

    dt = time.perf_counter() - t0
    print(f"[PASS] ShiftReflectExt stress suite passed: {len(sweep)}/{len(sweep)} S3 trees ({dt:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
