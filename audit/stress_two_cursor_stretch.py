"""Deterministic stress and regression suite for TwoCursor-Stretch (`proofs/two_cursor_stretch.py`).

Verifies:
  1. AST anti-cheat gate (`audit_script_integrity`, 0 findings) on `proofs/two_cursor_stretch.py`,
     plus `scan_banned_tokens` on all `TwoCursorStretch*.lean` modules.
  2. Closed-form Theorem T6b on W_4..W_24 (even) plus generalized T6b (arbitrary even s >= 2,
     r >= 0, k in {0, 1}, duplicate middle pairs, Case B q = 0).
  3. Frontier regression cases (`comp_008`, `comp_028`, `c12_042`, `bal_058`, `c12_010`,
     `d4ev_010`, `d4ev_004`, `d4ev_027`) plus parametric `G8_all_odd_r1`, `G9_D4_2223`,
     and `G10_D4_2222` instances.
  4. Vertex-map & labeled-edge verification, `select_core` / `select_dfa` / `solve_edges` /
     `solve_edges_dfa` / `construct_graceful_labeling` parity, permuted integer and string
     vertex IDs, and cache-cleared reversed call-order determinism.
"""
from __future__ import annotations

from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "audit"))

from adversarial_generator import permute_vertex_ids
from audit_lean import scan_banned_tokens
from proofs import kcut_closure as kc
from proofs import two_cursor_stretch as tcs
from verify_graceful import audit_script_integrity, verify_graceful_labeling


def _make_wm(m: int) -> tuple[tuple[int, ...], ...]:
    return ((1, 1),) + tuple((2, 1) * i for i in range(1, m))


def _check_case(
    tag: str,
    r: int,
    bs: tuple[tuple[int, ...], ...],
    seed: int,
    *,
    expected_prefix: str | None = None,
    require_dfa: bool = False,
) -> str:
    edges = kc.build_canonical_edges(r, bs)
    plan = tcs.select(bs, r)
    if plan is None:
        raise ValueError(f"{tag}: select returned None")
    if expected_prefix is not None and not plan[0].startswith(expected_prefix):
        raise ValueError(f"{tag}: expected prefix {expected_prefix!r}, got {plan[0]!r}")
    if tcs.select_core(kc.canon_key(r, bs)) != plan:
        raise ValueError(f"{tag}: select_core disagrees with select")

    f = tcs.construct_graceful_labeling(edges)
    chk = verify_graceful_labeling(edges, f, expected_diameter=6)
    if not chk.valid:
        raise ValueError(f"{tag}: invalid labeling: {chk.errors}")
    mapped = [(f[u], f[v]) for u, v in edges]
    chk_m = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not chk_m.valid:
        raise ValueError(f"{tag}: labeled_edges_output invalid: {chk_m.errors}")
    if tcs.solve_edges(edges) != f:
        raise ValueError(f"{tag}: solve_edges disagrees with construct_graceful_labeling")

    if require_dfa:
        pd = tcs.select_dfa(bs, r)
        if pd is None:
            raise ValueError(f"{tag}: select_dfa returned None")
        fd = tcs.solve_edges_dfa(edges)
        if fd is None or not verify_graceful_labeling(edges, fd, expected_diameter=6).valid:
            raise ValueError(f"{tag}: solve_edges_dfa invalid")

    perm = permute_vertex_ids(edges, seed, shift=709)
    fp = tcs.construct_graceful_labeling(perm)
    if not verify_graceful_labeling(perm, fp, expected_diameter=6).valid:
        raise ValueError(f"{tag}: permuted labeling invalid")
    if sorted((min(f[u], f[v]), max(f[u], f[v])) for u, v in edges) != sorted(
        (min(fp[u], fp[v]), max(fp[u], fp[v])) for u, v in perm
    ):
        raise ValueError(f"{tag}: permutation altered induced labeled edge set")

    str_edges = [(f"v_{u}", f"v_{v}") for u, v in edges]
    fs = tcs.construct_graceful_labeling(str_edges)
    if not verify_graceful_labeling(str_edges, fs, expected_diameter=6).valid:
        raise ValueError(f"{tag}: string-ID labeling invalid")
    return plan[0]


def main() -> int:
    t0 = time.perf_counter()

    # 1. AST & Lean banned-token gates
    rep = audit_script_integrity(ROOT / "proofs" / "two_cursor_stretch.py")
    if rep.findings:
        raise ValueError(f"two_cursor_stretch.py AST findings: {rep.findings}")
    print("[PASS] proofs/two_cursor_stretch.py AST clean (0 findings)")

    lean_files = sorted((ROOT / "lean" / "GracefulDiam6").glob("TwoCursorStretch*.lean"))
    if not lean_files:
        raise ValueError("No TwoCursorStretch*.lean files found")
    for lpath in lean_files:
        findings = scan_banned_tokens(lpath)
        if findings:
            raise ValueError(f"{lpath.name} banned tokens: {findings}")
        print(f"[PASS] lean/GracefulDiam6/{lpath.name} banned-token scan clean")

    # 2. Witness family W_4..W_24 (even) + generalized T6b
    cases: list[tuple[str, int, tuple[tuple[int, ...], ...], str | None, bool]] = []
    for m in range(4, 26, 2):
        pref = "TC_dfa_" if m in (4, 6) else ("TC_T6b_Wm_B" if m % 4 == 0 else "TC_T6b_Wm_A")
        cases.append((f"W_{m}", 0, _make_wm(m), pref, True))
    cases.extend([
        (
            "T6b_genA_dup_r3_k1",
            3,
            ((1, 1),)
            + tuple(tuple([1] * (d // 2) + [2 + 2 * (j % 4) for j in range(d // 2)]) for d in (2, 4, 6, 8, 10, 4, 6, 4, 6))
            + ((0, 0, 0),),
            "TC_T6b_Wm_A",
            True,
        ),
        (
            "T6b_genB_r2_k1",
            2,
            ((1, 1),)
            + tuple(tuple([1] * (d // 2) + [2 + 2 * (j % 5) for j in range(d // 2)]) for d in (2, 4, 6, 8, 10, 12, 14, 8, 2, 4, 10))
            + ((0, 0),),
            "TC_T6b_Wm_B",
            True,
        ),
    ])

    # 3. Frontier regression cases
    cases.extend([
        ("comp_008", 0, ((2, 1), (2, 2, 2), (2, 1), (1, 1)), "TC_dfa_G9_D4_2223", True),
        ("comp_028", 0, ((2, 2, 1), (2, 1, 1), (2, 2, 1, 1, 1, 1), (2, 1, 1, 1), (3,), (2, 2), (1, 1), (2, 2), (3, 1)), "TC_dfa_", True),
        ("c12_042", 0, ((1, 1, 1), (2, 2), (2, 1), (2, 1)), "TC_dfa_G9_D4_2223", True),
        ("bal_058", 0, ((3, 2), (3, 2), (2, 2, 1), (1, 1)), "TC_dfa_G9_D4_2223", True),
        ("c12_010", 0, ((2,), (2, 1), (2, 1), (1, 1), (2, 1, 1, 1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1, 1, 1, 1), (1, 1, 1), (1, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 1), (2,), (2, 2, 1, 1)), "TC_dfa_", True),
        ("d4ev_010", 1, ((4, 3, 1), (4, 2, 1, 1, 1), (4, 3, 3, 3, 0), (4, 3, 1), (0, 0), (0, 0)), "TC_dfa_G8_all_odd_r1", True),
        ("d4ev_027", 1, ((3, 0, 0), (4, 4, 2, 2), (1, 0, 0), (4, 4), (1, 1), (2, 0, 0), (0, 0, 0), (0,)), "TC_dfa_", True),
        ("d4ev_004", 0, ((2, 2, 2, 1, 0), (3, 2, 2, 2, 2, 0, 0), (3, 1, 1, 0), (3, 2, 2, 1, 1, 0)), "TC_transducer_", False),
    ])

    # 4. Parametric G8 / G9 / G10 (incl. large s and r >= 0)
    cases.extend([
        ("G8_D4_r1", 1, ((1, 2, 3), (2, 2, 5), (1, 4, 3), (3, 5, 7)), "TC_dfa_G8_all_odd_r1", True),
        ("G8_D6_r2_k2", 2, ((1, 2, 3), (2, 5, 2), (1, 3, 4), (2, 7, 3), (1,), (3,), (0, 0), (0, 0, 0)), "TC_dfa_G8_all_odd_r1", True),
        ("G8_D8_r1", 1, ((1, 2, 3), (2, 3, 4), (1, 5, 2), (3, 2, 5), (2, 1, 2), (3,), (1,), (5,)), "TC_dfa_", True),
        ("G8_D10_r1", 1, ((1, 2, 3), (2, 3, 4), (1, 5, 2), (3, 2, 5), (3,), (1,), (5,), (2,), (4,), (1,)), "TC_dfa_G8_all_odd_r1", True),
        ("G9_big_r0", 0, ((1, 15), (22, 31), (2, 40), (3, 15, 22)), "TC_dfa_G9_D4_2223", True),
        ("G9_big_r3", 3, ((1, 2), (14, 21), (30, 42), (1, 3, 19)), "TC_dfa_G9_D4_2223", True),
        ("G10_big_r0", 0, ((1, 14), (21, 30), (2, 42), (3, 21)), "TC_dfa_G10_D4_2222", True),
        ("G10_big_r5", 5, ((1, 1), (2, 14), (3, 21), (4, 30)), "TC_dfa_G10_D4_2222", True),
        ("G10_rot_test", 1, ((1, 1), (1, 1), (2, 3), (4, 5)), "TC_dfa_G10_D4_2222", True),
    ])

    forward_labels: dict[str, dict[int, int]] = {}
    for idx, (tag, r, bs, pref, req_dfa) in enumerate(cases):
        got = _check_case(tag, r, bs, 9000 + idx, expected_prefix=pref, require_dfa=req_dfa)
        edges = kc.build_canonical_edges(r, bs)
        forward_labels[tag] = tcs.construct_graceful_labeling(edges)
        print(f"[PASS] {tag}: {got} (n={len(edges)})")

    tcs.select.cache_clear()
    tcs.select_dfa.cache_clear()
    for tag, r, bs, _, _ in reversed(cases):
        edges = kc.build_canonical_edges(r, bs)
        if tcs.construct_graceful_labeling(edges) != forward_labels[tag]:
            raise ValueError(f"Order-dependent output on {tag}")

    dt = time.perf_counter() - t0
    print(f"[PASS] TwoCursor-Stretch stress suite passed: {len(cases)}/{len(cases)} verified ({dt:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
