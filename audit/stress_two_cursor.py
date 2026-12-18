"""Deterministic stress and regression suite for TwoCursor (`proofs/two_cursor.py`).

Verifies:
  1. AST anti-cheat gate (`audit_script_integrity`) on `proofs/two_cursor.py`,
     `proofs/kcut_closure.py`, and `proofs/extended_labeling.py` (0 findings), plus
     `scan_banned_tokens` on `TwoCursorCerts.lean`, `TwoCursorWalk.lean`,
     `TwoCursorStage2.lean`, and `TwoCursor.lean`.
  2. Direct `two_cursor.select` / `construct_graceful_labeling` and unified
     `extended_labeling.classify_theorem_case` / `construct_graceful_labeling` across
     parametric families for T1, T1b, T2, T3, T4, and T5:
       - Odd D (3, 5, 7, 9, 11) including `3 mod 4` all-even-degree `RURLDR` tail,
       - All 6 even-D Stage-2 gadgets (`G1`, `G2`, `G3`, `G5`, `G6`, `G7`),
       - Even and odd shallow-star counts `k = 0..7` (`s_pairs = 0..3` + optional wrapped `t0 >= 1`),
       - Arbitrary center leaves `r >= 0`,
       - Matched `(1, 1)^t` outer shallow `B_1` prefixes (`T5_prefix`),
     checked in vertex-map and labeled-edge modes under permuted integer and string vertex IDs,
     plus cache-cleared reversed call-order determinism.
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
from proofs import extended_labeling as ext
from proofs import kcut_closure as kc
from proofs import two_cursor as tc
from verify_graceful import audit_script_integrity, verify_graceful_labeling


def _check_case(
    tag: str,
    r: int,
    bs: tuple[tuple[int, ...], ...],
    seed: int,
    *,
    expected_prefix: str | None = None,
) -> str:
    edges = kc.build_canonical_edges(r, bs)

    plan = tc.select(bs, r)
    if plan is None:
        raise ValueError(f"{tag}: two_cursor.select returned None for r={r}, bs={bs}")
    if expected_prefix is not None and not plan[0].startswith(expected_prefix):
        raise ValueError(f"{tag}: expected plan prefix {expected_prefix!r}, got {plan[0]!r}")
    f_tc = tc.construct_graceful_labeling(edges)
    chk_tc = verify_graceful_labeling(edges, f_tc, expected_diameter=6)
    if not chk_tc.valid:
        raise ValueError(f"{tag}: two_cursor invalid: {chk_tc.errors}")
    mapped_tc = [(f_tc[u], f_tc[v]) for u, v in edges]
    chk_m_tc = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped_tc)
    if not chk_m_tc.valid:
        raise ValueError(f"{tag}: two_cursor labeled_edges_output invalid: {chk_m_tc.errors}")

    cls = ext.classify_theorem_case(edges)
    if cls is None:
        raise ValueError(f"{tag}: extended_labeling returned None for r={r}, bs={bs}")
    f_ext = ext.construct_graceful_labeling(edges)
    chk_ext = verify_graceful_labeling(edges, f_ext, expected_diameter=6)
    if not chk_ext.valid:
        raise ValueError(f"{tag}: extended_labeling invalid: {chk_ext.errors}")

    perm = permute_vertex_ids(edges, seed, shift=607)
    if ext.classify_theorem_case(perm) != cls:
        raise ValueError(f"{tag}: ID-permutation altered classification ({cls})")
    f_p = ext.construct_graceful_labeling(perm)
    if not verify_graceful_labeling(perm, f_p, expected_diameter=6).valid:
        raise ValueError(f"{tag}: permuted labeling invalid")

    str_edges = [(f"nd_{u}", f"nd_{v}") for u, v in edges]
    f_s = tc.construct_graceful_labeling(str_edges)
    if not verify_graceful_labeling(str_edges, f_s, expected_diameter=6).valid:
        raise ValueError(f"{tag}: string-ID two_cursor labeling invalid")
    return plan[0]


def main() -> int:
    t0 = time.perf_counter()

    # 1. AST & Lean banned-token purity gates
    for stem in ("two_cursor", "kcut_closure", "extended_labeling"):
        rep = audit_script_integrity(ROOT / "proofs" / f"{stem}.py")
        if rep.findings:
            raise ValueError(f"{stem}.py AST findings: {rep.findings}")
        print(f"[PASS] proofs/{stem}.py AST clean (0 findings)")

    for lstem in ("TwoCursorCerts", "TwoCursorWalk", "TwoCursorStage2", "TwoCursor"):
        lpath = ROOT / "lean" / "GracefulDiam6" / f"{lstem}.lean"
        findings = scan_banned_tokens(lpath)
        if findings:
            raise ValueError(f"{lstem}.lean banned tokens: {findings}")
        print(f"[PASS] lean/GracefulDiam6/{lstem}.lean banned-token scan clean")

    # 2. Parametric Two-Cursor T1..T5 suite covering odd D and all 6 even-D gadgets (G1..G7)
    cases: list[tuple[str, int, tuple[tuple[int, ...], ...], str | None]] = [
        # T1 syntactic (complete, s >= 3, mixed arm with d >= 3 or all-even s)
        ("T1_odd3_mix", 0, ((3, 4, 3), (3, 5), (4, 3)), "T1_"),
        ("T1_odd3_r4", 4, ((3, 4, 5), (3, 3), (4, 4, 4)), "T1_"),
        ("T1_odd3_e3mod4", 2, ((3, 4), (3, 5), (4, 4, 3, 3)), "T1_"),
        ("T1_G1_D4", 1, ((3, 4, 3), (3, 4), (3,), (5,)), "T1_"),
        ("T1_G2_D6", 0, ((3, 4), (3, 5), (4, 4), (3, 3), (5, 3), (4, 3, 3, 5)), "T1_"),
        ("T1_G3_D6", 3, ((3, 4), (3, 5), (4, 3), (3, 3, 4), (3,), (5,)), "T1_"),
        ("T1_G5_D4", 2, ((3, 4, 3, 5), (3, 3), (4, 4), (3, 5)), "T1_"),
        (
            "T1_G6_D8",
            1,
            ((3, 4, 3), (3, 5, 3), (4, 4, 3), (3, 3, 5), (3,), (4,), (5,), (3,)),
            "T1_",
        ),
        ("T1_G7_D4", 0, ((3, 4, 5, 3), (3, 3), (4, 5), (3,)), "T1_"),
        # T1b complete (no d >= 3 mixed arm, parity satisfied)
        ("T1b_G2_d2mix", 1, ((3, 4), (3, 4), (3, 5), (3, 5), (4, 4), (3, 3)), "T1b_"),
        # T3 shallow stars (even k and odd k with smallest shallow star t0 >= 1 wrapped)
        ("T3_even_sh2", 2, ((3, 4, 3), (3, 5), (4, 3), (0, 0, 0), (0, 0, 0, 0)), "T3_"),
        ("T3_odd_sh3_t0_1", 1, ((3, 4, 3), (3, 4), (3,), (5,), (0,), (0, 0, 0), (0, 0, 0, 0)), "T3_"),
        (
            "T3_G7_sh5",
            3,
            ((3, 4, 3, 3), (3, 5), (4, 4), (5,), (0, 0), (0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0)),
            "T3_",
        ),
        # T2 complete (min_s = 2, odd D + G1..G7, mixed parity and all-even s >= 2)
        ("T2_odd3_mix", 0, ((2, 3, 2), (2, 3), (2, 2)), "T2_"),
        ("T2_G1_D4", 2, ((2, 3, 2), (2, 2), (3,), (2,)), "T2_"),
        ("T2_G2_D6_allev", 1, ((2, 2), (2, 4), (4, 2), (2, 2), (2, 4), (2, 2)), "T2_"),
        ("T2_G2_D8_mix", 0, ((2, 3, 2, 2), (2, 2), (2, 3), (3, 3), (2, 2), (2, 4), (2, 3), (2, 2)), "T2_"),
        ("T2_G3_D6_mix", 2, ((2, 3), (2, 2), (3, 2), (2, 3, 2), (3,), (2,)), "T2_"),
        ("T2_G5_D4_mix", 1, ((2, 3, 2, 2), (2, 3), (2, 2), (3, 3)), "T2_"),
        (
            "T2_G6_D8_mix",
            0,
            ((2, 3, 2), (2, 2, 3), (3, 3, 2), (2, 4, 3), (2,), (3,), (2,), (2,)),
            "T2_",
        ),
        ("T2_G7_D4_mix", 3, ((2, 3, 2, 4), (2, 2), (3, 2), (2,)), "T2_"),
        # T4 shallow stars (min_s = 2, even and odd shallow-star counts)
        ("T4_even_sh2", 0, ((2, 3, 2), (2, 2), (3, 2), (0, 0), (0, 0, 0)), "T4_"),
        ("T4_odd_sh3_wrap1", 2, ((2, 3, 2), (2, 3), (2,), (3,), (0,), (0, 0), (0, 0, 0)), "T4_"),
        (
            "T4_G2_sh4",
            1,
            ((2, 3), (2, 2), (3, 3), (2, 4), (2, 2), (3, 2), (0, 0), (0, 0), (0, 0, 0), (0, 0)),
            "T4_",
        ),
        # T5 matched (1, 1)^t outer shallow B_1 prefix + q_min = 2 core (ek in {.R1, .L1})
        ("T5_b1_pair1_odd3_mix", 0, ((2, 3, 2), (2, 2), (2, 3), (0,), (0,)), "T5_"),
        ("T5_b1_pair1_G1_D4", 2, ((2, 3, 2), (2, 2), (3,), (2,), (0,), (0,)), "T5_"),
        ("T5_b1_pair2_G3_D6", 0, ((2, 3), (2, 2), (3, 2), (2, 3, 2), (3,), (2,), (0,), (0,), (0,), (0,)), "T5_"),
        ("T5_b1_pair2_oddwrap", 2, ((2, 3, 2), (2, 2), (2, 3), (0,), (0,), (0,), (0,), (0,)), "T5_"),
    ]

    # Add parametric scaling sweep up to D = 19
    for p in range(2, 10):
        D = 2 * p + 1
        arms = ((2, 3, 2),) + tuple((2, 2) if i % 2 == 0 else (2, 3) for i in range(D - 1))
        cases.append((f"T2_scale_D{D}", p % 3, arms, "T2_"))

    forward_labels: dict[str, dict[int, int]] = {}
    for idx, (tag, r, bs, pref) in enumerate(cases):
        got = _check_case(tag, r, bs, 7000 + idx, expected_prefix=pref)
        edges = kc.build_canonical_edges(r, bs)
        forward_labels[tag] = tc.construct_graceful_labeling(edges)
        if idx < 27:
            print(f"[PASS] {tag}: {got} (n={len(edges)})")

    tc.select.cache_clear()
    for tag, r, bs, _ in reversed(cases):
        edges = kc.build_canonical_edges(r, bs)
        if tc.construct_graceful_labeling(edges) != forward_labels[tag]:
            raise ValueError(f"Order-dependent TwoCursor output on {tag}")

    dt = time.perf_counter() - t0
    print(
        f"[PASS] TwoCursor stress suite passed: {len(cases)}/{len(cases)} "
        f"T1-T5 trees verified ({dt:.2f}s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
