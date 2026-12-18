"""Deterministic stress and regression suite for ShiftReflect (`proofs/shift_reflect.py`).

Verifies:
  1. AST anti-cheat gate (`audit_script_integrity`) on `proofs/shift_reflect.py`,
     `proofs/kcut_closure.py`, and `proofs/extended_labeling.py` (0 findings), plus
     `scan_banned_tokens` on `ShiftReflectCore.lean` and `ShiftReflect.lean`.
  2. All 10 remaining `n <= 24` diameter-6 trees (`rem_small_10` at `n = 23, 24`) that
     were outside `v5.0.0`, verifying `extended_labeling.classify_theorem_case` and
     `construct_graceful_labeling` in vertex-map and labeled-edge modes under permuted
     integer and string vertex IDs.
  3. Parametric Shift-Reflect Mod-2 families:
       - `uniform_11`: `[[1, 1]] * D` + `r` center leaves for `D = 2..30, r in {0, 2}`,
       - `pure_s1`: all-even (`peel_even_d0`), all 4 `E >= 1` parity branches, and
         all-odd `D = 4t` (`t = 1..8`),
       - E1 (`e1_b0_kcut`), E2 (`e2_wrap_starB`, `e2_wrap_cat`, `e2_max_arm`, `odd_shallow`),
         E3 (`e3_transfer`), E4 (`e4_twin_pump`), and E5 (`e5_kcut`),
     including cache-cleared reversed call-order determinism.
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
from proofs import shift_reflect as sr
from verify_graceful import audit_script_integrity, verify_graceful_labeling


REM_SMALL_10: list[tuple[str, int, tuple[tuple[int, ...], ...]]] = [
    ("n23_013", 0, ((1,), (1,), (1, 1, 1), (1, 1, 1), (0, 0))),
    ("n23_018", 0, ((1,), (1,), (1, 1), (1, 1), (1, 1), (0,))),
    ("n23_135", 0, ((1,), (1, 1), (1, 1), (1, 1, 1, 1, 0))),
    ("n23_142", 0, ((1, 1), (1, 1, 1), (1, 1, 1), (1, 0))),
    ("n23_146", 0, ((1, 1), (1, 1), (1, 1), (2, 1, 0, 0))),
    ("n24_059", 0, ((1,), (1, 1), (1, 1), (1, 1), (2,), (0,))),
    ("n24_186", 1, ((1, 1), (1, 1), (1, 1, 1, 1, 1, 1))),
    ("n24_198", 1, ((1, 1), (1, 1, 1), (1, 1, 1, 1, 1))),
    ("n24_300", 0, ((1,), (1,), (1,), (1, 1), (1, 1), (1, 1))),
    ("n24_325", 0, ((1, 1), (1, 1), (1, 1), (2, 2, 0, 0))),
]


def _check_ext_and_sr(
    tag: str,
    r: int,
    bs: tuple[tuple[int, ...], ...],
    seed: int,
    *,
    require_direct_sr: bool = False,
) -> str:
    edges = kc.build_canonical_edges(r, bs)
    if require_direct_sr:
        plan = sr.select(bs, r)
        if plan is None:
            raise ValueError(f"{tag}: shift_reflect.select returned None for r={r}, bs={bs}")
        f_sr = sr.construct_graceful_labeling(edges)
        chk_sr = verify_graceful_labeling(edges, f_sr, expected_diameter=6)
        if not chk_sr.valid:
            raise ValueError(f"{tag}: shift_reflect invalid: {chk_sr.errors}")

    cls = ext.classify_theorem_case(edges)
    if cls is None:
        raise ValueError(f"{tag}: extended_labeling returned None for r={r}, bs={bs}")
    f = ext.construct_graceful_labeling(edges)
    chk = verify_graceful_labeling(edges, f, expected_diameter=6)
    if not chk.valid:
        raise ValueError(f"{tag}: extended_labeling invalid: {chk.errors}")
    mapped = [(f[u], f[v]) for u, v in edges]
    chk_m = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not chk_m.valid:
        raise ValueError(f"{tag}: labeled_edges_output invalid: {chk_m.errors}")

    perm = permute_vertex_ids(edges, seed, shift=401)
    if ext.classify_theorem_case(perm) != cls:
        raise ValueError(f"{tag}: ID-permutation altered classification ({cls})")
    f_p = ext.construct_graceful_labeling(perm)
    if not verify_graceful_labeling(perm, f_p, expected_diameter=6).valid:
        raise ValueError(f"{tag}: permuted labeling invalid")

    str_edges = [(f"v_{u}", f"v_{v}") for u, v in edges]
    f_s = ext.construct_graceful_labeling(str_edges)
    if not verify_graceful_labeling(str_edges, f_s, expected_diameter=6).valid:
        raise ValueError(f"{tag}: string-ID labeling invalid")
    return cls


def main() -> int:
    t0 = time.perf_counter()

    # 1. AST & Lean banned-token purity gates
    for stem in ("shift_reflect", "kcut_closure", "extended_labeling"):
        rep = audit_script_integrity(ROOT / "proofs" / f"{stem}.py")
        if rep.findings:
            raise ValueError(f"{stem}.py AST findings: {rep.findings}")
        print(f"[PASS] proofs/{stem}.py AST clean (0 findings)")

    for lstem in ("ShiftReflectCore", "ShiftReflect"):
        lpath = ROOT / "lean" / "GracefulDiam6" / f"{lstem}.lean"
        findings = scan_banned_tokens(lpath)
        if findings:
            raise ValueError(f"{lstem}.lean banned tokens: {findings}")
        print(f"[PASS] lean/GracefulDiam6/{lstem}.lean banned-token scan clean")

    # 2. All 10 remaining n <= 24 residual trees (rem_small_10)
    for idx, (tid, r, bs) in enumerate(REM_SMALL_10):
        cls = _check_ext_and_sr(tid, r, bs, 2000 + idx, require_direct_sr=True)
        print(f"[PASS] rem_small_10 {tid}: {cls}")

    # 3. Parametric Shift-Reflect & E1-E5 sweeps
    sweep: list[tuple[str, int, tuple[tuple[int, ...], ...]]] = []

    # 3a. uniform_11: D = 2..30, r in {0, 2}
    for D in range(2, 31):
        for r in (0, 2):
            sweep.append((f"u11_D{D}_r{r}", r, tuple((1, 1) for _ in range(D))))

    # 3b. pure_s1: all-even, E >= 1 branches 1..4, and all-odd D = 4t (t = 1..8)
    sweep.extend(
        [
            ("ps1_even_4", 0, ((1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1, 1, 1))),
            ("ps1_b1_O3E2", 1, ((1,), (1, 1, 1), (1, 1, 1, 1, 1), (1, 1), (1, 1, 1, 1))),
            ("ps1_b2_O4E1", 0, ((1,), (1, 1, 1), (1, 1, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1))),
            ("ps1_b3_O2E4", 0, ((1,), (1, 1, 1), (1, 1), (1, 1), (1, 1, 1, 1), (1, 1, 1, 1))),
            (
                "ps1_b4_O2E3",
                0,
                ((1,), (1, 1, 1), (1, 1), (1, 1, 1, 1), (1, 1, 1, 1, 1, 1)),
            ),
        ]
    )
    for t in range(1, 9):
        arms_4t = tuple((1,) * (1 + 2 * (i % 3)) for i in range(4 * t))
        sweep.append((f"ps1_D4t_t{t}", t % 2, arms_4t))

    # 3c. E1-E5 corollaries
    for p0 in (1, 2, 3, 5):
        sweep.append(
            (
                f"e1_p{p0}",
                1,
                ((1,), (1, 1), (1, 1), (1, 1, 1, 1) + (0,) * p0),
            )
        )
    sweep.extend(
        [
            ("e2_starB_D4t", 0, ((1,), (1,), (1, 1, 1), (1, 1, 1), (0, 0, 0))),
            ("e2_cat_b2", 1, ((1, 1), (1, 1, 1), (1, 1, 1), (3, 0, 0))),
            ("e2_odd_sh_cat", 0, ((1,), (1, 1), (1, 1), (1, 1), (3, 0), (0, 0, 0))),
            ("e2_two_sh", 1, ((1, 1), (1, 1), (1, 1, 1, 1), (0, 0, 0), (0, 0))),
            ("e2_max_arm", 0, ((1, 1), (1, 1), (1, 1), (1, 1, 0, 0, 0))),
            ("e2_max_arm_lift_odd", 0, ((1, 1), (1, 1), (3, 1, 1, 0))),
        ]
    )
    for t_mix in (2, 3, 4):
        for k_mix in range(1, 7):
            for s_extra in (1, 2, 3, 4):
                arms_mix = tuple((1, 1) for _ in range(2 * t_mix - 2)) + (
                    (s_extra, 1, 1),
                    (1,) * k_mix,
                )
                sweep.append((f"e2d_fmix_t{t_mix}_k{k_mix}_s{s_extra}", 0, arms_mix))
    for k in (2, 3, 4):
        for h in (0, 1):
            arms_e3 = ((2, 1) + (0,) * (2 * h + 2),) + tuple((1, 1) for _ in range(2 * k - 1))
            sweep.append((f"e3_k{k}_h{h}", h, arms_e3))
            arms_e4 = ((3, 3) + (0,) * (2 * h),) + tuple((1, 1) for _ in range(2 * k - 1))
            sweep.append((f"e4_k{k}_h{h}", 0, arms_e4))
    for q in (2, 3, 4, 5):
        for t_add in (1, 3, 4):
            arms_e5 = ((1 + t_add, 1),) + tuple((1, 1) for _ in range(2 * q - 1))
            sweep.append((f"e5_q{q}_t{t_add}", 1, arms_e5))

    forward_labels: dict[str, dict[int, int]] = {}
    for idx, (tag, r, bs) in enumerate(sweep):
        _check_ext_and_sr(tag, r, bs, 5000 + idx, require_direct_sr=True)
        edges = kc.build_canonical_edges(r, bs)
        forward_labels[tag] = sr.construct_graceful_labeling(edges)

    sr.select.cache_clear()
    for tag, r, bs in reversed(sweep):
        edges = kc.build_canonical_edges(r, bs)
        if sr.construct_graceful_labeling(edges) != forward_labels[tag]:
            raise ValueError(f"Order-dependent ShiftReflect output on {tag}")

    dt = time.perf_counter() - t0
    print(
        f"[PASS] ShiftReflect stress suite passed: 10/10 rem_small_10 + "
        f"{len(sweep)}/{len(sweep)} parametric E1-E5 trees ({dt:.2f}s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
