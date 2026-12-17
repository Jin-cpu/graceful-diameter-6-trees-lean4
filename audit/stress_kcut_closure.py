"""Deterministic stress and regression suite for KCutClosure (`proofs/kcut_closure.py`).

Verifies:
  1. AST anti-cheat gate (`audit_script_integrity`) on `proofs/kcut_closure.py` and
     `proofs/extended_labeling.py` (0 findings).
  2. Concrete diameter-6 tree verification across all 5 KCutClosure modes:
       - `kcut_endpoint_batch`
       - `kcut_endpoint_lift`
       - `kcut_endpoint_wrap`
       - `kcut_interior` (including explicit verification of `k >= 5` non-alpha cuts)
       - `kcut_two_anchor`
     both standalone (`kcut_closure.construct_graceful_labeling`) and integrated
     (`extended_labeling.construct_graceful_labeling`, asserting strict `kcut_*` dispatch
     outside prior v4.0.0 + Superdock62 + SkipTape routes), in vertex-map and labeled-edge modes.
  3. Vertex-ID permutation invariance (shuffled/shifted integer IDs and string IDs) and
     cache-cleared reversed call-order determinism across 120 diameter-6 trees spanning
     `n = 23 .. 183`.
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "audit"))

from adversarial_generator import permute_vertex_ids
from proofs import extended_labeling as ext
from proofs import kcut_closure as kc
from verify_graceful import audit_script_integrity, verify_graceful_labeling


# 15 representative diameter-6 trees strictly outside prior v4.0.0 + Superdock62 + SkipTape routes,
# exercising all 5 KCutClosure modes across n = 23..183 (3 per mode).
WITNESS_CASES: list[tuple[str, str, int, tuple[tuple[int, ...], ...]]] = [
    # 1. Endpoint batch-leaf attachment (`kcut_endpoint_batch`)
    ("ep_batch_n23_000", "kcut_endpoint_batch", 1, ((1, 1), (1, 1), (1, 1), (0,), (0,), (0, 0))),
    ("ep_batch_n23_003", "kcut_endpoint_batch", 1, ((1, 1), (1, 1), (1, 1, 0), (0,), (0,), (0,))),
    ("ep_batch_rich_037", "kcut_endpoint_batch", 81, ((1, 0), (1, 0), (1, 0), (1, 1, 1, 1, 0))),
    # 2. Endpoint star-lift (`kcut_endpoint_lift`)
    ("ep_lift_n23_004", "kcut_endpoint_lift", 0, ((1, 1), (1, 1), (1, 1, 1), (0, 0), (0, 0))),
    ("ep_lift_n23_049", "kcut_endpoint_lift", 2, ((1, 1, 1), (1, 1, 1, 1), (1, 0, 0))),
    ("ep_lift_rich_035", "kcut_endpoint_lift", 81, ((1,) + (0,) * 80, (1, 1, 1, 1, 0), (1, 1, 1, 0, 0))),
    # 3. Endpoint alpha-wrapping (`kcut_endpoint_wrap`)
    ("ep_wrap_n24_006", "kcut_endpoint_wrap", 1, ((1, 1), (1, 1), (2, 1, 0), (0,), (0,), (0,))),
    ("ep_wrap_n24_033", "kcut_endpoint_wrap", 1, ((1, 1), (1, 1), (1, 1, 1, 1, 0), (0, 0))),
    ("ep_wrap_n24_229", "kcut_endpoint_wrap", 1, ((1, 1, 1, 1, 1), (2, 1, 0), (2, 0))),
    # 4. Interior k-cut (`kcut_interior`, non-alpha k >= 5 TransferBag cuts)
    ("kcut_int_n23_010", "kcut_interior", 0, ((1,), (1, 1), (1, 1), (2, 1), (0,), (0,))),
    ("kcut_int_n23_011", "kcut_interior", 0, ((1, 1), (1, 1), (1, 1), (2,), (0,), (0,))),
    ("kcut_int_rich_038", "kcut_interior", 25, ((1, 1) + (0,) * 50, (1, 1), (2, 1, 0), (0,), (0,), (0,))),
    # 5. Two-anchor compositions (`kcut_two_anchor`)
    ("two_anchor_n23_006", "kcut_two_anchor", 0, ((1, 1), (1, 1), (2, 1, 0), (0,), (0,), (0,))),
    ("two_anchor_n23_139", "kcut_two_anchor", 0, ((1, 1, 1, 1, 1, 0), (2,), (2, 2))),
    ("two_anchor_rich_039", "kcut_two_anchor", 1, ((1, 1) + (0,) * 50, (1, 1) + (0,) * 50, (1, 1, 0), (0,), (0,), (0,))),
]


def _verify_interior_k_ge_5(tag: str, r: int, bs: tuple[tuple[int, ...], ...]) -> int:
    """Confirm that the witnessing interior (g, k)-cut on `tag` genuinely uses `k >= 5`."""
    tk = kc.canon_key(r, bs)
    n = kc.key_num_edges(tk)
    for _, t, k_sub in kc.drop_batch_leaf_variants(tk):
        le = kc._eval_core_labeling(k_sub, False)
        if le is None:
            continue
        m = kc.key_num_edges(k_sub)
        for g, k in kc.find_kcuts(m, le):
            for cand in kc.kcut_attach_leaves(m, le, g, k, t):
                chk = kc.adj_to_canon_d6_center(n, cand)
                if chk is not None and chk[0] == tk:
                    if k < 5:
                        raise ValueError(f"{tag}: expected interior cut k >= 5, got (g={g}, k={k})")
                    return k
    raise ValueError(f"{tag}: no interior k-cut match reproduced")


def _check_all_modes(
    tag: str,
    r: int,
    bs: tuple[tuple[int, ...], ...],
    seed: int,
    expected_ext_route: str | None = None,
) -> tuple[str, str, dict[int, int]]:
    edges = kc.build_canonical_edges(r, bs)
    plan = kc.select(bs, r)
    if plan is None:
        raise ValueError(f"{tag}: kc.select returned None for r={r}, bs={bs}")
    kc_mode = "kcut_" + plan[0]

    f_kc = kc.construct_graceful_labeling(edges)
    rep1 = verify_graceful_labeling(edges, f_kc, expected_diameter=6)
    if not rep1.valid:
        raise ValueError((tag, "kc_map", rep1.errors))
    mapped = [(f_kc[u], f_kc[v]) for u, v in edges]
    rep2 = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not rep2.valid:
        raise ValueError((tag, "kc_edges", rep2.errors))

    ext_route = ext.classify_theorem_case(edges)
    if ext_route is None:
        raise ValueError(f"{tag}: ext.classify_theorem_case returned None")
    if expected_ext_route is not None and ext_route != expected_ext_route:
        raise ValueError(
            f"{tag}: expected strict {expected_ext_route!r} dispatch in extended_labeling, got {ext_route!r}"
        )
    f_ext = ext.construct_graceful_labeling(edges)
    if not verify_graceful_labeling(edges, f_ext, expected_diameter=6).valid:
        raise ValueError(f"{tag}: ext.construct_graceful_labeling invalid")

    # Shuffled + shifted integer IDs
    perm = permute_vertex_ids(edges, seed, shift=509)
    if ext.classify_theorem_case(perm) != ext_route:
        raise ValueError(f"{tag}: route changed under integer ID permutation")
    f_perm = kc.construct_graceful_labeling(perm)
    if not verify_graceful_labeling(perm, f_perm, expected_diameter=6).valid:
        raise ValueError(f"{tag}: invalid under integer ID permutation")

    # Arbitrary string IDs
    str_edges = [(f"node_{u}", f"node_{v}") for u, v in perm]
    if ext.classify_theorem_case(str_edges) != ext_route:
        raise ValueError(f"{tag}: route changed under string IDs")
    f_str = kc.construct_graceful_labeling(str_edges)
    if not verify_graceful_labeling(str_edges, f_str, expected_diameter=6).valid:
        raise ValueError(f"{tag}: invalid under string IDs")

    return kc_mode, ext_route, {int(u): int(v) for u, v in f_kc.items()}


def main() -> int:
    t0 = time.perf_counter()
    for stem in ("kcut_closure", "extended_labeling"):
        rep = audit_script_integrity(ROOT / "proofs" / f"{stem}.py")
        if rep.findings:
            raise ValueError((stem, rep.findings))
    print("1. AST integrity check on kcut_closure.py & extended_labeling.py: CLEAN (0 findings)")

    # Verify primitive k-cut detector & endpoint preservation on P_7 (`2-4-3-0-6-1-5`)
    p7_edges = [(2, 4), (4, 3), (3, 0), (0, 6), (6, 1), (1, 5)]
    cuts = kc.find_kcuts(6, p7_edges)
    if (3, 2) not in cuts:
        raise ValueError(f"Expected (3, 2) interior k-cut on P_7, got {cuts}")
    ins = kc.kcut_attach_leaves(6, p7_edges, 3, 2, 3)
    if not ins:
        raise ValueError("Expected non-empty kcut_attach_leaves on P_7")
    for cand in ins:
        chk = kc.adj_to_canon_d6_center(9, cand)
        if chk is None:
            raise ValueError("Expected valid diameter-6 tree from P_7 k-cut insertion")
        diffs = sorted(abs(u - v) for u, v in cand)
        if diffs != list(range(1, 10)):
            raise ValueError(f"Bad edge differences after k-cut insertion: {diffs}")
    print(f"2. Primitive interior k-cut detector & batch insertion on P_7 (cuts={cuts}): PASS")

    all_cases: list[tuple[str, str | None, int, tuple[tuple[int, ...], ...]]] = [
        (tag, exp_rt, r, bs) for tag, exp_rt, r, bs in WITNESS_CASES
    ]
    # 105 parametric scaling trees (21 values of t_add x 5 families) -> 15 + 105 = 120 trees total,
    # spanning n = 23 .. 183.
    t_values = (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 26, 30, 36, 45, 55, 70, 85, 105, 125)
    for t_add in t_values:
        for kind_idx, (r, bs) in enumerate((
            (t_add, ((1, 1), (1, 1), (1, 1), (0,), (0,), (0, 0))),
            (1, ((1 + t_add, 1), (1, 1), (1, 1), (0,), (0,), (0, 0))),
            (1, ((1, 1) + (0,) * t_add, (1, 1), (1, 1), (0,), (0,), (0, 0))),
            (t_add, ((1, 1) + (0,) * 8, (1, 1), (2, 1, 0), (0,), (0,), (0,))),
            (0, ((1, 1), (1, 1), (1, 1, 1), (0,) * (1 + t_add), (0, 0))),
        )):
            all_cases.append((f"sweep_{t_add}_{kind_idx}", None, r, bs))

    if len(all_cases) != 120:
        raise ValueError(f"Expected 120 total test trees, got {len(all_cases)}")

    mode_counts: Counter[str] = Counter()
    ext_counts: Counter[str] = Counter()
    fwd_results: dict[str, tuple[str, str, dict[int, int]]] = {}
    interior_ks: list[int] = []

    for idx, (tag, exp_rt, r, bs) in enumerate(all_cases):
        if exp_rt == "kcut_interior":
            interior_ks.append(_verify_interior_k_ge_5(tag, r, bs))
        kc_mode, ext_rt, f_map = _check_all_modes(tag, r, bs, 91000 + idx, expected_ext_route=exp_rt)
        mode_counts[kc_mode] += 1
        ext_counts[ext_rt] += 1
        fwd_results[tag] = (kc_mode, ext_rt, f_map)

    expected_modes = {
        "kcut_endpoint_batch",
        "kcut_endpoint_lift",
        "kcut_endpoint_wrap",
        "kcut_interior",
        "kcut_two_anchor",
    }
    if set(mode_counts) != expected_modes:
        raise ValueError(f"Missing kcut modes: expected {expected_modes}, got {set(mode_counts)}")
    for exp_m in expected_modes:
        if ext_counts[exp_m] < 3:
            raise ValueError(f"Expected >= 3 strict {exp_m} dispatches in extended_labeling, got {ext_counts[exp_m]}")

    # Explicit cache-state & reversed call-order determinism audit across all 120 trees
    kc._CORE_CACHE.clear()
    kc._KCUT_CACHE.clear()
    kc.select.cache_clear()
    for tag, _, r, bs in reversed(all_cases):
        edges = kc.build_canonical_edges(r, bs)
        plan_rev = kc.select(bs, r)
        if plan_rev is None or ("kcut_" + plan_rev[0]) != fwd_results[tag][0]:
            raise ValueError(f"{tag}: kc.select mode changed under reversed cache-cleared call order")
        f_rev = {int(u): int(v) for u, v in kc.construct_graceful_labeling(edges).items()}
        if f_rev != fwd_results[tag][2]:
            raise ValueError(f"{tag}: labeling changed under reversed cache-cleared call order")

    dt = time.perf_counter() - t0
    print(f"3. Parametric, ID-invariance & reversed-cache determinism ({len(all_cases)}/120 trees x 3 ID modes in {dt:.2f}s): PASS")
    print("   interior witness k values (>=5 verified):", interior_ks)
    print("   kcut_closure modes exercised:", dict(sorted(mode_counts.items())))
    print("   extended_labeling routes:", dict(sorted(ext_counts.items())))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
