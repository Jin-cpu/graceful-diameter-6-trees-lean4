"""Deterministic stress and regression suite for DoubledForest (`proofs/doubled_forest.py`).

Verifies:
  1. AST anti-cheat gate (`audit_script_integrity`) on `proofs/doubled_forest.py`,
     `proofs/kcut_closure.py`, and `proofs/extended_labeling.py` (0 findings).
  2. Exhaustive diameter-<=4 zero-at-any-star (`label_diam4_zero_at_star`), zero-at-center
     (`label_diam4_zero_at_c`), and general diameter-<=4 (`label_general_diam4_tree`) checks
     across all rooted height-<=2 profiles with `1 <= m_C <= 11` (all `r`, all partitions
     `stars`, all `star_idx`, both `pref` orientations, and permuted vertex IDs).
  3. Concrete diameter-6 tree verification across all 4 DoubledForest submodes:
       - `doubled_bh_contree`
       - `doubled_peel_corona`
       - `doubled_even_copy`
       - `doubled_superpos`
     plus all 4 1-step `KCutClosure`-over-`DoubledForest` synergy submodes
     (`kcut_endpoint_batch`, `kcut_endpoint_lift`, `kcut_endpoint_wrap`, `kcut_interior`),
     asserting strict `extended_labeling.classify_theorem_case` dispatch outside prior
     `v4.0.0 + Superdock62 + SkipTape + KCutClosure` routes, in vertex-map and labeled-edge modes.
  4. Parametric sparse diameter-6 sweep (>= 110 trees spanning `n = 14 .. 106` across
     `coronaDiam4`, `nearCoronaCenter`, `nearCoronaBRoot`, and multi-arm `{0, 1}` trees),
     verifying shuffled/shifted integer IDs, string IDs, and cache-cleared reversed call-order
     determinism.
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
from proofs import doubled_forest as df
from proofs import extended_labeling as ext
from proofs import kcut_closure as kc
from verify_graceful import audit_script_integrity, verify_graceful_labeling


# 12 representative diameter-6 trees strictly outside prior v4.0.0 + Superdock62 + SkipTape + KCutClosure
# routes, exercising all 4 direct `doubled_*` submodes.
DIRECT_WITNESSES: list[tuple[str, str, int, tuple[tuple[int, ...], ...]]] = [
    # 1. Closed-form Broersma-Hoede / Generalized Burzio-Ferrarese contree (`doubled_bh_contree`)
    ("bh_n24_038", "doubled_bh_contree", 0, ((1, 1, 1, 1, 1, 1), (1, 0), (2,), (0, 0))),
    ("bh_n24_078", "doubled_bh_contree", 2, ((1, 0), (1, 0), (1, 1, 1, 1, 1, 1, 0))),
    ("bh_n24_177", "doubled_bh_contree", 1, ((1, 0), (1, 1, 1, 0), (1, 1, 1, 1, 0, 0))),
    # 2. Closed-form Two-End Peeling + Shifted Corona (`doubled_peel_corona`)
    ("peel_n24_095", "doubled_peel_corona", 2, ((1, 1), (1, 1, 1, 1, 1), (1, 1, 0))),
    ("peel_n24_136", "doubled_peel_corona", 2, ((1, 1, 1), (1, 1, 0), (1, 1, 1, 0, 0))),
    ("peel_n28_scaled", "doubled_peel_corona", 2, ((1, 1), (1, 1, 1, 1, 1, 1, 1), (1, 1, 0))),
    # 3. Single doubled contree + odd completion (`doubled_even_copy`)
    ("ec_n23_170", "doubled_even_copy", 0, ((1, 1, 1), (1, 1, 1), (2, 2, 0, 0))),
    ("ec_n24_021", "doubled_even_copy", 1, ((1, 1), (1, 1), (1, 1, 1, 0, 0), (0,), (0,))),
    ("ec_n24_039", "doubled_even_copy", 0, ((1, 1, 1, 1, 1, 1), (1, 0), (1, 0), (0, 0))),
    # 4. Multi-arm doubled-forest superposition (`doubled_superpos`)
    ("sp_n23_088", "doubled_superpos", 1, ((1, 1), (1, 1, 1, 1, 1), (1, 1, 0))),
    ("sp_n23_120", "doubled_superpos", 1, ((1, 1, 1), (1, 1, 1, 1), (1, 1, 0))),
    ("sp_n23_138", "doubled_superpos", 0, ((1, 1), (1, 1, 1, 1, 1, 1, 0), (2,))),
]

# 4 synergy witnesses strictly outside `kc.select` AND `df.select`, solved by 1-step
# `kc.select_over_doubled` across all 4 endpoint/interior closure operators.
SYNERGY_WITNESSES: list[tuple[str, str, int, tuple[tuple[int, ...], ...]]] = [
    ("syn_batch_n24_216", "kcut_endpoint_batch", 1, ((1, 1), (1, 1, 1, 1), (1, 1, 1, 1))),
    ("syn_wrap_n24_019", "kcut_endpoint_wrap", 0, ((1, 1), (1, 1), (1, 1), (2,), (0,), (0, 0))),
    ("syn_int_comp_027", "kcut_interior", 0, ((3, 2, 2, 2), (2, 2), (1, 1), (2, 1))),
    (
        "syn_lift_d4ev_001",
        "kcut_endpoint_lift",
        2,
        ((3, 2, 2, 1, 1), (4, 2, 1), (3, 3, 2), (2, 2, 1, 0, 0), (2, 1)),
    ),
]


def _nonincreasing_partitions(total: int, max_val: int) -> list[list[int]]:
    """Iterative partition generator for small `total <= 11` (zero recursion)."""
    dp: list[list[list[int]]] = [[] for _ in range(total + 1)]
    dp[0] = [[]]
    for v in range(1, max_val + 1):
        new_dp: list[list[list[int]]] = [[] for _ in range(total + 1)]
        for s in range(total + 1):
            for part in dp[s]:
                cnt = 0
                while s + cnt * v <= total:
                    new_dp[s + cnt * v].append([v] * cnt + part)
                    cnt += 1
        dp = new_dp
    return dp[total]


def _build_diam4_edges(r: int, stars: list[int]) -> list[tuple[int, int]]:
    edges: list[tuple[int, int]] = []
    nxt = 1
    for _ in range(r):
        edges.append((0, nxt))
        nxt += 1
    for t in stars:
        sr = nxt
        nxt += 1
        edges.append((0, sr))
        for _ in range(t):
            edges.append((sr, nxt))
            nxt += 1
    return edges


def _verify_diam4_tuple(
    m_c: int, r: int, stars: list[int], res: tuple[int, list[int], list[tuple[int, list[int]]]]
) -> None:
    c_lbl, r_lbls, s_out = res
    if len(r_lbls) != r or len(s_out) != len(stars):
        raise ValueError(f"Bad shape for r={r}, stars={stars}: {res}")
    verts = [c_lbl] + list(r_lbls)
    diffs: list[int] = [abs(c_lbl - x) for x in r_lbls]
    for t, (sv, lvs) in zip(stars, s_out):
        if len(lvs) != t:
            raise ValueError(f"Bad star leaf count {len(lvs)} != {t}")
        verts.append(sv)
        diffs.append(abs(c_lbl - sv))
        for lv in lvs:
            verts.append(lv)
            diffs.append(abs(sv - lv))
    if sorted(verts) != list(range(m_c + 1)):
        raise ValueError(f"Non-bijective vertex labels for r={r}, stars={stars}: {sorted(verts)}")
    if sorted(diffs) != list(range(1, m_c + 1)):
        raise ValueError(f"Non-graceful diffs for r={r}, stars={stars}: {sorted(diffs)}")


def _run_diam4_exhaustive_audit() -> int:
    configs = 0
    for m_c in range(1, 12):
        for r in range(m_c + 1):
            rem = m_c - r
            if rem == 0:
                res = df.label_diam4_zero_at_c(r, [])
                if res is None or res[0] != 0:
                    raise ValueError(f"Pure star failed at r={r}: {res}")
                _verify_diam4_tuple(m_c, r, [], res)
                configs += 1
                continue
            for k in range(1, rem // 2 + 1):
                leaf_sum = rem - k
                for part in _nonincreasing_partitions(leaf_sum - k, leaf_sum - k):
                    if len(part) > k:
                        continue
                    stars = [1 + (part[i] if i < len(part) else 0) for i in range(k)]
                    edges = _build_diam4_edges(r, stars)
                    verts = list(range(m_c + 1))
                    g_gen = df.label_general_diam4_tree(verts, edges)
                    if g_gen is None or not verify_graceful_labeling(edges, g_gen).valid:
                        raise ValueError(f"label_general_diam4_tree failed on r={r}, stars={stars}")
                    perm_e = permute_vertex_ids(edges, 700 + configs, shift=101)
                    perm_v = sorted({u for e in perm_e for u in e})
                    g_perm = df.label_general_diam4_tree(perm_v, perm_e)
                    if g_perm is None or not verify_graceful_labeling(perm_e, g_perm).valid:
                        raise ValueError(f"Permuted label_general_diam4_tree failed on r={r}, stars={stars}")

                    if (r + k) % 2 == 1 or r >= 1:
                        rc = df.label_diam4_zero_at_c(r, stars)
                        if rc is None or rc[0] != 0:
                            raise ValueError(f"label_diam4_zero_at_c failed on r={r}, stars={stars}")
                        _verify_diam4_tuple(m_c, r, stars, rc)
                        configs += 1

                    for idx in range(k):
                        for pref in (True, False):
                            rs = df.label_diam4_zero_at_star(
                                r, stars, idx, prefer_contiguous_leaves=pref
                            )
                            if rs is None or rs[2][idx][0] != 0:
                                raise ValueError(
                                    f"label_diam4_zero_at_star failed on r={r}, stars={stars}, idx={idx}"
                                )
                            _verify_diam4_tuple(m_c, r, stars, rs)
                            configs += 1
    return configs


def _check_case(
    tag: str,
    r: int,
    bs: tuple[tuple[int, ...], ...],
    seed: int,
    *,
    expected_ext_route: str | None = None,
    expect_synergy: bool = False,
) -> tuple[str, str, dict[int, int]]:
    edges = kc.build_canonical_edges(r, bs)
    if expect_synergy:
        if kc.select(bs, r) is not None:
            raise ValueError(f"{tag}: expected kc.select is None for synergy case")
        if df.select(bs, r) is not None:
            raise ValueError(f"{tag}: expected df.select is None for synergy case")
        p_syn = kc.select_over_doubled(bs, r)
        if p_syn is None:
            raise ValueError(f"{tag}: kc.select_over_doubled returned None")
        local_mode = "kcut_df_" + p_syn[0]
        f_loc = kc.construct_graceful_labeling(edges)
    else:
        plan = df.select(bs, r)
        if plan is None:
            raise ValueError(f"{tag}: df.select returned None for r={r}, bs={bs}")
        local_mode = "doubled_" + plan[0]
        f_loc = df.construct_graceful_labeling(edges)

    rep1 = verify_graceful_labeling(edges, f_loc, expected_diameter=6)
    if not rep1.valid:
        raise ValueError((tag, "local_map", rep1.errors))
    mapped = [(f_loc[u], f_loc[v]) for u, v in edges]
    rep2 = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not rep2.valid:
        raise ValueError((tag, "local_edges", rep2.errors))

    ext_route = ext.classify_theorem_case(edges)
    if ext_route is None:
        raise ValueError(f"{tag}: ext.classify_theorem_case returned None")
    if expected_ext_route is not None and ext_route != expected_ext_route:
        raise ValueError(f"{tag}: expected ext route {expected_ext_route!r}, got {ext_route!r}")
    f_ext = ext.construct_graceful_labeling(edges)
    if not verify_graceful_labeling(edges, f_ext, expected_diameter=6).valid:
        raise ValueError(f"{tag}: ext.construct_graceful_labeling invalid")

    # Shuffled + shifted integer IDs
    perm = permute_vertex_ids(edges, seed, shift=613)
    if ext.classify_theorem_case(perm) != ext_route:
        raise ValueError(f"{tag}: route changed under integer ID permutation")
    f_perm = kc.construct_graceful_labeling(perm) if expect_synergy else df.construct_graceful_labeling(perm)
    if not verify_graceful_labeling(perm, f_perm, expected_diameter=6).valid:
        raise ValueError(f"{tag}: invalid under integer ID permutation")

    # Arbitrary string IDs
    str_edges = [(f"v_{u}", f"v_{v}") for u, v in perm]
    if ext.classify_theorem_case(str_edges) != ext_route:
        raise ValueError(f"{tag}: route changed under string IDs")
    f_str = (
        kc.construct_graceful_labeling(str_edges)
        if expect_synergy
        else df.construct_graceful_labeling(str_edges)
    )
    if not verify_graceful_labeling(str_edges, f_str, expected_diameter=6).valid:
        raise ValueError(f"{tag}: invalid under string IDs")

    return local_mode, ext_route, {int(u): int(v) for u, v in f_loc.items()}


def _build_parametric_sparse_cases() -> list[tuple[str, int, tuple[tuple[int, ...], ...]]]:
    cases: list[tuple[str, int, tuple[tuple[int, ...], ...]]] = []

    # Family 1 (`coronaDiam4`): centerLeaves = 1, r shallow unit stars, k `(1, [1,...,1])` branches
    for r in (0, 1, 2, 3):
        for stars in ((2, 3), (2, 2, 4), (1, 3, 5, 2), (3, 4, 5, 6, 7), (6, 7, 8, 9, 10)):
            bs = tuple((1,) * s + (0,) for s in stars) + ((0,),) * r
            cases.append((f"fam_corona_r{r}_{len(stars)}_{sum(stars)}", 1, bs))

    # Family 2 (`nearCoronaCenter`): centerLeaves = 0, (r + k) odd or r >= 1
    for r, stars in (
        (0, (2, 2, 2)),
        (0, (2, 3, 4)),
        (0, (1, 2, 3, 4, 5)),
        (0, (3, 3, 4, 4, 5, 5, 6)),
        (1, (2, 4)),
        (1, (3, 5, 7, 9)),
        (2, (2, 3, 4, 5)),
        (2, (5, 6, 7, 8, 9, 10)),
    ):
        bs = tuple((1,) * s + (0,) for s in stars) + ((0,),) * r
        cases.append((f"fam_near_center_r{r}_{len(stars)}_{sum(stars)}", 0, bs))

    # Family 3 (`nearCoronaBRoot`): centerLeaves = 1, arbitrary even or odd k, branch i0 has p = 0
    for r in (0, 1, 2):
        for stars in ((2, 3), (2, 4, 3, 5), (3, 4, 5, 6, 7, 8)):
            for i0 in (0, len(stars) - 1):
                bs_l = [((1,) * s if i == i0 else (1,) * s + (0,)) for i, s in enumerate(stars)]
                bs_l.extend([(0,)] * r)
                cases.append((f"fam_near_broot_r{r}_k{len(stars)}_i{i0}", 1, tuple(bs_l)))

    # Multi-arm sparse `{0, 1}` trees spanning n = 23 .. 160
    for m in range(1, 15):
        cases.append((f"sp01_even_{m}", 1, ((1, 1) + (0,) * (1 + m % 3), (1, 1, 1), (1, 1, 0), (1, 0))))
        cases.append((f"sp01_super_{m}", m % 3, ((1,) * (m + 2) + (0,), (1, 1, 1), (1, 1, 0))))
        cases.append(
            (
                f"sp01_large_{m}",
                m % 2,
                ((1,) * (2 * m + 1) + (0,) * (1 + m % 2), (1,) * (m + 2) + (0,), (1, 1, 0), (1, 0)),
            )
        )
        cases.append(
            (
                f"sp01_sixarm_{m}",
                0,
                ((1,) * (m + 2), (1,) * (m + 1) + (0,), (1, 1, 0), (1, 0), (1, 0), (0, 0)),
            )
        )

    return cases


def _clear_all_caches() -> None:
    df.select.cache_clear()
    kc._CORE_CACHE.clear()
    kc._DF_CORE_CACHE.clear()
    kc._KCUT_CACHE.clear()
    kc.select.cache_clear()
    kc.select_over_doubled.cache_clear()


def main() -> int:
    t0 = time.perf_counter()
    for path in (
        ROOT / "proofs" / "doubled_forest.py",
        ROOT / "proofs" / "kcut_closure.py",
        ROOT / "proofs" / "extended_labeling.py",
        Path(__file__).resolve(),
    ):
        rep = audit_script_integrity(path)
        if rep.findings:
            raise ValueError((path.name, rep.findings))
    print("1. AST integrity check on doubled_forest.py, kcut_closure.py, extended_labeling.py & suite: CLEAN")

    d4_count = _run_diam4_exhaustive_audit()
    print(f"2. Exhaustive diameter-<=4 zero-at-any-star & general labeler audit ({d4_count} configs, m<=11): PASS")

    all_cases: list[tuple[str, str | None, bool, int, tuple[tuple[int, ...], ...]]] = []
    for tag, exp_rt, r, bs in DIRECT_WITNESSES:
        all_cases.append((tag, exp_rt, False, r, bs))
    for tag, exp_rt, r, bs in SYNERGY_WITNESSES:
        all_cases.append((tag, exp_rt, True, r, bs))
    for tag, r, bs in _build_parametric_sparse_cases():
        all_cases.append((tag, None, False, r, bs))

    _clear_all_caches()
    local_counts: Counter[str] = Counter()
    ext_counts: Counter[str] = Counter()
    forward_maps: dict[str, dict[int, int]] = {}
    min_n = 10**9
    max_n = 0

    for idx, (tag, exp_rt, is_syn, r, bs) in enumerate(all_cases):
        n = r + sum(1 + len(b) + sum(b) for b in bs)
        min_n = min(min_n, n)
        max_n = max(max_n, n)
        loc_m, ext_rt, fmap = _check_case(
            tag, r, bs, 9200 + idx, expected_ext_route=exp_rt, expect_synergy=is_syn
        )
        local_counts[loc_m] += 1
        ext_counts[ext_rt] += 1
        forward_maps[tag] = fmap

    for req in ("doubled_bh_contree", "doubled_peel_corona", "doubled_even_copy", "doubled_superpos"):
        if local_counts[req] < 3 or ext_counts[req] < 3:
            raise ValueError(f"Insufficient coverage for {req}: local={local_counts}, ext={ext_counts}")
    for syn_req in ("kcut_df_endpoint_batch", "kcut_df_endpoint_lift", "kcut_df_endpoint_wrap", "kcut_df_interior"):
        if local_counts[syn_req] < 1:
            raise ValueError(f"Missing synergy mode {syn_req}: {local_counts}")

    # Cache-cleared reversed call-order determinism check
    _clear_all_caches()
    for tag, _, is_syn, r, bs in reversed(all_cases):
        edges = kc.build_canonical_edges(r, bs)
        f_rev = kc.construct_graceful_labeling(edges) if is_syn else df.construct_graceful_labeling(edges)
        if {int(u): int(v) for u, v in f_rev.items()} != forward_maps[tag]:
            raise ValueError(f"{tag}: labeling drifted under reversed cache-cleared call order")

    dt = time.perf_counter() - t0
    print(f"3. Direct & synergy mode counts ({len(all_cases)} trees, n={min_n}..{max_n}): {dict(sorted(local_counts.items()))}")
    print(f"4. Integrated extended_labeling routes: {dict(sorted(ext_counts.items()))}")
    print(
        f"5. ID-permutation + string-ID + cache-cleared reversed-order determinism across {len(all_cases)} trees x 3 ID modes in {dt:.2f}s: PASS"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
