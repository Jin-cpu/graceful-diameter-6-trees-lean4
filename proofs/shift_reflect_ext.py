"""Deterministic zero-search Shift-Reflect extensions (Theorem S3 & Lemma S2.1).

Implements the proved theorems from GracefulDiam6.ShiftReflectExt (Lean 4.36.0):
  - Theorem S3 (`sr_S3_all_odd_D4t2_graceful`, `sr_S3_all_odd_D4t2_p0_graceful`):
    All-odd pure-`s=1` diameter-6 trees with `D = 4t + 2` (`t >= 0`) arms,
    arbitrary odd arm sizes `2k_i + 1 >= 1`, optional `p_0 >= 0` `L_2`-leaves on
    any chosen arm (via the `(1, 2M + 1)`-cut at `b_0`), and `r >= 2` center
    leaves via `SRPart(a, b; 1)` (`iter_odd_odd_d1`) plus the two gap center
    leaves `{2M + 2, 2M + D + 1}`.
  - Corollaries S3-wrap (`sr_S3_all_odd_D4t2_wrap_starB`,
    `sr_S3_all_odd_D4t2_wrap_cat`): single shallow height-2 star or single-star
    caterpillar branch `(p, [s])` wrapped on `c = 0` (`r >= 2`).
  - Optional endpoint extensions at `r = 2`, `k = 0`: second arm `p_1 >= 1`
    `L_2`-leaves on the maximum-label arm `a_{k-1} = 2M + D + 2`, and single-star
    `EndpointLift` `[s_extra]` (`s_extra >= 2`) on `a_{k-1}`.
  - Lemma S2.1 (`sr_S2_adjacent_cut_graceful`): `apply_twin_adjacent_cut` helper
    for simultaneous adjacent `(g, k)` and `(g + 1, k + 1)` batch-leaf insertion.

Strict O(M) interval-tracking construction: zero `while` loops, zero recursion,
zero backtracking, zero randomness, zero lookup tables.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Hashable, Iterable, Sequence

if __package__:
    from . import construct_labeling as base
    from . import kcut_closure as kc
else:
    import construct_labeling as base
    import kcut_closure as kc

CanonKey = tuple[int, tuple[tuple[int, ...], ...]]
LabeledEdge = tuple[int, int]
Plan = tuple[str, int, int, tuple[LabeledEdge, ...]]


def build_all_odd_delta1_sr(
    arms: Sequence[int],
    *,
    b0_val: int | None = None,
    alast_val: int | None = None,
) -> tuple[list[int], list[int], list[list[int]], list[list[int]]] | None:
    """Strict O(M) zero-`while` `SRPart(a, b; 1)` for equal-length all-odd arm vectors.

    Applies `drop_odd_odd_d1` iteratively across `k = len(arms) // 2` pairs.
    Optionally pins `b[0] = b0_val` and/or `a[-1] = alast_val`.
    """
    d_cnt = len(arms)
    if d_cnt < 2 or d_cnt % 2 != 0:
        return None
    if any(x < 1 or x % 2 == 0 for x in arms):
        return None
    k = d_cnt // 2
    rest = sorted(arms, reverse=True)
    if b0_val is not None:
        if b0_val not in rest:
            return None
        rest.remove(b0_val)
    if alast_val is not None:
        if alast_val not in rest:
            return None
        rest.remove(alast_val)
    need_a = k - (1 if alast_val is not None else 0)
    a_t = rest[:need_a] + ([alast_val] if alast_val is not None else [])
    b_t = ([b0_val] if b0_val is not None else []) + rest[need_a:]
    if len(a_t) != k or len(b_t) != k:
        return None

    m_tot = sum(a_t) + sum(b_t)
    lo = 1
    hi = m_tot
    a_sets: list[list[int]] = [[] for _ in range(k)]
    b_sets: list[list[int]] = [[] for _ in range(k)]
    for i in range(k):
        kb = (b_t[i] - 1) // 2
        bi = b_sets[i]
        for j in range(kb):
            bi.append(lo + j)
            bi.append(hi - j)
        lo += kb
        hi -= kb
        # drop_b0_d1: lo -> B_i, hi -> A_i (delta: 1 -> 0)
        bi.append(lo)
        ai = a_sets[i]
        ai.append(hi)
        lo += 1
        hi -= 1
        # peel_a_pairs + drop_a0 (delta: 0 -> 1)
        ka = (a_t[i] - 1) // 2
        for j in range(ka):
            ai.append(lo + j)
            ai.append(hi - j)
        lo += ka
        hi -= ka
    return a_t, b_t, a_sets, b_sets


def embed_sr_delta1(a_sets: Sequence[Sequence[int]], b_sets: Sequence[Sequence[int]]) -> list[LabeledEdge]:
    """Mod-2 embedding of `SRPart(A, B; 1)` (`|A| = |B|`) with 2 gap center leaves."""
    m_tot = sum(len(ap) for ap in a_sets) + sum(len(br) for br in b_sets)
    d_cnt = len(a_sets) + len(b_sets)
    edges: list[LabeledEdge] = []
    for r_idx, br_set in enumerate(b_sets):
        b_lbl = 2 * (m_tot + r_idx) + 1
        edges.append((0, b_lbl))
        for u in br_set:
            w_u = 2 * (m_tot - u) + 1
            z_u = 2 * u
            edges.append((b_lbl, w_u))
            edges.append((w_u, z_u))
    for p_idx, ap_set in enumerate(a_sets):
        a_lbl = 2 * (m_tot + 2 + p_idx)
        edges.append((0, a_lbl))
        for u in ap_set:
            w_u = 2 * u
            z_u = 2 * (m_tot - u) + 1
            edges.append((a_lbl, w_u))
            edges.append((w_u, z_u))
    # Two mandatory unoccupied top labels at delta = 1 attach to c = 0.
    edges.append((0, 2 * m_tot + 2))
    edges.append((0, 2 * m_tot + d_cnt + 1))
    return edges


def apply_twin_adjacent_cut(
    edges: Iterable[LabeledEdge], g: int, k: int, q: int
) -> list[LabeledEdge]:
    """Lemma S2.1: simultaneous adjacent `(g, k)` and `(g + 1, k + 1)` batch-leaf insertion.

    Attaches `2q` leaves to `g + k - 1` and `2q` leaves to `g + k + 1` while shifting
    `x < g -> x`, `g -> g + 2q`, and `x >= g + 1 -> x + 4q`.
    """
    edge_list = list(edges)
    if q <= 0:
        return edge_list
    two_q = 2 * q
    four_q = 4 * q
    out: list[LabeledEdge] = []
    for u, v in edge_list:
        nu = u if u < g else (u + two_q if u == g else u + four_q)
        nv = v if v < g else (v + two_q if v == g else v + four_q)
        out.append((nu, nv))
    anc1 = g + k + four_q - 1
    anc2 = g + k + four_q + 1
    for j in range(q):
        out.append((anc1, g + 2 * j))
        out.append((anc1, g + two_q + 1 + 2 * j))
        out.append((anc2, g + 1 + 2 * j))
        out.append((anc2, g + two_q + 2 + 2 * j))
    return out


def _apply_e1_b0(edges: list[LabeledEdge], m_tot: int, p0: int) -> list[LabeledEdge]:
    """Apply the `(g = 1, k = 2M + 1)`-cut on `b_0 = 2M + 1` to attach `p0` `L_2`-leaves."""
    if p0 <= 0:
        return edges
    out = [(u + p0 if u >= 1 else 0, v + p0 if v >= 1 else 0) for u, v in edges]
    anc = 2 * m_tot + 1 + p0
    for x in range(1, 1 + p0):
        out.append((anc, x))
    return out


def _wrap_shallow_on_0(edges: list[LabeledEdge], t_sh: int) -> list[LabeledEdge]:
    out = kc.attach_leaves_at_zero(len(edges), edges, 1)
    out = kc.complement_edges(len(out), out)
    return kc.attach_leaves_at_zero(len(out), out, t_sh)


def _wrap_caterpillar_on_0(
    edges: list[LabeledEdge], p_leaves: int, s_leaves: int
) -> list[LabeledEdge]:
    out = kc.attach_leaves_at_zero(len(edges), edges, 1)
    out = kc.complement_edges(len(out), out)
    out = kc.attach_leaves_at_zero(len(out), out, p_leaves + 1)
    out = kc.complement_edges(len(out), out)
    return kc.attach_leaves_at_zero(len(out), out, s_leaves)


def _verify_plan(tag: str, tk: CanonKey, edges: list[LabeledEdge]) -> Plan | None:
    """Strict O(n) check that `edges` is a graceful labeling matching `tk`."""
    n = kc.key_num_edges(tk)
    if len(edges) != n:
        return None
    seen_d = [False] * (n + 1)
    for u, v in edges:
        if u < 0 or u > n or v < 0 or v > n:
            return None
        d = v - u if v > u else u - v
        if d <= 0 or seen_d[d]:
            return None
        seen_d[d] = True
    got = kc.adj_to_canon_d6_center(n, edges)
    if got is None or got[0] != tk:
        return None
    return (tag, n, got[1], tuple(edges))


def _finalize_c0(
    tag: str,
    tk: CanonKey,
    edges: list[LabeledEdge],
    r_extra: int,
    wrap_spec: tuple[str, int, int] | None,
) -> Plan | None:
    out = kc.attach_leaves_at_zero(len(edges), edges, r_extra) if r_extra > 0 else edges
    if wrap_spec is not None:
        if wrap_spec[0] == "sh":
            out = _wrap_shallow_on_0(out, wrap_spec[1])
        else:
            out = _wrap_caterpillar_on_0(out, wrap_spec[1], wrap_spec[2])
    return _verify_plan(tag, tk, out)


def _solve_s3_core(
    tk: CanonKey,
    deep: Sequence[tuple[int, tuple[int, ...]]],
    r_extra: int,
    wrap_spec: tuple[str, int, int] | None,
) -> Plan | None:
    d_cnt = len(deep)
    if d_cnt < 2 or d_cnt % 4 != 2:
        return None
    suffix = "" if wrap_spec is None else ("_wrap_starB" if wrap_spec[0] == "sh" else "_wrap_cat")

    # Case 1: Pure s = 1 with all odd arm sizes
    if all(len(st) % 2 == 1 and all(s == 1 for s in st) for _, st in deep):
        arms_m = [len(st) for _, st in deep]
        m_tot = sum(arms_m)
        p_arms = [(p_i, len(st)) for p_i, st in deep if p_i > 0]
        if len(p_arms) == 0:
            sr = build_all_odd_delta1_sr(arms_m)
            if sr is not None:
                return _finalize_c0(f"s3_odd_d4t2{suffix}", tk, embed_sr_delta1(sr[2], sr[3]), r_extra, wrap_spec)
        elif len(p_arms) == 1:
            p0, m0 = p_arms[0]
            sr = build_all_odd_delta1_sr(arms_m, b0_val=m0)
            if sr is not None:
                e = _apply_e1_b0(embed_sr_delta1(sr[2], sr[3]), m_tot, p0)
                return _finalize_c0(f"s3_odd_d4t2_p1{suffix}", tk, e, r_extra, wrap_spec)
        elif len(p_arms) == 2 and r_extra == 0 and wrap_spec is None:
            (p0, m0), (p1, m1) = p_arms
            sr = build_all_odd_delta1_sr(arms_m, b0_val=m0, alast_val=m1)
            if sr is not None:
                e = _apply_e1_b0(embed_sr_delta1(sr[2], sr[3]), m_tot, p0)
                e = kc.attach_leaves_at_m(len(e), e, p1)
                return _verify_plan("s3_odd_d4t2_p2", tk, e)
        return None

    # Case 2: Single-star EndpointLift at r = 2, no wrap
    if r_extra == 0 and wrap_spec is None:
        big_idxs = [i for i, (_, st) in enumerate(deep) if st and st[0] >= 2]
        if len(big_idxs) == 1:
            li = big_idxs[0]
            p_last, st_last = deep[li]
            s_ex = st_last[0]
            rem_st = st_last[1:]
            if rem_st and len(rem_st) % 2 == 1 and all(s == 1 for s in rem_st):
                if all(
                    len(deep[j][1]) % 2 == 1 and all(s == 1 for s in deep[j][1])
                    for j in range(d_cnt)
                    if j != li
                ):
                    other_p = [(deep[j][0], len(deep[j][1])) for j in range(d_cnt) if j != li and deep[j][0] > 0]
                    if len(other_p) <= 1:
                        base_m = [len(rem_st) if j == li else len(deep[j][1]) for j in range(d_cnt)]
                        p0 = other_p[0][0] if other_p else 0
                        m0 = other_p[0][1] if other_p else None
                        sr = build_all_odd_delta1_sr(base_m, b0_val=m0, alast_val=len(rem_st))
                        if sr is not None:
                            e = embed_sr_delta1(sr[2], sr[3])
                            if p0 > 0:
                                e = _apply_e1_b0(e, sum(base_m), p0)
                            e = kc.lift_at_max_edges(len(e), e, p_last, s_ex)
                            return _verify_plan("s3_odd_d4t2_lift", tk, e)
    return None


@lru_cache(maxsize=256)
def select_core(tk: CanonKey) -> Plan | None:
    """Direct canonical-key Theorem S3 query (`r >= 2`, `D = 4t + 2` all-odd core)."""
    if not kc.is_diam6_key(tk):
        return None
    r, bs = tk
    if r < 2:
        return None
    r_extra = r - 2
    deep: list[tuple[int, tuple[int, ...]]] = []
    shallows: list[int] = []
    for b in bs:
        p_i = sum(1 for x in b if x == 0)
        st = tuple(x for x in b if x > 0)
        if not st:
            shallows.append(p_i)
        else:
            deep.append((p_i, st))

    if len(shallows) == 0:
        hit = _solve_s3_core(tk, deep, r_extra, None)
        if hit is not None:
            return hit
        # Try peeling one single-star caterpillar branch (p, (s,)) for alpha-wrapping on c = 0.
        seen_cat: set[tuple[int, int]] = set()
        for idx, (p_i, st) in enumerate(deep):
            if len(st) == 1:
                sig = (p_i, st[0])
                if sig in seen_cat:
                    continue
                seen_cat.add(sig)
                sub = deep[:idx] + deep[idx + 1 :]
                hit = _solve_s3_core(tk, sub, r_extra, ("cat", p_i, st[0]))
                if hit is not None:
                    return hit
        return None

    if len(shallows) == 1 and shallows[0] >= 1:
        return _solve_s3_core(tk, deep, r_extra, ("sh", shallows[0], 0))

    return None


def select(bs: Iterable[Iterable[int]], r: int) -> Plan | None:
    """Return a verified Theorem S3 plan `(tag, n, center_lbl, labeled_edges)` or `None`."""
    mat = tuple(tuple(int(x) for x in b) for b in bs)
    tk = kc.canon_key(int(r), mat)
    return select_core(tk)


def clear_cache() -> None:
    """Clear the `select_core` LRU cache."""
    select_core.cache_clear()


def build(plan: Plan) -> tuple[dict[int, set[int]], int]:
    """Convert a `Plan` into `(labeled_adj, center_label)`."""
    _, n, center_lbl, edges_tuple = plan
    adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}
    for u, v in edges_tuple:
        adj[u].add(v)
        adj[v].add(u)
    return adj, center_lbl


def construct_graceful_labeling(
    edges: Iterable[tuple[Hashable, Hashable]],
) -> dict[Hashable, int]:
    """Return a graceful labeling for diameter-6 `edges` inside Theorem S3, or raise `ValueError`."""
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    es = list(edges)
    orig, bs = ext._parse(es)
    r = len(orig[-1])
    plan = select(tuple(bs), r)
    if plan is None:
        raise ValueError(f"Outside ShiftReflectExt (Theorem S3) scope: {bs!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))
