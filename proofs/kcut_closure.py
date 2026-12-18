"""Deterministic zero-search endpoint, interior k-cut, and two-anchor closure constructors.

Implements the proved closure operators from GracefulDiam6.KCutClosure (Lean 4.36.0):
  1. Universal endpoint batch-leaf attachment (`0` or `m`) across all 7 distance-<=2 H3Vertex sites.
  2. Endpoint star-lift (`_lift(p, s)` at `0` or `m`) across `.aRoot`, `.bRoot`, `.l1Leaf`.
  3. Endpoint alpha-wrapping (`0` or `m`) of a caterpillar branch `(p, [s])` or shallow star + `r` leaves.
  4. Interior `(g, k)`-cut batch-leaf insertion (`1 <= g <= m`, crossing differences `{k..m}`),
     preserving both extreme labels `0` and `m + t`.
  5. Two-anchor compositions (`kcut_then_endpoint`, `endpoint_then_kcut`, `kcut_then_lift`,
     `kcut_then_alphawrap`).

Zero backtracking, zero randomness, zero external solvers.
"""
from __future__ import annotations

from collections import deque
from functools import lru_cache
from typing import Hashable, Iterable

if __package__:
    from . import construct_labeling as base, superdock62, skip_tape
else:
    import construct_labeling as base
    import superdock62
    import skip_tape

CanonKey = tuple[int, tuple[tuple[int, ...], ...]]
LabeledEdge = tuple[int, int]
Plan = tuple[str, int, int, tuple[LabeledEdge, ...]]

_CORE_CACHE: dict[tuple[CanonKey, bool], tuple[LabeledEdge, ...] | None] = {}
_KCUT_CACHE: dict[tuple[CanonKey, bool], tuple[tuple[int, int], ...]] = {}
_DF_CORE_CACHE: dict[CanonKey, tuple[LabeledEdge, ...] | None] = {}
_SR_CORE_CACHE: dict[CanonKey, tuple[LabeledEdge, ...] | None] = {}
_TC_CORE_CACHE: dict[CanonKey, tuple[LabeledEdge, ...] | None] = {}


def canon_key(r: int, bs: Iterable[Iterable[int]]) -> CanonKey:
    norm_bs = [tuple(sorted((int(x) for x in b), reverse=True)) for b in bs if b]
    norm_bs.sort()
    return (int(r), tuple(norm_bs))


def is_diam6_key(key: CanonKey) -> bool:
    _, bs = key
    deep = 0
    for b in bs:
        if any(x > 0 for x in b):
            deep += 1
            if deep >= 2:
                return True
    return False


def key_num_edges(key: CanonKey) -> int:
    r, bs = key
    return r + sum(1 + len(b) + sum(b) for b in bs)


def build_canonical_edges(r: int, bs: tuple[tuple[int, ...], ...]) -> list[LabeledEdge]:
    edges: list[LabeledEdge] = []
    nxt = 1
    for _ in range(r):
        edges.append((0, nxt))
        nxt += 1
    for b in bs:
        a = nxt
        nxt += 1
        edges.append((0, a))
        for s in b:
            w = nxt
            nxt += 1
            edges.append((a, w))
            for _ in range(s):
                leaf = nxt
                nxt += 1
                edges.append((w, leaf))
    return edges


def adj_to_canon_d6_center(n: int, edges: list[LabeledEdge]) -> tuple[CanonKey, int] | None:
    """Iterative O(n) tree check + canonical diameter-6 key and unique center label."""
    if len(edges) != n:
        return None
    nv = n + 1
    adj: list[set[int]] = [set() for _ in range(nv)]
    deg_sum = 0
    for u, v in edges:
        if not (0 <= u <= n and 0 <= v <= n) or u == v or v in adj[u]:
            return None
        adj[u].add(v)
        adj[v].add(u)
        deg_sum += 2
    if deg_sum != 2 * n:
        return None

    dist = [-1] * nv
    dist[0] = 0
    q = deque([0])
    far1 = 0
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        far1 = u
        du = dist[u] + 1
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = du
                q.append(v)
    if seen != nv:
        return None

    parent = [-1] * nv
    dist = [-1] * nv
    dist[far1] = 0
    q.append(far1)
    far2 = far1
    while q:
        u = q.popleft()
        far2 = u
        du = dist[u] + 1
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = du
                parent[v] = u
                q.append(v)
    if dist[far2] != 6:
        return None

    c = parent[parent[parent[far2]]]
    r = 0
    bs: list[tuple[int, ...]] = []
    for x in adj[c]:
        dx = len(adj[x])
        if dx == 1:
            r += 1
        else:
            b: list[int] = []
            for y in adj[x]:
                if y == c:
                    continue
                for z in adj[y]:
                    if z != x and len(adj[z]) != 1:
                        return None
                b.append(len(adj[y]) - 1)
            b.sort(reverse=True)
            bs.append(tuple(b))
    bs.sort()
    return (r, tuple(bs)), c


def complement_edges(m: int, edges: Iterable[LabeledEdge]) -> list[LabeledEdge]:
    return [(m - u, m - v) for u, v in edges]


def dict_adj_to_edges(g: dict[int, set[int]]) -> list[LabeledEdge]:
    out: list[LabeledEdge] = []
    for u in sorted(g):
        for v in sorted(g[u]):
            if u < v:
                out.append((u, v))
    return out


def attach_leaves_at_zero(m: int, edges: Iterable[LabeledEdge], t: int) -> list[LabeledEdge]:
    out = list(edges)
    for x in range(m + 1, m + t + 1):
        out.append((0, x))
    return out


def attach_leaves_at_m(m: int, edges: Iterable[LabeledEdge], t: int) -> list[LabeledEdge]:
    out = [(u + t, v + t) for u, v in edges]
    for x in range(t):
        out.append((m + t, x))
    return out


def lift_at_max_edges(m: int, edges: Iterable[LabeledEdge], p: int, s: int) -> list[LabeledEdge]:
    t = p + (1 if s > 0 else 0)
    out = [(u + t, v + t) for u, v in edges]
    for x in range(t):
        out.append((m + t, x))
    for j in range(1, s + 1):
        out.append((0, m + t + j))
    return out


def find_kcuts(m: int, edges: Iterable[LabeledEdge]) -> tuple[tuple[int, int], ...]:
    """All interior (g, k)-cuts (1 <= g <= m) whose crossing differences equal {k..m}."""
    ev = [(u, v, v - u) if u < v else (v, u, u - v) for u, v in edges]
    res: list[tuple[int, int]] = []
    for g in range(1, m + 1):
        cnt = 0
        mn = m + 1
        for u, v, d in ev:
            if u < g <= v:
                cnt += 1
                if d < mn:
                    mn = d
        if cnt > 0 and mn == m - cnt + 1:
            res.append((g, mn))
    return tuple(res)


def kcut_attach_leaves(
    m: int, edges: Iterable[LabeledEdge], g: int, k: int, t: int
) -> list[list[LabeledEdge]]:
    shifted = [(u + (t if u >= g else 0), v + (t if v >= g else 0)) for u, v in edges]
    out: list[list[LabeledEdge]] = []
    u_lo = g - k
    if 0 <= u_lo < g:
        e1 = list(shifted)
        for j in range(t):
            e1.append((u_lo, g + j))
        out.append(e1)
    u_hi_orig = g + k - 1
    if g <= u_hi_orig <= m:
        u_hi = u_hi_orig + t
        e2 = list(shifted)
        for j in range(t):
            e2.append((u_hi, g + j))
        out.append(e2)
    return out


def drop_batch_leaf_variants(key: CanonKey) -> list[tuple[str, int, CanonKey]]:
    """Distinct batch-leaf deletions (t >= 1 leaves removed from a single parent vertex)."""
    r, bs = key
    out: dict[tuple[int, CanonKey], str] = {}

    def record(tag: str, t: int, rr: int, bbs: tuple[tuple[int, ...], ...]) -> None:
        if t < 1:
            return
        k2 = canon_key(rr, bbs)
        if is_diam6_key(k2):
            out.setdefault((t, k2), tag)

    if r >= 1:
        for rem in (0, 1, 2, r - 1):
            if 0 <= rem < r:
                record(f"r_to_{rem}", r - rem, rem, bs)

    seen_b: set[tuple[int, ...]] = set()
    for i, b in enumerate(bs):
        if b in seen_b:
            continue
        seen_b.add(b)
        rest = bs[:i] + bs[i + 1 :]
        p = b.count(0)
        pos = tuple(x for x in b if x > 0)
        if p >= 1:
            for rem in (0, 1, 2, p - 1):
                if 0 <= rem < p:
                    if pos or rem > 0:
                        record(f"L2_to_{rem}", p - rem, r, rest + (pos + (0,) * rem,))
                    else:
                        record("shallow_to_r", p, r + 1, rest)
        seen_s: set[int] = set()
        for j, s in enumerate(b):
            if s > 0 and s not in seen_s:
                seen_s.add(s)
                for rem in (0, 1, 2, s - 1):
                    if 0 <= rem < s:
                        b2 = list(b)
                        b2[j] = rem
                        record(f"L3_s{s}_to_{rem}", s - rem, r, rest + (tuple(b2),))

    items = [(tag, t, k) for (t, k), tag in out.items()]
    items.sort(key=lambda x: (-x[1], x[0], x[2]))
    return items


def drop_star_variants(key: CanonKey) -> list[tuple[str, int, int, CanonKey]]:
    """Drop p_drop L2-leaves and one star of size s >= 1 from a single branch."""
    r, bs = key
    out: dict[tuple[int, int, CanonKey], str] = {}
    seen_b: set[tuple[int, ...]] = set()
    for i, b in enumerate(bs):
        if b in seen_b:
            continue
        seen_b.add(b)
        rest = bs[:i] + bs[i + 1 :]
        p = b.count(0)
        pos = tuple(x for x in b if x > 0)
        if not pos:
            continue
        seen_s: set[int] = set()
        for j, s in enumerate(pos):
            if s in seen_s:
                continue
            seen_s.add(s)
            pos_rem = pos[:j] + pos[j + 1 :]
            for p_rem in (0, 1, p):
                if p_rem > p:
                    continue
                p_drop = p - p_rem
                if pos_rem or p_rem > 0:
                    k2 = canon_key(r, rest + (pos_rem + (0,) * p_rem,))
                    if is_diam6_key(k2):
                        out.setdefault((p_drop, s, k2), "star_from_branch")
                else:
                    k2 = canon_key(r + 1, rest)
                    if is_diam6_key(k2):
                        out.setdefault((p_drop, s, k2), "star_to_rleaf")
    return sorted(
        ((tag, pd, s, k) for (pd, s, k), tag in out.items()),
        key=lambda x: (-(x[1] + x[2]), x[0], x[3]),
    )


def drop_caterpillar_branch_variants(key: CanonKey) -> list[tuple[str, int, int, int, CanonKey]]:
    """Drop one branch with <= 1 star (p, s) plus r_drop center leaves."""
    r, bs = key
    out: dict[tuple[int, int, int, CanonKey], str] = {}
    seen_b: set[tuple[int, ...]] = set()
    for i, b in enumerate(bs):
        if b in seen_b:
            continue
        seen_b.add(b)
        pos = [x for x in b if x > 0]
        if len(pos) > 1:
            continue
        p = b.count(0)
        s = pos[0] if pos else 0
        rest = bs[:i] + bs[i + 1 :]
        for r_rem in (0, 1, r):
            if r_rem > r:
                continue
            k2 = canon_key(r_rem, rest)
            if is_diam6_key(k2):
                out.setdefault((p, s, r - r_rem, k2), "wrap_branch")
    return sorted(
        ((tag, p, s, rd, k) for (p, s, rd, k), tag in out.items()),
        key=lambda x: (-(x[1] + x[2] + x[3]), x[4]),
    )


def _eval_core_labeling(key: CanonKey, allow_st: bool) -> tuple[LabeledEdge, ...] | None:
    """Query strictly non-kcut core constructors (`base`, `ext._select`, `superdock62`, and
    optionally `skip_tape` for `m <= 23`) on canonical tree `key`."""
    fast_hit = _CORE_CACHE.get((key, False))
    if fast_hit is not None:
        return fast_hit
    ck = (key, allow_st)
    if ck in _CORE_CACHE:
        return _CORE_CACHE[ck]
    if not is_diam6_key(key):
        _CORE_CACHE[ck] = None
        return None

    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext

    r_sub, bs_sub = key
    es = build_canonical_edges(r_sub, bs_sub)
    f: dict[Hashable, int] | None = None
    if base.is_in_theorem_scope(es):
        f = base.construct_graceful_labeling(es)
    else:
        orig, pbs = ext._parse(es)
        rr = len(orig[-1])
        rt = ext._select(pbs, rr)
        if rt is not None:
            f = ext._construct_from_route(es, orig, pbs, rr, rt)
        else:
            s62 = superdock62.select(tuple(pbs), rr)
            if s62 is not None:
                f = ext._construct_from_route(es, orig, pbs, rr, ("superdock62", s62, 0, 0))

    if f is not None:
        le = tuple((int(f[u]), int(f[v])) for u, v in es)
        if len(_CORE_CACHE) >= 8192:
            _CORE_CACHE.clear()
        _CORE_CACHE[(key, False)] = le
        _CORE_CACHE[(key, True)] = le
        return le

    if len(_CORE_CACHE) >= 8192:
        _CORE_CACHE.clear()
    _CORE_CACHE[(key, False)] = None
    if not allow_st:
        return None

    orig, pbs = ext._parse(es)
    rr = len(orig[-1])
    st = skip_tape.select(tuple(pbs), rr)
    if st is None:
        _CORE_CACHE[(key, True)] = None
        return None
    f_st = ext._construct_from_route(es, orig, pbs, rr, ("skiptape", st, 0, 0))
    le_st = tuple((int(f_st[u]), int(f_st[v])) for u, v in es)
    _CORE_CACHE[(key, True)] = le_st
    return le_st


def _cached_kcuts(key: CanonKey, allow_st: bool, m: int, le: tuple[LabeledEdge, ...]) -> tuple[tuple[int, int], ...]:
    ck = (key, allow_st)
    res = _KCUT_CACHE.get(ck)
    if res is None:
        if len(_KCUT_CACHE) >= 8192:
            _KCUT_CACHE.clear()
        res = find_kcuts(m, le)
        _KCUT_CACHE[ck] = res
    return res


def _match_target(tag: str, n: int, tk: CanonKey, cand: list[LabeledEdge]) -> Plan | None:
    chk = adj_to_canon_d6_center(n, cand)
    if chk is not None and chk[0] == tk:
        return (tag, n, chk[1], tuple(cand))
    return None


def _wrap_alpha_edges(m: int, edges: Iterable[LabeledEdge], p: int, s: int, r_drop: int) -> list[LabeledEdge]:
    g: dict[int, set[int]] = {i: set() for i in range(m + 1)}
    for u, v in edges:
        g[u].add(v)
        g[v].add(u)
    g_out, _ = base._apply_general_alpha_wrapping(g, p, s, r_drop)
    return dict_adj_to_edges(g_out)


def _eval_doubled_core(key: CanonKey) -> tuple[LabeledEdge, ...] | None:
    """Query strictly non-kcut DoubledForest constructor on canonical tree `key`."""
    if key in _DF_CORE_CACHE:
        return _DF_CORE_CACHE[key]
    if not is_diam6_key(key):
        _DF_CORE_CACHE[key] = None
        return None
    if __package__:
        from . import doubled_forest as df
    else:
        import doubled_forest as df
    plan = df.select_core(key)
    le = plan[3] if plan is not None else None
    if len(_DF_CORE_CACHE) >= 4096:
        _DF_CORE_CACHE.clear()
    _DF_CORE_CACHE[key] = le
    return le


@lru_cache(maxsize=64)
def select_over_doubled(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    """1-step KCutClosure operators (`endpoint_batch`, `interior`, `endpoint_lift`,
    `endpoint_wrap`) applied to `DoubledForest` cores."""
    tk = canon_key(r, bs)
    if not is_diam6_key(tk):
        return None
    n = key_num_edges(tk)

    for _, t, k_sub in drop_batch_leaf_variants(tk):
        le = _eval_doubled_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for cand in (attach_leaves_at_zero(m, le, t), attach_leaves_at_m(m, le, t)):
            hit = _match_target("endpoint_batch", n, tk, cand)
            if hit is not None:
                return hit
        for g, k in find_kcuts(m, le):
            for cand in kcut_attach_leaves(m, le, g, k, t):
                hit = _match_target("interior", n, tk, cand)
                if hit is not None:
                    return hit

    for _, p_drop, s, k_sub in drop_star_variants(tk):
        le = _eval_doubled_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = lift_at_max_edges(m, le_or, p_drop, s)
            hit = _match_target("endpoint_lift", n, tk, cand)
            if hit is not None:
                return hit

    for _, p, s, r_drop, k_sub in drop_caterpillar_branch_variants(tk):
        le = _eval_doubled_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = _wrap_alpha_edges(m, le_or, p, s, r_drop)
            hit = _match_target("endpoint_wrap", n, tk, cand)
            if hit is not None:
                return hit

    return None


def _eval_shift_reflect_core(key: CanonKey) -> tuple[LabeledEdge, ...] | None:
    """Query strictly non-kcut ShiftReflect constructor on canonical tree `key`."""
    if key in _SR_CORE_CACHE:
        return _SR_CORE_CACHE[key]
    if not is_diam6_key(key):
        _SR_CORE_CACHE[key] = None
        return None
    if __package__:
        from . import shift_reflect as sr_mod
    else:
        import shift_reflect as sr_mod
    plan = sr_mod.select_core(key)
    le = plan[3] if plan is not None else None
    if len(_SR_CORE_CACHE) >= 4096:
        _SR_CORE_CACHE.clear()
    _SR_CORE_CACHE[key] = le
    return le


@lru_cache(maxsize=64)
def select_over_shift_reflect(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    """1-step KCutClosure operators (`endpoint_batch`, `interior`, `endpoint_lift`,
    `endpoint_wrap`) applied to `ShiftReflect` cores."""
    tk = canon_key(r, bs)
    if not is_diam6_key(tk):
        return None
    n = key_num_edges(tk)

    for _, t, k_sub in drop_batch_leaf_variants(tk):
        le = _eval_shift_reflect_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for cand in (attach_leaves_at_zero(m, le, t), attach_leaves_at_m(m, le, t)):
            hit = _match_target("endpoint_batch", n, tk, cand)
            if hit is not None:
                return hit
        for g, k in find_kcuts(m, le):
            for cand in kcut_attach_leaves(m, le, g, k, t):
                hit = _match_target("interior", n, tk, cand)
                if hit is not None:
                    return hit

    for _, p_drop, s, k_sub in drop_star_variants(tk):
        le = _eval_shift_reflect_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = lift_at_max_edges(m, le_or, p_drop, s)
            hit = _match_target("endpoint_lift", n, tk, cand)
            if hit is not None:
                return hit

    for _, p, s, r_drop, k_sub in drop_caterpillar_branch_variants(tk):
        le = _eval_shift_reflect_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = _wrap_alpha_edges(m, le_or, p, s, r_drop)
            hit = _match_target("endpoint_wrap", n, tk, cand)
            if hit is not None:
                return hit

    return None


def _eval_two_cursor_core(key: CanonKey) -> tuple[LabeledEdge, ...] | None:
    """Query strictly non-kcut TwoCursor constructor on canonical tree `key`."""
    if key in _TC_CORE_CACHE:
        return _TC_CORE_CACHE[key]
    if not is_diam6_key(key):
        _TC_CORE_CACHE[key] = None
        return None
    if __package__:
        from . import two_cursor as tc_mod
    else:
        import two_cursor as tc_mod
    plan = tc_mod.select_core(key)
    le = plan[3] if plan is not None else None
    if len(_TC_CORE_CACHE) >= 4096:
        _TC_CORE_CACHE.clear()
    _TC_CORE_CACHE[key] = le
    return le


@lru_cache(maxsize=64)
def select_over_two_cursor(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    """1-step KCutClosure operators (`endpoint_batch`, `interior`, `endpoint_lift`,
    `endpoint_wrap`) applied to `TwoCursor` cores."""
    tk = canon_key(r, bs)
    if not is_diam6_key(tk):
        return None
    n = key_num_edges(tk)

    for _, t, k_sub in drop_batch_leaf_variants(tk):
        le = _eval_two_cursor_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for cand in (attach_leaves_at_zero(m, le, t), attach_leaves_at_m(m, le, t)):
            hit = _match_target("endpoint_batch", n, tk, cand)
            if hit is not None:
                return hit
        for g, k in find_kcuts(m, le):
            for cand in kcut_attach_leaves(m, le, g, k, t):
                hit = _match_target("interior", n, tk, cand)
                if hit is not None:
                    return hit

    for _, p_drop, s, k_sub in drop_star_variants(tk):
        le = _eval_two_cursor_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = lift_at_max_edges(m, le_or, p_drop, s)
            hit = _match_target("endpoint_lift", n, tk, cand)
            if hit is not None:
                return hit

    for _, p, s, r_drop, k_sub in drop_caterpillar_branch_variants(tk):
        le = _eval_two_cursor_core(k_sub)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = _wrap_alpha_edges(m, le_or, p, s, r_drop)
            hit = _match_target("endpoint_wrap", n, tk, cand)
            if hit is not None:
                return hit

    return None


@lru_cache(maxsize=64)
def select(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    tk = canon_key(r, bs)
    if not is_diam6_key(tk):
        return None
    n = key_num_edges(tk)
    allow_st = False

    batch_drops = drop_batch_leaf_variants(tk)
    star_drops = drop_star_variants(tk)
    cat_drops = drop_caterpillar_branch_variants(tk)

    # 1a. Universal endpoint batch-leaf attachment (`0` or `m`)
    for _, t, k_sub in batch_drops:
        le = _eval_core_labeling(k_sub, allow_st)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for cand in (attach_leaves_at_zero(m, le, t), attach_leaves_at_m(m, le, t)):
            hit = _match_target("endpoint_batch", n, tk, cand)
            if hit is not None:
                return hit

    # 1b. Endpoint star-lift (`_lift(p_drop, s)` at `m` or at `0` via complement)
    for _, p_drop, s, k_sub in star_drops:
        le = _eval_core_labeling(k_sub, allow_st)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = lift_at_max_edges(m, le_or, p_drop, s)
            hit = _match_target("endpoint_lift", n, tk, cand)
            if hit is not None:
                return hit

    # 1c. Endpoint alpha-wrapping (`0` or `m` via complement)
    for _, p, s, r_drop, k_sub in cat_drops:
        le = _eval_core_labeling(k_sub, allow_st)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for le_or in (le, complement_edges(m, le)):
            cand = _wrap_alpha_edges(m, le_or, p, s, r_drop)
            hit = _match_target("endpoint_wrap", n, tk, cand)
            if hit is not None:
                return hit

    # 2. Interior (g, k)-cut batch-leaf insertion (`1 <= g <= m`)
    for _, t, k_sub in batch_drops:
        le = _eval_core_labeling(k_sub, allow_st)
        if le is None:
            continue
        m = key_num_edges(k_sub)
        for g, k in _cached_kcuts(k_sub, allow_st, m, le):
            for cand in kcut_attach_leaves(m, le, g, k, t):
                hit = _match_target("interior", n, tk, cand)
                if hit is not None:
                    return hit

    # 3. Two-anchor composition on fast core routes (`allow_st = False`)
    # 3a & 3b: kcut_then_endpoint and endpoint_then_kcut
    for _, t2, k_mid in batch_drops:
        for _, t1, k_sub in drop_batch_leaf_variants(k_mid):
            le = _eval_core_labeling(k_sub, False)
            if le is None:
                continue
            m = key_num_edges(k_sub)
            m2 = m + t1
            for g, k in _cached_kcuts(k_sub, False, m, le):
                for mid_e in kcut_attach_leaves(m, le, g, k, t1):
                    for cand in (attach_leaves_at_zero(m2, mid_e, t2), attach_leaves_at_m(m2, mid_e, t2)):
                        hit = _match_target("two_anchor", n, tk, cand)
                        if hit is not None:
                            return hit
            for mid_e in (attach_leaves_at_zero(m, le, t1), attach_leaves_at_m(m, le, t1)):
                for g, k in find_kcuts(m2, mid_e):
                    for cand in kcut_attach_leaves(m2, mid_e, g, k, t2):
                        hit = _match_target("two_anchor", n, tk, cand)
                        if hit is not None:
                            return hit

    # 3c & 3d: kcut_then_lift and kcut_then_alphawrap across all sizes
    for _, p_drop, s, k_mid in star_drops:
        for _, t1, k_sub in drop_batch_leaf_variants(k_mid):
            le = _eval_core_labeling(k_sub, False)
            if le is None:
                continue
            m = key_num_edges(k_sub)
            m2 = m + t1
            for g, k in _cached_kcuts(k_sub, False, m, le):
                for mid_e in kcut_attach_leaves(m, le, g, k, t1):
                    for le_or in (mid_e, complement_edges(m2, mid_e)):
                        cand = lift_at_max_edges(m2, le_or, p_drop, s)
                        hit = _match_target("two_anchor", n, tk, cand)
                        if hit is not None:
                            return hit
    for _, p, s, r_drop, k_mid in cat_drops:
        for _, t1, k_sub in drop_batch_leaf_variants(k_mid):
            le = _eval_core_labeling(k_sub, False)
            if le is None:
                continue
            m = key_num_edges(k_sub)
            m2 = m + t1
            for g, k in _cached_kcuts(k_sub, False, m, le):
                for mid_e in kcut_attach_leaves(m, le, g, k, t1):
                    for le_or in (mid_e, complement_edges(m2, mid_e)):
                        cand = _wrap_alpha_edges(m2, le_or, p, s, r_drop)
                        hit = _match_target("two_anchor", n, tk, cand)
                        if hit is not None:
                            return hit

    return None


def build(plan: Plan) -> tuple[dict[int, set[int]], int]:
    _, n, center_lbl, edges_tuple = plan
    adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}
    for u, v in edges_tuple:
        adj[u].add(v)
        adj[v].add(u)
    return adj, center_lbl


def construct_graceful_labeling(edges: Iterable[tuple[Hashable, Hashable]]) -> dict[Hashable, int]:
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    es = list(edges)
    orig, bs = ext._parse(es)
    r = len(orig[-1])
    plan = select(tuple(bs), r)
    if plan is None:
        plan = select_over_doubled(tuple(bs), r)
    if plan is None:
        plan = select_over_shift_reflect(tuple(bs), r)
    if plan is None:
        plan = select_over_two_cursor(tuple(bs), r)
    if plan is None:
        raise ValueError(f"Outside KCutClosure scope: {bs!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))
