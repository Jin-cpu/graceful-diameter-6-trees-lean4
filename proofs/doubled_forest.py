"""Deterministic zero-search doubled-forest, contree, and diameter-<=4 constructors.

Implements the proved theorems from GracefulDiam6.DoubledForest (Lean 4.36.0):
  1. Universal diameter-<=4 graceful labeler and zero-at-any-star constructor
     (`diam4_graceful`, `diam4_zero_bRoot`, `diam4_max_bRoot`, `diam4_zero_center`).
  2. Closed-form Broersma-Hoede (`n = 2m_c + 1`) and Generalized Burzio-Ferrarese
     (`n = 2m_c`, including `coronaDiam4`, `nearCoronaCenter`, `nearCoronaBRoot`)
     contree constructions (`bh_contree`).
  3. Two-end peeling + shifted `[L, R]` / `[L+1, R+1]` corona odd-difference
     completion (`peel_corona`, `peel_corona_graceful`).
  4. Multi-arm doubled-forest superposition (`even_copy` for `q = 0` and `superpos`
     for `q >= 1` reflected/translated odd arms + bipartite odd completion,
     `doubled_forest_graceful`).

Every candidate labeling is checked against the exact hypotheses of
`GracefulDiam6.DoubledForest.doubled_forest_graceful` (graceful contree on `{0..e-1}`,
even/odd vertex-label partition, `ArmEdgeEmbed` same-parity realization of `{2..2(e-1)}`,
and cross-parity realization of `{1..2o-1}`) before acceptance.

Zero recursion, zero backtracking, zero randomness, zero external solvers.
"""
from __future__ import annotations

from collections import Counter, deque
from functools import lru_cache
from typing import Hashable, Iterable

if __package__:
    from . import construct_labeling as base, kcut_closure as kc
else:
    import construct_labeling as base
    import kcut_closure as kc

CanonKey = tuple[int, tuple[tuple[int, ...], ...]]
LabeledEdge = tuple[int, int]
Plan = tuple[str, int, int, tuple[LabeledEdge, ...]]


# ---------------------------------------------------------------------------
# 1. Small deterministic index helpers (zero itertools, zero recursion)
# ---------------------------------------------------------------------------


def _choose_indices_up_to_4(nb: int, max_q: int) -> list[tuple[int, ...]]:
    """Deterministic combinations of `0..nb-1` of size `0..min(max_q, 4)`."""
    out: list[tuple[int, ...]] = [()]
    if max_q >= 1:
        for i0 in range(nb):
            out.append((i0,))
    if max_q >= 2:
        for i0 in range(nb):
            for i1 in range(i0 + 1, nb):
                out.append((i0, i1))
    if max_q >= 3:
        for i0 in range(nb):
            for i1 in range(i0 + 1, nb):
                for i2 in range(i1 + 1, nb):
                    out.append((i0, i1, i2))
    if max_q >= 4:
        for i0 in range(nb):
            for i1 in range(i0 + 1, nb):
                for i2 in range(i1 + 1, nb):
                    for i3 in range(i2 + 1, nb):
                        out.append((i0, i1, i2, i3))
    return out


def _choose_exact_k_up_to_4(seq: list[int], k: int) -> list[tuple[int, ...]]:
    """Deterministic `k`-subsets of `seq` for `0 <= k <= 4`."""
    m = len(seq)
    if k == 0:
        return [()]
    if k < 0 or k > m or k > 4:
        return []
    out: list[tuple[int, ...]] = []
    if k == 1:
        for i0 in range(m):
            out.append((seq[i0],))
    elif k == 2:
        for i0 in range(m):
            for i1 in range(i0 + 1, m):
                out.append((seq[i0], seq[i1]))
    elif k == 3:
        for i0 in range(m):
            for i1 in range(i0 + 1, m):
                for i2 in range(i1 + 1, m):
                    out.append((seq[i0], seq[i1], seq[i2]))
    elif k == 4:
        for i0 in range(m):
            for i1 in range(i0 + 1, m):
                for i2 in range(i1 + 1, m):
                    for i3 in range(i2 + 1, m):
                        out.append((seq[i0], seq[i1], seq[i2], seq[i3]))
    return out


def _small_perms(seq: list[int]) -> list[tuple[int, ...]]:
    """Explicit permutations of a list of length `<= 3`."""
    m = len(seq)
    if m == 0:
        return [()]
    if m == 1:
        return [(seq[0],)]
    if m == 2:
        a, b = seq[0], seq[1]
        return [(a, b), (b, a)]
    if m == 3:
        a, b, c = seq[0], seq[1], seq[2]
        return [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]
    return []


# ---------------------------------------------------------------------------
# 2. Universal non-recursive diameter-<=4 & diameter-5 contree labelers
# ---------------------------------------------------------------------------


def _chain_vertices(n: int, start_idx: int, count: int) -> list[int]:
    seq: list[int] = []
    for idx in range(start_idx, start_idx + count):
        if idx % 2 == 0:
            seq.append(idx // 2)
        else:
            seq.append(n - idx // 2)
    return seq


def _distribute_interval_forward_backward(
    interval_lo: int,
    interval_hi: int,
    u_chain: list[int],
    targets: list[int],
    even_fwd_keeps: list[int] | None = None,
) -> list[list[int]]:
    m = len(u_chain)
    if m == 1:
        return [list(range(interval_lo, interval_hi + 1))]

    p = 0
    while p < m and targets[p] % 2 == 1:
        p += 1
    q = m - p

    kept: list[list[int]] = [[] for _ in range(m)]
    lo, hi = interval_lo, interval_hi

    def take_sub(cur_lo: int, cur_hi: int, target_sum: int, keep_cnt: int) -> tuple[list[int], int, int]:
        cur_len = cur_hi - cur_lo + 1
        send_len = cur_len - keep_cnt
        a = (target_sum - send_len + 1) // 2
        b = a + send_len - 1
        rem = list(range(cur_lo, a)) + list(range(b + 1, cur_hi + 1))
        return rem, a, b

    for i in range(min(p, m - 1)):
        rem, lo, hi = take_sub(lo, hi, u_chain[i] + u_chain[i + 1], targets[i])
        kept[i].extend(rem)

    if q <= 1:
        kept[m - 1].extend(range(lo, hi + 1))
        return kept

    fwd: list[int] = []
    for idx_e, i in enumerate(range(p, m - 1)):
        fk = even_fwd_keeps[idx_e] if (even_fwd_keeps is not None and idx_e < len(even_fwd_keeps)) else 1
        fwd.append(fk)
        rem, lo, hi = take_sub(lo, hi, u_chain[i] + u_chain[i + 1], fk)
        kept[i].extend(rem)

    rem, lo, hi = take_sub(lo, hi, u_chain[m - 1] + u_chain[m - 2], targets[m - 1])
    kept[m - 1].extend(rem)

    for i in range(m - 2, p, -1):
        rem, lo, hi = take_sub(lo, hi, u_chain[i] + u_chain[i - 1], targets[i] - fwd[i - p])
        kept[i].extend(rem)

    kept[p].extend(range(lo, hi + 1))
    return kept


def _order_star_indices(
    sizes: list[int], odd_order: list[int] | None, even_order: list[int] | None
) -> list[int]:
    if odd_order is not None and even_order is not None:
        return list(odd_order) + list(even_order)
    return [i for i, t in enumerate(sizes) if t % 2 == 1] + [
        i for i, t in enumerate(sizes) if t % 2 == 0
    ]


def _label_diam4_odd_or_rpos(
    r: int,
    star_sizes: list[int],
    odd_order: list[int] | None = None,
    even_order: list[int] | None = None,
    even_fwd_keeps: list[int] | None = None,
) -> tuple[int, list[int], list[tuple[int, list[int]]]]:
    """Non-recursive core for `(r + k) % 2 == 1` or `r >= 1`."""
    k = len(star_sizes)
    n = r + k + sum(star_sizes)
    if k == 0:
        return 0, list(range(1, r + 1)), []

    if (r + k) % 2 == 1:
        a0 = (r + k + 1) // 2
        lo, hi = a0, n - a0
        kept_at_c = set(range(1, a0)) | set(range(n - a0 + 1, n + 1))
        u_chain = _chain_vertices(n, 1, k)
        for u in u_chain:
            kept_at_c.remove(u)
        c_leaves = sorted(kept_at_c)
        order = _order_star_indices(star_sizes, odd_order, even_order)
        buckets = _distribute_interval_forward_backward(
            lo, hi, u_chain, [star_sizes[i] for i in order], even_fwd_keeps=even_fwd_keeps
        )
        star_out: list[tuple[int, list[int]]] = [(0, []) for _ in range(k)]
        for pos, orig_i in enumerate(order):
            star_out[orig_i] = (u_chain[pos], buckets[pos])
        return 0, c_leaves, star_out

    # r >= 1 and (r + k) % 2 == 0
    a1 = (r + k) // 2 + 1
    lo, hi = a1, n + 1 - a1
    kept_at_c = {0} | set(range(1, a1)) | set(range(n + 2 - a1, n))
    u_chain = _chain_vertices(n, 2, k)
    for u in u_chain:
        kept_at_c.remove(u)
    kept_at_c.remove(0)
    c_leaves = [0] + sorted(kept_at_c)
    order = _order_star_indices(star_sizes, odd_order, even_order)
    buckets = _distribute_interval_forward_backward(
        lo, hi, u_chain, [star_sizes[i] for i in order], even_fwd_keeps=even_fwd_keeps
    )
    star_out = [(0, []) for _ in range(k)]
    for pos, orig_i in enumerate(order):
        star_out[orig_i] = (u_chain[pos], buckets[pos])
    return n, c_leaves, star_out


def label_diam4_indexed(
    r: int,
    star_sizes: list[int],
    *,
    odd_order: list[int] | None = None,
    even_order: list[int] | None = None,
    even_fwd_keeps: list[int] | None = None,
    anchor_star_idx: int | None = None,
) -> tuple[int, list[int], list[tuple[int, list[int]]]]:
    """Universal non-recursive graceful labeler for ALL trees of diameter <= 4 (`diam4_graceful`)."""
    k = len(star_sizes)
    n = r + k + sum(star_sizes)
    if k == 0 or (r + k) % 2 == 1 or r >= 1:
        return _label_diam4_odd_or_rpos(r, star_sizes, odd_order, even_order, even_fwd_keeps)

    # r == 0 and k >= 2 even: promote leaf 0 of (1, sub_sizes) to anchor star `a` at label 0
    a = 0 if anchor_star_idx is None else anchor_star_idx
    t_a = star_sizes[a]
    sub_sizes = [star_sizes[i] for i in range(k) if i != a]
    sub_map = [i for i in range(k) if i != a]
    n_prime = n - t_a
    c_lbl, _, sub_out = _label_diam4_odd_or_rpos(1, sub_sizes, None, None, even_fwd_keeps)
    star_out: list[tuple[int, list[int]]] = [(0, []) for _ in range(k)]
    star_out[a] = (0, list(range(n_prime + 1, n + 1)))
    for pos, orig_i in enumerate(sub_map):
        star_out[orig_i] = sub_out[pos]
    return c_lbl, [], star_out


def complement_diam4(
    n: int, res: tuple[int, list[int], list[tuple[int, list[int]]]]
) -> tuple[int, list[int], list[tuple[int, list[int]]]]:
    c_lbl, c_leaves, stars = res
    return (
        n - c_lbl,
        [n - x for x in c_leaves],
        [(n - v, [n - x for x in ls]) for v, ls in stars],
    )


def label_diam4_zero_at_star(
    r: int, star_sizes: list[int], star_idx: int, *, prefer_contiguous_leaves: bool = True
) -> tuple[int, list[int], list[tuple[int, list[int]]]]:
    """Universal non-recursive graceful labeling with `f(bRoot[star_idx]) = 0` (`diam4_zero_bRoot`)."""
    k = len(star_sizes)
    n = r + k + sum(star_sizes)
    t_a = star_sizes[star_idx]
    if (r + k) % 2 == 0:
        if k == 1:
            n_prime = r + 1
            return n_prime, list(range(1, r + 1)), [(0, list(range(n_prime + 1, n + 1)))]
        sub_sizes = [star_sizes[i] for i in range(k) if i != star_idx]
        sub_map = [i for i in range(k) if i != star_idx]
        n_prime = n - t_a
        c_lbl, c_leaves_p, sub_out = _label_diam4_odd_or_rpos(r + 1, sub_sizes)
        star_out: list[tuple[int, list[int]]] = [(0, []) for _ in range(k)]
        star_out[star_idx] = (0, list(range(n_prime + 1, n + 1)))
        for pos, orig_i in enumerate(sub_map):
            star_out[orig_i] = sub_out[pos]
        return c_lbl, c_leaves_p[1:], star_out

    if k == 1 and r == 0:
        return 1, [], [(0, list(range(2, t_a + 2)))]
    if t_a == 1:
        oo = [star_idx] + [i for i, t in enumerate(star_sizes) if t % 2 == 1 and i != star_idx]
        eo = [i for i, t in enumerate(star_sizes) if t % 2 == 0 and i != star_idx]
        return complement_diam4(n, _label_diam4_odd_or_rpos(r, star_sizes, oo, eo))
    if not prefer_contiguous_leaves and (t_a % 2 == 1 or all(t % 2 == 0 for t in star_sizes)):
        odds = [i for i, t in enumerate(star_sizes) if t % 2 == 1 and i != star_idx]
        evens = [i for i, t in enumerate(star_sizes) if t % 2 == 0 and i != star_idx]
        oo, eo = ([star_idx] + odds, evens) if t_a % 2 == 1 else (odds, [star_idx] + evens)
        return complement_diam4(n, _label_diam4_odd_or_rpos(r, star_sizes, oo, eo))

    n_prime = n - (t_a - 1)
    red = list(star_sizes)
    red[star_idx] = 1
    oo = [star_idx] + [i for i, t in enumerate(red) if t % 2 == 1 and i != star_idx]
    eo = [i for i, t in enumerate(red) if t % 2 == 0 and i != star_idx]
    c_lbl, c_leaves, sts = complement_diam4(n_prime, _label_diam4_odd_or_rpos(r, red, oo, eo))
    sts[star_idx] = (0, sts[star_idx][1] + list(range(n_prime + 1, n + 1)))
    return c_lbl, c_leaves, sts


def label_diam4_zero_at_c(
    r: int, star_sizes: list[int]
) -> tuple[int, list[int], list[tuple[int, list[int]]]] | None:
    """Zero-centered diameter-<=4 labeler (`diam4_zero_center`, plus subdivided stars)."""
    k = len(star_sizes)
    if k == 0:
        return 0, list(range(1, r + 1)), []
    n = r + k + sum(star_sizes)
    if (r + k) % 2 == 1:
        return _label_diam4_odd_or_rpos(r, star_sizes)
    if r >= 1:
        return complement_diam4(n, _label_diam4_odd_or_rpos(r, star_sizes))
    if k >= 2 and all(t == 1 for t in star_sizes):
        return 0, [], [(2 * i + 2, [2 * k - 1 - 2 * i]) for i in range(k)]
    if k == 2 and star_sizes[0] % 2 == 0 and star_sizes[1] % 2 == 0:
        half = n // 2
        if half % 2 == 1:
            s1 = star_sizes[1] // 2
            a = (3 * half - 2 * s1 + 1) // 2
            b = a + 2 * s1 - 1
            if half + 1 <= a <= b <= n - 1:
                v0_l = list(range(1, half)) + list(range(half + 1, a)) + list(range(b + 1, n))
                return 0, [], [(n, v0_l), (half, list(range(a, b + 1)))]
    return None


def _bfs_dist_map(adj: dict[int, list[int]], src: int) -> dict[int, int]:
    d = {src: 0}
    q = deque([src])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return d


def _peel_tree_centers(vertices: list[int], adj: dict[int, list[int]]) -> list[int]:
    deg = {v: len(adj[v]) for v in vertices}
    rem = set(vertices)
    leaves = [v for v in vertices if deg[v] <= 1]
    while len(rem) > 2 and leaves:
        nxt: list[int] = []
        for v in leaves:
            rem.remove(v)
            for u in adj[v]:
                if u in rem:
                    deg[u] -= 1
                    if deg[u] == 1:
                        nxt.append(u)
        leaves = nxt
    return sorted(rem)


def _label_general_diam4_core(
    vertices: list[int],
    edges: list[tuple[int, int]],
    zero_vertex: int | None = None,
) -> dict[int, int] | None:
    if len(vertices) == 1:
        return {vertices[0]: 0}
    if len(vertices) == 2:
        u, v = vertices
        return {v: 0, u: 1} if zero_vertex == v else {u: 0, v: 1}

    adj: dict[int, list[int]] = {v: [] for v in vertices}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    rem = _peel_tree_centers(vertices, adj)
    centers = [c for c in rem if max(_bfs_dist_map(adj, c).values()) <= 2]
    if not centers:
        return None

    for c in centers:
        c_leaf_nodes: list[int] = []
        star_nodes: list[tuple[int, list[int]]] = []
        for u in sorted(adj[c]):
            ch = sorted(w for w in adj[u] if w != c)
            if not ch:
                c_leaf_nodes.append(u)
            else:
                star_nodes.append((u, ch))
        r = len(c_leaf_nodes)
        sizes = [len(ch) for _, ch in star_nodes]
        n = len(vertices) - 1

        def unpack(res: tuple[int, list[int], list[tuple[int, list[int]]]]) -> dict[int, int]:
            cl, cls, sts = res
            lbl = {c: cl}
            for node, val in zip(c_leaf_nodes, cls):
                lbl[node] = val
            for (vn, ch), (vv, lvs) in zip(star_nodes, sts):
                lbl[vn] = vv
                for ln, lv in zip(ch, lvs):
                    lbl[ln] = lv
            return lbl

        if zero_vertex is None:
            return unpack(label_diam4_indexed(r, sizes))
        if zero_vertex == c:
            res = label_diam4_zero_at_c(r, sizes)
            if res is not None:
                return unpack(res)
            continue
        for si, (vn, ch) in enumerate(star_nodes):
            if zero_vertex == vn:
                return unpack(label_diam4_zero_at_star(r, sizes, si))
            if zero_vertex in ch and len(ch) == 1 and (r + len(sizes)) % 2 == 0 and len(sizes) >= 2:
                k = len(sizes)
                a = (r + k + 2) // 2
                lo, hi = a, n - a
                kept1 = set(range(2, a)) | set(range(n - a + 1, n))
                u_chain = _chain_vertices(n, 3, k - 1)
                if all(u in kept1 for u in u_chain):
                    for u in u_chain:
                        kept1.remove(u)
                    other = [j for j in range(k) if j != si]
                    order = [j for j in other if sizes[j] % 2 == 1] + [
                        j for j in other if sizes[j] % 2 == 0
                    ]
                    buckets = _distribute_interval_forward_backward(
                        lo, hi, u_chain, [sizes[j] for j in order]
                    )
                    lbl = {zero_vertex: 0, vn: n, c: 1}
                    for node, val in zip(c_leaf_nodes, sorted(kept1)):
                        lbl[node] = val
                    for pos, j in enumerate(order):
                        vj, chj = star_nodes[j]
                        lbl[vj] = u_chain[pos]
                        for ln, lv in zip(chj, buckets[pos]):
                            lbl[ln] = lv
                    return lbl
    return None


def label_general_diam4_tree(
    vertices: list[int],
    edges: list[tuple[int, int]],
    zero_vertex: int | None = None,
) -> dict[int, int] | None:
    """Non-recursive general diameter-<=4 labeler with optional `zero_vertex`."""
    if len(vertices) <= 2 or zero_vertex is None:
        return _label_general_diam4_core(vertices, edges, zero_vertex)
    deg_z = 0
    parent_z = -1
    for u, v in edges:
        if u == zero_vertex:
            deg_z += 1
            parent_z = v
        elif v == zero_vertex:
            deg_z += 1
            parent_z = u
    if deg_z == 1:
        sub_v = [v for v in vertices if v != zero_vertex]
        sub_e = [(u, v) for u, v in edges if u != zero_vertex and v != zero_vertex]
        sub_lbl = _label_general_diam4_core(sub_v, sub_e, zero_vertex=parent_z)
        if sub_lbl is not None:
            n = len(vertices) - 1
            out = {v: n - l for v, l in sub_lbl.items()}
            out[zero_vertex] = 0
            return out
    return _label_general_diam4_core(vertices, edges, zero_vertex)


def generate_diam4_variants(
    vertices: list[int],
    edges: list[tuple[int, int]],
    max_variants: int = 20,
) -> list[dict[int, int]]:
    if len(vertices) <= 2:
        lbl = label_general_diam4_tree(vertices, edges)
        return [lbl] if lbl is not None else []
    adj: dict[int, list[int]] = {v: [] for v in vertices}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    rem = _peel_tree_centers(vertices, adj)
    centers = [c for c in rem if max(_bfs_dist_map(adj, c).values()) <= 2]
    if not centers:
        return []
    c = centers[0]
    c_leaf_nodes: list[int] = []
    star_nodes: list[tuple[int, list[int]]] = []
    for u in sorted(adj[c]):
        ch = sorted(w for w in adj[u] if w != c)
        if not ch:
            c_leaf_nodes.append(u)
        else:
            star_nodes.append((u, ch))
    r = len(c_leaf_nodes)
    sizes = [len(ch) for _, ch in star_nodes]
    k = len(sizes)
    n = len(vertices) - 1

    def unpack(res: tuple[int, list[int], list[tuple[int, list[int]]]]) -> dict[int, int]:
        cl, cls, sts = res
        lbl = {c: cl}
        for node, val in zip(c_leaf_nodes, cls):
            lbl[node] = val
        for (vn, ch), (vv, lvs) in zip(star_nodes, sts):
            lbl[vn] = vv
            for ln, lv in zip(ch, lvs):
                lbl[ln] = lv
        return lbl

    out: list[dict[int, int]] = []
    seen: set[tuple[int, ...]] = set()

    def add(res: tuple[int, list[int], list[tuple[int, list[int]]]]) -> None:
        if len(out) >= max_variants:
            return
        lbl = unpack(res)
        k1 = tuple(lbl[v] for v in vertices)
        if k1 not in seen:
            seen.add(k1)
            out.append(lbl)
        if len(out) < max_variants:
            lbl2 = {v: n - l for v, l in lbl.items()}
            k2 = tuple(lbl2[v] for v in vertices)
            if k2 not in seen:
                seen.add(k2)
                out.append(lbl2)

    if r >= 1 and (r + k) % 2 == 1:
        for r_keep in (r - 1, 0 if r % 2 == 1 else 1):
            if 0 <= r_keep < r:
                r_sub = label_diam4_zero_at_c(r_keep, sizes)
                if r_sub is not None:
                    n_sub = n - (r - r_keep)
                    cl, cls, sts = r_sub
                    add((cl, cls + list(range(n_sub + 1, n + 1)), sts))

    star_by_size = sorted(range(k), key=lambda i: (-sizes[i], i))
    for a in star_by_size[: min(k, max(6, max_variants // 3))]:
        if len(out) >= max_variants:
            break
        add(label_diam4_zero_at_star(r, sizes, a, prefer_contiguous_leaves=True))
        if (r + k) % 2 == 1 and len(out) < max_variants:
            add(label_diam4_zero_at_star(r, sizes, a, prefer_contiguous_leaves=False))

    odds = [i for i, t in enumerate(sizes) if t % 2 == 1]
    evens = [i for i, t in enumerate(sizes) if t % 2 == 0]
    odd_orders = [odds]
    if len(odds) > 1:
        odd_orders.extend(
            [
                list(reversed(odds)),
                sorted(odds, key=lambda i: sizes[i]),
                sorted(odds, key=lambda i: -sizes[i]),
            ]
        )
        for sh in range(1, min(len(odds), 5)):
            odd_orders.append(odds[sh:] + odds[:sh])
    even_orders = [evens]
    if len(evens) > 1:
        even_orders.extend(
            [
                list(reversed(evens)),
                sorted(evens, key=lambda i: sizes[i]),
                sorted(evens, key=lambda i: -sizes[i]),
            ]
        )
        for sh in range(1, min(len(evens), 5)):
            even_orders.append(evens[sh:] + evens[:sh])

    if (r + k) % 2 == 1 or r >= 1:
        for oo in odd_orders:
            for eo in even_orders:
                if len(out) >= max_variants:
                    break
                add(label_diam4_indexed(r, sizes, odd_order=oo, even_order=eo))
                if len(eo) >= 2 and any(sizes[i] >= 4 for i in eo[:-1]) and len(out) < max_variants:
                    add(
                        label_diam4_indexed(
                            r,
                            sizes,
                            odd_order=oo,
                            even_order=eo,
                            even_fwd_keeps=[sizes[i] - 1 for i in eo[:-1]],
                        )
                    )
    else:
        for a in star_by_size:
            if len(out) >= max_variants:
                break
            add(label_diam4_indexed(r, sizes, anchor_star_idx=a))

    return out[:max_variants]


def _diam5_comp(n: int, res: tuple):
    c1l, c1ls, s_out, c2l, c2ls, t_out = res
    return (
        n - c1l,
        [n - x for x in c1ls],
        [(n - v, [n - x for x in ls]) for v, ls in s_out],
        n - c2l,
        [n - x for x in c2ls],
        [(n - v, [n - x for x in ls]) for v, ls in t_out],
    )


def _diam5_swap(res: tuple):
    return (res[3], res[4], res[5], res[0], res[1], res[2])


def _try_d5_contig_chain(r1_: int, s_: list[int], r2_: int, t_: list[int]):
    a_ = len(s_)
    b_ = len(t_)
    n_ = 1 + r1_ + a_ + sum(s_) + r2_ + b_ + sum(t_)
    if a_ == 0 or b_ == 0:
        return None
    if r1_ == 0 and a_ % 2 == 0 and (r2_ + b_) % 2 == 1:
        if all(x % 2 == 1 for x in s_) or (
            all(x % 2 == 0 for x in s_) and all(x % 2 == 0 for x in t_)
        ):
            a0 = a_ // 2 + 1
            a1 = a0 + (r2_ + b_ + 1) // 2
            lo, hi = a1, n_ + 1 - a1
            kept_c1 = set(range(1, a0)) | set(range(n_ - a0 + 1, n_))
            kept_c2 = set(range(a0, a1)) | set(range(n_ + 2 - a1, n_ - a0 + 1))
            u_s = _chain_vertices(n_, 2, a_)
            u_t = _chain_vertices(n_, 2 + a_, b_)
            if all(u in kept_c1 for u in u_s) and all(u in kept_c2 for u in u_t) and hi >= lo:
                for u in u_t:
                    kept_c2.remove(u)
                t_ord = [i for i, x in enumerate(t_) if x % 2 == 1] + [
                    i for i, x in enumerate(t_) if x % 2 == 0
                ]
                targets = list(s_) + [t_[i] for i in t_ord]
                if sum(targets) == hi - lo + 1:
                    buckets = _distribute_interval_forward_backward(lo, hi, u_s + u_t, targets)
                    s_out = [(u_s[i], buckets[i]) for i in range(a_)]
                    t_out: list[tuple[int, list[int]]] = [(0, []) for _ in range(b_)]
                    for pos, oi in enumerate(t_ord):
                        t_out[oi] = (u_t[pos], buckets[a_ + pos])
                    return 0, [], s_out, n_, sorted(kept_c2), t_out
    if r1_ == 1 and a_ % 2 == 0 and (r2_ + b_) % 2 == 1:
        if all(x % 2 == 1 for x in s_) or (
            all(x % 2 == 0 for x in s_) and all(x % 2 == 0 for x in t_)
        ):
            a1 = (2 + a_) // 2 + 1
            a2 = a1 + (r2_ + b_ - 1) // 2
            lo, hi = a2, n_ - a2
            kept_c1 = {0} | set(range(1, a1)) | set(range(n_ + 2 - a1, n_))
            kept_c2 = set(range(a1, a2)) | set(range(n_ - a2 + 1, n_ + 2 - a1))
            u_s = _chain_vertices(n_, 3, a_)
            u_t = _chain_vertices(n_, 3 + a_, b_)
            if all(u in kept_c1 for u in u_s) and all(u in kept_c2 for u in u_t) and hi >= lo:
                for u in u_t:
                    kept_c2.remove(u)
                t_ord = [i for i, x in enumerate(t_) if x % 2 == 1] + [
                    i for i, x in enumerate(t_) if x % 2 == 0
                ]
                targets = list(s_) + [t_[i] for i in t_ord]
                if sum(targets) == hi - lo + 1:
                    buckets = _distribute_interval_forward_backward(lo, hi, u_s + u_t, targets)
                    s_out = [(u_s[i], buckets[i]) for i in range(a_)]
                    t_out = [(0, []) for _ in range(b_)]
                    for pos, oi in enumerate(t_ord):
                        t_out[oi] = (u_t[pos], buckets[a_ + pos])
                    return n_, [0], s_out, 1, sorted(kept_c2), t_out
    return None


def label_diam5_zero_at_c2(r1: int, s_sizes: list[int], r2: int, t_sizes: list[int]):
    n = 1 + r1 + len(s_sizes) + sum(s_sizes) + r2 + len(t_sizes) + sum(t_sizes)
    if len(s_sizes) == 0:
        res = (
            label_diam4_zero_at_c(r2, [r1] + list(t_sizes))
            if r1 > 0
            else label_diam4_zero_at_c(r2 + 1, list(t_sizes))
        )
        if res is None:
            return None
        c2l, c2ls, sts = res
        return (
            (sts[0][0], sts[0][1], [], c2l, c2ls, sts[1:])
            if r1 > 0
            else (c2ls[0], [], [], c2l, c2ls[1:], sts)
        )
    for r2_keep in (0, 1, r2):
        if r2_keep > r2:
            continue
        n_sub = n - (r2 - r2_keep)
        r_a = _try_d5_contig_chain(r1, s_sizes, r2_keep, t_sizes)
        if r_a is not None:
            if r_a[3] == n_sub:
                r_a = _diam5_comp(n_sub, r_a)
            if r_a[3] == 0:
                return r_a[0], r_a[1], r_a[2], 0, r_a[4] + list(range(n_sub + 1, n + 1)), r_a[5]
        r_b = _try_d5_contig_chain(r2_keep, t_sizes, r1, s_sizes)
        if r_b is not None:
            r_b = _diam5_swap(r_b)
            if r_b[3] == n_sub:
                r_b = _diam5_comp(n_sub, r_b)
            if r_b[3] == 0:
                return r_b[0], r_b[1], r_b[2], 0, r_b[4] + list(range(n_sub + 1, n + 1)), r_b[5]
    return None


def _label_diam5_oriented(r1: int, s_sizes: list[int], r2: int, t_sizes: list[int]):
    a = len(s_sizes)
    b = len(t_sizes)
    n = 1 + r1 + a + sum(s_sizes) + r2 + b + sum(t_sizes)
    if a == 0:
        res = (
            label_diam4_indexed(r2, [r1] + list(t_sizes))
            if r1 > 0
            else label_diam4_indexed(r2 + 1, list(t_sizes))
        )
        c2l, c2ls, sts = res
        return (
            (sts[0][0], sts[0][1], [], c2l, c2ls, sts[1:])
            if r1 > 0
            else (c2ls[0], [], [], c2l, c2ls[1:], sts)
        )
    if a == 1:
        t0 = s_sizes[0]
        n_pp = n - t0 - 1
        if r1 >= 1:
            res_pp = label_diam4_zero_at_star(r2, [r1] + list(t_sizes), 0)
            c2l, c2ls, sts = res_pp
            c1l, c1ls = sts[0]
            n_p = n_pp + 1
            return (
                n_p - c1l,
                [n_p - x for x in c1ls],
                [(0, list(range(n_p + 1, n + 1)))],
                n_p - c2l,
                [n_p - x for x in c2ls],
                [(n_p - v, [n_p - x for x in ls]) for v, ls in sts[1:]],
            )
        res_pp2 = None
        if (r2 + 1 + b) % 2 == 0:
            c2l, c2ls, sts = label_diam4_indexed(r2 + 1, list(t_sizes))
            res_pp2 = (c2l, c2ls[1:], sts)
        else:
            r3 = label_diam4_zero_at_c(r2, list(t_sizes))
            if r3 is not None:
                c2l, c2ls, sts = r3
                res_pp2 = (
                    n_pp - c2l,
                    [n_pp - x for x in c2ls],
                    [(n_pp - v, [n_pp - x for x in ls]) for v, ls in sts],
                )
        if res_pp2 is not None:
            c2l, c2ls, sts = res_pp2
            n_p = n_pp + 1
            return (
                n_p,
                [],
                [(0, list(range(n_p + 1, n + 1)))],
                n_p - c2l,
                [n_p - x for x in c2ls],
                [(n_p - v, [n_p - x for x in ls]) for v, ls in sts],
            )
    return label_diam5_zero_at_c2(r1, s_sizes, r2, t_sizes)


def label_diam5_closed(r1: int, s_sizes: list[int], r2: int, t_sizes: list[int]):
    """Non-recursive closed-form diameter-5 contree labeler."""
    r_fwd = _label_diam5_oriented(r1, s_sizes, r2, t_sizes)
    if r_fwd is not None:
        return r_fwd
    r_rev = _label_diam5_oriented(r2, t_sizes, r1, s_sizes)
    if r_rev is not None:
        return _diam5_swap(r_rev)
    return None


def label_diam5_with_c2_star_leaves_at_0(
    r1: int, s_sizes: list[int], r2: int, t_sizes: list[int], t_idx: int
):
    b = len(t_sizes)
    t_val = t_sizes[t_idx]
    rem_t = [t_sizes[i] for i in range(b) if i != t_idx]
    rem_map = [i for i in range(b) if i != t_idx]
    n_pp = 1 + r1 + len(s_sizes) + sum(s_sizes) + r2 + len(rem_t) + sum(rem_t)
    res_pp = label_diam5_zero_at_c2(r1, s_sizes, r2, rem_t)
    if res_pp is None:
        return None
    n_p = n_pp + 1
    c1l, c1ls, s_out, c2l, c2ls, t_out_p = _diam5_comp(n_p, res_pp)
    n = n_p + t_val
    t_full: list[tuple[int, list[int]]] = [(0, []) for _ in range(b)]
    t_full[t_idx] = (0, list(range(n_p + 1, n + 1)))
    for pos, oi in enumerate(rem_map):
        t_full[oi] = t_out_p[pos]
    return _diam5_comp(n, (c1l, c1ls, s_out, c2l, c2ls, t_full))


def optimize_sibling_leaf_labels(
    vertices: list[int],
    edges: list[tuple[int, int]],
    g: dict[int, int],
    anchor_counts: dict[int, int],
    o: int,
) -> dict[int, int]:
    """Permute labels among automorphic sibling leaves of `C` (`IsGraceful`-preserving)."""
    if len(vertices) <= 2:
        return dict(g)
    vset = set(vertices)
    adj: dict[int, list[int]] = {v: [] for v in vertices}
    for u, v in edges:
        if u in vset and v in vset:
            adj[u].append(v)
            adj[v].append(u)
    out = dict(g)
    for u in vertices:
        sibs = [v for v in adj[u] if len(adj[v]) == 1]
        if len(sibs) <= 1:
            continue
        lbls = sorted((g[v] for v in sibs), key=lambda a: (-max(o - 1 - a, a - 1), a))
        sibs.sort(key=lambda v: (-anchor_counts.get(v, 0), v))
        for v, lv in zip(sibs, lbls):
            out[v] = lv
    return out


# ---------------------------------------------------------------------------
# 3. Deterministic odd-difference completion (`PeelCorona` + 1-augment greedy)
# ---------------------------------------------------------------------------


def odd_weight_idx(a: int, k: int) -> int:
    return (k - a) if k >= a else (a - 1 - k)


def check_2a_necessary(e: int, o: int, d: list[int]) -> bool:
    if sum(d) != o:
        return False
    if o == 0:
        return True
    if d[0] == 0 and (e <= o or d[o] == 0):
        return False
    cnt = 0
    for t in range(1, o + 1):
        lo_a = t - 1
        hi_a = o - t + 1
        if lo_a < e:
            cnt += d[lo_a]
        if hi_a != lo_a and hi_a < e:
            cnt += d[hi_a]
        if cnt < t:
            return False
        if lo_a >= hi_a:
            break
    return True


def solve_peel_corona(e: int, o: int, d_in: list[int]) -> dict[int, list[int]] | None:
    """Exact two-end peeling + shifted `[L,R]` / `[L+1,R+1]` corona (`PeelCorona`)."""
    d = list(d_in)
    if sum(d) != o:
        return None
    lo, hi = 0, o - 1
    assign: dict[int, list[int]] = {}
    while lo <= hi:
        if all(d[a] == 1 for a in range(lo, hi + 1)):
            for a in range(lo, hi + 1):
                assign.setdefault(a, []).append(lo + hi - a)
            return assign
        if hi + 1 < e and all(d[a] == 1 for a in range(lo + 1, hi + 2)):
            for a in range(lo + 1, hi + 2):
                assign.setdefault(a, []).append(lo + hi + 1 - a)
            return assign

        can_r = hi + 1 < e and d[hi + 1] > 0
        can_l = d[lo] > 0
        if not can_l and not can_r:
            return None
        if can_r and (not can_l or d[hi + 1] > d[lo]):
            d[hi + 1] -= 1
            assign.setdefault(hi + 1, []).append(lo)
            lo += 1
        else:
            d[lo] -= 1
            assign.setdefault(lo, []).append(hi)
            hi -= 1
    return assign


def solve_odd_completion_greedy(
    e: int,
    o: int,
    d_even_in: dict[int, int],
    avail_k_in: set[int],
    avail_w_in: set[int],
    *,
    d_odd_in: dict[int, int] | None = None,
    avail_x_in: set[int] | None = None,
    mode: str = "innermost",
    allow_1swap: bool = False,
) -> tuple[dict[int, list[int]], dict[int, list[int]]] | None:
    """Strictly non-backtracking descending-`w` odd-difference completion."""
    d_e = {a: c for a, c in d_even_in.items() if c > 0}
    d_o = {b: c for b, c in (d_odd_in or {}).items() if c > 0}
    avail_k = set(avail_k_in)
    avail_x = set(avail_x_in or set())
    if sum(d_e.values()) != len(avail_k) or sum(d_o.values()) != len(avail_x):
        return None
    if len(avail_k) + len(avail_x) != len(avail_w_in):
        return None

    mid_e = (e - 1) / 2.0
    mid_o = (o - 1) / 2.0
    placed: list[tuple[str, int, int, int]] = []
    ws_desc = sorted(avail_w_in, reverse=True)
    if ws_desc:
        w0 = ws_desc[0]
        ok0 = any((a + w0) in avail_k or (a - 1 - w0) in avail_k for a in d_e)
        if not ok0:
            ok0 = any((b + 1 + w0) in avail_x or (b - w0) in avail_x for b in d_o)
        if not ok0:
            return None

    for w in ws_desc:
        cands: list[tuple[str, int, int, int]] = []
        for a, cnt in d_e.items():
            if cnt <= 0:
                continue
            if (a + w) in avail_k:
                cands.append(("E", a, a + w, cnt))
            if (a - 1 - w) in avail_k:
                cands.append(("E", a, a - 1 - w, cnt))
        for b, cnt in d_o.items():
            if cnt <= 0:
                continue
            if (b + 1 + w) in avail_x:
                cands.append(("O", b, b + 1 + w, cnt))
            if (b - w) in avail_x:
                cands.append(("O", b, b - w, cnt))

        if not cands:
            if not allow_1swap:
                return None
            fixed = False
            for idx in range(len(placed) - 1, -1, -1):
                ps, pa, pl, pw = placed[idx]
                if ps == "E":
                    if not (
                        (pa + w) in avail_k
                        or (pa - 1 - w) in avail_k
                        or d_e.get(pl - w, 0) > 0
                        or d_e.get(pl + 1 + w, 0) > 0
                    ):
                        continue
                    d_e[pa] = d_e.get(pa, 0) + 1
                    avail_k.add(pl)
                else:
                    if not (
                        (pa + 1 + w) in avail_x
                        or (pa - w) in avail_x
                        or d_o.get(pl - 1 - w, 0) > 0
                        or d_o.get(pl + w, 0) > 0
                    ):
                        continue
                    d_o[pa] = d_o.get(pa, 0) + 1
                    avail_x.add(pl)

                w_cands: list[tuple[str, int, int]] = []
                if ps == "E":
                    for kk in (pa + w, pa - 1 - w):
                        if kk in avail_k:
                            w_cands.append(("E", pa, kk))
                    for aa in (pl - w, pl + 1 + w):
                        if aa != pa and d_e.get(aa, 0) > 0:
                            w_cands.append(("E", aa, pl))
                else:
                    for xx in (pa + 1 + w, pa - w):
                        if xx in avail_x:
                            w_cands.append(("O", pa, xx))
                    for bb in (pl - 1 - w, pl + w):
                        if bb != pa and d_o.get(bb, 0) > 0:
                            w_cands.append(("O", bb, pl))

                for ws, wa, wl in w_cands:
                    if ws == "E":
                        d_e[wa] -= 1
                        avail_k.remove(wl)
                    else:
                        d_o[wa] -= 1
                        avail_x.remove(wl)
                    rep: tuple[str, int, int] | None = None
                    for aa, cc in d_e.items():
                        if cc <= 0:
                            continue
                        if aa + pw in avail_k:
                            rep = ("E", aa, aa + pw)
                            break
                        if aa - 1 - pw in avail_k:
                            rep = ("E", aa, aa - 1 - pw)
                            break
                    if rep is None and d_o:
                        for bb, cc in d_o.items():
                            if cc <= 0:
                                continue
                            if bb + 1 + pw in avail_x:
                                rep = ("O", bb, bb + 1 + pw)
                                break
                            if bb - pw in avail_x:
                                rep = ("O", bb, bb - pw)
                                break
                    if rep is not None:
                        rs, ra, rl = rep
                        if rs == "E":
                            d_e[ra] -= 1
                            avail_k.remove(rl)
                        else:
                            d_o[ra] -= 1
                            avail_x.remove(rl)
                        placed[idx] = (rs, ra, rl, pw)
                        placed.append((ws, wa, wl, w))
                        fixed = True
                        break
                    if ws == "E":
                        d_e[wa] += 1
                        avail_k.add(wl)
                    else:
                        d_o[wa] += 1
                        avail_x.add(wl)
                if fixed:
                    break
                if ps == "E":
                    d_e[pa] -= 1
                    avail_k.remove(pl)
                else:
                    d_o[pa] -= 1
                    avail_x.remove(pl)
            if not fixed:
                return None
            continue

        def score(item: tuple[str, int, int, int]) -> tuple[float, float, int, int]:
            side, anc, lbl, cnt = item
            dist = abs(anc - (mid_e if side == "E" else mid_o))
            if mode == "innermost":
                return (dist, float(-cnt), anc, lbl)
            if mode == "max_d":
                return (float(-cnt), dist, anc, lbl)
            if mode == "corona_pref":
                is_cor = 0.0 if (anc + lbl == o - 1) else 1.0
                return (is_cor, float(-cnt), int(dist * 2), lbl)
            return (float(anc), float(lbl), anc, lbl)

        side, anc, lbl, _ = min(cands, key=score)
        if side == "E":
            d_e[anc] -= 1
            if d_e[anc] == 0:
                del d_e[anc]
            avail_k.remove(lbl)
        else:
            d_o[anc] -= 1
            if d_o[anc] == 0:
                del d_o[anc]
            avail_x.remove(lbl)
        placed.append((side, anc, lbl, w))

    out_e: dict[int, list[int]] = {}
    out_o: dict[int, list[int]] = {}
    for side, anc, lbl, _ in placed:
        if side == "E":
            out_e.setdefault(anc, []).append(lbl)
        else:
            out_o.setdefault(anc, []).append(lbl)
    return out_e, out_o


def _solve_corona_defect_small(
    o: int,
    p_even: list[int],
    p_odd: list[int],
    x_even: list[int],
    x_odd: list[int],
) -> tuple[list[int], list[int]] | None:
    """Closed-form small-defect (`<= 3` per parity) corona alignment without `itertools`."""
    if len(p_even) != len(x_even) or len(p_odd) != len(x_odd):
        return None
    if len(p_even) > 3 or len(p_odd) > 3:
        return None
    k = len(p_even) + len(p_odd)
    if k == 0:
        return [], []
    target = Counter(abs(2 * o - 1 - 4 * p) for p in p_even + p_odd)
    for pe in _small_perms(p_even):
        for po in _small_perms(p_odd):
            got: Counter[int] = Counter()
            for p, x in zip(pe, x_even):
                got[abs(2 * o - 1 - 2 * (p + x))] += 1
            for p, x in zip(po, x_odd):
                got[abs(2 * o - 1 - 2 * (p + x))] += 1
            if got == target:
                return list(pe), list(po)
    return None


# ---------------------------------------------------------------------------
# 4. Exact certificate verifier matching `DoubledForest.doubled_forest_graceful`
# ---------------------------------------------------------------------------


def _verify_doubled_forest_cert(
    tag: str,
    tk: CanonKey,
    edges: list[LabeledEdge],
    f: dict[int, int],
    c_verts: list[int],
    c_edges: list[LabeledEdge],
    g: dict[int, int],
) -> Plan | None:
    """Check `DoubledForest.doubled_forest_graceful` hypotheses and canonical tree match."""
    n = len(edges)
    e = n // 2 + 1
    o = (n + 1) // 2
    if len(c_verts) != e or len(c_edges) != e - 1:
        return None
    if set(g.get(v, -1) for v in c_verts) != set(range(e)):
        return None
    if {abs(g[u] - g[v]) for u, v in c_edges} != set(range(1, e)):
        return None
    if len(f) != n + 1:
        return None
    vals = [f.get(v, -1) for v in range(n + 1)]
    if {x for x in vals if x >= 0 and x % 2 == 0} != {2 * x for x in range(e)}:
        return None
    if {y for y in vals if y >= 0 and y % 2 == 1} != {2 * k + 1 for k in range(o)}:
        return None

    same_by_diff: dict[int, tuple[int, int]] = {}
    even_diffs: set[int] = set()
    odd_diffs: set[int] = set()
    labeled_edges: list[LabeledEdge] = []
    for u, v in edges:
        fu, fv = int(f[u]), int(f[v])
        d = abs(fu - fv)
        if (fu % 2) == (fv % 2):
            even_diffs.add(d)
            same_by_diff[d] = (fu, fv) if fu < fv else (fv, fu)
        else:
            odd_diffs.add(d)
        labeled_edges.append((fu, fv))
    if even_diffs != {2 * d for d in range(1, e)}:
        return None
    if odd_diffs != {2 * w + 1 for w in range(o)}:
        return None
    for u_c, v_c in c_edges:
        xu, xv = (g[u_c], g[v_c]) if g[u_c] < g[v_c] else (g[v_c], g[u_c])
        lo, hi = same_by_diff[2 * (xv - xu)]
        if lo % 2 == 0:
            if (lo, hi) != (2 * xu, 2 * xv):
                return None
        else:
            cs = hi + 2 * xu
            if cs % 2 != 1 or 2 * xv > cs:
                return None

    chk = kc.adj_to_canon_d6_center(n, labeled_edges)
    if chk is None or chk[0] != tk:
        return None
    return (tag, n, chk[1], tuple(labeled_edges))


# ---------------------------------------------------------------------------
# 5. Tree structural decomposition & contree submode solvers
# ---------------------------------------------------------------------------


def _build_tree_info(key: CanonKey) -> dict:
    r, bs = key
    edges = kc.build_canonical_edges(r, bs)
    n = len(edges)
    nv = n + 1
    adj: list[list[int]] = [[] for _ in range(nv)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    depth = [-1] * nv
    parent = [-1] * nv
    depth[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if depth[v] == -1:
                depth[v] = depth[u] + 1
                parent[v] = u
                q.append(v)
    return {
        "edges": edges,
        "n": n,
        "nv": nv,
        "adj": adj,
        "depth": depth,
        "parent": parent,
        "leaves": [v for v in range(nv) if len(adj[v]) == 1],
    }


def _max_matching_tree(
    nv: int, edges: list[LabeledEdge], prefer_l1_match_c: int | None = None
) -> tuple[list[LabeledEdge], list[int]]:
    adj = [set() for _ in range(nv)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    matched = [False] * nv
    m_edges: list[LabeledEdge] = []
    if prefer_l1_match_c is not None and prefer_l1_match_c in adj[0]:
        a = prefer_l1_match_c
        matched[0] = matched[a] = True
        m_edges.append((0, a))
        for x in (0, a):
            for y in list(adj[x]):
                adj[y].discard(x)
            adj[x].clear()
    alive = [not matched[v] for v in range(nv)]
    leaves = deque(sorted(v for v in range(nv) if alive[v] and len(adj[v]) == 1))
    while leaves:
        v = leaves.popleft()
        if not alive[v]:
            continue
        alive[v] = False
        if not adj[v]:
            continue
        u = min(adj[v])
        adj[u].remove(v)
        if not matched[v] and not matched[u]:
            matched[v] = matched[u] = True
            m_edges.append((u, v))
        if alive[u] and len(adj[u]) == 1:
            leaves.append(u)
    unm = [v for v in range(nv) if not matched[v]]
    return m_edges, unm


def _label_c_variants(
    c_verts: list[int], c_edges: list[LabeledEdge], max_variants: int
) -> list[dict[int, int]]:
    gs = generate_diam4_variants(c_verts, c_edges, max_variants=max_variants)
    if gs:
        return gs
    e = len(c_verts)
    adj = {v: [] for v in c_verts}
    for u, v in c_edges:
        adj[u].append(v)
        adj[v].append(u)
    rem = _peel_tree_centers(c_verts, adj)
    if len(rem) != 2:
        return []
    c1, c2 = rem[0], rem[1]

    def collect(root: int, forbid: int):
        rn: list[int] = []
        sn: list[tuple[int, list[int]]] = []
        for u in sorted(adj[root]):
            if u == forbid:
                continue
            ch = sorted(w for w in adj[u] if w != root)
            if any(len(adj[w]) > 1 for w in ch):
                return None
            if not ch:
                rn.append(u)
            else:
                sn.append((u, ch))
        return rn, sn

    s1 = collect(c1, c2)
    s2 = collect(c2, c1)
    if s1 is None or s2 is None:
        return []
    r1n, st1n = s1
    r2n, st2n = s2
    ss = [len(ch) for _, ch in st1n]
    ts = [len(ch) for _, ch in st2n]

    def unpack5(res: tuple) -> dict[int, int]:
        c1l, c1ls, s_out, c2l, c2ls, t_out = res
        lbl = {c1: c1l, c2: c2l}
        for nd, vl in zip(r1n, c1ls):
            lbl[nd] = vl
        for nd, vl in zip(r2n, c2ls):
            lbl[nd] = vl
        for (vn, ch), (vv, lvs) in zip(st1n, s_out):
            lbl[vn] = vv
            for ln, lv in zip(ch, lvs):
                lbl[ln] = lv
        for (vn, ch), (vv, lvs) in zip(st2n, t_out):
            lbl[vn] = vv
            for ln, lv in zip(ch, lvs):
                lbl[ln] = lv
        return lbl

    out: list[dict[int, int]] = []
    seen: set[tuple[int, ...]] = set()

    def add5(res: tuple | None) -> None:
        if res is None or len(out) >= max_variants:
            return
        lbl = unpack5(res)
        k1 = tuple(lbl[v] for v in c_verts)
        if k1 not in seen:
            seen.add(k1)
            out.append(lbl)
        if len(out) < max_variants:
            lbl2 = {v: (e - 1) - l for v, l in lbl.items()}
            k2 = tuple(lbl2[v] for v in c_verts)
            if k2 not in seen:
                seen.add(k2)
                out.append(lbl2)

    for ti in sorted(range(len(ts)), key=lambda i: (-ts[i], i))[:4]:
        add5(label_diam5_with_c2_star_leaves_at_0(len(r1n), ss, len(r2n), ts, ti))
    for si in sorted(range(len(ss)), key=lambda i: (-ss[i], i))[:4]:
        r_sw = label_diam5_with_c2_star_leaves_at_0(len(r2n), ts, len(r1n), ss, si)
        if r_sw is not None:
            add5(_diam5_swap(r_sw))
    add5(label_diam5_closed(len(r1n), ss, len(r2n), ts))
    return out


def _label_subtree_d4_or_d5(keep_verts: list[int], edges: list[LabeledEdge]) -> dict[int, int] | None:
    kset = set(keep_verts)
    sub_e = [(u, v) for u, v in edges if u in kset and v in kset]
    g = label_general_diam4_tree(keep_verts, sub_e)
    if g is not None:
        return g
    gs5 = _label_c_variants(keep_verts, sub_e, max_variants=2)
    return gs5[0] if gs5 else None


def _build_bh_decomposition(
    info: dict,
    m_edges: list[LabeledEdge],
    u_free_leaves: list[int],
    flip_root_parity: bool = False,
) -> dict | None:
    n = info["n"]
    nv = info["nv"]
    e = n // 2 + 1
    o = (n + 1) // 2
    free_set = set(u_free_leaves)
    if len(u_free_leaves) != o - len(m_edges):
        return None

    in_m_edge: set[LabeledEdge] = set()
    partner: dict[int, int] = {}
    for u, v in m_edges:
        in_m_edge.add((u, v))
        in_m_edge.add((v, u))
        partner[u] = v
        partner[v] = u

    core_v = [v for v in range(nv) if v not in free_set]
    core_set = set(core_v)
    p = {core_v[0]: 1 if flip_root_parity else 0}
    q = deque([core_v[0]])
    while q:
        u = q.popleft()
        for v in info["adj"][u]:
            if v in core_set and v not in p:
                p[v] = 1 - p[u] if (u, v) in in_m_edge else p[u]
                q.append(v)
    if len(p) != len(core_v):
        return None
    for v in u_free_leaves:
        par = info["adj"][v][0]
        if par not in p:
            return None
        p[v] = 1 - p[par]
    if sum(1 for v in range(nv) if p[v] == 0) != e:
        return None

    cid: dict[int, int] = {}
    next_c = 0
    c_even_v: dict[int, int] = {}
    c_odd_v: dict[int, int] = {}
    for u, v in m_edges:
        if p[u] == 1:
            u, v = v, u
        cid[u] = next_c
        cid[v] = next_c
        c_even_v[next_c] = u
        c_odd_v[next_c] = v
        next_c += 1
    u_in_c = [v for v in core_v if v not in partner]
    for v in u_in_c:
        cid[v] = next_c
        if p[v] == 0:
            c_even_v[next_c] = v
        else:
            c_odd_v[next_c] = v
        next_c += 1

    c_edges: list[LabeledEdge] = []
    seen_ce: set[LabeledEdge] = set()
    for u, v in info["edges"]:
        if u in free_set or v in free_set or (u, v) in in_m_edge:
            continue
        cu, cv = cid[u], cid[v]
        if cu > cv:
            cu, cv = cv, cu
        if (cu, cv) not in seen_ce:
            seen_ce.add((cu, cv))
            c_edges.append((cu, cv))
    if len(c_edges) != e - 1:
        return None

    has_same_edge = [False] * nv
    for u, v in info["edges"]:
        if p[u] == p[v]:
            has_same_edge[u] = True
            has_same_edge[v] = True
    free_parents = {info["adj"][v][0] for v in u_free_leaves}
    locked = [False] * nv
    for v in core_v:
        if v not in partner or has_same_edge[v] or v in free_parents:
            locked[v] = True
    for u, v in m_edges:
        if not locked[u] and not locked[v]:
            locked[u] = True

    return {
        "e": e,
        "o": o,
        "p": p,
        "M": m_edges,
        "free_leaves": u_free_leaves,
        "cid": cid,
        "c_even_v": c_even_v,
        "c_odd_v": c_odd_v,
        "c_edges": c_edges,
        "u_in_C": u_in_c,
        "locked": locked,
    }


def _apply_bh_g(
    info: dict,
    dec: dict,
    g: dict[int, int],
    *,
    unlock: bool = False,
    c_shifts: list[int] | None = None,
    greedy_modes: tuple[str, ...] = ("corona_pref", "innermost"),
    allow_1swap: bool = False,
) -> dict[int, int] | None:
    e, o = dec["e"], dec["o"]
    p = dec["p"]
    c_even_v = dec["c_even_v"]
    c_odd_v = dec["c_odd_v"]
    locked = dec["locked"]
    cid = dec["cid"]

    if c_shifts is None:
        c_shifts = [2 * o - 1]
        if e > o:
            c_shifts.append(2 * o + 1)

    for cs in c_shifts:
        if cs % 2 == 0:
            continue
        if not unlock:
            if cs != 2 * o - 1:
                continue
            ok = True
            p_even: list[int] = []
            p_odd: list[int] = []
            f: dict[int, int] = {}
            for ci in range(e):
                gv = g[ci]
                has_e = ci in c_even_v
                has_o = ci in c_odd_v
                if has_e:
                    f[c_even_v[ci]] = 2 * gv
                if has_o:
                    ol = cs - 2 * gv
                    if ol < 1 or ol > 2 * o - 1:
                        ok = False
                        break
                    f[c_odd_v[ci]] = ol
                if has_e and not has_o and gv != o:
                    p_even.append(gv)
                elif has_o and not has_e:
                    p_odd.append(gv)
            if not ok:
                continue
            free_odd_nodes: list[int] = []
            x_even: list[int] = []
            free_even_nodes: list[int] = []
            x_odd: list[int] = []
            for lv in dec["free_leaves"]:
                gp = g[cid[info["adj"][lv][0]]]
                if p[lv] == 1:
                    free_odd_nodes.append(lv)
                    x_even.append(gp)
                else:
                    free_even_nodes.append(lv)
                    x_odd.append(gp)
            sol = _solve_corona_defect_small(o, p_even, p_odd, x_even, x_odd)
            if sol is not None:
                for lv, pv in zip(free_odd_nodes, sol[0]):
                    f[lv] = cs - 2 * pv
                for lv, pv in zip(free_even_nodes, sol[1]):
                    f[lv] = 2 * pv
                return f
            continue

        ok = True
        f = {}
        used_x: set[int] = set()
        used_k: set[int] = set()
        used_w: set[int] = set()
        free_odd_by_a: dict[int, list[int]] = {}
        free_even_by_b: dict[int, list[int]] = {}
        for ci in range(e):
            gv = g[ci]
            uv = c_even_v.get(ci)
            vv = c_odd_v.get(ci)
            u_lock = (uv is not None) and locked[uv]
            v_lock = (vv is not None) and locked[vv]
            if u_lock:
                if gv < 0 or gv >= e or gv in used_x:
                    ok = False
                    break
                used_x.add(gv)
                f[uv] = 2 * gv  # type: ignore[index]
            if v_lock:
                ol = cs - 2 * gv
                if ol < 1 or ol > 2 * o - 1:
                    ok = False
                    break
                k = (ol - 1) // 2
                if k in used_k:
                    ok = False
                    break
                used_k.add(k)
                f[vv] = ol  # type: ignore[index]
            if u_lock and v_lock:
                w = odd_weight_idx(gv, (cs - 2 * gv - 1) // 2)
                if w < 0 or w >= o or w in used_w:
                    ok = False
                    break
                used_w.add(w)
            elif u_lock and vv is not None:
                free_odd_by_a.setdefault(gv, []).append(vv)
            elif v_lock and uv is not None:
                b = (cs - 2 * gv - 1) // 2
                free_even_by_b.setdefault(b, []).append(uv)
        if not ok:
            continue
        for lv in dec["free_leaves"]:
            par = info["adj"][lv][0]
            if p[lv] == 1:
                free_odd_by_a.setdefault(f[par] // 2, []).append(lv)
            else:
                free_even_by_b.setdefault((f[par] - 1) // 2, []).append(lv)

        d_e = {a: len(vs) for a, vs in free_odd_by_a.items()}
        d_o = {b: len(vs) for b, vs in free_even_by_b.items()}
        avail_k = set(range(o)) - used_k
        avail_x = set(range(e)) - used_x
        avail_w = set(range(o)) - used_w

        for mode in greedy_modes:
            res = solve_odd_completion_greedy(
                e,
                o,
                d_e,
                avail_k,
                avail_w,
                d_odd_in=d_o,
                avail_x_in=avail_x,
                mode=mode,
                allow_1swap=allow_1swap,
            )
            if res is not None:
                for a, ks in res[0].items():
                    for lv, k in zip(free_odd_by_a[a], ks):
                        f[lv] = 2 * k + 1
                for b, xs in res[1].items():
                    for lv, x in zip(free_even_by_b[b], xs):
                        f[lv] = 2 * x
                return f
    return None


def _try_bh_contree(tk: CanonKey, info: dict) -> Plan | None:
    """Submode `bh_contree`: exact PM (`unm=0`), exact near-PM (`unm=1`), and small-defect corona."""
    m0, unm0 = _max_matching_tree(info["nv"], info["edges"])
    edges = info["edges"]
    if len(unm0) == 0:
        dec = _build_bh_decomposition(info, m0, [])
        if dec is not None:
            c_verts = list(range(dec["e"]))
            g = _label_subtree_d4_or_d5(c_verts, dec["c_edges"])
            if g is not None:
                f = _apply_bh_g(info, dec, g, unlock=False)
                if f is not None:
                    hit = _verify_doubled_forest_cert("bh_contree", tk, edges, f, c_verts, dec["c_edges"], g)
                    if hit is not None:
                        return hit
    elif len(unm0) == 1:
        cands_m = [(m0, unm0)]
        for a in info["adj"][0]:
            ma, unma = _max_matching_tree(info["nv"], edges, prefer_l1_match_c=a)
            if len(unma) == 1:
                cands_m.append((ma, unma))
        for m_cur, unm_cur in cands_m:
            for flip in (False, True):
                dec = _build_bh_decomposition(info, m_cur, [], flip_root_parity=flip)
                if dec is None:
                    continue
                c_verts = list(range(dec["e"]))
                g = label_general_diam4_tree(c_verts, dec["c_edges"], zero_vertex=dec["cid"][unm_cur[0]])
                if g is None:
                    continue
                gc = {ci: (dec["e"] - 1) - l for ci, l in g.items()}
                f = _apply_bh_g(info, dec, gc, unlock=False)
                if f is not None:
                    hit = _verify_doubled_forest_cert("bh_contree", tk, edges, f, c_verts, dec["c_edges"], gc)
                    if hit is not None:
                        return hit

    if 1 <= len(unm0) <= 5:
        o = (info["n"] + 1) // 2
        cands_m2 = [(m0, unm0)]
        for a in info["adj"][0]:
            ma, unma = _max_matching_tree(info["nv"], edges, prefer_l1_match_c=a)
            if len(unma) == len(unm0):
                cands_m2.append((ma, unma))
        seen_dec: set[tuple] = set()
        for m_cur, unm_cur in cands_m2[:4]:
            need_free = o - len(m_cur)
            unm_leaves = [v for v in unm_cur if len(info["adj"][v]) == 1]
            if need_free < 0 or need_free > 4 or len(unm_leaves) < need_free:
                continue
            for fl in _choose_exact_k_up_to_4(unm_leaves, need_free):
                for flip in (False, True):
                    dec = _build_bh_decomposition(info, m_cur, list(fl), flip_root_parity=flip)
                    if dec is None:
                        continue
                    dkey = (fl, flip, tuple(sorted(dec["u_in_C"])))
                    if dkey in seen_dec:
                        continue
                    seen_dec.add(dkey)
                    c_verts = list(range(dec["e"]))
                    gs = generate_diam4_variants(c_verts, dec["c_edges"], max_variants=12)
                    if info["n"] % 2 == 0:
                        for zv in dec["u_in_C"]:
                            if dec["p"][zv] == 0:
                                gz = label_general_diam4_tree(c_verts, dec["c_edges"], zero_vertex=dec["cid"][zv])
                                if gz is not None:
                                    gs.append({ci: (dec["e"] - 1) - l for ci, l in gz.items()})
                    for g in gs:
                        f = _apply_bh_g(info, dec, g, unlock=False)
                        if f is not None:
                            hit = _verify_doubled_forest_cert(
                                "bh_contree", tk, edges, f, c_verts, dec["c_edges"], g
                            )
                            if hit is not None:
                                return hit
    return None


def _choose_2a_leaf_strip(info: dict, strategy: str) -> tuple[list[int], list[int]] | None:
    n = info["n"]
    nv = info["nv"]
    o = (n + 1) // 2
    depth = info["depth"]
    leaves = info["leaves"]
    parent = info["parent"]
    if len(leaves) < o:
        return None
    l3 = [v for v in leaves if depth[v] == 3]
    l2 = [v for v in leaves if depth[v] == 2]
    l1 = [v for v in leaves if depth[v] == 1]

    def l1_anc(v: int) -> int:
        while depth[v] > 1:
            v = parent[v]
        return v

    p_deg = Counter(parent[v] for v in leaves)
    if strategy == "l3_first_then_l2_l1":
        if len(l3) <= o:
            l2_s = sorted(l2, key=lambda v: (-p_deg[parent[v]], parent[v], v))
            stripped = (l3 + l2_s + l1)[:o]
        else:
            excess = len(l3) - o
            by_w: dict[int, list[int]] = {}
            for v in l3:
                by_w.setdefault(parent[v], []).append(v)
            big_ws = sorted([w for w, vs in by_w.items() if len(vs) >= excess], key=lambda w: len(by_w[w]))
            if big_ws:
                keep_l3 = set(by_w[big_ws[0]][:excess])
            else:
                by_b: dict[int, list[int]] = {}
                for v in l3:
                    by_b.setdefault(l1_anc(v), []).append(v)
                big_bs = sorted([b for b, vs in by_b.items() if len(vs) >= excess], key=lambda b: len(by_b[b]))
                if not big_bs:
                    return None
                b_vs = sorted(by_b[big_bs[0]], key=lambda v: (-len(by_w[parent[v]]), parent[v], v))
                keep_l3 = set(b_vs[:excess])
            stripped = [v for v in l3 if v not in keep_l3]
    elif strategy == "l3_then_l1_then_l2":
        if len(l3) > o:
            return None
        stripped = (l3 + l1 + sorted(l2, key=lambda v: (-p_deg[parent[v]], parent[v], v)))[:o]
    elif strategy == "l3_then_l2_spread_then_l1":
        if len(l3) > o:
            return None
        by_p: dict[int, list[int]] = {}
        for v in l2:
            by_p.setdefault(parent[v], []).append(v)
        l2_rr: list[int] = []
        rem = {p: list(by_p[p]) for p in sorted(by_p.keys(), key=lambda p: len(by_p[p]))}
        while rem:
            for p_k in list(rem.keys()):
                l2_rr.append(rem[p_k].pop())
                if not rem[p_k]:
                    del rem[p_k]
        stripped = (l3 + l2_rr + l1)[:o]
    elif strategy == "l3_then_l1_one_then_l2_spread":
        if len(l3) > o:
            return None
        pool = list(l3)
        if l1:
            pool.append(l1[0])
        by_p = {}
        for v in l2:
            by_p.setdefault(parent[v], []).append(v)
        rem = {p: list(by_p[p]) for p in sorted(by_p.keys(), key=lambda p: len(by_p[p]))}
        while rem:
            for p_k in list(rem.keys()):
                pool.append(rem[p_k].pop())
                if not rem[p_k]:
                    del rem[p_k]
        pool.extend(l1[1:])
        stripped = pool[:o]
    elif strategy == "l3_then_l1_l2_shallow_first":
        if len(l3) > o:
            return None
        adj = info["adj"]

        def is_shallow(p_node: int) -> bool:
            return all(len(adj[x]) == 1 for x in adj[p_node] if x != 0)

        l2_sh = [v for v in l2 if is_shallow(parent[v])]
        l2_arm = [v for v in l2 if not is_shallow(parent[v])]
        stripped = (l3 + l1[:1] + l2_sh + l2_arm + l1[1:])[:o]
    else:
        return None

    if len(stripped) != o:
        return None
    s_set = set(stripped)
    keep = [v for v in range(nv) if v not in s_set]
    return keep, stripped


def _try_2a_modes(tk: CanonKey, info: dict, *, fast_core: bool = False) -> Plan | None:
    """Submodes `peel_corona` (closed-form `PeelCorona`) and `even_copy` (`q = 0` odd completion)."""
    n = info["n"]
    e = n // 2 + 1
    o = (n + 1) // 2
    edges = info["edges"]
    parent = info["parent"]
    all_strategies = (
        "l3_first_then_l2_l1",
        "l3_then_l1_then_l2",
        "l3_then_l2_spread_then_l1",
        "l3_then_l1_one_then_l2_spread",
        "l3_then_l1_l2_shallow_first",
    )
    strategies = all_strategies[:2] if fast_core else all_strategies
    max_vars = 8 if fast_core else 16
    prepared: list[tuple[list[int], list[int], list[LabeledEdge], list[dict[int, int]]]] = []
    for st in strategies:
        sp = _choose_2a_leaf_strip(info, st)
        if sp is None:
            continue
        keep, stripped = sp
        kset = set(keep)
        sub_e = [(u, v) for u, v in edges if u in kset and v in kset]
        anc = Counter(parent[v] for v in stripped)
        gs = generate_diam4_variants(keep, sub_e, max_variants=max_vars)
        if not gs:
            g5 = _label_subtree_d4_or_d5(keep, edges)
            if g5 is not None:
                gs = [g5, {v: (e - 1) - l for v, l in g5.items()}]
        opt_gs = [optimize_sibling_leaf_labels(keep, sub_e, g, anc, o) for g in gs]
        prepared.append((keep, stripped, sub_e, opt_gs))

    # Pass A: closed-form PeelCorona (`peel_corona_graceful`)
    for keep, stripped, sub_e, opt_gs in prepared:
        for go in opt_gs:
            leaves_by_a: dict[int, list[int]] = {}
            d = [0] * e
            for v in stripped:
                a = go[parent[v]]
                leaves_by_a.setdefault(a, []).append(v)
                d[a] += 1
            if not check_2a_necessary(e, o, d):
                continue
            assign = solve_peel_corona(e, o, d)
            if assign is not None:
                f = {v: 2 * go[v] for v in keep}
                for a, ks in assign.items():
                    for v, k in zip(leaves_by_a[a], ks):
                        f[v] = 2 * k + 1
                hit = _verify_doubled_forest_cert("peel_corona", tk, edges, f, keep, sub_e, go)
                if hit is not None:
                    return hit

    # Pass B: non-backtracking descending-w / 1-swap odd completion (`even_copy`)
    greedy_modes = ("innermost", "corona_pref") if fast_core else ("innermost", "corona_pref", "max_d")
    for keep, stripped, sub_e, opt_gs in prepared:
        for go in opt_gs:
            leaves_by_a = {}
            d = [0] * e
            for v in stripped:
                a = go[parent[v]]
                leaves_by_a.setdefault(a, []).append(v)
                d[a] += 1
            if not check_2a_necessary(e, o, d):
                continue
            d_e = {a: c for a, c in enumerate(d) if c > 0}
            avail_k = set(range(o))
            avail_w = set(range(o))
            for mode in greedy_modes:
                res = solve_odd_completion_greedy(e, o, d_e, avail_k, avail_w, mode=mode, allow_1swap=True)
                if res is not None:
                    f = {v: 2 * go[v] for v in keep}
                    for a, ks in res[0].items():
                        for v, k in zip(leaves_by_a[a], ks):
                            f[v] = 2 * k + 1
                    hit = _verify_doubled_forest_cert("even_copy", tk, edges, f, keep, sub_e, go)
                    if hit is not None:
                        return hit
    return None


def _extract_branches_struct(info: dict) -> tuple[list[int], list[dict]]:
    adj = info["adj"]
    r_leaves: list[int] = []
    bs: list[dict] = []
    for u in sorted(adj[0]):
        ch = sorted(w for w in adj[u] if w != 0)
        if not ch:
            r_leaves.append(u)
            continue
        p_leaves: list[int] = []
        w_stars: list[tuple[int, list[int]]] = []
        for w in ch:
            zs = sorted(z for z in adj[w] if z != u)
            if not zs:
                p_leaves.append(w)
            else:
                w_stars.append((w, zs))
        w_stars.sort(key=lambda it: (-len(it[1]), it[0]))
        bs.append(
            {
                "root": u,
                "p_leaves": p_leaves,
                "w_stars": w_stars,
                "M": len(w_stars),
                "L": len(p_leaves) + sum(len(zs) for _, zs in w_stars),
            }
        )
    return r_leaves, bs


def _solve_superpos_for_flip(
    tk: CanonKey,
    info: dict,
    r_leaves: list[int],
    bs: list[dict],
    flip_indices: list[int],
    *,
    max_g_variants: int = 10,
    max_c_shifts: int = 7,
    keep_mode: str = "l1_l2_first",
) -> Plan | None:
    n = info["n"]
    e = n // 2 + 1
    o = (n + 1) // 2
    fset = set(flip_indices)
    s_flip = [bs[i] for i in flip_indices]
    s_keep = [bs[i] for i in range(len(bs)) if i not in fset]
    q = len(s_flip)

    m_flip = sum(b["M"] for b in s_flip)
    l_flip = sum(b["L"] for b in s_flip)
    if l_flip < m_flip or (l_flip - m_flip) % 2 != 0:
        return None
    k_flip = (l_flip - m_flip) // 2
    b_0 = l_flip - k_flip

    m_keep = sum(b["M"] for b in s_keep)
    l_keep = len(r_leaves) + sum(b["L"] for b in s_keep)
    k_keep = e - b_0 - (1 + len(s_keep) + m_keep)
    if not (0 <= k_keep <= l_keep):
        return None

    s_flip_ord = sorted(
        s_flip, key=lambda b: (-(b["L"] - len(b["p_leaves"])), -b["L"], b["root"])
    )
    kept_flip_p: dict[int, list[int]] = {b["root"]: [] for b in s_flip_ord}
    kept_flip_z: dict[int, list[int]] = {}
    free_even_by_v: dict[int, list[int]] = {}
    rem_kf = k_flip

    if q > 0:
        for b in s_flip_ord:
            take = min(rem_kf, len(b["p_leaves"]))
            kept_flip_p[b["root"]] = b["p_leaves"][:take]
            if take < len(b["p_leaves"]):
                free_even_by_v.setdefault(b["root"], []).extend(b["p_leaves"][take:])
            rem_kf -= take
        for b in s_flip_ord:
            for w, zs in b["w_stars"]:
                if keep_mode == "leave_one_free" and rem_kf > 0 and len(zs) >= 2:
                    take = min(rem_kf, len(zs) - 1)
                else:
                    take = min(rem_kf, len(zs))
                kept_flip_z[w] = zs[:take]
                if take < len(zs):
                    free_even_by_v.setdefault(w, []).extend(zs[take:])
                rem_kf -= take
        if rem_kf > 0:
            for b in s_flip_ord:
                for w, _ in b["w_stars"]:
                    if rem_kf == 0:
                        break
                    avail = free_even_by_v.get(w, [])
                    if avail:
                        take = min(rem_kf, len(avail))
                        kept_flip_z[w].extend(avail[:take])
                        if take == len(avail):
                            del free_even_by_v[w]
                        else:
                            free_even_by_v[w] = avail[take:]
                        rem_kf -= take

    kept_r: list[int] = []
    kept_keep_p: dict[int, list[int]] = {b["root"]: [] for b in s_keep}
    kept_keep_z: dict[int, list[int]] = {}
    free_odd_by_v: dict[int, list[int]] = {}
    rem_kk = k_keep

    if keep_mode == "l1_l2_first":
        take_r = min(rem_kk, len(r_leaves))
        kept_r = r_leaves[:take_r]
        if take_r < len(r_leaves):
            free_odd_by_v.setdefault(0, []).extend(r_leaves[take_r:])
        rem_kk -= take_r
        for b in s_keep:
            take = min(rem_kk, len(b["p_leaves"]))
            kept_keep_p[b["root"]] = b["p_leaves"][:take]
            if take < len(b["p_leaves"]):
                free_odd_by_v.setdefault(b["root"], []).extend(b["p_leaves"][take:])
            rem_kk -= take
    else:
        for b in s_keep:
            take = min(rem_kk, len(b["p_leaves"]))
            kept_keep_p[b["root"]] = b["p_leaves"][:take]
            if take < len(b["p_leaves"]):
                free_odd_by_v.setdefault(b["root"], []).extend(b["p_leaves"][take:])
            rem_kk -= take
        take_r = min(rem_kk, len(r_leaves))
        kept_r = r_leaves[:take_r]
        if take_r < len(r_leaves):
            free_odd_by_v.setdefault(0, []).extend(r_leaves[take_r:])
        rem_kk -= take_r

    s_keep_ord = sorted(s_keep, key=lambda b: (-(b["L"] - len(b["p_leaves"])), b["root"]))
    if rem_kk > 0:
        best_w: tuple[int, int] | None = None
        for b in s_keep:
            for w, zs in b["w_stars"]:
                if len(zs) >= rem_kk + 1 and (best_w is None or len(zs) < best_w[0]):
                    best_w = (len(zs), w)
        if best_w is None:
            for b in s_keep:
                for w, zs in b["w_stars"]:
                    if len(zs) >= rem_kk and (best_w is None or len(zs) < best_w[0]):
                        best_w = (len(zs), w)
        for b in s_keep_ord:
            for w, zs in b["w_stars"]:
                if best_w is not None and w == best_w[1]:
                    take = rem_kk
                elif best_w is not None:
                    take = 0
                else:
                    take = min(rem_kk, len(zs))
                kept_keep_z[w] = zs[:take]
                if take < len(zs):
                    free_odd_by_v.setdefault(w, []).extend(zs[take:])
                rem_kk -= take
    else:
        for b in s_keep_ord:
            for w, zs in b["w_stars"]:
                kept_keep_z[w] = []
                free_odd_by_v.setdefault(w, []).extend(zs)

    by_root = {b["root"]: b for b in s_keep}
    host_pool = (
        [0]
        + sorted(
            [b["root"] for b in s_keep],
            key=lambda rt: (
                sum(len(kept_keep_z.get(w, [])) for w, _ in by_root[rt]["w_stars"]),
                rt,
            ),
        )
        + kept_r
    )
    if len(host_pool) < q:
        return None
    hosts = host_pool[:q]

    t0_verts = [0] + list(kept_r)
    t0_edges = [(0, lv) for lv in kept_r]
    for b in s_keep:
        rt = b["root"]
        t0_verts.append(rt)
        t0_edges.append((0, rt))
        for lv in kept_keep_p[rt]:
            t0_verts.append(lv)
            t0_edges.append((rt, lv))
        for w, _ in b["w_stars"]:
            t0_verts.append(w)
            t0_edges.append((rt, w))
            for z in kept_keep_z.get(w, []):
                t0_verts.append(z)
                t0_edges.append((w, z))

    cid: dict[int, int] = {}
    nxt = 0
    for v in t0_verts:
        cid[v] = nxt
        nxt += 1
    c_edges = [(cid[u], cid[v]) for u, v in t0_edges]

    t1_roots: list[int] = []
    t1_nonroots: list[int] = []
    for j, b in enumerate(s_flip_ord):
        rt = b["root"]
        cid[rt] = cid[hosts[j]]
        t1_roots.append(rt)
        for lv in kept_flip_p[rt]:
            cid[lv] = nxt
            nxt += 1
            t1_nonroots.append(lv)
            c_edges.append((cid[rt], cid[lv]))
        for w, _ in b["w_stars"]:
            cid[w] = nxt
            nxt += 1
            t1_nonroots.append(w)
            c_edges.append((cid[rt], cid[w]))
            for z in kept_flip_z.get(w, []):
                cid[z] = nxt
                nxt += 1
                t1_nonroots.append(z)
                c_edges.append((cid[w], cid[z]))

    if nxt != e or len(c_edges) != e - 1:
        return None

    anc_cnt: dict[int, int] = {}
    for v, ls in free_odd_by_v.items():
        anc_cnt[cid[v]] = anc_cnt.get(cid[v], 0) + len(ls)
    for v, ls in free_even_by_v.items():
        anc_cnt[cid[v]] = anc_cnt.get(cid[v], 0) + len(ls)

    c_verts = list(range(e))
    gs = _label_c_variants(c_verts, c_edges, max_variants=max_g_variants)
    if not gs:
        return None

    t1_all = t1_roots + t1_nonroots
    base_cs = 2 * o - 1
    c_shifts = [base_cs]
    step = 2
    while len(c_shifts) < max_c_shifts and step <= 4 * o:
        if base_cs + step <= 4 * o - 3:
            c_shifts.append(base_cs + step)
        if len(c_shifts) < max_c_shifts and base_cs - step >= 1:
            c_shifts.append(base_cs - step)
        step += 2

    edges = info["edges"]
    for g_raw in gs:
        g = optimize_sibling_leaf_labels(c_verts, c_edges, g_raw, anc_cnt, o)
        g_list = [g]
        if max_g_variants > 2 and g != g_raw:
            g_list.append(g_raw)
        for gg in g_list:
            if t1_all:
                g_min = min(gg[cid[v]] for v in t1_all)
                g_max = max(gg[cid[v]] for v in t1_all)
                cs_lo = 1 + 2 * g_max
                cs_hi = 2 * o - 1 + 2 * g_min
                if cs_lo > cs_hi:
                    cs_iter: list[int] = []
                else:
                    cs_iter = [cs for cs in c_shifts if cs_lo <= cs <= cs_hi]
                    for extra_cs in (cs_lo, cs_hi, cs_lo + 2, cs_hi - 2):
                        if cs_lo <= extra_cs <= cs_hi and extra_cs % 2 == 1 and extra_cs not in cs_iter:
                            cs_iter.append(extra_cs)
            else:
                cs_iter = [base_cs]

            for cs in cs_iter:
                gc = gg[cid[0]]
                used_w: set[int] = set()
                ok = True
                for rt in t1_roots:
                    ol = cs - 2 * gg[cid[rt]]
                    w = odd_weight_idx(gc, (ol - 1) // 2)
                    if w < 0 or w >= o or w in used_w:
                        ok = False
                        break
                    used_w.add(w)
                if not ok:
                    continue
                used_x = {gg[cid[v]] for v in t0_verts}
                used_k = {(cs - 2 * gg[cid[v]] - 1) // 2 for v in t1_all}
                avail_x = set(range(e)) - used_x
                avail_k = set(range(o)) - used_k
                avail_w = set(range(o)) - used_w

                d_e: dict[int, int] = {}
                odd_by_a: dict[int, list[int]] = {}
                for v, ls in free_odd_by_v.items():
                    a = gg[cid[v]]
                    d_e[a] = d_e.get(a, 0) + len(ls)
                    odd_by_a.setdefault(a, []).extend(ls)
                d_o: dict[int, int] = {}
                even_by_b: dict[int, list[int]] = {}
                for v, ls in free_even_by_v.items():
                    b = (cs - 2 * gg[cid[v]] - 1) // 2
                    d_o[b] = d_o.get(b, 0) + len(ls)
                    even_by_b.setdefault(b, []).extend(ls)

                for mode in ("innermost", "corona_pref", "max_d"):
                    res = solve_odd_completion_greedy(
                        e,
                        o,
                        d_e,
                        avail_k,
                        avail_w,
                        d_odd_in=d_o,
                        avail_x_in=avail_x,
                        mode=mode,
                        allow_1swap=True,
                    )
                    if res is not None:
                        out_e, out_o = res
                        f = {v: 2 * gg[cid[v]] for v in t0_verts}
                        for v in t1_all:
                            f[v] = cs - 2 * gg[cid[v]]
                        for a, ks in out_e.items():
                            for lv, k in zip(odd_by_a[a], ks):
                                f[lv] = 2 * k + 1
                        for b, xs in out_o.items():
                            for lv, x in zip(even_by_b[b], xs):
                                f[lv] = 2 * x
                        hit = _verify_doubled_forest_cert("superpos", tk, edges, f, c_verts, c_edges, gg)
                        if hit is not None:
                            return hit

            if q == 1 and max_c_shifts > 1:
                g_min = min(gg[cid[v]] for v in t1_all)
                g_max = max(gg[cid[v]] for v in t1_all)
                gc = gg[cid[0]]
                rt = t1_roots[0]
                for t_sh in range(-g_min, o - g_max):
                    k_rt = gg[cid[rt]] + t_sh
                    w = odd_weight_idx(gc, k_rt)
                    if not (0 <= w < o):
                        continue
                    used_x = {gg[cid[v]] for v in t0_verts}
                    used_k = {gg[cid[v]] + t_sh for v in t1_all}
                    avail_x = set(range(e)) - used_x
                    avail_k = set(range(o)) - used_k
                    avail_w = set(range(o)) - {w}
                    d_e = {}
                    odd_by_a = {}
                    for v, ls in free_odd_by_v.items():
                        a = gg[cid[v]]
                        d_e[a] = d_e.get(a, 0) + len(ls)
                        odd_by_a.setdefault(a, []).extend(ls)
                    d_o = {}
                    even_by_b = {}
                    for v, ls in free_even_by_v.items():
                        b = gg[cid[v]] + t_sh
                        d_o[b] = d_o.get(b, 0) + len(ls)
                        even_by_b.setdefault(b, []).extend(ls)
                    for mode in ("innermost", "max_d"):
                        res = solve_odd_completion_greedy(
                            e,
                            o,
                            d_e,
                            avail_k,
                            avail_w,
                            d_odd_in=d_o,
                            avail_x_in=avail_x,
                            mode=mode,
                            allow_1swap=True,
                        )
                        if res is not None:
                            out_e, out_o = res
                            f = {v: 2 * gg[cid[v]] for v in t0_verts}
                            for v in t1_all:
                                f[v] = 2 * (gg[cid[v]] + t_sh) + 1
                            for a, ks in out_e.items():
                                for lv, k in zip(odd_by_a[a], ks):
                                    f[lv] = 2 * k + 1
                            for b, xs in out_o.items():
                                for lv, x in zip(even_by_b[b], xs):
                                    f[lv] = 2 * x
                            hit = _verify_doubled_forest_cert(
                                "superpos", tk, edges, f, c_verts, c_edges, gg
                            )
                            if hit is not None:
                                return hit
    return None


def _pick_balanced_bh_decomps(
    info: dict, m_edges: list[LabeledEdge], unm: list[int], c_matched_arm: int | None
) -> list[dict]:
    n = info["n"]
    e = n // 2 + 1
    o = (n + 1) // 2
    need_free = o - len(m_edges)
    if need_free < 0:
        return []
    unm_leaves = [v for v in unm if len(info["adj"][v]) == 1]
    if len(unm_leaves) < need_free:
        return []
    all_ul = set(unm_leaves)
    in_m = {(u, v) for u, v in m_edges} | {(v, u) for u, v in m_edges}

    def l1_anc(v: int) -> int:
        x = v
        while info["depth"][x] > 1:
            x = info["parent"][x]
        return x

    out: list[dict] = []
    for flip in (False, True):
        p = {0: 1 if flip else 0}
        q = deque([0])
        while q:
            u = q.popleft()
            for v in info["adj"][u]:
                if v not in all_ul and v not in p:
                    p[v] = 1 - p[u] if (u, v) in in_m else p[u]
                    q.append(v)
        if len(p) != info["nv"] - len(unm_leaves):
            continue
        v0_base = sum(1 for val in p.values() if val == 0)
        ul0 = [v for v in unm_leaves if p[info["adj"][v][0]] == 0]
        ul1 = [v for v in unm_leaves if p[info["adj"][v][0]] == 1]
        diff = e - v0_base - len(ul0)
        if (need_free + diff) % 2 != 0:
            continue
        f1 = (need_free + diff) // 2
        f0 = need_free - f1
        if not (0 <= f0 <= len(ul0) and 0 <= f1 <= len(ul1)):
            continue

        def prio_keep_arm(v: int) -> tuple[int, int, int, int, int]:
            is_in_arm = 1 if (c_matched_arm is not None and l1_anc(v) == c_matched_arm) else 0
            d3_out = (
                0
                if (info["depth"][v] == 3 and not is_in_arm)
                else (1 if info["depth"][v] == 2 else 2)
            )
            return (d3_out, is_in_arm, -info["depth"][v], info["parent"][v], v)

        fl = sorted(ul0, key=prio_keep_arm)[:f0] + sorted(ul1, key=prio_keep_arm)[:f1]
        dec = _build_bh_decomposition(info, m_edges, fl, flip_root_parity=flip)
        if dec is not None:
            out.append(dec)
    return out


def _try_superpos(tk: CanonKey, info: dict, *, fast_core: bool = False) -> Plan | None:
    """Submode `superpos`: multi-arm doubled-forest superposition + unlocked BH superposition."""
    n = info["n"]
    e = n // 2 + 1
    o = (n + 1) // 2
    r_leaves, bs = _extract_branches_struct(info)
    nb = len(bs)
    m_tot = sum(b["M"] for b in bs)
    l_tot = len(r_leaves) + sum(b["L"] for b in bs)
    seen_sig: set[tuple] = set()
    cands: list[tuple[int, int, int, int, list[int]]] = []

    max_q = min(nb - 1, 2 if fast_core else (4 if nb <= 10 else 3))
    for comb in _choose_indices_up_to_4(nb, max_q):
        q = len(comb)
        if q == 0:
            continue
        sig = tuple(
            sorted(
                (len(bs[i]["p_leaves"]), tuple(len(zs) for _, zs in bs[i]["w_stars"]))
                for i in comb
            )
        )
        if sig in seen_sig:
            continue
        seen_sig.add(sig)
        m_f = sum(bs[i]["M"] for i in comb)
        l_f = sum(bs[i]["L"] for i in comb)
        if l_f < m_f or (l_f - m_f) % 2 != 0:
            continue
        k_f = (l_f - m_f) // 2
        b_0 = l_f - k_f
        k_k = e - b_0 - (1 + (nb - q) + (m_tot - m_f))
        if not (0 <= k_k <= l_tot - l_f):
            continue
        fset = set(comb)
        p_keep = len(r_leaves) + sum(len(bs[i]["p_leaves"]) for i in range(nb) if i not in fset)
        ex_k = max(0, k_k - p_keep)
        p_flip = sum(len(bs[i]["p_leaves"]) for i in comb)
        max_l3_f = max(bs[i]["L"] - len(bs[i]["p_leaves"]) for i in comb)
        ex_f = max(0, k_f - p_flip - max_l3_f)
        cands.append((ex_f, ex_k, q, abs(b_0 - (o - b_0 - q)), list(comb)))

    cands.sort()
    cap = 5 if fast_core else 12
    keep_modes = ("l1_l2_first",) if fast_core else ("l1_l2_first", "l2_p_first", "leave_one_free")
    max_gv = 6 if fast_core else 10
    max_cs = 5 if fast_core else 7
    for _, _, _, _, fl in cands[:cap]:
        for km in keep_modes:
            hit = _solve_superpos_for_flip(
                tk, info, r_leaves, bs, fl, max_g_variants=max_gv, max_c_shifts=max_cs, keep_mode=km
            )
            if hit is not None:
                return hit
    if fast_core:
        return None

    # Matching-induced unlocked BH superposition (still verified by `_verify_doubled_forest_cert`)
    m0, unm0 = _max_matching_tree(info["nv"], info["edges"])
    c_arm0 = None
    for u, v in m0:
        if u == 0 and len(info["adj"][v]) > 1:
            c_arm0 = v
        elif v == 0 and len(info["adj"][u]) > 1:
            c_arm0 = u
    cands_m = [(m0, unm0, c_arm0)]
    seen_msig: set[tuple] = set()
    for a in info["adj"][0]:
        msig = (len(info["adj"][a]), tuple(sorted(len(info["adj"][w]) for w in info["adj"][a] if w != 0)))
        if msig in seen_msig:
            continue
        seen_msig.add(msig)
        ma, unma = _max_matching_tree(info["nv"], info["edges"], prefer_l1_match_c=a)
        cands_m.append((ma, unma, a if len(info["adj"][a]) > 1 else None))
        if len(cands_m) >= 5:
            break

    edges = info["edges"]
    for m_cur, unm_cur, c_arm in cands_m:
        for dec in _pick_balanced_bh_decomps(info, m_cur, unm_cur, c_arm):
            c_verts = list(range(dec["e"]))
            anc: dict[int, int] = {}
            for lv in dec["free_leaves"]:
                par = info["adj"][lv][0]
                anc[dec["cid"][par]] = anc.get(dec["cid"][par], 0) + 1
            for u, v in dec["M"]:
                if dec["locked"][u] and not dec["locked"][v]:
                    anc[dec["cid"][u]] = anc.get(dec["cid"][u], 0) + 1
                elif dec["locked"][v] and not dec["locked"][u]:
                    anc[dec["cid"][v]] = anc.get(dec["cid"][v], 0) + 1
            gs = _label_c_variants(c_verts, dec["c_edges"], max_variants=8)
            shifts = [2 * dec["o"] - 1, 2 * dec["o"] + 1, 2 * dec["o"] - 3]
            for g in gs:
                go = optimize_sibling_leaf_labels(c_verts, dec["c_edges"], g, anc, dec["o"])
                f = _apply_bh_g(
                    info,
                    dec,
                    go,
                    unlock=True,
                    c_shifts=shifts,
                    greedy_modes=("corona_pref", "innermost", "max_d"),
                    allow_1swap=True,
                )
                if f is not None:
                    hit = _verify_doubled_forest_cert(
                        "superpos", tk, edges, f, c_verts, dec["c_edges"], go
                    )
                    if hit is not None:
                        return hit
    return None


# ---------------------------------------------------------------------------
# 6. Public entrypoints (`select_core`, `select`, `build`, `construct_graceful_labeling`)
# ---------------------------------------------------------------------------


def select_core(tk: CanonKey) -> Plan | None:
    """Fast non-backtracking DoubledForest core query for 1-step KCutClosure."""
    if not kc.is_diam6_key(tk):
        return None
    info = _build_tree_info(tk)
    hit = _try_bh_contree(tk, info)
    if hit is not None:
        return hit
    hit = _try_2a_modes(tk, info, fast_core=True)
    if hit is not None:
        return hit
    return _try_superpos(tk, info, fast_core=True)


@lru_cache(maxsize=256)
def select(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    tk = kc.canon_key(r, bs)
    if not kc.is_diam6_key(tk):
        return None
    info = _build_tree_info(tk)

    hit = _try_bh_contree(tk, info)
    if hit is not None:
        return hit

    hit = _try_2a_modes(tk, info)
    if hit is not None:
        return hit

    return _try_superpos(tk, info)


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
        raise ValueError(f"Outside DoubledForest scope: {bs!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))
