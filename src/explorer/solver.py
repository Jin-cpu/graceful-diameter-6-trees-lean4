"""Fast exact graceful / alpha / near-alpha / center-constrained solver for diameter-6 trees.

Exploits the two-phase structure of trees:
  Phase 1: Label internal (non-leaf) vertices with isomorphism symmetry breaking
           and domain/edge-label bitmask pruning.
  Phase 2: Match remaining unused vertex labels and unused edge labels to leaf slots
           using MRV over both unused edge labels and unused vertex labels.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from typing import Optional

from diam6 import ExplicitTree, TreeSig, build_tree, verify_graceful


def _compute_internal_symmetry_groups(tree: ExplicitTree) -> list[tuple[int, int]]:
    """Return pairs (u, v) of isomorphic sibling internal vertices where we may
    enforce f(u) < f(v) (when neither vertex is fixed by user constraints).
    """
    # Compute canonical subtree signature for every vertex (height <= 3).
    sub_sig: list[tuple] = [()] * tree.n_vertices
    for d in (3, 2, 1, 0):
        for v in range(tree.n_vertices):
            if tree.depth[v] == d:
                sub_sig[v] = tuple(sorted(sub_sig[ch] for ch in tree.children[v]))

    pairs: list[tuple[int, int]] = []
    for p in range(tree.n_vertices):
        by_sig: dict[tuple, list[int]] = defaultdict(list)
        for ch in tree.children[p]:
            if tree.children[ch]:  # internal only
                by_sig[sub_sig[ch]].append(ch)
        for grp in by_sig.values():
            for i in range(len(grp) - 1):
                pairs.append((grp[i], grp[i + 1]))
    return pairs


def _solve_leaves(
    internal_verts: list[int],
    labels: list[int],
    leaf_quota: list[int],
    used_v_mask: int,
    used_e_mask: int,
    n: int,
    leaf_allowed_mask: list[int],
    leaf_nodes_by_parent: list[list[int]],
    node_budget: list[int],
) -> bool:
    """Phase 2: Assign leaf labels to match all unused vertex labels and unused edge labels.

    Uses dual MRV: picks the most constrained among all unused edge labels d and
    unused vertex labels x.
    """
    full_v = (1 << (n + 1)) - 1
    full_e = ((1 << n) - 1) << 1
    rem_v_mask = full_v ^ used_v_mask
    rem_e_mask = full_e ^ used_e_mask

    # Active parents that still have leaf slots to fill.
    active = [v for v in internal_verts if leaf_quota[v] > 0]
    assigned_leaves: dict[int, list[int]] = {v: [] for v in active}

    def backtrack(rv: int, re: int) -> bool:
        if re == 0:
            return rv == 0
        node_budget[0] -= 1
        if node_budget[0] <= 0:
            return False

        # Choose most constrained unused edge label d OR unused vertex label x.
        best_kind = 0  # 1 = edge, 2 = vertex
        best_cands: list[tuple[int, int, int]] | None = None
        best_cnt = 10**9

        # Scan unused edge labels (highest first breaks ties toward tightest constraints)
        e_bits = re
        while e_bits:
            # Take highest set bit first
            d = e_bits.bit_length() - 1
            e_bits ^= 1 << d
            cands: list[tuple[int, int, int]] = []
            for v in active:
                if leaf_quota[v] == 0:
                    continue
                fv = labels[v]
                amask = leaf_allowed_mask[v]
                x1 = fv - d
                if x1 >= 0 and (rv & (1 << x1)) and (amask & (1 << x1)):
                    cands.append((v, x1, d))
                x2 = fv + d
                if x2 <= n and (rv & (1 << x2)) and (amask & (1 << x2)):
                    cands.append((v, x2, d))
            cnt = len(cands)
            if cnt == 0:
                return False
            if cnt == 1:
                best_cands = cands
                best_cnt = 1
                break
            if cnt < best_cnt:
                best_cnt = cnt
                best_cands = cands

        if best_cnt > 1:
            # Also scan unused vertex labels x for even tighter MRV / dead-end detection.
            v_bits = rv
            while v_bits:
                lsb = v_bits & -v_bits
                x = lsb.bit_length() - 1
                v_bits ^= lsb
                cands_v: list[tuple[int, int, int]] = []
                bit_x = 1 << x
                for v in active:
                    if leaf_quota[v] == 0 or not (leaf_allowed_mask[v] & bit_x):
                        continue
                    d = abs(labels[v] - x)
                    if re & (1 << d):
                        cands_v.append((v, x, d))
                cnt = len(cands_v)
                if cnt == 0:
                    return False
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_cands = cands_v
                    if cnt == 1:
                        break

        assert best_cands is not None
        for v, x, d in best_cands:
            leaf_quota[v] -= 1
            assigned_leaves[v].append(x)
            if backtrack(rv ^ (1 << x), re ^ (1 << d)):
                return True
            assigned_leaves[v].pop()
            leaf_quota[v] += 1
        return False

    if not backtrack(rem_v_mask, rem_e_mask):
        return False

    for v, xs in assigned_leaves.items():
        xs.sort()
        for leaf_id, val in zip(leaf_nodes_by_parent[v], xs):
            labels[leaf_id] = val
    return True


@dataclass
class SolveResult:
    found: bool
    labels: Optional[list[int]] = None
    timed_out: bool = False
    nodes: int = 0


def find_graceful(
    tree: ExplicitTree,
    fixed: Optional[dict[int, int]] = None,
    alpha_orientation: Optional[int] = None,
    break_complement_symmetry: bool = True,
    max_nodes: int = 500_000,
) -> SolveResult:
    """Find a graceful labeling of `tree` matching optional constraints.

    Args:
        tree: ExplicitTree rooted at center 0.
        fixed: optional dict {vertex_id: required_label}.
        alpha_orientation:
            None -> general graceful labeling
            1    -> alpha-labeling with even vertices in {0..|A|-1}, odd in {|A|..n}
            0    -> alpha-labeling with odd vertices in {0..|B|-1}, even in {|B|..n}
        break_complement_symmetry: if True and fixed is None and alpha_orientation is None,
            enforces f(0) <= n // 2.
        max_nodes: search node limit (returns timed_out=True if exhausted).
    """
    n = tree.n_edges
    nv = tree.n_vertices
    fixed = dict(fixed) if fixed else {}

    # Identify internal vertices vs leaf vertices.
    internal_verts = [v for v in range(nv) if tree.children[v]]
    leaf_nodes_by_parent: list[list[int]] = [[] for _ in range(nv)]
    leaf_quota = [0] * nv
    for v in range(nv):
        if v != 0 and not tree.children[v]:
            p = tree.parent[v]
            leaf_nodes_by_parent[p].append(v)
            leaf_quota[p] += 1

    # Domain bitmask for every vertex.
    all_v_mask = (1 << (n + 1)) - 1
    dom = [all_v_mask] * nv

    if alpha_orientation is not None:
        a = len(tree.even_verts)
        b = len(tree.odd_verts)
        if alpha_orientation == 1:
            even_mask = (1 << a) - 1
            odd_mask = all_v_mask ^ even_mask
        else:
            odd_mask = (1 << b) - 1
            even_mask = all_v_mask ^ odd_mask
        for v in tree.even_verts:
            dom[v] &= even_mask
        for v in tree.odd_verts:
            dom[v] &= odd_mask

    for v, val in fixed.items():
        if not (0 <= val <= n):
            return SolveResult(False)
        dom[v] &= 1 << val
        if dom[v] == 0:
            return SolveResult(False)

    if break_complement_symmetry and not fixed and alpha_orientation is None:
        half_mask = (1 << (n // 2 + 1)) - 1
        dom[0] &= half_mask

    # Check if any leaf is explicitly fixed — handle cleanly by treating fixed leaves as internal.
    for v in fixed:
        if v != 0 and not tree.children[v]:
            p = tree.parent[v]
            leaf_nodes_by_parent[p].remove(v)
            leaf_quota[p] -= 1
            internal_verts.append(v)

    # Leaf allowed masks per parent (all non-fixed leaves of parent p share same parity).
    leaf_allowed_mask = [0] * nv
    for p in internal_verts:
        if leaf_nodes_by_parent[p]:
            leaf_allowed_mask[p] = dom[leaf_nodes_by_parent[p][0]]

    # Order internal vertices: center 0 first, then depth 1 (most leaves/children first),
    # then depth 2, then any fixed leaves.
    internal_set = set(internal_verts)
    internal_order = sorted(
        internal_verts,
        key=lambda v: (tree.depth[v], -len(tree.children[v]), v),
    )

    # Symmetry breaking constraints u < v for isomorphic internal siblings (only if neither is fixed).
    sym_pairs = _compute_internal_symmetry_groups(tree)
    order_pos = {v: i for i, v in enumerate(internal_order)}
    lower_bound_pred: dict[int, list[int]] = defaultdict(list)
    for u, v in sym_pairs:
        if u in internal_set and v in internal_set and u not in fixed and v not in fixed:
            if order_pos[u] < order_pos[v]:
                lower_bound_pred[v].append(u)
            else:
                lower_bound_pred[u].append(v)

    labels = [-1] * nv
    node_budget = [max_nodes]
    k_int = len(internal_order)
    # Precompute already-placed neighbors in internal_order.
    prev_neighbors: list[list[int]] = []
    placed_so_far: set[int] = set()
    for v in internal_order:
        prev_neighbors.append([nb for nb in tree.adj[v] if nb in placed_so_far])
        placed_so_far.add(v)

    # Precompute which internal vertices can still hold a leaf (for edge-n feasibility check).
    has_leaves = [leaf_quota[v] > 0 for v in range(nv)]
    adj_set = [set(nbs) for nbs in tree.adj]

    # Precompute remaining internal neighbors of each vertex v at each step idx:
    # rem_int_nbs[idx][v] = count of internal neighbors of v at positions >= idx.
    rem_int_nbs = [[0] * nv for _ in range(k_int + 1)]
    for i in range(k_int - 1, -1, -1):
        vi = internal_order[i]
        for v in range(nv):
            rem_int_nbs[i][v] = rem_int_nbs[i + 1][v] + (1 if vi in adj_set[v] else 0)

    def dfs_internal(idx: int, used_v: int, used_e: int, pos0: int, posn: int) -> bool:
        if node_budget[0] <= 0:
            return False
        # Exact edge-n adjacency pruning:
        # If 0 is placed at pos0 and n is not placed yet, pos0 must still have
        # an unassigned internal neighbor OR a leaf slot that can take n.
        if pos0 != -1 and posn == -1:
            can_leaf = has_leaves[pos0] and bool(leaf_allowed_mask[pos0] & (1 << n))
            if not can_leaf and rem_int_nbs[idx][pos0] == 0:
                return False
        if posn != -1 and pos0 == -1:
            can_leaf = has_leaves[posn] and bool(leaf_allowed_mask[posn] & 1)
            if not can_leaf and rem_int_nbs[idx][posn] == 0:
                return False

        if idx == k_int:
            # Fast edge-n check before entering Phase 2:
            if not (used_e & (1 << n)):
                if (pos0 == -1) == (posn == -1):
                    return False
                if pos0 != -1:
                    if not (has_leaves[pos0] and (leaf_allowed_mask[pos0] & (1 << n))):
                        return False
                else:
                    if not (has_leaves[posn] and (leaf_allowed_mask[posn] & 1)):
                        return False
            return _solve_leaves(
                internal_order,
                labels,
                leaf_quota,
                used_v,
                used_e,
                n,
                leaf_allowed_mask,
                leaf_nodes_by_parent,
                node_budget,
            )

        node_budget[0] -= 1
        v = internal_order[idx]
        avail = dom[v] & ~used_v

        # Exact edge-n domain restriction on v:
        # If pos0 is placed and v is NOT adjacent to pos0, v cannot take label n!
        if pos0 != -1 and posn == -1 and v not in adj_set[pos0]:
            avail &= ~(1 << n)
        if posn != -1 and pos0 == -1 and v not in adj_set[posn]:
            avail &= ~1
        # If pos0 is placed, has NO leaf slot for n, and v is its LAST unassigned internal neighbor,
        # then v MUST take label n!
        if pos0 != -1 and posn == -1 and v in adj_set[pos0]:
            if not (has_leaves[pos0] and (leaf_allowed_mask[pos0] & (1 << n))) and rem_int_nbs[idx][pos0] == 1:
                avail &= 1 << n
        if posn != -1 and pos0 == -1 and v in adj_set[posn]:
            if not (has_leaves[posn] and (leaf_allowed_mask[posn] & 1)) and rem_int_nbs[idx][posn] == 1:
                avail &= 1

        if avail == 0:
            return False

        # Apply symmetry lower bounds f(u) < f(v)
        lb = 0
        for u in lower_bound_pred[v]:
            if labels[u] + 1 > lb:
                lb = labels[u] + 1
        if lb > 0:
            avail &= ~((1 << lb) - 1)
            if avail == 0:
                return False

        p_nbs = prev_neighbors[idx]

        # Build candidate list from bitmask ordered by distance from middle (extremal first).
        cands = []
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            tmp ^= lsb
            cands.append(x)
        mid = n * 0.5
        cands.sort(key=lambda x: -abs(x - mid))

        for x in cands:
            new_e = used_e
            ok = True
            for nb in p_nbs:
                d = abs(x - labels[nb])
                bit = 1 << d
                if new_e & bit:
                    ok = False
                    break
                new_e |= bit
            if not ok:
                continue
            labels[v] = x
            npos0 = v if x == 0 else pos0
            nposn = v if x == n else posn
            if dfs_internal(idx + 1, used_v | (1 << x), new_e, npos0, nposn):
                return True
        labels[v] = -1
        return False

    found = dfs_internal(0, 0, 0, -1, -1)
    used_nodes = max_nodes - node_budget[0]
    if found:
        ok, msg = verify_graceful(tree, labels)
        assert ok, f"Internal solver bug: {msg}"
        return SolveResult(True, labels=list(labels), timed_out=False, nodes=used_nodes)
    return SolveResult(False, labels=None, timed_out=(node_budget[0] <= 0), nodes=used_nodes)


def find_alpha_labeling(tree: ExplicitTree, max_nodes: int = 300_000) -> SolveResult:
    """Check whether `tree` admits ANY alpha-labeling (either orientation)."""
    r1 = find_graceful(tree, alpha_orientation=1, max_nodes=max_nodes)
    if r1.found:
        return r1
    r0 = find_graceful(tree, alpha_orientation=0, max_nodes=max_nodes)
    return SolveResult(
        found=r0.found,
        labels=r0.labels,
        timed_out=r1.timed_out or r0.timed_out,
        nodes=r1.nodes + r0.nodes,
    )


def find_center_label_spectrum(
    tree: ExplicitTree,
    max_nodes_per_val: int = 100_000,
) -> dict[int, bool]:
    """For each k in 0..n//2 (up to complement symmetry), determine whether a graceful
    labeling exists with f(center) = k.
    """
    n = tree.n_edges
    res: dict[int, bool] = {}
    for k in range(n // 2 + 1):
        r = find_graceful(tree, fixed={0: k}, break_complement_symmetry=False, max_nodes=max_nodes_per_val)
        res[k] = r.found
    return res


if __name__ == "__main__":
    import time
    from diam6 import generate_diameter6_trees, format_tree

    t0 = time.perf_counter()
    for n in range(6, 12):
        total = 0
        ok_any = 0
        ok_c0 = 0
        ok_alpha = 0
        fail_c0 = []
        fail_alpha = []
        for sig in generate_diameter6_trees(n):
            total += 1
            tr = build_tree(sig)
            ra = find_alpha_labeling(tr)
            if ra.found:
                ok_alpha += 1
            else:
                fail_alpha.append(sig)
            r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False)
            if r0.found:
                ok_c0 += 1
                ok_any += 1
            else:
                fail_c0.append(sig)
                rg = find_graceful(tr)
                if rg.found:
                    ok_any += 1
        print(
            f"n={n:2d}: total={total:4d} | graceful={ok_any:4d} | "
            f"f(c)=0: {ok_c0:4d}/{total:4d} (fails={len(fail_c0)}) | "
            f"alpha: {ok_alpha:4d}/{total:4d} (fails={len(fail_alpha)})"
        )
        if fail_c0 and len(fail_c0) <= 5:
            for s in fail_c0:
                print("   NO f(c)=0:", format_tree(s))
        if fail_alpha and len(fail_alpha) <= 5:
            for s in fail_alpha:
                print("   NO alpha: ", format_tree(s))
    print(f"Elapsed: {time.perf_counter() - t0:.2f}s")
