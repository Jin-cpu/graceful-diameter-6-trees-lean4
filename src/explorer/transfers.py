"""Graceful transfer algebra, caterpillar alpha-labelings, and transfer-orbit analysis.

Implements:
1. General `LabeledTree` structure with O(n) validation and canonical tree isomorphism key.
2. Exact Caterpillar alpha-labeling constructor for any spine leaf-count vector.
3. Type-1 Reflection Transfers:
   - Given (T, f), vertices u != v, and subset S subseteq N(u) not intersecting the u-v path:
     replacing edges {ux : x in S} with {vx : x in S} preserves graceful labeling iff
     f(S) is invariant under reflection x |-> f(u) + f(v) - x.
   - Supports BOTH leaf-only transfers (Hrnciar-Haviar first type) AND general subtree
     transfers (moving entire Level-2 stars or depth-2/3 subtrees!).
4. Type-2 Simultaneous Opposite-Shift Transfers:
   - Move S1 from u1 -> v1 and S2 from u2 -> v2 simultaneously so that lost and gained
     edge-difference multisets match exactly.
5. Reverse-transfer reduction / orbit explorer:
   - Tests whether a graceful tree (T, f) can be reduced to a caterpillar or diameter-<=5
     tree via Type-1 transfers, and explores forward Type-1 orbits from caterpillars.
"""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass
from typing import Iterable, Optional

from diam6 import ExplicitTree, TreeSig, build_tree, canonicalize_tree


@dataclass
class LabeledTree:
    """Arbitrary labeled tree on vertices 0..n with labels f[v] in {0..n}."""
    n: int  # number of edges; vertices are 0..n
    adj: list[set[int]]
    labels: list[int]  # f[v]

    def copy(self) -> LabeledTree:
        return LabeledTree(self.n, [set(s) for s in self.adj], list(self.labels))

    def edges(self) -> list[tuple[int, int]]:
        res = []
        for u in range(self.n + 1):
            for v in self.adj[u]:
                if u < v:
                    res.append((u, v))
        return res

    def is_tree(self) -> bool:
        m = sum(len(s) for s in self.adj) // 2
        if m != self.n:
            return False
        seen = [False] * (self.n + 1)
        q = deque([0])
        seen[0] = True
        cnt = 0
        while q:
            u = q.popleft()
            cnt += 1
            for v in self.adj[u]:
                if not seen[v]:
                    seen[v] = True
                    q.append(v)
        return cnt == self.n + 1

    def is_graceful(self) -> bool:
        if not self.is_tree():
            return False
        if set(self.labels) != set(range(self.n + 1)):
            return False
        diffs = {abs(self.labels[u] - self.labels[v]) for u, v in self.edges()}
        return len(diffs) == self.n and diffs == set(range(1, self.n + 1))

    def diameter_and_centers(self) -> tuple[int, list[int]]:
        """Return (diameter, list of 1 or 2 center vertices)."""
        def bfs(start: int) -> tuple[int, list[int], list[int]]:
            dist = [-1] * (self.n + 1)
            par = [-1] * (self.n + 1)
            dist[start] = 0
            q = deque([start])
            far = start
            while q:
                u = q.popleft()
                far = u
                for v in self.adj[u]:
                    if dist[v] == -1:
                        dist[v] = dist[u] + 1
                        par[v] = u
                        q.append(v)
            return far, dist, par

        a, _, _ = bfs(0)
        b, dist, par = bfs(a)
        diam = dist[b]
        path = []
        cur = b
        while cur != -1:
            path.append(cur)
            cur = par[cur]
        mid = len(path) // 2
        if len(path) % 2 == 1:
            return diam, [path[mid]]
        return diam, [path[mid - 1], path[mid]]

    def is_caterpillar(self) -> bool:
        """A tree is a caterpillar iff removing all leaves leaves a path (or empty)."""
        deg = [len(s) for s in self.adj]
        non_leaves = [v for v in range(self.n + 1) if deg[v] >= 2]
        if len(non_leaves) <= 2:
            return True
        nl_set = set(non_leaves)
        for v in non_leaves:
            int_deg = sum(1 for nb in self.adj[v] if nb in nl_set)
            if int_deg > 2:
                return False
        return True

    def to_diam6_sig(self) -> Optional[TreeSig]:
        """If diameter == 6, return its canonical TreeSig; else None."""
        diam, centers = self.diameter_and_centers()
        if diam != 6 or len(centers) != 1:
            return None
        c = centers[0]
        branches = []
        for u in self.adj[c]:
            counts = []
            for w in self.adj[u]:
                if w == c:
                    continue
                l3 = len(self.adj[w]) - 1
                counts.append(l3)
            branches.append(tuple(sorted(counts)))
        return tuple(sorted(branches))

    def canonical_unrooted_key(self) -> tuple:
        """AHU canonical hash of the unrooted tree structure (ignoring labels)."""
        _, centers = self.diameter_and_centers()

        def rooted_code(v: int, p: int) -> tuple:
            kids = [rooted_code(nb, v) for nb in self.adj[v] if nb != p]
            kids.sort()
            return tuple(kids)

        codes = [rooted_code(c, -1) for c in centers]
        codes.sort()
        return tuple(codes)

    def path_neighbor_toward(self, u: int, v: int) -> int:
        """Return the unique neighbor of u lying on the path from u to v."""
        par = [-1] * (self.n + 1)
        q = deque([v])
        par[v] = v
        while q:
            cur = q.popleft()
            if cur == u:
                return par[u]
            for nb in self.adj[cur]:
                if par[nb] == -1:
                    par[nb] = cur
                    q.append(nb)
        raise ValueError("Graph is not connected")


def from_explicit(tree: ExplicitTree, labels: list[int]) -> LabeledTree:
    adj = [set(nbs) for nbs in tree.adj]
    return LabeledTree(tree.n_edges, adj, list(labels))


def build_caterpillar_alpha(leaf_counts: list[int]) -> LabeledTree:
    """Build a caterpillar with spine vertices v_0 - v_1 - ... - v_{k-1} where v_i
    has `leaf_counts[i]` pendant leaves, equipped with the standard alpha-labeling:
      v_0 = 0 (low), v_1 = n - l_0 (high), v_2 = l_1 + 1 (low), ...
    Wait: for k=1 (star), leaf_counts=[n] gives center 0 and leaves 1..n.
    """
    k = len(leaf_counts)
    assert k >= 1
    n = (k - 1) + sum(leaf_counts)
    adj: list[set[int]] = [set() for _ in range(n + 1)]
    labels = [-1] * (n + 1)

    # Vertices 0..k-1 are spine; k..n are leaves.
    for i in range(k - 1):
        adj[i].add(i + 1)
        adj[i + 1].add(i)

    low = 0
    high = n
    next_leaf = k

    for i in range(k):
        if i % 2 == 0:
            # Spine vertex i gets `low`
            labels[i] = low
            low += 1
            # Its leaves take the top `leaf_counts[i]` values from `high` downward
            for _ in range(leaf_counts[i]):
                lv = next_leaf
                next_leaf += 1
                adj[i].add(lv)
                adj[lv].add(i)
                labels[lv] = high
                high -= 1
        else:
            # Spine vertex i gets `high`
            labels[i] = high
            high -= 1
            # Its leaves take the bottom `leaf_counts[i]` values from `low` upward
            for _ in range(leaf_counts[i]):
                lv = next_leaf
                next_leaf += 1
                adj[i].add(lv)
                adj[lv].add(i)
                labels[lv] = low
                low += 1

    lt = LabeledTree(n, adj, labels)
    assert lt.is_graceful(), f"Caterpillar alpha bug for {leaf_counts}"
    return lt


@dataclass(frozen=True)
class Type1Move:
    u: int
    v: int
    moved: tuple[int, ...]  # vertices transferred from u to v
    leaf_only: bool
    is_interval: bool


def enumerate_type1_moves(
    lt: LabeledTree,
    leaf_only: bool = False,
    minimal_pairs_only: bool = True,
) -> list[Type1Move]:
    """Enumerate valid Type-1 reflection transfers (u -> v, S) on labeled tree `lt`.

    Recall our exact theorem: moving S subseteq N(u) (avoiding the u->v path edge)
    preserves graceful labeling iff f(S) is invariant under x |-> f(u) + f(v) - x.

    Therefore, for fixed (u, v), valid S are precisely non-empty unions of
    reflection-symmetric orbits (singletons {x} with 2*f(x) == f(u)+f(v), and
    pairs {x, y} with f(x)+f(y) == f(u)+f(v)) among eligible neighbors of u!

    If `minimal_pairs_only=True`, returns:
      - every atomic orbit (size 1 or 2), AND
      - every maximal contiguous-label interval among eligible neighbors (classic H&H Type-1).
    """
    n = lt.n
    f = lt.labels
    # Map label -> vertex for fast lookup
    val_to_vert = [0] * (n + 1)
    for v, fv in enumerate(f):
        val_to_vert[fv] = v

    moves: list[Type1Move] = []
    seen_sig: set[tuple[int, int, tuple[int, ...]]] = set()

    for u in range(n + 1):
        nbs_u = lt.adj[u]
        if len(nbs_u) <= 1:
            continue
        fu = f[u]
        # Precompute which component of T - u each vertex lies in!
        # Vertex x in nbs_u defines a branch; for v in that branch, x is forbidden.
        branch_of = [-1] * (n + 1)
        branch_of[u] = u
        for x in nbs_u:
            q = deque([x])
            branch_of[x] = x
            while q:
                cur = q.popleft()
                for nb in lt.adj[cur]:
                    if branch_of[nb] == -1:
                        branch_of[nb] = x
                        q.append(nb)

        for v in range(n + 1):
            if v == u:
                continue
            forb = branch_of[v]  # neighbor of u on path to v
            s_sum = fu + f[v]
            # Collect atomic reflection orbits among eligible neighbors of u.
            orbits: list[tuple[int, ...]] = []
            visited_x: set[int] = set()
            eligible_vals: dict[int, int] = {}
            for x in nbs_u:
                if x == forb:
                    continue
                if leaf_only and len(lt.adj[x]) != 1:
                    continue
                eligible_vals[f[x]] = x

            for fx, x in eligible_vals.items():
                if x in visited_x:
                    continue
                fy = s_sum - fx
                if fy == fx:
                    orbits.append((x,))
                    visited_x.add(x)
                elif fy in eligible_vals:
                    y = eligible_vals[fy]
                    orbits.append((min(x, y), max(x, y)))
                    visited_x.add(x)
                    visited_x.add(y)

            if not orbits:
                continue

            # Emit each atomic orbit
            for orb in orbits:
                is_leaf = all(len(lt.adj[x]) == 1 for x in orb)
                vals = sorted(f[x] for x in orb)
                is_int = (vals[-1] - vals[0] + 1 == len(vals))
                key = (u, v, orb)
                if key not in seen_sig:
                    seen_sig.add(key)
                    moves.append(Type1Move(u, v, orb, is_leaf, is_int))

            # Also emit symmetric contiguous intervals around s_sum / 2!
            # Center is (s_sum // 2, (s_sum + 1) // 2)
            lo = s_sum // 2
            hi = (s_sum + 1) // 2
            interval_verts: list[int] = []
            while lo in eligible_vals and hi in eligible_vals:
                if lo == hi:
                    interval_verts.append(eligible_vals[lo])
                else:
                    interval_verts.append(eligible_vals[lo])
                    interval_verts.append(eligible_vals[hi])
                tup = tuple(sorted(interval_verts))
                key = (u, v, tup)
                if key not in seen_sig:
                    seen_sig.add(key)
                    is_leaf = all(len(lt.adj[x]) == 1 for x in tup)
                    moves.append(Type1Move(u, v, tup, is_leaf, True))
                lo -= 1
                hi += 1

            # Also emit the union of all orbits if > 1 orbit
            if len(orbits) > 1:
                all_v = tuple(sorted(x for orb in orbits for x in orb))
                key = (u, v, all_v)
                if key not in seen_sig:
                    seen_sig.add(key)
                    is_leaf = all(len(lt.adj[x]) == 1 for x in all_v)
                    vals = sorted(f[x] for x in all_v)
                    is_int = (vals[-1] - vals[0] + 1 == len(vals))
                    moves.append(Type1Move(u, v, all_v, is_leaf, is_int))

    return moves


def apply_type1(lt: LabeledTree, move: Type1Move) -> LabeledTree:
    res = lt.copy()
    u, v = move.u, move.v
    for x in move.moved:
        res.adj[u].remove(x)
        res.adj[x].remove(u)
        res.adj[v].add(x)
        res.adj[x].add(v)
    return res


def enumerate_type2_pair_shifts(
    lt: LabeledTree,
    leaf_only: bool = True,
    max_step: int = 3,
) -> list[tuple[int, int, tuple[int, ...], int, int, tuple[int, ...]]]:
    """Enumerate simultaneous opposite-shift Type-2 moves:
      Move S1 from u1 -> v1 (edges decrease by d = f(v1) - f(u1) > 0, or vice versa)
      AND  S2 from u2 -> v2 (edges increase by d)
    so that the net lost edge label from S1 equals the net gained edge label from S2,
    and the net gained edge label from S1 equals the net lost edge label from S2!

    Specifically, for an arithmetic progression S1 of step d > 0 above max(f(u1), f(v1))
    moving u1 -> v1 where f(v1) = f(u1) + d:
      - loses edge label max(f(S1)) - f(u1)
      - gains edge label min(f(S1)) - f(v1)
    And similarly for progressions below min(f(u1), f(v1)).
    """
    n = lt.n
    f = lt.labels

    # Precompute branch_of[u][v] for tree legality
    def branch_map(u: int) -> list[int]:
        bm = [-1] * (n + 1)
        bm[u] = u
        for x in lt.adj[u]:
            q = deque([x])
            bm[x] = x
            while q:
                cur = q.popleft()
                for nb in lt.adj[cur]:
                    if bm[nb] == -1:
                        bm[nb] = x
                        q.append(nb)
        return bm

    bmaps = [branch_map(u) for u in range(n + 1)]

    # Index all single-swap net effects: (lost_diff, gained_diff) -> list[(u, v, S_tuple)]
    effects: dict[tuple[int, int], list[tuple[int, int, tuple[int, ...]]]] = {}

    for u in range(n + 1):
        if len(lt.adj[u]) <= 1:
            continue
        fu = f[u]
        for v in range(n + 1):
            if v == u:
                continue
            fv = f[v]
            d = abs(fv - fu)
            if d == 0 or d > max_step:
                continue
            forb = bmaps[u][v]
            elig: dict[int, int] = {}
            for x in lt.adj[u]:
                if x == forb:
                    continue
                if leaf_only and len(lt.adj[x]) != 1:
                    continue
                elig[f[x]] = x
            if not elig:
                continue

            # Find arithmetic progressions of step d completely > max(fu, fv) or < min(fu, fv)
            hi_bound = max(fu, fv)
            lo_bound = min(fu, fv)

            for side_vals in (
                sorted(val for val in elig if val > hi_bound),
                sorted(val for val in elig if val < lo_bound),
            ):
                val_set = set(side_vals)
                for start in side_vals:
                    chain = []
                    cur_val = start
                    while cur_val in val_set:
                        chain.append(elig[cur_val])
                        # Compute net lost/gained for chain = [start, ..., cur_val]
                        if start > hi_bound:
                            if fv > fu:
                                lost = cur_val - fu
                                gained = start - fv
                            else:
                                lost = start - fu
                                gained = cur_val - fv
                        else:
                            if fv > fu:
                                lost = fu - start
                                gained = fv - cur_val
                            else:
                                lost = fu - cur_val
                                gained = fv - start
                        if lost > 0 and gained > 0 and lost != gained:
                            effects.setdefault((lost, gained), []).append((u, v, tuple(sorted(chain))))
                        cur_val += d

    # Match (lost, gained) with complementary (gained, lost)!
    results = []
    for (lost, gained), list1 in effects.items():
        if lost >= gained:
            continue
        list2 = effects.get((gained, lost))
        if not list2:
            continue
        for u1, v1, s1 in list1:
            s1_set = set(s1)
            for u2, v2, s2 in list2:
                s2_set = set(s2)
                if s1_set & s2_set:
                    continue
                # Verify resulting graph is still a valid graceful tree
                tmp = lt.copy()
                ok = True
                for x in s1:
                    if x not in tmp.adj[u1]:
                        ok = False
                        break
                    tmp.adj[u1].remove(x)
                    tmp.adj[x].remove(u1)
                    tmp.adj[v1].add(x)
                    tmp.adj[x].add(v1)
                if not ok:
                    continue
                for x in s2:
                    if x not in tmp.adj[u2]:
                        ok = False
                        break
                    tmp.adj[u2].remove(x)
                    tmp.adj[x].remove(u2)
                    tmp.adj[v2].add(x)
                    tmp.adj[x].add(v2)
                if ok and tmp.is_graceful():
                    results.append((u1, v1, s1, u2, v2, s2))
    return results


def explore_caterpillar_type1_reachability(
    n_edges: int,
    leaf_only: bool = False,
    max_states_per_cat: int = 2000,
) -> tuple[set[TreeSig], dict[TreeSig, tuple[list[int], int]]]:
    """Start from all caterpillars of size n_edges (with standard alpha-labeling)
    and BFS under Type-1 transfers to see which diameter-6 trees are reached!

    Returns:
        reached_diam6: set of canonical TreeSigs of diameter 6 reached.
        witness: TreeSig -> (caterpillar leaf_counts, transfer_steps).
    """
    # Generate all caterpillar spine leaf-count vectors of size n_edges.
    # Spine length k >= 2 (k=1 is star, diam 2; k=2 is double star, diam 3).
    # For canonical caterpillars, leaf_counts[0] >= 1 and leaf_counts[-1] >= 1 (so spine has
    # only internal vertices, diameter = k + 1).
    cats: list[list[int]] = []

    def gen_cats(k: int, rem: int, cur: list[int]) -> None:
        idx = len(cur)
        if idx == k:
            if rem == 0:
                if cur <= cur[::-1]:  # break reversal symmetry
                    cats.append(list(cur))
            return
        min_l = 1 if (idx == 0 or idx == k - 1) else 0
        # Remaining ends need at least 1 if idx < k - 1
        reserve = 1 if idx < k - 1 else 0
        for l in range(min_l, rem - reserve + 1):
            cur.append(l)
            gen_cats(k, rem - l, cur)
            cur.pop()

    # Include caterpillars of diameter 3..n_edges (k=2..n_edges-1)
    for k in range(2, n_edges):
        rem_leaves = n_edges - (k - 1)
        if rem_leaves >= 2:
            gen_cats(k, rem_leaves, [])

    reached: set[TreeSig] = set()
    witness: dict[TreeSig, tuple[list[int], int]] = {}

    for lc in cats:
        start = build_caterpillar_alpha(lc)
        # BFS over labeled trees (keyed by edge-set frozenset since vertex labels stay fixed!)
        def edge_key(t: LabeledTree) -> frozenset[tuple[int, int]]:
            return frozenset(t.edges())

        seen = {edge_key(start)}
        q: deque[tuple[LabeledTree, int]] = deque([(start, 0)])
        while q and len(seen) < max_states_per_cat:
            cur, dist = q.popleft()
            sig = cur.to_diam6_sig()
            if sig is not None and sig not in reached:
                reached.add(sig)
                witness[sig] = (lc, dist)
            for mv in enumerate_type1_moves(cur, leaf_only=leaf_only):
                nxt = apply_type1(cur, mv)
                ek = edge_key(nxt)
                if ek not in seen:
                    seen.add(ek)
                    q.append((nxt, dist + 1))

    return reached, witness


if __name__ == "__main__":
    import time
    from diam6 import format_tree, generate_diameter6_trees

    print("=== Caterpillar -> Diameter-6 Type-1 Reachability ===")
    for n in range(6, 11):
        all_d6 = set(generate_diameter6_trees(n))
        t0 = time.perf_counter()
        r_leaf, _ = explore_caterpillar_type1_reachability(n, leaf_only=True, max_states_per_cat=1500)
        r_sub, wit = explore_caterpillar_type1_reachability(n, leaf_only=False, max_states_per_cat=1500)
        dt = time.perf_counter() - t0
        miss_leaf = sorted(all_d6 - r_leaf)
        miss_sub = sorted(all_d6 - r_sub)
        print(
            f"n={n:2d}: total={len(all_d6):3d} | leaf-T1={len(r_leaf):3d}/{len(all_d6):3d} "
            f"(miss={len(miss_leaf):2d}) | subtree-T1={len(r_sub):3d}/{len(all_d6):3d} "
            f"(miss={len(miss_sub):2d}) [{dt:.2f}s]"
        )
        if miss_sub:
            for s in miss_sub[:6]:
                print("   MISSED by subtree-T1:", format_tree(s))
        elif miss_leaf and len(miss_leaf) <= 5:
            for s in miss_leaf:
                print("   Needs subtree-T1 (missed by leaf-T1):", format_tree(s))
