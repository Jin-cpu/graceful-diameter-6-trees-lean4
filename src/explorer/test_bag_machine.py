"""Test the Single-Bag Contiguous-Interval Transfer Machine on diameter-6 trees
(including Open Gaps 1-4: even deg(c), even L1, mixed sibling L2 leaves, and lobsters).

Machine model:
- Start from K_{1,n}: center c=0, active holder u=0, contiguous interval bag [1, n].
- At each step, holder u with bag [L, R] picks ANY vertex v != u (either already fixed
  at depth 0, 1, or 2 outside [L, R], OR a new vertex v inside [L, R] at depth(u)+1 <= 2
  that stays outside [L', R']), and transfers a contiguous subinterval [L', R'] <= [L, R]
  with L' + R' == u + v from u to v!
- Notice:
  * If v is NEW (from [L, R]), its parent is u and depth(v) = depth(u) + 1.
  * If v is EXISTING (revisited), v keeps its existing parent/depth and receives a new
    batch of children/leaves (generalizing Superdock's backward pass without splitting
    the active bag!).
  * Leftover vertices [L, L'-1] U [R'+1, R] stay permanently attached to u (though any
    such vertex at depth <= 2 may later act as a recipient v!).
- Note: this is 100% pure Type-1 contiguous-interval leaf-only transfers!
"""

from __future__ import annotations

import time
from collections import Counter
from dataclasses import dataclass
from typing import Optional

from diam6 import Branch, TreeSig, build_tree, canonicalize_tree, format_tree, generate_diameter6_trees
from transfers import LabeledTree


@dataclass(frozen=True)
class BagStep:
    u: int
    v: int
    L_new: int
    R_new: int
    kept_left: int   # L_new - L
    kept_right: int  # R - R_new
    v_depth: int
    revisit: bool


def find_bag_construction(
    target_sig: TreeSig,
    allow_revisit: bool = True,
    allow_cross_layer: bool = True,
    max_nodes: int = 200_000,
) -> tuple[bool, list[BagStep] | None, LabeledTree | None]:
    """Goal-directed search: can `target_sig` be built from K_{1,n} by the
    Contiguous-Bag Transfer Machine (pure contiguous-interval Type-1 transfers)?

    Target constraints tracked incrementally:
    - Center 0 needs exact degree deg(c) = len(target_sig).
    - Each L1 vertex u in L_1 must eventually match one branch multiset from `target_sig`.
    - Each L2 vertex w under u must eventually have leaf count matching an element of u's branch.
    """
    target_sig = canonicalize_tree(target_sig)
    n = sum(1 + len(b) + sum(b) for b in target_sig)
    deg_c_target = len(target_sig)
    # Multisets of required branch sizes / L2 counts / L3 counts for tight pruning!
    # For each branch b, its L1 degree-down is len(b), and its L2 children have leaf counts b.
    branch_pool = Counter(target_sig)
    max_l1_deg = max(len(b) for b in target_sig)
    # Multiset of ALL positive L3 star sizes across the whole tree:
    all_l3_sizes = Counter(t for b in target_sig for t in b if t > 0)
    total_l2_leaves = sum(1 for b in target_sig for t in b if t == 0)
    total_l1_leaves = sum(1 for b in target_sig if len(b) == 0)
    max_l3 = max((t for b in target_sig for t in b), default=0)

    # State during DFS:
    # parent[x]: current parent of vertex x (starts 0 for 1..n, -1 for 0)
    # depth[x]: current depth of x (starts 1 for 1..n, 0 for 0)
    # children[x]: set of vertices currently attached to x OUTSIDE the active bag (permanent so far)
    # Plus active holder `u` currently holding bag `[L, R]` (all of [L, R] are children of u at depth(u)+1).
    parent = [0] * (n + 1)
    parent[0] = -1
    depth = [1] * (n + 1)
    depth[0] = 0
    # Track fixed children outside active bag
    fixed_kids: list[list[int]] = [[] for _ in range(n + 1)]
    visited_as_holder = [False] * (n + 1)
    visited_as_holder[0] = True

    steps: list[BagStep] = []
    budget = [max_nodes]
    path_states: set[tuple[int, int, int]] = {(0, 1, n)}
    max_steps = n + 4

    def check_goal(u: int, L: int, R: int) -> bool:
        """Check if committing [L, R] permanently to u yields exact `target_sig`."""
        # Build signature from fixed_kids + bag [L..R] on u!
        c_kids = list(fixed_kids[0]) + (list(range(L, R + 1)) if u == 0 else [])
        if len(c_kids) != deg_c_target:
            return False
        branches: list[Branch] = []
        for l1 in c_kids:
            l2_kids = list(fixed_kids[l1]) + (list(range(L, R + 1)) if u == l1 else [])
            counts = []
            for l2 in l2_kids:
                l3_kids = list(fixed_kids[l2]) + (list(range(L, R + 1)) if u == l2 else [])
                # Check no depth-4 vertices exist
                for l3 in l3_kids:
                    if fixed_kids[l3] or u == l3:
                        return False
                counts.append(len(l3_kids))
            branches.append(tuple(sorted(counts)))
        return tuple(sorted(branches)) == target_sig

    def build_lt(u: int, L: int, R: int) -> LabeledTree:
        adj: list[set[int]] = [set() for _ in range(n + 1)]
        for p in range(n + 1):
            for ch in fixed_kids[p]:
                adj[p].add(ch)
                adj[ch].add(p)
        for x in range(L, R + 1):
            adj[u].add(x)
            adj[x].add(u)
        lt = LabeledTree(n, adj, list(range(n + 1)))
        assert lt.is_graceful(), "Bag machine produced non-graceful tree!"
        assert lt.to_diam6_sig() == target_sig, "Bag machine signature mismatch!"
        return lt

    # Allowed leaf counts at L1 and L2 for fast pruning:
    allowed_l1_child_counts = {len(b) for b in target_sig}
    max_l1_children = max(allowed_l1_child_counts)
    allowed_l2_leaf_counts = {t for b in target_sig for t in b}

    # Exact target counts of vertices at depth 1, 2, 3:
    target_n_l1 = deg_c_target
    target_n_l2 = sum(len(b) for b in target_sig)
    target_n_l3 = sum(sum(b) for b in target_sig)

    def dfs(u: int, L: int, R: int, cur_l1: int, cur_l2: int, cur_l3: int) -> Optional[LabeledTree]:
        if budget[0] <= 0:
            return None
        budget[0] -= 1

        bag_len = R - L + 1
        du = depth[u]

        # Check if we can stop right now!
        if du == 2 and cur_l1 == target_n_l1 and cur_l2 == target_n_l2 and cur_l3 + bag_len == target_n_l3:
            if check_goal(u, L, R):
                return build_lt(u, L, R)

        # Prune on vertex counts exceeding targets!
        if cur_l1 > target_n_l1 or cur_l2 > target_n_l2 or cur_l3 > target_n_l3:
            return None
        if len(steps) >= max_steps:
            return None
        # Total fixed + bag must equal n; remaining bag will be distributed among depths >= 1.
        # If u is at depth 0, all fixed_kids[0] + leftover from bag are L1.
        if du == 0 and cur_l1 >= target_n_l1:
            return None  # cannot keep >= 1 more child on 0? Wait: we could keep 0 if L'=L, R'=R (not possible since v!=0)

        # Candidate recipients v:
        # 1. Existing fixed vertices at depth 1 or 2 (or 0 if allow_revisit)
        # 2. New vertices inside [L, R] if du <= 1 (they will have depth du+1 <= 2!)
        cands: list[tuple[int, int, bool]] = []  # (v, v_depth, is_new_from_bag)

        # Prefer new vertices from bag at extremes of [L, R] + existing vertices with 0 children yet!
        if du <= 1:
            # New vertices in [L, R] become children of u at depth du+1
            # Wait: for v in [L, R] to receive [L', R'] not containing v, v must be outside [L', R'].
            # Also u + v = L' + R' must be between 2*L and 2*R!
            for v in range(L, R + 1):
                cands.append((v, du + 1, True))

        # Existing vertices at depth 1 or 2 (and depth 0 if revisit)
        for v in range(0, n + 1):
            if v == u or (L <= v <= R):
                continue
            dv = depth[v]
            if dv > 2:
                continue
            if dv == 0 and not allow_revisit:
                continue
            if visited_as_holder[v] and not allow_revisit:
                continue
            if not allow_cross_layer and dv < du:
                continue
            # Quick check: can u+v be the sum of any subinterval [L', R'] <= [L, R]?
            if u + v < 2 * L or u + v > 2 * R:
                continue
            cands.append((v, dv, False))

        # Heuristic ordering: prefer existing unvisited vertices at same/higher depth, then extreme new vertices
        def cand_key(item: tuple[int, int, bool]) -> tuple[int, int, int]:
            v, dv, is_new = item
            # Prefer visiting L1 before L2 if cur_l1 < target_n_l1, etc.
            unvis = 0 if not visited_as_holder[v] else 1
            ext = -abs(2 * v - (L + R))
            return (unvis, dv, ext)

        cands.sort(key=cand_key)

        for v, dv, is_new in cands:
            s_uv = u + v
            # Enumerate valid contiguous subintervals [L', R'] <= [L, R] with L' + R' == s_uv
            # Note if is_new, v cannot lie inside [L', R']!
            # Max half-width around s_uv / 2:
            # L' >= L, R' = s_uv - L' <= R => L' >= max(L, s_uv - R)
            l_min = max(L, s_uv - R)
            l_max = s_uv // 2  # since L' <= R' = s_uv - L'
            if is_new:
                # v cannot be in [L', R']:
                # If v <= s_uv // 2, we need L' > v; if v > s_uv // 2, we need R' < v => L' > s_uv - v!
                if v <= l_max:
                    l_min = max(l_min, v + 1)
                else:
                    l_min = max(l_min, s_uv - v + 1)

            if l_min > l_max:
                continue

            # Try larger transferred intervals first (peeling small counts onto u!)
            for Lp in range(l_min, l_max + 1):
                Rp = s_uv - Lp
                if Rp > R or Lp < L:
                    continue
                if (v, Lp, Rp) in path_states:
                    continue
                kept_cnt = (Lp - L) + (R - Rp)
                # Forbid useless zero-keep relay when bag didn't shrink and u already kept 0
                if kept_cnt == 0 and steps and steps[-1].kept_left == 0 and steps[-1].kept_right == 0:
                    continue
                # Fast pruning on kept count at u!
                if du == 0:
                    new_l1 = cur_l1 + kept_cnt
                    if new_l1 > target_n_l1:
                        continue
                    # If no revisit to 0, new_l1 MUST equal target_n_l1 right on Step 1!
                    if not allow_revisit and new_l1 != target_n_l1:
                        continue
                    new_l2, new_l3 = cur_l2, cur_l3
                elif du == 1:
                    new_l1 = cur_l1
                    new_l2 = cur_l2 + kept_cnt
                    new_l3 = cur_l3
                    if new_l2 > target_n_l2:
                        continue
                    if len(fixed_kids[u]) + kept_cnt > max_l1_children:
                        continue
                else:  # du == 2
                    new_l1, new_l2 = cur_l1, cur_l2
                    new_l3 = cur_l3 + kept_cnt
                    if new_l3 > target_n_l3:
                        continue
                    if len(fixed_kids[u]) + kept_cnt > max_l3:
                        continue
                    if not allow_revisit and (len(fixed_kids[u]) + kept_cnt) not in allowed_l2_leaf_counts:
                        continue

                # Also if v is at depth 2 and not revisiting, transferred size must be >= some target? (ok, v can pass on)
                # Apply move!
                left_kept = list(range(L, Lp))
                right_kept = list(range(Rp + 1, R + 1))
                kept_all = left_kept + right_kept
                fixed_kids[u].extend(kept_all)
                for x in kept_all:
                    parent[x] = u
                    depth[x] = du + 1
                prev_vis = visited_as_holder[v]
                visited_as_holder[v] = True
                steps.append(BagStep(u, v, Lp, Rp, len(left_kept), len(right_kept), dv, prev_vis))
                path_states.add((v, Lp, Rp))

                res = dfs(v, Lp, Rp, new_l1, new_l2, new_l3)
                if res is not None:
                    return res

                path_states.remove((v, Lp, Rp))
                steps.pop()
                visited_as_holder[v] = prev_vis
                if kept_all:
                    del fixed_kids[u][-len(kept_all):]

        return None

    res = dfs(0, 1, n, 0, 0, 0)
    if res is not None:
        return True, list(steps), res
    return False, None, None


if __name__ == "__main__":
    print("=== Testing Single-Bag Contiguous-Interval Transfer Machine ===")
    # 1. Test hard Gap 1-4 cases!
    hard_cases = [
        ("non_alpha_n10", canonicalize_tree([(1,), (1, 1, 1)])),
        ("Gap1+2_P1_n14", canonicalize_tree([(1, 1), (1, 1, 1, 1)])),
        ("Gap1+2+3_P1_n16", canonicalize_tree([(), (1, 1), (1, 1), (1, 1)])),
        ("Gap1+2_evenL2", canonicalize_tree([(2, 2), (2, 2)])),
        ("Gap1+2_mixedL2", canonicalize_tree([(1, 2), (1, 2)])),
        ("Gap3_sibL2_even", canonicalize_tree([(0, 0, 2), (0, 0, 2)])),
        ("Gap3_mixed_S_D3", canonicalize_tree([(0, 0), (0, 0), (2,), (2,)])),
        ("Gap2_odd_c_even_L1", canonicalize_tree([(1, 1), (1, 1), (1, 1)])),
        ("Gap2_evenL1_L2_3", canonicalize_tree([(2, 2), (2, 2), (2, 2)])),
        ("Gap4_lobster_hard", canonicalize_tree([(0,), (0, 0), (0, 0, 2), (1, 2)])),
        ("spider_3^5", canonicalize_tree([(1,)] * 5)),
        ("spider_3^6", canonicalize_tree([(1,)] * 6)),
        ("S(1)^3+D3(1)^2", canonicalize_tree([(0,), (0,), (0,), (1,), (1,)])),
        ("S(2)^2+D3(1)^2", canonicalize_tree([(0, 0), (0, 0), (1,), (1,)])),
    ]
    for name, sig in hard_cases:
        t0 = time.perf_counter()
        ok, steps, _ = find_bag_construction(sig, allow_revisit=True, allow_cross_layer=True, max_nodes=80_000)
        dt = time.perf_counter() - t0
        revis = sum(1 for s in steps if s.revisit) if steps else -1
        print(f"  {name:20s} {format_tree(sig):34s}: ok={str(ok):5s} steps={len(steps) if steps else -1:2d} revisits={revis:2d} [{dt:.2f}s]")
        if ok and steps and name in ("Gap1+2_P1_n14", "Gap1+2_evenL2", "Gap2_odd_c_even_L1", "Gap2_evenL1_L2_3", "spider_3^6"):
            for i, s in enumerate(steps, 1):
                print(f"     step {i}: {s.u:2d} -> {s.v:2d} (d={s.v_depth}, rev={s.revisit}) bag=[{s.L_new},{s.R_new}] kept=({s.kept_left},{s.kept_right})")

    # 2. Exhaustive test on n=6..11!
    print("\n=== Exhaustive Bag-Machine Check (n=6..11) ===")
    for n in range(6, 12):
        t0 = time.perf_counter()
        tot = 0
        ok_cnt = 0
        fails = []
        for sig in generate_diameter6_trees(n):
            tot += 1
            ok, _, _ = find_bag_construction(sig, allow_revisit=True, allow_cross_layer=True, max_nodes=50_000)
            if ok:
                ok_cnt += 1
            else:
                fails.append(sig)
        print(f"  n={n:2d}: bag-machine ok={ok_cnt:3d}/{tot:3d} (fails={len(fails)}) [{time.perf_counter()-t0:.2f}s]")
        for s in fails[:5]:
            print(f"     FAIL bag-machine: {format_tree(s)}")
