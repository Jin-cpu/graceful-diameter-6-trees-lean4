"""Canonical representation, structural analysis, and generators for diameter-6 trees.

Every diameter-6 tree T has a unique center c at depth 0, with all vertices at
distance <= 3 from c and at least two branches of height 3 (depth-3 branches).

Canonical signature:
- A branch rooted at a Layer-1 vertex u in N(c) is represented as a sorted tuple
  of non-negative integers `b = (t_1, ..., t_d)`, where each entry t_j >= 0 is the
  number of Layer-3 leaf children of the j-th Layer-2 child of u:
    * `()`          : depth-1 leaf (u is a leaf)
    * `(0, ..., 0)` : depth-2 star (u has d >= 1 leaf children at Layer 2)
    * max(b) >= 1   : depth-3 branch (u has at least one Layer-2 vertex with Layer-3 leaves)
- The entire rooted height-<=3 tree is `T = tuple(sorted(branches))`.
- T has diameter 6 iff at least two branches satisfy `len(b) > 0 and max(b) >= 1`.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Iterator

Branch = tuple[int, ...]
TreeSig = tuple[Branch, ...]


def canonicalize_branch(children_leaf_counts: tuple[int, ...] | list[int]) -> Branch:
    return tuple(sorted(int(x) for x in children_leaf_counts))


def canonicalize_tree(branches: tuple[Branch, ...] | list[Branch]) -> TreeSig:
    return tuple(sorted(canonicalize_branch(b) for b in branches))


def branch_height(b: Branch) -> int:
    """Height of branch from center c: 1 (leaf), 2 (star), or 3 (depth-3)."""
    if not b:
        return 1
    if max(b) == 0:
        return 2
    return 3


def branch_vertices(b: Branch) -> int:
    """Number of vertices in branch (excluding center c): 1 (u) + len(b) + sum(b)."""
    return 1 + len(b) + sum(b)


def branch_edges(b: Branch) -> int:
    """Number of edges in branch including the edge (c, u)."""
    return branch_vertices(b)


def is_diameter_6(sig: TreeSig) -> bool:
    d3 = sum(1 for b in sig if branch_height(b) == 3)
    return d3 >= 2


@dataclass(frozen=True)
class TreeStats:
    n_edges: int
    n_vertices: int
    even_size: int  # |A| = |L0| + |L2|
    odd_size: int   # |B| = |L1| + |L3|
    imbalance: int  # |A| - |B|
    deg_center: int
    n_depth1: int   # leaves at L1
    n_depth2: int   # depth-2 stars
    n_depth3: int   # depth-3 branches
    is_lobster: bool
    is_caterpillar: bool
    n_odd_branches: int     # branches with odd vertex count (excluding c)
    n_even_branches: int    # branches with even vertex count (excluding c)
    n_odd_l2_stars: int     # Layer-2 vertices with odd number of L3 leaves (i.e. even vertex count star)
    n_even_l2_stars: int    # Layer-2 vertices with even >= 2 number of L3 leaves
    l2_leaf_count: int      # Layer-2 leaves
    l3_leaf_count: int      # Layer-3 leaves
    max_deg: int


def tree_stats(sig: TreeSig) -> TreeStats:
    deg_c = len(sig)
    l2_total = sum(len(b) for b in sig)
    l3_total = sum(sum(b) for b in sig)
    even_size = 1 + l2_total
    odd_size = deg_c + l3_total
    n_vertices = even_size + odd_size
    n_edges = n_vertices - 1

    n_d1 = sum(1 for b in sig if branch_height(b) == 1)
    n_d2 = sum(1 for b in sig if branch_height(b) == 2)
    n_d3 = sum(1 for b in sig if branch_height(b) == 3)

    # Diameter-6 tree is a lobster iff it has <= 2 depth-3 branches.
    is_lobster = n_d3 <= 2
    # Caterpillar iff at most 2 branches have height >= 2, and every branch has at most 1 L2 vertex with leaves.
    is_caterpillar = (n_d2 + n_d3 <= 2) and all(sum(1 for t in b if t > 0) <= 1 for b in sig)

    n_odd_b = sum(1 for b in sig if branch_vertices(b) % 2 == 1)
    n_even_b = deg_c - n_odd_b

    n_odd_l2 = sum(1 for b in sig for t in b if t > 0 and t % 2 == 1)
    n_even_l2 = sum(1 for b in sig for t in b if t > 0 and t % 2 == 0)
    l2_leaves = sum(1 for b in sig for t in b if t == 0)

    max_deg = deg_c
    for b in sig:
        max_deg = max(max_deg, 1 + len(b))
        for t in b:
            max_deg = max(max_deg, 1 + t)

    return TreeStats(
        n_edges=n_edges,
        n_vertices=n_vertices,
        even_size=even_size,
        odd_size=odd_size,
        imbalance=even_size - odd_size,
        deg_center=deg_c,
        n_depth1=n_d1,
        n_depth2=n_d2,
        n_depth3=n_d3,
        is_lobster=is_lobster,
        is_caterpillar=is_caterpillar,
        n_odd_branches=n_odd_b,
        n_even_branches=n_even_b,
        n_odd_l2_stars=n_odd_l2,
        n_even_l2_stars=n_even_l2,
        l2_leaf_count=l2_leaves,
        l3_leaf_count=l3_total,
        max_deg=max_deg,
    )


@dataclass
class ExplicitTree:
    """Explicit indexed tree rooted at center 0."""
    sig: TreeSig
    n_vertices: int
    n_edges: int
    edges: list[tuple[int, int]]
    adj: list[list[int]]
    parent: list[int]
    depth: list[int]
    children: list[list[int]]
    even_verts: list[int]  # depth 0, 2
    odd_verts: list[int]   # depth 1, 3

    def to_signature(self) -> TreeSig:
        """Recompute canonical signature from adjacency (assuming root 0 is center)."""
        branches: list[Branch] = []
        for u in self.children[0]:
            counts = []
            for w in self.children[u]:
                assert all(len(self.children[z]) == 0 for z in self.children[w]), "Depth > 3"
                counts.append(len(self.children[w]))
            branches.append(tuple(sorted(counts)))
        return tuple(sorted(branches))


def build_tree(sig: TreeSig) -> ExplicitTree:
    """Build explicit vertex-indexed tree with center at vertex 0."""
    sig = canonicalize_tree(sig)
    edges: list[tuple[int, int]] = []
    parent: list[int] = [-1]
    depth: list[int] = [0]
    children: list[list[int]] = [[]]

    def add_node(p: int, d: int) -> int:
        v = len(parent)
        parent.append(p)
        depth.append(d)
        children.append([])
        children[p].append(v)
        edges.append((p, v))
        return v

    for b in sig:
        u = add_node(0, 1)
        for t in b:
            w = add_node(u, 2)
            for _ in range(t):
                add_node(w, 3)

    nv = len(parent)
    adj: list[list[int]] = [[] for _ in range(nv)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    even_verts = [v for v in range(nv) if depth[v] % 2 == 0]
    odd_verts = [v for v in range(nv) if depth[v] % 2 == 1]

    return ExplicitTree(
        sig=sig,
        n_vertices=nv,
        n_edges=nv - 1,
        edges=edges,
        adj=adj,
        parent=parent,
        depth=depth,
        children=children,
        even_verts=even_verts,
        odd_verts=odd_verts,
    )


def verify_graceful(tree: ExplicitTree, labels: list[int] | dict[int, int]) -> tuple[bool, str]:
    """Independently verify that `labels` is a graceful labeling of `tree`."""
    n = tree.n_edges
    nv = tree.n_vertices
    if isinstance(labels, dict):
        if len(labels) != nv:
            return False, f"expected {nv} vertex labels, got {len(labels)}"
        f = [labels[i] for i in range(nv)]
    else:
        if len(labels) != nv:
            return False, f"expected {nv} vertex labels, got {len(labels)}"
        f = list(labels)

    if set(f) != set(range(nv)):
        return False, f"vertex labels are not a bijection to 0..{n}"

    diffs = [abs(f[u] - f[v]) for u, v in tree.edges]
    if set(diffs) != set(range(1, nv)):
        missing = sorted(set(range(1, nv)) - set(diffs))
        dups = [d for d, c in Counter(diffs).items() if c > 1]
        return False, f"edge diffs invalid: missing={missing[:5]}, dups={dups[:5]}"
    return True, "ok"


def is_alpha_labeling(tree: ExplicitTree, labels: list[int]) -> tuple[bool, int | None]:
    """Check if graceful labeling `labels` is an alpha-labeling (bipartite threshold)."""
    even_vals = [labels[v] for v in tree.even_verts]
    odd_vals = [labels[v] for v in tree.odd_verts]
    if max(even_vals) < min(odd_vals):
        return True, max(even_vals)
    if max(odd_vals) < min(even_vals):
        return True, max(odd_vals)
    return False, None


def alpha_violations(tree: ExplicitTree, labels: list[int]) -> tuple[int, int]:
    """Return minimum number of vertices out of place from an alpha bipartition split.

    Tests both orientations: (even=low, odd=high) and (odd=low, even=high).
    Returns (min_misplaced_vertices, best_orientation_even_is_low_bool_as_int).
    """
    a = len(tree.even_verts)
    b = len(tree.odd_verts)
    # Orientation 1: even gets {0..a-1}, odd gets {a..n}
    v1 = sum(1 for v in tree.even_verts if labels[v] >= a)
    # Orientation 0: odd gets {0..b-1}, even gets {b..n}
    v0 = sum(1 for v in tree.odd_verts if labels[v] >= b)
    if v1 <= v0:
        return v1, 1
    return v0, 0


def _gen_branches_of_size(size: int) -> list[Branch]:
    """Generate all canonical branches with exactly `size` vertices (excluding c).

    size = 1 + len(b) + sum(b) = 1 + sum(1 + t_j for t_j in b).
    So (1 + t_j) is a partition of `size - 1` into positive integers >= 1.
    """
    rem = size - 1
    if rem == 0:
        return [()]

    res: list[Branch] = []

    def part(target: int, min_val: int, cur: list[int]) -> None:
        if target == 0:
            res.append(tuple(cur))
            return
        for x in range(min_val, target + 1):
            cur.append(x - 1)
            part(target - x, x, cur)
            cur.pop()

    part(rem, 1, [])
    return res


_BRANCH_CACHE: dict[int, list[Branch]] = {}


def branches_of_size(size: int) -> list[Branch]:
    if size not in _BRANCH_CACHE:
        _BRANCH_CACHE[size] = _gen_branches_of_size(size)
    return _BRANCH_CACHE[size]


def generate_diameter6_trees(n_edges: int, non_lobster_only: bool = False) -> Iterator[TreeSig]:
    """Yield every non-isomorphic diameter-6 tree with exactly `n_edges` edges.

    Sum of branch sizes (each = vertices in branch) equals `n_edges`
    (since center c accounts for 1 vertex and total vertices = n_edges + 1).
    """
    if n_edges < 6:
        return

    # Pre-index branches by size, sorted canonically.
    all_branches_by_size: dict[int, list[Branch]] = {
        s: sorted(branches_of_size(s)) for s in range(1, n_edges + 1)
    }
    # Build ordered list of (size, branch, is_d3) for sizes 1..n_edges-3
    # (Wait: a depth-3 branch has minimum size 3: `(1,)`. Since we need at least two
    # depth-3 branches, max single branch size is n_edges - 3.)
    items: list[tuple[int, Branch, bool]] = []
    for s in range(1, n_edges - 2):
        for b in all_branches_by_size[s]:
            items.append((s, b, branch_height(b) == 3))
    # Sort by branch signature so combinations are canonical without sorting each tree.
    items.sort(key=lambda x: x[1])
    # Wait: sorting by size descending makes pruning much faster!
    items.sort(key=lambda x: (-x[0], x[1]))

    min_d3 = 3 if non_lobster_only else 2
    n_items = len(items)

    # Suffix check: maximum possible remaining d3 count? Every d3 branch costs >= 3.
    cur: list[Branch] = []

    def dfs(idx: int, rem: int, d3_count: int) -> Iterator[TreeSig]:
        if rem == 0:
            if d3_count >= min_d3:
                yield tuple(sorted(cur))
            return
        need_d3 = max(0, min_d3 - d3_count)
        if rem < 3 * need_d3:
            return
        for i in range(idx, n_items):
            s, b, is_d3 = items[i]
            if s > rem:
                continue
            # If we still need d3 branches and all remaining items have size < 3, stop.
            if need_d3 > 0 and s < 3:
                break
            cur.append(b)
            yield from dfs(i, rem - s, d3_count + (1 if is_d3 else 0))
            cur.pop()

    yield from dfs(0, n_edges, 0)


def count_diameter6_trees(n_edges: int) -> tuple[int, int]:
    """Return (total_diam6, non_lobster_diam6) counts for given n_edges."""
    total = 0
    non_lob = 0
    for sig in generate_diameter6_trees(n_edges):
        total += 1
        if sum(1 for b in sig if branch_height(b) == 3) >= 3:
            non_lob += 1
    return total, non_lob


def format_tree(sig: TreeSig) -> str:
    """Compact human-readable description of a diameter-6 tree."""
    parts = []
    for b in sig:
        if not b:
            parts.append("L1")
        elif max(b) == 0:
            parts.append(f"S({len(b)})")
        else:
            parts.append("D3(" + ",".join(str(t) for t in b) + ")")
    return "[" + " | ".join(parts) + "]"


if __name__ == "__main__":
    for n in range(6, 15):
        tot, nl = count_diameter6_trees(n)
        print(f"n={n:2d}: total={tot:6d}, non-lobster(d3>=3)={nl:5d}")
