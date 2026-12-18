"""Independent verification & structural audit module for graceful diameter-6 trees.

This module is owned exclusively by @verifier and serves as an independent,
zero-trust oracle for:
  1. Validating tree topology, diameter, unique center, and exact isomorphism.
  2. Validating graceful labelings (strict bijection V -> {0..n} and E -> {1..n}).
  3. Computing canonical diameter-6 structural profiles and subclass tags.
  4. Auditing constructive proof scripts via AST for hidden search/backtracking.
"""

from __future__ import annotations

import ast
from collections import Counter, deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Hashable, Iterable, Mapping, Sequence


Edge = tuple[Hashable, Hashable]


@dataclass(frozen=True)
class TreeStructure:
    vertices: tuple[Hashable, ...]
    edges: tuple[tuple[Hashable, Hashable], ...]
    adj: dict[Hashable, tuple[Hashable, ...]]
    n_edges: int
    diameter: int
    centers: tuple[Hashable, ...]
    canonical_unrooted: str


@dataclass(frozen=True)
class Diameter6Profile:
    n_edges: int
    n_vertices: int
    center: Hashable
    canonical_rooted: str
    bipartition_even_size: int  # |L0 union L2|
    bipartition_odd_size: int   # |L1 union L3|
    layer_sizes: tuple[int, int, int, int]  # (|L0|, |L1|, |L2|, |L3|)
    depth1_leaves: int
    depth2_stars: tuple[int, ...]  # sorted leaf counts of height-1 children of c
    # Each height-2 child of c is represented canonically as:
    # (num_l2_leaves, tuple(sorted(l3_leaf_counts_of_l2_stars)))
    depth3_branches: tuple[tuple[int, tuple[int, ...]], ...]
    # Edge counts of each branch rooted at c (including edge c-v), sorted
    branch_edge_counts: tuple[int, ...]
    # All level-2 stars (level-2 vertices with >=1 level-3 leaf), sorted by leaf count
    all_l2_star_leaves: tuple[int, ...]
    is_caterpillar: bool
    is_lobster: bool
    is_subdivided_star: bool
    is_all_odd_l2_stars: bool
    is_all_even_l2_stars: bool
    is_all_odd_branches: bool
    is_all_even_branches: bool
    contains_s222: bool  # S(2,2,2) itself has no alpha-labeling (Rosa 1967), but supergraphs can (e.g. comp_008)


@dataclass(frozen=True)
class VerificationResult:
    valid: bool
    errors: tuple[str, ...]
    n_edges: int | None = None
    diameter: int | None = None
    center_label: int | None = None
    is_alpha_labeling: bool | None = None
    alpha_threshold: int | None = None


@dataclass(frozen=True)
class IntegrityFinding:
    severity: str  # "ERROR" or "WARNING"
    line: int
    category: str
    detail: str


@dataclass(frozen=True)
class IntegrityAuditReport:
    path: str
    clean: bool
    findings: tuple[IntegrityFinding, ...] = field(default_factory=tuple)


def normalize_and_validate_tree(
    edges: Iterable[Edge],
    vertices: Iterable[Hashable] | None = None,
) -> tuple[TreeStructure | None, list[str]]:
    """Validate that (vertices, edges) is a simple connected acyclic tree."""
    errors: list[str] = []
    edge_list = list(edges)

    adj_sets: dict[Hashable, set[Hashable]] = {}
    if vertices is not None:
        for v in vertices:
            adj_sets.setdefault(v, set())

    seen_edges: set[frozenset[Hashable]] = set()
    normalized_edges: list[tuple[Hashable, Hashable]] = []

    for idx, e in enumerate(edge_list):
        if not isinstance(e, (tuple, list)) or len(e) != 2:
            errors.append(f"Edge #{idx} is not a 2-tuple: {e!r}")
            continue
        u, v = e[0], e[1]
        if u == v:
            errors.append(f"Self-loop detected on vertex {u!r}")
            continue
        key = frozenset((u, v))
        if key in seen_edges:
            errors.append(f"Duplicate edge detected: ({u!r}, {v!r})")
            continue
        seen_edges.add(key)
        adj_sets.setdefault(u, set()).add(v)
        adj_sets.setdefault(v, set()).add(u)
        normalized_edges.append((u, v))

    if errors:
        return None, errors

    n_vertices = len(adj_sets)
    n_edges = len(normalized_edges)

    if n_vertices == 0:
        return None, ["Empty graph has 0 vertices"]

    if n_edges != n_vertices - 1:
        return None, [
            f"Not a tree: |V|={n_vertices}, |E|={n_edges} (expected |E| == |V| - 1)"
        ]

    # Check connectivity via BFS
    start = next(iter(adj_sets))
    visited: set[Hashable] = {start}
    q: deque[Hashable] = deque([start])
    while q:
        curr = q.popleft()
        for nxt in adj_sets[curr]:
            if nxt not in visited:
                visited.add(nxt)
                q.append(nxt)

    if len(visited) != n_vertices:
        return None, [
            f"Disconnected graph: reached {len(visited)} of {n_vertices} vertices"
        ]

    adj: dict[Hashable, tuple[Hashable, ...]] = {
        v: tuple(nbrs) for v, nbrs in adj_sets.items()
    }
    diameter, centers = _compute_diameter_and_centers(adj)
    canon = ahu_canonical_unrooted(adj, centers)

    return (
        TreeStructure(
            vertices=tuple(adj.keys()),
            edges=tuple(normalized_edges),
            adj=adj,
            n_edges=n_edges,
            diameter=diameter,
            centers=centers,
            canonical_unrooted=canon,
        ),
        [],
    )


def _bfs_farthest(
    adj: Mapping[Hashable, Sequence[Hashable]], start: Hashable
) -> tuple[Hashable, dict[Hashable, int], dict[Hashable, Hashable | None]]:
    dist: dict[Hashable, int] = {start: 0}
    parent: dict[Hashable, Hashable | None] = {start: None}
    q: deque[Hashable] = deque([start])
    farthest = start
    while q:
        u = q.popleft()
        farthest = u
        du = dist[u]
        for v in adj[u]:
            if v not in dist:
                dist[v] = du + 1
                parent[v] = u
                q.append(v)
    return farthest, dist, parent


def _compute_diameter_and_centers(
    adj: Mapping[Hashable, Sequence[Hashable]]
) -> tuple[int, tuple[Hashable, ...]]:
    """Compute exact diameter and unique center (or bicenters) of a tree."""
    if len(adj) == 1:
        v = next(iter(adj))
        return 0, (v,)
    any_v = next(iter(adj))
    u, _, _ = _bfs_farthest(adj, any_v)
    w, dist_u, parent_u = _bfs_farthest(adj, u)
    diam = dist_u[w]

    # Reconstruct diameter path from w back to u
    path: list[Hashable] = []
    curr: Hashable | None = w
    while curr is not None:
        path.append(curr)
        curr = parent_u[curr]

    mid = diam // 2
    if diam % 2 == 0:
        centers = (path[mid],)
    else:
        centers = (path[mid], path[mid + 1])
    return diam, centers


def ahu_canonical_rooted(
    adj: Mapping[Hashable, Sequence[Hashable]], root: Hashable
) -> str:
    """Iterative Aho-Hopcroft-Ullman canonical parenthesis encoding of a rooted tree."""
    parent: dict[Hashable, Hashable | None] = {root: None}
    order: list[Hashable] = [root]
    children: dict[Hashable, list[Hashable]] = {root: []}

    idx = 0
    while idx < len(order):
        u = order[idx]
        idx += 1
        pu = parent[u]
        for v in adj[u]:
            if v != pu:
                parent[v] = u
                children[u].append(v)
                children[v] = []
                order.append(v)

    code: dict[Hashable, str] = {}
    for u in reversed(order):
        ch_codes = sorted(code[v] for v in children[u])
        code[u] = "(" + "".join(ch_codes) + ")"
    return code[root]


def ahu_canonical_unrooted(
    adj: Mapping[Hashable, Sequence[Hashable]],
    centers: tuple[Hashable, ...] | None = None,
) -> str:
    """Canonical isomorphism invariant for an unrooted tree."""
    if centers is None:
        _, centers = _compute_diameter_and_centers(adj)
    if len(centers) == 1:
        return ahu_canonical_rooted(adj, centers[0])
    c1, c2 = centers
    s1 = ahu_canonical_rooted(adj, c1)
    s2 = ahu_canonical_rooted(adj, c2)
    return min(s1, s2) + "|" + max(s1, s2)


def find_explicit_tree_isomorphism(
    adj1: Mapping[Hashable, Sequence[Hashable]],
    adj2: Mapping[Hashable, Sequence[Hashable]],
) -> dict[Hashable, Hashable] | None:
    """Construct an explicit isomorphism phi: V1 -> V2 if T1 ~= T2, else None."""
    if len(adj1) != len(adj2):
        return None
    d1, c1 = _compute_diameter_and_centers(adj1)
    d2, c2 = _compute_diameter_and_centers(adj2)
    if d1 != d2 or len(c1) != len(c2):
        return None

    def try_rooted(r1: Hashable, r2: Hashable) -> dict[Hashable, Hashable] | None:
        def build_codes(
            adj: Mapping[Hashable, Sequence[Hashable]], root: Hashable
        ) -> tuple[dict[Hashable, list[Hashable]], dict[Hashable, str]]:
            parent: dict[Hashable, Hashable | None] = {root: None}
            order: list[Hashable] = [root]
            ch: dict[Hashable, list[Hashable]] = {root: []}
            i = 0
            while i < len(order):
                u = order[i]
                i += 1
                pu = parent[u]
                for v in adj[u]:
                    if v != pu:
                        parent[v] = u
                        ch[u].append(v)
                        ch[v] = []
                        order.append(v)
            codes: dict[Hashable, str] = {}
            for u in reversed(order):
                ch[u].sort(key=lambda x: codes[x])
                codes[u] = "(" + "".join(codes[v] for v in ch[u]) + ")"
            return ch, codes

        ch1, code1 = build_codes(adj1, r1)
        ch2, code2 = build_codes(adj2, r2)
        if code1[r1] != code2[r2]:
            return None

        mapping: dict[Hashable, Hashable] = {r1: r2}
        stack: list[tuple[Hashable, Hashable]] = [(r1, r2)]
        while stack:
            u1, u2 = stack.pop()
            if len(ch1[u1]) != len(ch2[u2]):
                return None
            for v1, v2 in zip(ch1[u1], ch2[u2]):
                if code1[v1] != code2[v2]:
                    return None
                mapping[v1] = v2
                stack.append((v1, v2))
        return mapping

    for r2 in c2:
        phi = try_rooted(c1[0], r2)
        if phi is not None:
            # Double-check edge preservation explicitly
            for u, nbrs in adj1.items():
                mapped_nbrs = set(adj2[phi[u]])
                if {phi[v] for v in nbrs} != mapped_nbrs:
                    return None
            return phi
    return None


def _is_caterpillar(adj: Mapping[Hashable, Sequence[Hashable]]) -> bool:
    """A tree is a caterpillar iff removing all leaves leaves a path (or empty)."""
    if len(adj) <= 2:
        return True
    non_leaves = {v for v, nbrs in adj.items() if len(nbrs) > 1}
    if len(non_leaves) <= 2:
        return True
    for v in non_leaves:
        deg_in_spine = sum(1 for u in adj[v] if u in non_leaves)
        if deg_in_spine > 2:
            return False
    return True


def _is_lobster(adj: Mapping[Hashable, Sequence[Hashable]]) -> bool:
    """A tree is a lobster iff removing all leaves leaves a caterpillar."""
    if len(adj) <= 2:
        return True
    non_leaves = {v for v, nbrs in adj.items() if len(nbrs) > 1}
    if len(non_leaves) <= 2:
        return True
    sub_adj = {
        v: tuple(u for u in adj[v] if u in non_leaves) for v in non_leaves
    }
    return _is_caterpillar(sub_adj)


def analyze_diameter6_tree(edges: Iterable[Edge]) -> Diameter6Profile:
    """Analyze a diameter-6 tree and return its canonical structural profile."""
    tree, errs = normalize_and_validate_tree(edges)
    if tree is None:
        raise ValueError(f"Invalid tree: {errs}")
    if tree.diameter != 6 or len(tree.centers) != 1:
        raise ValueError(
            f"Expected diameter-6 tree with unique center, got diameter={tree.diameter}, centers={tree.centers}"
        )

    c = tree.centers[0]
    adj = tree.adj

    # BFS from c to assign depths 0, 1, 2, 3 and parent/children
    depth: dict[Hashable, int] = {c: 0}
    children: dict[Hashable, list[Hashable]] = {v: [] for v in tree.vertices}
    q: deque[Hashable] = deque([c])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in depth:
                depth[v] = depth[u] + 1
                children[u].append(v)
                q.append(v)

    max_d = max(depth.values())
    if max_d != 3:
        raise ValueError(f"Unexpected max depth from center: {max_d}")

    layer_counts = [0, 0, 0, 0]
    for d in depth.values():
        layer_counts[d] += 1

    depth1_leaves = 0
    depth2_stars: list[int] = []
    depth3_branches: list[tuple[int, tuple[int, ...]]] = []
    branch_edge_counts: list[int] = []
    all_l2_star_leaves: list[int] = []

    for v1 in children[c]:
        ch1 = children[v1]
        if not ch1:
            depth1_leaves += 1
            branch_edge_counts.append(1)
            continue

        # Check heights of children of v1
        l2_leaves = 0
        l2_stars: list[int] = []
        for v2 in ch1:
            ch2 = children[v2]
            if not ch2:
                l2_leaves += 1
            else:
                k = len(ch2)
                l2_stars.append(k)
                all_l2_star_leaves.append(k)

        if not l2_stars:
            depth2_stars.append(l2_leaves)
            branch_edge_counts.append(1 + l2_leaves)
        else:
            l2_stars_sorted = tuple(sorted(l2_stars))
            depth3_branches.append((l2_leaves, l2_stars_sorted))
            edges_in_branch = 1 + l2_leaves + len(l2_stars_sorted) + sum(l2_stars_sorted)
            branch_edge_counts.append(edges_in_branch)

    depth2_stars.sort()
    depth3_branches.sort()
    branch_edge_counts.sort()
    all_l2_star_leaves.sort()

    # Subdivided star: every vertex except center has degree <= 2
    is_subdivided_star = all(len(adj[v]) <= 2 for v in tree.vertices if v != c)

    # Contains S(2,2,2) iff there exists a vertex u with >= 3 neighbors
    # in distinct subtrees of u of height >= 2, i.e., >= 3 branches of depth >= 2 from u.
    # For a tree rooted at c (radius 3), check every vertex u directly.
    contains_s222 = _tree_contains_s222(adj)

    even_size = layer_counts[0] + layer_counts[2]
    odd_size = layer_counts[1] + layer_counts[3]

    return Diameter6Profile(
        n_edges=tree.n_edges,
        n_vertices=len(tree.vertices),
        center=c,
        canonical_rooted=ahu_canonical_rooted(adj, c),
        bipartition_even_size=even_size,
        bipartition_odd_size=odd_size,
        layer_sizes=(layer_counts[0], layer_counts[1], layer_counts[2], layer_counts[3]),
        depth1_leaves=depth1_leaves,
        depth2_stars=tuple(depth2_stars),
        depth3_branches=tuple(depth3_branches),
        branch_edge_counts=tuple(branch_edge_counts),
        all_l2_star_leaves=tuple(all_l2_star_leaves),
        is_caterpillar=_is_caterpillar(adj),
        is_lobster=_is_lobster(adj),
        is_subdivided_star=is_subdivided_star,
        is_all_odd_l2_stars=bool(all_l2_star_leaves) and all(k % 2 == 1 for k in all_l2_star_leaves),
        is_all_even_l2_stars=bool(all_l2_star_leaves) and all(k % 2 == 0 for k in all_l2_star_leaves),
        is_all_odd_branches=all(b % 2 == 1 for b in branch_edge_counts),
        is_all_even_branches=all(b % 2 == 0 for b in branch_edge_counts),
        contains_s222=contains_s222,
    )


def _tree_contains_s222(adj: Mapping[Hashable, Sequence[Hashable]]) -> bool:
    """Check if tree contains S(2,2,2) (subdivided K_{1,3} with 3 legs of length 2)."""
    for u, nbrs in adj.items():
        if len(nbrs) < 3:
            continue
        long_branches = 0
        for v in nbrs:
            # Does v have any neighbor other than u? If yes, path u-v-w has length 2!
            if len(adj[v]) >= 2:
                long_branches += 1
                if long_branches >= 3:
                    return True
    return False


def _check_alpha_labeling(
    adj: Mapping[Hashable, Sequence[Hashable]],
    labeling: Mapping[Hashable, int],
) -> tuple[bool, int | None]:
    """Check whether a valid graceful labeling is an alpha-labeling."""
    start = next(iter(adj))
    color: dict[Hashable, int] = {start: 0}
    q: deque[Hashable] = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in color:
                color[v] = 1 - color[u]
                q.append(v)

    side0 = [labeling[v] for v, col in color.items() if col == 0]
    side1 = [labeling[v] for v, col in color.items() if col == 1]

    if not side0 or not side1:
        return True, 0

    if max(side0) < min(side1):
        return True, max(side0)
    if max(side1) < min(side0):
        return True, max(side1)
    return False, None


def verify_graceful_labeling(
    edges: Iterable[Edge],
    labeling: Mapping[Hashable, Any] | None = None,
    *,
    vertices: Iterable[Hashable] | None = None,
    expected_diameter: int | None = None,
    labeled_edges_output: Iterable[tuple[Any, Any]] | None = None,
) -> VerificationResult:
    """Independently verify that a proposed labeling is a genuine graceful labeling.

    Supports two verification modes:
      - labeling={vertex: label}: verifies exact vertex-set bijection to {0..n}
        and edge-difference bijection to {1..n} on the exact input edges.
      - labeled_edges_output=[(lu, lv), ...]: verifies labels {0..n}, diffs {1..n},
        AND exact explicit graph isomorphism to the input tree.
    """
    tree, errs = normalize_and_validate_tree(edges, vertices=vertices)
    if tree is None:
        return VerificationResult(valid=False, errors=tuple(errs))

    n = tree.n_edges
    errors: list[str] = []

    if expected_diameter is not None and tree.diameter != expected_diameter:
        errors.append(
            f"Input tree diameter is {tree.diameter}, expected {expected_diameter}"
        )

    if labeling is None and labeled_edges_output is None:
        errors.append("Neither labeling dict nor labeled_edges_output was provided")
        return VerificationResult(
            valid=False, errors=tuple(errors), n_edges=n, diameter=tree.diameter
        )

    if labeling is not None:
        if not isinstance(labeling, Mapping):
            return VerificationResult(
                valid=False,
                errors=(f"Labeling must be a Mapping, got {type(labeling).__name__}",),
                n_edges=n,
                diameter=tree.diameter,
            )

        expected_v = set(tree.vertices)
        got_v = set(labeling.keys())
        if got_v != expected_v:
            missing = expected_v - got_v
            extra = got_v - expected_v
            errors.append(
                f"Vertex set mismatch: missing={len(missing)} ({list(missing)[:5]}), "
                f"extra={len(extra)} ({list(extra)[:5]})"
            )

        clean_labels: dict[Hashable, int] = {}
        seen_labels: dict[int, Hashable] = {}
        for v in tree.vertices:
            if v not in labeling:
                continue
            raw = labeling[v]
            if isinstance(raw, bool) or not isinstance(raw, int):
                errors.append(
                    f"Vertex {v!r} has non-int label {raw!r} (type {type(raw).__name__})"
                )
                continue
            if raw < 0 or raw > n:
                errors.append(
                    f"Vertex {v!r} label {raw} out of valid range [0, {n}]"
                )
                continue
            if raw in seen_labels:
                errors.append(
                    f"Duplicate vertex label {raw} assigned to both {seen_labels[raw]!r} and {v!r}"
                )
                continue
            seen_labels[raw] = v
            clean_labels[v] = raw

        if not errors and len(seen_labels) != n + 1:
            missing_lbls = sorted(set(range(n + 1)) - set(seen_labels.keys()))
            errors.append(f"Vertex labels do not cover 0..{n}; missing {missing_lbls[:10]}")

        if not errors:
            edge_weights: dict[int, tuple[Hashable, Hashable]] = {}
            for u, v in tree.edges:
                w = abs(clean_labels[u] - clean_labels[v])
                if w < 1 or w > n:
                    errors.append(
                        f"Edge ({u!r}, {v!r}) has invalid weight {w} (labels {clean_labels[u]}, {clean_labels[v]})"
                    )
                elif w in edge_weights:
                    u0, v0 = edge_weights[w]
                    errors.append(
                        f"Duplicate edge weight {w}: edges ({u0!r}, {v0!r}) and ({u!r}, {v!r})"
                    )
                else:
                    edge_weights[w] = (u, v)

            if len(edge_weights) != n:
                missing_w = sorted(set(range(1, n + 1)) - set(edge_weights.keys()))
                errors.append(f"Edge weights do not cover 1..{n}; missing {missing_w[:10]}")

        if errors:
            return VerificationResult(
                valid=False,
                errors=tuple(errors),
                n_edges=n,
                diameter=tree.diameter,
            )

        center_lbl = clean_labels[tree.centers[0]] if len(tree.centers) == 1 else None
        is_alpha, alpha_k = _check_alpha_labeling(tree.adj, clean_labels)

        if labeled_edges_output is not None:
            # Also verify consistency with labeled_edges_output if both supplied
            expected_lbl_edges = Counter(
                (min(clean_labels[u], clean_labels[v]), max(clean_labels[u], clean_labels[v]))
                for u, v in tree.edges
            )
            got_lbl_edges = Counter(
                (min(a, b), max(a, b)) for a, b in labeled_edges_output
            )
            if expected_lbl_edges != got_lbl_edges:
                return VerificationResult(
                    valid=False,
                    errors=("labeled_edges_output does not match labeling dict",),
                    n_edges=n,
                    diameter=tree.diameter,
                )

        return VerificationResult(
            valid=True,
            errors=(),
            n_edges=n,
            diameter=tree.diameter,
            center_label=center_lbl,
            is_alpha_labeling=is_alpha,
            alpha_threshold=alpha_k,
        )

    # Mode B: only labeled_edges_output provided -> verify gracefulness AND isomorphism
    assert labeled_edges_output is not None
    out_edges_raw = list(labeled_edges_output)
    out_edges: list[tuple[int, int]] = []
    for idx, e in enumerate(out_edges_raw):
        if not isinstance(e, (tuple, list)) or len(e) != 2:
            errors.append(f"Output edge #{idx} is not a 2-tuple: {e!r}")
            continue
        a, b = e[0], e[1]
        if isinstance(a, bool) or not isinstance(a, int) or isinstance(b, bool) or not isinstance(b, int):
            errors.append(f"Output edge #{idx} has non-int endpoints: ({a!r}, {b!r})")
            continue
        out_edges.append((a, b))

    if errors:
        return VerificationResult(valid=False, errors=tuple(errors), n_edges=n, diameter=tree.diameter)

    out_tree, out_errs = normalize_and_validate_tree(out_edges)
    if out_tree is None:
        return VerificationResult(
            valid=False,
            errors=tuple(f"Output labeled graph is not a valid tree: {e}" for e in out_errs),
            n_edges=n,
            diameter=tree.diameter,
        )

    if set(out_tree.vertices) != set(range(n + 1)):
        errors.append(
            f"Output vertex labels do not equal {{0..{n}}} (got {len(out_tree.vertices)} vertices)"
        )

    weights = [abs(a - b) for a, b in out_tree.edges]
    if sorted(weights) != list(range(1, n + 1)):
        errors.append(f"Output edge differences do not equal {{1..{n}}}")

    phi = find_explicit_tree_isomorphism(tree.adj, out_tree.adj)
    if phi is None:
        errors.append(
            "Output labeled tree is NOT isomorphic to the input tree! "
            f"(input canonical={tree.canonical_unrooted[:60]}, output canonical={out_tree.canonical_unrooted[:60]})"
        )

    if errors:
        return VerificationResult(
            valid=False, errors=tuple(errors), n_edges=n, diameter=tree.diameter
        )

    assert phi is not None
    center_lbl = int(phi[tree.centers[0]]) if len(tree.centers) == 1 else None
    is_alpha, alpha_k = _check_alpha_labeling(tree.adj, {v: int(phi[v]) for v in tree.vertices})
    return VerificationResult(
        valid=True,
        errors=(),
        n_edges=n,
        diameter=tree.diameter,
        center_label=center_lbl,
        is_alpha_labeling=is_alpha,
        alpha_threshold=alpha_k,
    )


BANNED_SOLVER_MODULES = frozenset(
    {
        "z3",
        "pysat",
        "ortools",
        "pulp",
        "cvxpy",
        "mip",
        "sympy.logic",
        "scipy.optimize",
        "random",
        "secrets",
        "constraint",
        "subprocess",
        "ctypes",
        "multiprocessing",
    }
)

SUSPICIOUS_ITERTOOLS = frozenset({"permutations", "combinations", "product", "combinations_with_replacement"})
SUSPICIOUS_BUILTINS = frozenset({"eval", "exec", "__import__", "open"})


def audit_script_integrity(script_path: str | Path) -> IntegrityAuditReport:
    """Static AST audit to detect banned solvers, randomness, lookup cheats, or backtracking."""
    path = Path(script_path)
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))

    findings: list[IntegrityFinding] = []
    defined_funcs: dict[str, ast.FunctionDef] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if alias.name in BANNED_SOLVER_MODULES or root_mod in BANNED_SOLVER_MODULES:
                    findings.append(
                        IntegrityFinding(
                            severity="ERROR",
                            line=node.lineno,
                            category="banned_import",
                            detail=f"Banned solver/random/subprocess module imported: {alias.name}",
                        )
                    )
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if mod in BANNED_SOLVER_MODULES or root_mod in BANNED_SOLVER_MODULES:
                findings.append(
                    IntegrityFinding(
                        severity="ERROR",
                        line=node.lineno,
                        category="banned_import",
                        detail=f"Banned solver/random/subprocess module imported from: {mod}",
                    )
                )
            if mod == "itertools":
                for alias in node.names:
                    if alias.name in SUSPICIOUS_ITERTOOLS:
                        findings.append(
                            IntegrityFinding(
                                severity="WARNING",
                                line=node.lineno,
                                category="combinatorial_search",
                                detail=f"Suspicious itertools.{alias.name} imported; verify no brute-force search",
                            )
                        )
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in SUSPICIOUS_BUILTINS:
                findings.append(
                    IntegrityFinding(
                        severity="WARNING",
                        line=node.lineno,
                        category="suspicious_builtin",
                        detail=f"Call to {node.func.id}(); verify no dynamic loading or lookup-table cheating",
                    )
                )
        elif isinstance(node, ast.Attribute):
            if node.attr in SUSPICIOUS_ITERTOOLS:
                findings.append(
                    IntegrityFinding(
                        severity="WARNING",
                        line=node.lineno,
                        category="combinatorial_search",
                        detail=f"Call/reference to .{node.attr}; verify no brute-force search",
                    )
                )
            if node.attr in {"system", "popen"}:
                findings.append(
                    IntegrityFinding(
                        severity="ERROR",
                        line=node.lineno,
                        category="shell_exec",
                        detail=f"External process execution call .{node.attr} is forbidden",
                    )
                )
        elif isinstance(node, (ast.Dict, ast.List, ast.Tuple, ast.Set)):
            size = len(node.keys) if isinstance(node, ast.Dict) else len(node.elts)
            if size >= 200:
                findings.append(
                    IntegrityFinding(
                        severity="WARNING",
                        line=node.lineno,
                        category="large_constant_table",
                        detail=f"Large literal container of size {size}; verify no hardcoded lookup table",
                    )
                )
        elif isinstance(node, ast.Try):
            findings.append(
                IntegrityFinding(
                    severity="WARNING",
                    line=node.lineno,
                    category="exception_handler",
                    detail="try/except block present; verify it does not swallow failures or invoke a fallback",
                )
            )
        elif isinstance(node, ast.FunctionDef):
            defined_funcs[node.name] = node

    # Check for recursive functions that also contain loops + mutation (classic backtracking)
    for fname, fnode in defined_funcs.items():
        calls_self = False
        has_loop = False
        has_undo_mutation = False
        for sub in ast.walk(fnode):
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == fname:
                calls_self = True
            if isinstance(sub, (ast.For, ast.While)):
                has_loop = True
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute):
                if sub.func.attr in {"remove", "discard", "pop"}:
                    has_undo_mutation = True
            if isinstance(sub, ast.Delete):
                has_undo_mutation = True
        if calls_self and has_loop and has_undo_mutation:
            findings.append(
                IntegrityFinding(
                    severity="WARNING",
                    line=fnode.lineno,
                    category="possible_backtracking",
                    detail=(
                        f"Recursive function '{fname}' contains both loops and delete/pop/remove mutations; "
                        "manually inspect to confirm ZERO backtracking/search"
                    ),
                )
            )

    # Check for names strongly indicative of search/backtracking
    suspicious_name_tokens = ("backtrack", "brute", "search", "solve_sat", "fallback", "dfs_search")
    for fname, fnode in defined_funcs.items():
        low = fname.lower()
        for tok in suspicious_name_tokens:
            if tok in low:
                findings.append(
                    IntegrityFinding(
                        severity="ERROR",
                        line=fnode.lineno,
                        category="suspicious_function_name",
                        detail=f"Function name '{fname}' suggests search/backtracking/fallback",
                    )
                )

    has_errors = any(f.severity == "ERROR" for f in findings)
    return IntegrityAuditReport(
        path=str(path),
        clean=not has_errors,
        findings=tuple(sorted(findings, key=lambda f: (f.line, f.severity))),
    )
