"""Exact novelty-boundary classifier for diameter-6 trees against K1-K10 (docs/literature.md).

Owned exclusively by @verifier. Classifies any diameter-6 tree against:
  - Published proved subclasses K1..K10 (to reject re-proving known classes)
  - The 4 open residual gaps from docs/literature.md §4.4
  - The provable non-alpha infinite family (Proposition 1 of framework.md / §4.2)
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Hashable, Iterable, Mapping, Sequence

from verify_graceful import (
    Diameter6Profile,
    Edge,
    analyze_diameter6_tree,
    normalize_and_validate_tree,
)


@dataclass(frozen=True)
class NoveltyClassification:
    known_structural_tags: tuple[str, ...]  # matches in K2..K10 (structural theorems)
    known_small_tags: tuple[str, ...]       # matches in K1 (|V| <= 35 or <= 39)
    open_gap_tags: tuple[str, ...]          # matches in Gaps 1..4 + Non-Alpha
    is_structurally_open: bool              # True iff NOT covered by K2..K10
    is_strictly_open: bool                  # True iff NOT covered by K1..K10 (|V| >= 40)


def _tree_has_perfect_matching(adj: Mapping[Hashable, Sequence[Hashable]]) -> bool:
    """Exact O(n) bottom-up check whether a tree admits a perfect matching."""
    n = len(adj)
    if n % 2 == 1:
        return False
    deg = {v: len(nbrs) for v, nbrs in adj.items()}
    alive = set(adj.keys())
    leaves = [v for v, d in deg.items() if d == 1]

    while leaves:
        u = leaves.pop()
        if u not in alive:
            continue
        # Find unique alive neighbor of leaf u
        nbrs = [w for w in adj[u] if w in alive]
        if not nbrs:
            return False  # isolated vertex left unmatched
        p = nbrs[0]
        # Match edge (u, p) and remove both
        alive.remove(u)
        alive.remove(p)
        for z in adj[p]:
            if z in alive:
                deg[z] -= 1
                if deg[z] == 0:
                    return False  # isolated vertex created
                if deg[z] == 1:
                    leaves.append(z)
    return len(alive) == 0


def classify_diameter6_novelty(edges: Iterable[Edge]) -> NoveltyClassification:
    """Classify a diameter-6 tree against K1..K10 and open residual gaps."""
    tree, errs = normalize_and_validate_tree(edges)
    if tree is None:
        raise ValueError(f"Invalid tree: {errs}")
    prof: Diameter6Profile = analyze_diameter6_tree(edges)

    m = len(prof.depth3_branches)
    k = len(prof.depth2_stars)
    r = prof.depth1_leaves
    deg_c = m + k + r

    # Count leaves of T
    n_leaves = sum(1 for v, nbrs in tree.adj.items() if len(nbrs) == 1)
    max_deg = max(len(nbrs) for nbrs in tree.adj.values())

    small_tags: list[str] = []
    if prof.n_vertices <= 35:
        small_tags.append("K1_Fang2011_V<=35")
    elif prof.n_vertices <= 39:
        small_tags.append("K1_unpub_V<=39")

    struct_tags: list[str] = []

    # K2: <= 5 leaves (Uyar 2026)
    if n_leaves <= 5:
        struct_tags.append("K2_leaves<=5")

    # K3: Caterpillars (Rosa 1967)
    if prof.is_caterpillar:
        struct_tags.append("K3_caterpillar")

    # K4: Symmetric / level-regular trees (Bermond-Sotteau 1976, Poljak-Sura 1982)
    if (
        k == 0
        and r == 0
        and all(p_ai == 0 for p_ai, _ in prof.depth3_branches)
        and len({len(stars) for _, stars in prof.depth3_branches}) == 1
        and len(set(prof.all_l2_star_leaves)) == 1
    ):
        struct_tags.append("K4_symmetric_balanced")

    # K5: Generalized banana trees (k=r=0, every a_i has exactly 1 child w_i in L2)
    if (
        k == 0
        and r == 0
        and all(p_ai == 0 and len(stars) == 1 for p_ai, stars in prof.depth3_branches)
    ):
        struct_tags.append("K5_generalized_banana")

    # K6: Restricted diameter-6 spiders
    if prof.is_subdivided_star:
        if deg_c <= 5 or r == 0 or (m + k) <= 4 or (deg_c % 2 == 1):
            struct_tags.append("K6_known_spider")

    # Child counts at L1
    a_child_counts = [p_ai + len(stars) for p_ai, stars in prof.depth3_branches]
    b_child_counts = list(prof.depth2_stars)
    all_l1_odd_children = all(c % 2 == 1 for c in a_child_counts) and all(
        c % 2 == 1 for c in b_child_counts
    )

    # K7: Superdock Thm 4 & Cor. 5 (2014/2015)
    if deg_c % 2 == 1 and all_l1_odd_children:
        # K7(a): Complete diam-6 (k=r=0, no L2-leaves)
        if k == 0 and r == 0 and all(p_ai == 0 for p_ai, _ in prof.depth3_branches):
            struct_tags.append("K7a_Superdock_complete")
        # K7(b): k=r=0, p(a_i) <= 1, each L2-leaf has sibling w with even s(w) >= 2
        if (
            k == 0
            and r == 0
            and all(p_ai <= 1 for p_ai, _ in prof.depth3_branches)
            and all(
                any(s % 2 == 0 for s in stars)
                for p_ai, stars in prof.depth3_branches
                if p_ai == 1
            )
        ):
            struct_tags.append("K7b_Superdock_controlled_L2_leaves")
        # K7(e) / Cor. 5: all internal vertices have odd child count
        if prof.is_all_odd_l2_stars:
            struct_tags.append("K7e_Superdock_all_odd_children")

    # K8: Mishra-Panda-Dash / Rout-Mishra-Nayak (conservative superset check:
    # requires EVERY a_i to have an odd number of L2-children, and (m+k odd or restricted mod 4))
    all_ai_odd_children = all(c % 2 == 1 for c in a_child_counts)
    if all_ai_odd_children and r == 0:
        # Check if every a_i has all-odd or all-even stars, or single-type restricted mix,
        # and (m+k) is odd (conservative tag so we investigate carefully if claimed novel)
        if (m + k) % 2 == 1:
            all_ai_pure_or_no_l2_leaf = all(
                p_ai == 0 and (all(s % 2 == 1 for s in stars) or all(s % 2 == 0 for s in stars))
                for p_ai, stars in prof.depth3_branches
            )
            if all_ai_pure_or_no_l2_leaf:
                struct_tags.append("K8_MPD_RMN_odd_L1_branches")

    # K9: Known diameter-6 lobster subclasses (m == 2)
    if m == 2:
        if max_deg <= 3:
            struct_tags.append("K9_Younso2026_subcubic_lobster")
        if _tree_has_perfect_matching(tree.adj):
            struct_tags.append("K9_Morgan2008_perfect_matching_lobster")

    # K10: Identical-branch amalgamation at c (k=r=0, all branches identical)
    if k == 0 and r == 0 and len(set(prof.depth3_branches)) == 1:
        struct_tags.append("K10_identical_branches_amalgamation")

    # Open residual gaps from docs/literature.md §4.4
    gap_tags: list[str] = []
    if deg_c % 2 == 0:
        gap_tags.append("GAP1_EVEN_CENTER")
    if not all_l1_odd_children:
        gap_tags.append("GAP2_EVEN_L1_CHILDREN")
    has_even_l2_star = any(s % 2 == 0 for s in prof.all_l2_star_leaves)
    has_uncontrolled_l2_or_mixed = (
        r >= 1
        or k >= 1
        or any(p_ai >= 2 for p_ai, _ in prof.depth3_branches)
        or any(
            p_ai == 1 and all(s % 2 == 1 for s in stars)
            for p_ai, stars in prof.depth3_branches
        )
    )
    if has_even_l2_star and has_uncontrolled_l2_or_mixed:
        gap_tags.append("GAP3_MIXED_DEPTH_EVEN_L2")
    if m == 2 and not any(
        t.startswith(("K2", "K3", "K9")) for t in struct_tags
    ):
        gap_tags.append("GAP4_OPEN_LOBSTER")

    # Proposition 1 infinite non-alpha obstruction family
    if (
        deg_c % 2 == 0
        and all(c % 2 == 0 for c in a_child_counts)
        and all(c % 2 == 0 for c in b_child_counts)
        and all(p_ai == 0 for p_ai, _ in prof.depth3_branches)
        and k == 0
        and prof.is_all_odd_l2_stars
        and (prof.layer_sizes[2] % 4 == 2)
    ):
        gap_tags.append("NON_ALPHA_PROP1")

    is_structurally_open = len(struct_tags) == 0
    is_strictly_open = is_structurally_open and len(small_tags) == 0

    return NoveltyClassification(
        known_structural_tags=tuple(struct_tags),
        known_small_tags=tuple(small_tags),
        open_gap_tags=tuple(gap_tags),
        is_structurally_open=is_structurally_open,
        is_strictly_open=is_strictly_open,
    )
