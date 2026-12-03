"""Exhaustive and adversarial generator of diameter-6 trees for @verifier.

Generates:
  1. Exhaustive non-isomorphic diameter-6 trees on n edges (exact combinatorial
     bijection via rooted height <= 2 multisets with >= 2 height-2 subtrees).
  2. Comprehensive adversarial extremal families covering parity obstructions,
     skewed bipartitions, non-lobsters, all-odd stars/branches, subdivided stars,
     multi-brooms, high-degree hubs, and large trees up to n = 1000 edges.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
import random
from typing import Iterator

from verify_graceful import Edge, analyze_diameter6_tree, normalize_and_validate_tree


# Canonical branch specs:
# - Depth-1 leaf: implicit count `depth1_leaves` (int >= 0)
# - Depth-2 star: leaf count k >= 1 (branch has k+1 edges including edge to c)
# - Depth-3 branch: (l2_leaves: int >= 0, l2_stars: tuple[int, ...] with >= 1 element, each >= 1)
Depth3BranchSpec = tuple[int, tuple[int, ...]]


@dataclass(frozen=True)
class TestCase:
    case_id: str
    family: str
    n_edges: int
    edges: tuple[tuple[int, int], ...]
    description: str


def build_diameter6_edges(
    depth1_leaves: int,
    depth2_stars: tuple[int, ...] | list[int],
    depth3_branches: tuple[Depth3BranchSpec, ...] | list[Depth3BranchSpec],
) -> tuple[tuple[int, int], ...]:
    """Build deterministic edge list (center = vertex 0) from branch specs."""
    if len(depth3_branches) < 2:
        raise ValueError("A diameter-6 tree must have at least 2 depth-3 branches")

    edges: list[tuple[int, int]] = []
    next_id = 1
    center = 0

    for _ in range(depth1_leaves):
        v1 = next_id
        next_id += 1
        edges.append((center, v1))

    for k in depth2_stars:
        if k < 1:
            raise ValueError(f"Depth-2 star must have >= 1 leaf, got {k}")
        v1 = next_id
        next_id += 1
        edges.append((center, v1))
        for _ in range(k):
            v2 = next_id
            next_id += 1
            edges.append((v1, v2))

    for l2_leaves, l2_stars in depth3_branches:
        if l2_leaves < 0 or len(l2_stars) < 1 or any(k < 1 for k in l2_stars):
            raise ValueError(f"Invalid depth-3 branch spec: {(l2_leaves, l2_stars)!r}")
        v1 = next_id
        next_id += 1
        edges.append((center, v1))
        for _ in range(l2_leaves):
            v2 = next_id
            next_id += 1
            edges.append((v1, v2))
        for k in l2_stars:
            v2 = next_id
            next_id += 1
            edges.append((v1, v2))
            for _ in range(k):
                v3 = next_id
                next_id += 1
                edges.append((v2, v3))

    return tuple(edges)


def permute_vertex_ids(
    edges: tuple[tuple[int, int], ...],
    seed: int,
    *,
    shift: int = 0,
) -> tuple[tuple[int, int], ...]:
    """Deterministically permute vertex labels (and edge order/orientation)."""
    verts = sorted({u for e in edges for u in e})
    rng = random.Random(seed)
    perm = list(range(shift, shift + len(verts)))
    rng.shuffle(perm)
    mapping = dict(zip(verts, perm))
    out = []
    for u, v in edges:
        a, b = mapping[u], mapping[v]
        if rng.random() < 0.5:
            a, b = b, a
        out.append((a, b))
    rng.shuffle(out)
    return tuple(out)


@lru_cache(maxsize=None)
def _integer_partitions(total: int, max_part: int | None = None) -> tuple[tuple[int, ...], ...]:
    """All integer partitions of `total` into positive parts <= max_part, non-increasing."""
    if total == 0:
        return ((),)
    if max_part is None or max_part > total:
        max_part = total
    res: list[tuple[int, ...]] = []
    for first in range(max_part, 0, -1):
        for rest in _integer_partitions(total - first, first):
            res.append((first,) + rest)
    return tuple(res)


@lru_cache(maxsize=None)
def _height2_branches_of_size(m: int) -> tuple[Depth3BranchSpec, ...]:
    """All non-isomorphic height-2 rooted trees on exactly `m` vertices (m >= 3).

    Bijection: partitions of (m - 1) excluding the all-ones partition.
    Each part 1 -> an l2 leaf; each part p >= 2 -> an l2 star with (p - 1) leaves.
    """
    if m < 3:
        return ()
    specs: list[Depth3BranchSpec] = []
    for part in _integer_partitions(m - 1):
        if part[0] < 2:
            continue  # all-ones partition has height 1, not height 2
        l2_leaves = 0
        l2_stars: list[int] = []
        for p in part:
            if p == 1:
                l2_leaves += 1
            else:
                l2_stars.append(p - 1)
        l2_stars.sort()
        specs.append((l2_leaves, tuple(l2_stars)))
    specs.sort()
    return tuple(specs)


def _iter_height2_multisets(
    target_sum: int,
    min_count: int = 2,
) -> Iterator[tuple[Depth3BranchSpec, ...]]:
    """Yield all non-decreasing tuples of >= min_count height-2 branches summing to target_sum."""
    if target_sum < 3 * min_count:
        return

    # Flatten all height-2 branches of size 3..(target_sum - 3) into an ordered catalog
    max_branch_size = target_sum - 3
    catalog: list[tuple[int, Depth3BranchSpec]] = []
    for sz in range(3, max_branch_size + 1):
        for spec in _height2_branches_of_size(sz):
            catalog.append((sz, spec))

    chosen: list[Depth3BranchSpec] = []

    def gen(start_idx: int, rem: int) -> Iterator[tuple[Depth3BranchSpec, ...]]:
        if rem == 0:
            if len(chosen) >= min_count:
                yield tuple(chosen)
            return
        if rem < 3:
            return
        for idx in range(start_idx, len(catalog)):
            sz, spec = catalog[idx]
            if sz > rem:
                break
            chosen.append(spec)
            yield from gen(idx, rem - sz)
            chosen.pop()

    yield from gen(0, target_sum)


def count_diameter6_trees(n: int) -> int:
    """Exact count of non-isomorphic diameter-6 trees with n edges via DP."""
    if n < 6:
        return 0
    # Number of multisets of height-2 trees of total size s, split by count = 0, 1, >=2
    # Actually simpler: generating function via standard unbounded knapsack DP.
    # For each height-2 tree of size m (there are c_m = p(m-1) - 1 of them),
    # multiply by 1/(1 - x^m). Then subtract (1 + sum c_m x^m) to require >= 2 trees!
    # Wait: (1 - x^m)^{-c_m} expanded up to degree n:
    dp_h2 = [0] * (n + 1)
    dp_h2[0] = 1
    single_h2 = [0] * (n + 1)
    for m in range(3, n + 1):
        cnt = len(_height2_branches_of_size(m))
        single_h2[m] = cnt
        for _ in range(cnt):
            for s in range(m, n + 1):
                dp_h2[s] += dp_h2[s - m]

    # At least 2 height-2 branches of total size s:
    at_least_2_h2 = [0] * (n + 1)
    for s in range(6, n + 1):
        at_least_2_h2[s] = dp_h2[s] - single_h2[s]

    # Combine with height-0 and height-1 branches of size (n - s): count is p(n - s)!
    total = 0
    for s_h2 in range(6, n + 1):
        rem = n - s_h2
        p_rem = len(_integer_partitions(rem))
        total += at_least_2_h2[s_h2] * p_rem
    return total


def enumerate_diameter6_trees(n: int) -> Iterator[TestCase]:
    """Yield ALL non-isomorphic diameter-6 trees with exactly n edges."""
    if n < 6:
        return
    idx = 0
    for s_h2 in range(6, n + 1):
        rem = n - s_h2
        partitions_rem = _integer_partitions(rem)
        for h2_tuple in _iter_height2_multisets(s_h2, min_count=2):
            for part in partitions_rem:
                d1 = 0
                d2: list[int] = []
                for p in part:
                    if p == 1:
                        d1 += 1
                    else:
                        d2.append(p - 1)
                d2.sort()
                edges = build_diameter6_edges(d1, d2, h2_tuple)
                idx += 1
                yield TestCase(
                    case_id=f"exh_n{n}_{idx:06d}",
                    family=f"exhaustive_n{n}",
                    n_edges=n,
                    edges=edges,
                    description=f"d1={d1}, d2={tuple(d2)}, d3={h2_tuple}",
                )


def generate_adversarial_suite() -> list[TestCase]:
    """Generate comprehensive adversarial extremal diameter-6 trees."""
    cases: list[TestCase] = []
    counter = 0

    def add(
        family: str,
        d1: int,
        d2: list[int] | tuple[int, ...],
        d3: list[Depth3BranchSpec] | tuple[Depth3BranchSpec, ...],
        desc: str,
    ) -> None:
        nonlocal counter
        edges = build_diameter6_edges(d1, d2, d3)
        counter += 1
        cases.append(
            TestCase(
                case_id=f"adv_{family}_{counter:04d}",
                family=family,
                n_edges=len(edges),
                edges=edges,
                description=desc,
            )
        )

    # 1. All-odd level-2 stars (every l2 star has odd leaf count)
    odd_star_branches: list[Depth3BranchSpec] = [
        (0, (1,)),
        (0, (3,)),
        (0, (5,)),
        (0, (1, 1)),
        (0, (1, 3)),
        (0, (1, 1, 1)),
        (1, (1,)),
        (1, (3, 5)),
        (2, (1, 3, 7)),
        (0, (1, 1, 1, 1, 1)),
        (3, (3, 3, 3)),
    ]
    for b in odd_star_branches:
        for mult in (2, 3, 4, 5, 7):
            add("all_odd_l2_stars", 0, (), [b] * mult, f"{mult}x {b}")
            add("all_odd_l2_stars", 1, (1,), [b] * mult, f"d1=1, d2=(1,), {mult}x {b}")
            add("all_odd_l2_stars", 2, (2, 3), [b] * mult, f"d1=2, d2=(2,3), {mult}x {b}")
    # Mixed all-odd l2 stars
    add("all_odd_l2_stars", 0, (), [(0, (1,)), (0, (3,)), (0, (5,)), (0, (7,)), (0, (9,))], "distinct odd single-star branches")
    add("all_odd_l2_stars", 3, (1, 3, 5), [(1, (1, 3)), (2, (5, 7)), (0, (1, 1, 1)), (3, (9,))], "complex mixed all-odd l2 stars")
    add("all_odd_l2_stars", 0, (), [(0, (1, 3, 5, 7, 9, 11))] * 4, "4x heavy multi-odd-star branch")

    # 2. All-even level-2 stars (every l2 star has even leaf count)
    even_star_branches: list[Depth3BranchSpec] = [
        (0, (2,)),
        (0, (4,)),
        (0, (6,)),
        (0, (2, 2)),
        (0, (2, 4)),
        (1, (2,)),
        (1, (2, 4, 6)),
        (2, (2, 2, 2)),
    ]
    for b in even_star_branches:
        for mult in (2, 3, 4, 5):
            add("all_even_l2_stars", 0, (), [b] * mult, f"{mult}x {b}")
            add("all_even_l2_stars", 1, (2,), [b] * mult, f"d1=1, d2=(2,), {mult}x {b}")

    # 3. All-odd branches (EVERY branch attached to c has ODD total edge count)
    # Branch edge count = 1 + l2_leaves + len(l2_stars) + sum(l2_stars)
    # For odd edge count: l2_leaves + len(l2_stars) + sum(l2_stars) must be EVEN.
    # Depth-2 star has 1 + k edges -> odd iff k is EVEN.
    # Depth-1 leaf has 1 edge -> ALWAYS odd!
    odd_edge_d3_branches: list[Depth3BranchSpec] = [
        (0, (1,)),          # 1 + 0 + 1 + 1 = 3 edges
        (0, (3,)),          # 5 edges
        (0, (5,)),          # 7 edges
        (1, (2,)),          # 5 edges
        (2, (1,)),          # 5 edges
        (0, (1, 1)),        # 1 + 0 + 2 + 2 = 5 edges
        (0, (2, 2)),        # 1 + 0 + 2 + 4 = 7 edges
        (0, (1, 3)),        # 7 edges
        (1, (1, 2)),        # 1 + 1 + 2 + 3 = 7 edges
        (0, (1, 1, 1)),     # 7 edges
        (0, (1, 1, 1, 1)),  # 9 edges
        (3, (2, 4)),        # 1 + 3 + 2 + 6 = 12? NO: 1+3+2+6=12 even! Fix: (2, (2, 4)) -> 1+2+2+6=11 odd!
        (2, (2, 4)),        # 11 edges
        (1, (1, 1, 2)),     # 1 + 1 + 3 + 4 = 9 edges
    ]
    # Filter to verify all truly odd:
    odd_edge_d3_branches = [
        b for b in odd_edge_d3_branches if (1 + b[0] + len(b[1]) + sum(b[1])) % 2 == 1
    ]
    for b in odd_edge_d3_branches:
        for mult in (2, 3, 4, 5, 6, 7):
            add("all_odd_branches", 0, (), [b] * mult, f"all-odd {mult}x {b}")
        add("all_odd_branches", 1, (2,), [b, b, b], f"all-odd d1=1, d2=(2,), 3x {b}")
        add("all_odd_branches", 3, (2, 4, 6), [b, (0, (1,))], f"all-odd mixed with {b}")
    add("all_odd_branches", 0, (), odd_edge_d3_branches[:8], "8 distinct odd-edge d3 branches")
    add("all_odd_branches", 5, (2, 2, 4, 6), odd_edge_d3_branches[:7], "all-odd large mixed")

    # 4. All-even branches (every branch attached to c has EVEN total edge count)
    # Depth-1 leaves not allowed (size 1 is odd); depth-2 stars must have ODD leaves (1+k even).
    even_edge_d3_branches: list[Depth3BranchSpec] = [
        (0, (2,)),          # 4 edges
        (1, (1,)),          # 4 edges
        (0, (4,)),          # 6 edges
        (0, (1, 2)),        # 6 edges
        (2, (2,)),          # 6 edges
        (1, (1, 1)),        # 6 edges
        (0, (2, 3)),        # 8 edges
        (1, (1, 3)),        # 8 edges
        (0, (1, 1, 2)),     # 8 edges
    ]
    for b in even_edge_d3_branches:
        for mult in (2, 3, 4, 5):
            add("all_even_branches", 0, (), [b] * mult, f"all-even {mult}x {b}")
            add("all_even_branches", 0, (1, 3), [b] * mult, f"all-even d2=(1,3), {mult}x {b}")

    # 5. Skewed bipartitions (A = L0 U L2, B = L1 U L3)
    # 5a: Maximize |A| - |B| (huge L2 leaves via depth-2 stars or l2_leaves in d3)
    for big in (10, 11, 25, 26, 50, 51, 100, 101, 200, 350):
        add("skewed_bipartition", 0, (big,), [(0, (1,)), (0, (1,))], f"max A>>B via d2=({big},)")
        add("skewed_bipartition", 0, (), [(big, (1,)), (0, (1,))], f"max A>>B via l2_leaves={big}")
        add("skewed_bipartition", 0, (big // 2, big - big // 2), [(5, (1,)), (5, (1,)), (5, (1,))], f"max A>>B non-lobster big={big}")
    # 5b: Maximize |B| - |A| (huge depth-1 leaves and/or huge depth-3 leaves)
    for big in (10, 11, 25, 26, 50, 51, 100, 101, 200, 350):
        add("skewed_bipartition", big, (), [(0, (1,)), (0, (1,))], f"max B>>A via d1={big}")
        add("skewed_bipartition", 0, (), [(0, (big,)), (0, (1,))], f"max B>>A via single l2 star {big}")
        add("skewed_bipartition", big // 2, (), [(0, (big // 2,)), (0, (1,)), (0, (1,))], f"max B>>A split d1+l3 big={big}")
    # 5c: Exact balanced |A| == |B| and |A| == |B| +/- 1 on complex non-lobsters
    for k in (3, 4, 5, 10, 20):
        # Each (2, (1,)) has L1=1, L2=3, L3=1 -> A_contrib=3, B_contrib=2
        # Add k+1 depth-1 leaves -> A = 1 + 3k, B = 2k + (k+1) = 3k + 1 (exact |A|=|B|-1)
        add("skewed_bipartition", k + 1, (), [(2, (1,))] * k, f"balanced |A|=|B|-1 non-lobster k={k}")
        add("skewed_bipartition", k, (), [(2, (1,))] * k, f"balanced |A|=|B| non-lobster k={k}")
        add("skewed_bipartition", max(0, k - 1), (), [(2, (1,))] * k, f"balanced |A|=|B|+1 non-lobster k={k}")

    # 6. Exhaustive 6-bit mixed parity profile grid
    # Vary parity of: (#d3, #odd_l2_stars, #even_l2_stars, l2_leaves_in_d3, d2_config, d1)
    for num_d3 in (2, 3):
        for odd_stars in (0, 1, 2):
            for even_stars in (0, 1, 2):
                if odd_stars == 0 and even_stars == 0:
                    continue
                for l2_lv in (0, 1):
                    # Distribute stars across num_d3 branches (ensure each has >= 1 star)
                    pool = [1] * odd_stars + [2] * even_stars
                    # Guarantee at least num_d3 stars total while preserving parities
                    while len(pool) < num_d3:
                        pool.extend([1, 1])  # preserves odd_stars parity!
                    d3_list: list[Depth3BranchSpec] = []
                    for i in range(num_d3):
                        stars_i = tuple(sorted(pool[i::num_d3]))
                        lv_i = l2_lv if i == 0 else 0
                        d3_list.append((lv_i, stars_i))
                    for d2_cfg in ((), (1,), (2,), (1, 2)):
                        for d1_cfg in (0, 1):
                            add(
                                "mixed_parity_grid",
                                d1_cfg,
                                d2_cfg,
                                d3_list,
                                f"d3={num_d3}, oddS={odd_stars}, evenS={even_stars}, l2v={l2_lv}, d2={d2_cfg}, d1={d1_cfg}",
                            )

    # 7. Subdivided stars S(3^a, 2^b, 1^c) and single-edge-leg hedgehogs
    for a in (2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 20, 25, 50, 51, 100, 101):
        for b in (0, 1, 2, 3):
            for c_lv in (0, 1, 2):
                if a > 10 and (b > 1 or c_lv > 1):
                    continue
                add(
                    "subdivided_stars",
                    c_lv,
                    [1] * b,
                    [(0, (1,))] * a,
                    f"S(3^{a}, 2^{b}, 1^{c_lv})",
                )
    # Single-edge-leg hedgehogs: every l2 star has leaf count 1, multiple per l1 vertex
    for m in (2, 3, 4, 5, 7, 10):
        for k in (2, 3, 4, 5):
            add("single_edge_legs", 0, (), [(0, (1,) * m)] * k, f"{k} branches of {m} unit-stars")
            add("single_edge_legs", 1, (1,), [(1, (1,) * m)] * k, f"d1=1, d2=(1,), {k} branches of (1, 1^{m})")

    # 8. Symmetric & asymmetric double-brooms, triple-brooms, multi-brooms, twin branches
    for a in (1, 2, 3, 5, 10, 25):
        for b in (1, 2, 3, 5, 10, 25):
            if b < a:
                continue
            # Double broom with l2_leaves=0 and with l2_leaves>0
            add("multi_brooms", 0, (), [(0, (a,)), (0, (b,))], f"double-broom ({a},{b})")
            add("multi_brooms", 0, (), [(a, (b,)), (b, (a,))], f"symmetric double-broom with l2 leaves ({a},{b})")
            if a <= 10 and b <= 10:
                add("multi_brooms", 0, (), [(0, (a,)), (0, (b,)), (0, (a + b,))], f"triple-broom ({a},{b},{a+b})")
    # Twin identical complex branches
    complex_templates: list[Depth3BranchSpec] = [
        (0, (1, 2, 3)),
        (1, (1, 1, 2)),
        (2, (3, 3, 4)),
        (0, (1, 2, 3, 4, 5)),
        (3, (1, 1, 1, 1, 1)),
        (1, (2, 2, 2, 2)),
    ]
    for tpl in complex_templates:
        for mult in (2, 3, 4, 5, 8, 15, 30):
            add("twin_branches", 0, (), [tpl] * mult, f"{mult} twins of {tpl}")

    # 9. Non-lobster rich branching trees
    add(
        "non_lobster_complex",
        4,
        (1, 2, 3, 4, 5),
        [
            (0, (1, 2, 3)),
            (1, (1, 1, 4)),
            (2, (2, 5, 7)),
            (3, (1, 3, 3, 3)),
            (0, (6, 8)),
        ],
        "rich 5-branch non-lobster with mixed d1, d2, d3",
    )
    add(
        "non_lobster_complex",
        0,
        (),
        [(i % 4, tuple(range(1, (i % 5) + 2))) for i in range(1, 16)],
        "15 distinct heterogeneous depth-3 branches",
    )
    add(
        "non_lobster_complex",
        7,
        (1, 1, 2, 2, 3, 5, 8),
        [(i % 3, (1, 2, (i % 4) + 1, (i % 3) + 2)) for i in range(1, 21)],
        "20 heterogeneous depth-3 branches + d2 + d1",
    )

    # 10. High-degree hub extremes
    # 10a: Center hub with 100..250 branches
    add("high_degree", 100, [1] * 30 + [2] * 20, [(0, (1,))] * 50, "center deg=200 mixed")
    add("high_degree", 1, (), [(0, (1,))] * 150, "center deg=151 all P3 + 1 leaf")
    add("high_degree", 0, (), [(0, (1,)), (0, (1,))] + [(0, (2,))] * 80 + [(1, (1,))] * 80, "center deg=162 all depth-3")
    # 10b: Single L1 hub with 150..200 children
    add("high_degree", 0, (), [(50, tuple([1] * 60 + [2] * 40 + [3] * 20)), (0, (1,))], "single L1 deg=171")
    add("high_degree", 5, (3, 4), [(0, tuple([1] * 150)), (0, (1,)), (0, (2,))], "single L1 with 150 unit-stars")
    # 10c: Single L2 hub with 300..500 leaves
    add("high_degree", 0, (), [(0, (400,)), (0, (1,))], "single L2 deg=401")
    add("high_degree", 1, (1,), [(1, (250, 250)), (0, (1,))], "two L2 hubs of 250 leaves each")

    # 11. Large-scale stress tests (n = 300..1000)
    # 11a: Structured huge trees
    add("large_scale", 0, (), [(2, (1, 2, 3, 4, 5))] * 25, "25x complex branch (n=550)")
    add("large_scale", 13, [1, 2, 3, 4, 5] * 6, [(1, (1, 3, 5, 7))] * 20, "large odd-star mix (n~550)")
    add("large_scale", 0, (), [(0, (1,))] * 333, "S(3^333) n=999 all-odd")
    add("large_scale", 1, (), [(0, (1,))] * 333, "S(3^333, 1^1) n=1000")
    add("large_scale", 0, (), [(0, (2,))] * 250, "250x (0,(2,)) n=1000 all-even")
    add("large_scale", 50, [2] * 50, [(3, (1, 2, 3, 4))] * 35, "large mixed n~835")

    # 11b: Deterministic seeded random diameter-6 trees at scales n~30, 80, 200, 500, 800
    rng = random.Random(20261202)
    for scale_idx, (num_d3_rng, max_stars, max_leaves, max_d2, max_d1) in enumerate(
        [
            ((2, 5), 3, 4, 4, 4),
            ((3, 8), 4, 5, 6, 8),
            ((4, 15), 5, 6, 10, 15),
            ((8, 25), 6, 8, 15, 25),
            ((12, 40), 6, 8, 20, 40),
        ]
    ):
        for rep in range(15):
            k_d3 = rng.randint(*num_d3_rng)
            d3_specs: list[Depth3BranchSpec] = []
            for _ in range(k_d3):
                l2_lv = rng.randint(0, max_leaves)
                n_st = rng.randint(1, max_stars)
                stars = tuple(sorted(rng.randint(1, max_leaves) for _ in range(n_st)))
                d3_specs.append((l2_lv, stars))
            d2_cnt = rng.randint(0, max_d2)
            d2_list = sorted(rng.randint(1, max_leaves) for _ in range(d2_cnt))
            d1_cnt = rng.randint(0, max_d1)
            add(
                "random_seeded",
                d1_cnt,
                d2_list,
                d3_specs,
                f"seeded_scale{scale_idx}_rep{rep}",
            )

    # 12. Provable Non-Alpha Infinite Family (Proposition 1 / docs/literature.md §4.2)
    # Minimal 15-vertex (n=14) instance: deg(c)=2, a1 has 2 unit stars, a2 has 4 unit stars (|L2|=6 == 2 mod 4)
    add("prop1_non_alpha", 0, (), [(0, (1, 1)), (0, (1, 1, 1, 1))], "Prop1 minimal n=14 (15v)")
    # Strictly open (|V| >= 40) non-alpha instances across varied k, r, and odd d(w):
    add("prop1_non_alpha", 0, (), [(0, (1, 3)), (0, (3, 5, 7, 9))], "Prop1 |V|=35? wait n=34")
    add("prop1_non_alpha", 0, (), [(0, (3, 5)), (0, (5, 7, 9, 11))], "Prop1 strictly open k=2, |L2|=6")
    add("prop1_non_alpha", 0, (), [(0, (1, 1)), (0, (1, 3)), (0, (3, 5)), (0, (5, 7, 9, 11))], "Prop1 strictly open k=4, |L2|=10")
    add("prop1_non_alpha", 2, (), [(0, (3, 5)), (0, (1, 3, 5, 7)), (0, (3, 7)), (0, (5, 5))], "Prop1 strictly open with r=2 leaves, |L2|=10")
    add("prop1_non_alpha", 0, (), [(0, (1, 1, 1, 1)), (0, (3, 3, 3, 3)), (0, (1, 3)), (0, (5, 7, 9, 11))], "Prop1 strictly open k=4, |L2|=14")
    add("prop1_non_alpha", 0, (), [(0, (1, 1)), (0, (1, 1)), (0, (1, 1)), (0, (3, 3)), (0, (5, 5)), (0, (7, 9, 11, 13))], "Prop1 strictly open k=6, |L2|=14")
    add("prop1_non_alpha", 0, (), [(0, (1, 3, 5, 7, 9, 11)), (0, (1, 3, 5, 7)), (0, (3, 5)), (0, (1, 1))], "Prop1 strictly open k=4, |L2|=14 mixed")

    # 13. Open Frontier Gaps (|V| >= 40, strictly outside ALL of K1..K10!)
    # 13a. GAP 1 isolated: even deg(c), complete diam-6, all L1 odd children, non-identical branches
    add("open_frontier_gaps", 0, (), [(0, (2, 3, 4)), (0, (1, 2, 5)), (0, (3, 4, 6)), (0, (2, 2, 7))], "GAP1 complete diam-6 even center m=4")
    add("open_frontier_gaps", 0, (), [(0, (1, 2, 3, 4, 5)), (0, (2, 4, 6, 8, 10))], "GAP1 complete diam-6 lobster even center m=2")
    add("open_frontier_gaps", 0, (), [(0, (1, 1, 2)), (0, (2, 3, 3)), (0, (1, 4, 5)), (0, (2, 2, 6)), (0, (3, 5, 7)), (0, (1, 2, 8))], "GAP1 complete diam-6 even center m=6")

    # 13b. GAP 2 isolated: odd deg(c), even L1 children, complete diam-6, mixed L2 parities
    add("open_frontier_gaps", 0, (), [(0, (2, 3)), (0, (4, 5)), (0, (1, 2, 3, 4)), (0, (2, 6)), (0, (3, 7))], "GAP2 odd center, all even L1 children, m=5")
    add("open_frontier_gaps", 0, (), [(0, (1, 2)), (0, (3, 4, 5)), (0, (2, 2, 4, 6)), (0, (5, 7)), (0, (1, 3, 5, 7))], "GAP2 odd center, mixed odd/even L1 children, m=5")
    add("open_frontier_gaps", 0, (), [(0, (2, 4, 6, 8)), (0, (1, 3, 5, 7)), (0, (2, 3, 4, 5))], "GAP2 odd center m=3, all ch(a_i)=4")

    # 13c. GAP 3 isolated: odd deg(c), odd L1 children, mixed depths / sibling L2-leaves + even L2 stars
    add("open_frontier_gaps", 1, (3,), [(2, (2, 4, 6)), (3, (2, 3)), (0, (4, 6, 8))], "GAP3 odd center, odd L1, sibling L2 leaves + B1 + r=1 + even L2")
    add("open_frontier_gaps", 2, (1, 5), [(2, (2, 4, 5)), (2, (1, 3, 6))], "GAP3 lobster odd center, odd L1, sibling L2 leaves + B_j + r=2 + even L2")
    add("open_frontier_gaps", 0, (3, 5), [(0, (2, 4, 6)), (1, (1, 3)), (2, (2, 4, 8))], "GAP3 odd center, odd L1, B_j + uncontrolled L2-leaf + even L2")

    # 13d. GAP 4: Open diameter-6 lobsters (m=2, |V|>=40, non-subcubic, no perfect matching)
    add("open_frontier_gaps", 3, (2, 4, 6), [(2, (2, 3, 4)), (3, (1, 4, 5))], "GAP4 open lobster odd center")
    add("open_frontier_gaps", 2, (2, 4, 5), [(1, (2, 2, 3, 4)), (2, (3, 5, 6))], "GAP4 open lobster even center")
    add("open_frontier_gaps", 0, (), [(3, (1, 2, 3, 4)), (4, (2, 3, 4, 5))], "GAP4 open lobster k=r=0 even center")
    add("open_frontier_gaps", 1, (), [(0, (2, 4, 6, 8)), (0, (3, 5, 7, 9))], "GAP4 open lobster r=1 odd center even L1")
    add("open_frontier_gaps", 0, (4, 6), [(0, (2, 3, 4, 5)), (0, (1, 2, 5, 6))], "GAP4 open lobster k=2 even center even L1")

    # 13e. Combined GAP 1 + GAP 2 + GAP 3 (all obstructions simultaneously, m >= 3)
    add("open_frontier_gaps", 2, (2, 3), [(2, (2, 4)), (1, (1, 3, 5)), (3, (2, 3, 4)), (0, (4, 6))], "GAPS 1+2+3 combined m=4")
    add("open_frontier_gaps", 1, (4, 5), [(2, (2, 2)), (2, (3, 4)), (1, (2, 3, 5))], "GAPS 1+2+3 combined m=3 even center")
    add("open_frontier_gaps", 3, (2, 4, 6), [(4, (1, 2, 3, 4)), (2, (2, 4)), (3, (1, 3, 5)), (1, (6, 8)), (0, (2, 3, 4, 5))], "GAPS 1+2+3 combined m=5 even center")

    # 13f. Open spider subcase (even deg(c) >= 6, r >= 1, m+k >= 5, |V| >= 40)
    add("open_frontier_gaps", 2, [1] * 4, [(0, (1,))] * 10, "Open spider S(3^10, 2^4, 1^2) deg(c)=16")
    add("open_frontier_gaps", 3, [1] * 5, [(0, (1,))] * 10, "Open spider S(3^10, 2^5, 1^3) deg(c)=18")
    add("open_frontier_gaps", 1, [1] * 2, [(0, (1,))] * 13, "Open spider S(3^13, 2^2, 1^1) deg(c)=16")

    # 13g. Systematic strictly-open (|V| >= 40) grid across Gaps 1-4 & parity combinations
    for extra_d1 in (0, 1, 2):
        for extra_d2 in ((), (2,), (3, 4)):
            for branch_mode in range(4):
                if branch_mode == 0:
                    # m=2 open lobster with mixed even/odd L1 and L2
                    d3_s = [(1, (2, 3, 5, 6)), (2, (1, 4, 7, 8))]
                elif branch_mode == 1:
                    # m=3 complete/mixed with even L1 children
                    d3_s = [(0, (2, 3)), (0, (4, 5)), (0, (1, 2, 6, 7))]
                elif branch_mode == 2:
                    # m=4 even center with odd/even mixed L1 and sibling L2 leaves
                    d3_s = [(2, (2, 4)), (0, (1, 3, 5)), (1, (2, 6)), (0, (3, 4, 7))]
                else:
                    # m=5 odd center with high-branching even L1 & all-odd L2 stars + 1 even L2 star
                    d3_s = [(0, (1, 3)), (0, (3, 5)), (0, (1, 1, 3, 5)), (2, (2, 3)), (0, (5, 7))]
                add(
                    "open_frontier_gaps",
                    extra_d1,
                    extra_d2,
                    d3_s,
                    f"open_grid d1={extra_d1}, d2={extra_d2}, mode={branch_mode}",
                )

    return cases


def _self_test() -> None:
    """Verify generator exactness against networkx.nonisomorphic_trees."""
    import networkx as nx

    print("Exact counts of non-isomorphic diameter-6 trees:")
    for n in range(6, 19):
        cnt = count_diameter6_trees(n)
        print(f"  n={n:2d} edges ({n+1:2d} vertices): {cnt:,}")

    print("\nCross-checking exhaustive enumeration vs networkx.nonisomorphic_trees (n=6..12):")
    for n in range(6, 13):
        gen_cases = list(enumerate_diameter6_trees(n))
        gen_canons: set[str] = set()
        for tc in gen_cases:
            t, errs = normalize_and_validate_tree(tc.edges)
            assert t is not None and not errs, f"Invalid generated tree: {errs}"
            assert t.diameter == 6, f"Expected diameter 6, got {t.diameter}"
            assert t.n_edges == n, f"Expected {n} edges, got {t.n_edges}"
            assert t.canonical_unrooted not in gen_canons, f"Duplicate canonical tree at n={n}"
            gen_canons.add(t.canonical_unrooted)

        nx_canons: set[str] = set()
        for g in nx.nonisomorphic_trees(n + 1):
            if nx.diameter(g) == 6:
                t, errs = normalize_and_validate_tree(g.edges())
                assert t is not None and not errs
                nx_canons.add(t.canonical_unrooted)

        assert len(gen_cases) == count_diameter6_trees(n), (
            f"DP count mismatch at n={n}: {len(gen_cases)} vs {count_diameter6_trees(n)}"
        )
        assert gen_canons == nx_canons, (
            f"Mismatch vs networkx at n={n}: gen={len(gen_canons)}, nx={len(nx_canons)}"
        )
        print(f"  n={n:2d}: MATCH ({len(gen_canons)} trees, 0 duplicates, 0 missing)")

    adv = generate_adversarial_suite()
    max_n = 0
    families: dict[str, int] = {}
    for tc in adv:
        prof = analyze_diameter6_tree(tc.edges)
        assert prof.n_edges == tc.n_edges
        max_n = max(max_n, tc.n_edges)
        families[tc.family] = families.get(tc.family, 0) + 1
    print(f"\nAdversarial suite validated: {len(adv)} trees, max n={max_n}")
    for fam, cnt in sorted(families.items()):
        print(f"  {fam:22s}: {cnt:4d} trees")


if __name__ == "__main__":
    _self_test()
