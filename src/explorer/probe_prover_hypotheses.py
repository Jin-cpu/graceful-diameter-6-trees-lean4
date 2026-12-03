"""Targeted computational experiments on @prover's framework.md hypotheses."""

from __future__ import annotations

import time
from diam6 import (
    Branch,
    ExplicitTree,
    TreeSig,
    alpha_violations,
    branches_of_size,
    build_tree,
    canonicalize_tree,
    format_tree,
    generate_diameter6_trees,
    tree_stats,
)
from solver import find_alpha_labeling, find_graceful
from transfers import from_explicit
from probe_structure import print_labeled_tree, reverse_reduce_to_caterpillar


def rosa_parity_blocks_alpha(sig: TreeSig) -> bool:
    """Check if Rosa's parity condition alone forbids ANY alpha-labeling of sig.

    In an alpha-labeling, one bipartition side gets {0..a-1} and the other {a..n}.
    Wait: for general trees, sum_{v in V} deg(v)*f(v) mod 2 is only forced when
    deg(v) mod 2 is constant on A and constant on B (actually even more generally,
    if all vertices in A have even degree, then sum_{v} deg(v)f(v) == sum_{b in B, deg(b) odd} f(b)).
    Specifically, check the exact sufficient parity obstruction:
    if every vertex in one side (say X) has EVEN degree and every vertex in the other side (Y)
    has ODD degree, then sum_{y in Y} f(y) mod 2 is fixed by |X|, |Y| for both orientations.
    """
    tr = build_tree(sig)
    n = tr.n_edges
    rhs = (n * (n + 1) // 2) % 2

    def check_side(even_deg_side: list[int], odd_deg_side: list[int]) -> bool:
        if all(len(tr.adj[v]) % 2 == 0 for v in even_deg_side) and all(
            len(tr.adj[v]) % 2 == 1 for v in odd_deg_side
        ):
            a = len(even_deg_side)
            b = len(odd_deg_side)
            # Orientation 1: odd_deg_side gets {0..b-1}
            s1 = (b * (b - 1) // 2) % 2
            # Orientation 2: odd_deg_side gets {a..a+b-1}
            s2 = (b * (2 * a + b - 1) // 2) % 2
            return s1 != rhs and s2 != rhs
        return False

    return check_side(tr.even_verts, tr.odd_verts) or check_side(tr.odd_verts, tr.even_verts)


def test_prop1_family() -> None:
    print("=== 1. Testing @prover Proposition 1 Parity Non-Alpha Family ===")
    # k even, all m_i even, all d(w) odd, m = |L_2| = 2 mod 4
    members = [
        ("P1_n14_k2", canonicalize_tree([(1, 1), (1, 1, 1, 1)])),
        ("P1_n16_k4", canonicalize_tree([(), (1, 1), (1, 1), (1, 1)])),
        ("P1_n16_k2_3", canonicalize_tree([(1, 3), (1, 1, 1, 1)])),
        ("P1_n18_k2_33", canonicalize_tree([(3, 3), (1, 1, 1, 1)])),
        ("P1_n18_k4_3", canonicalize_tree([(), (1, 3), (1, 1), (1, 1)])),
        ("P1_n20_k4_alld3", canonicalize_tree([(1, 1), (1, 1), (1, 1), (1, 1, 1, 1)])),  # m=10=2 mod 4!
    ]
    for name, sig in members:
        tr = build_tree(sig)
        st = tree_stats(sig)
        pblock = rosa_parity_blocks_alpha(sig)
        ra = find_alpha_labeling(tr, max_nodes=150_000) if st.n_edges <= 16 else None
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=300_000)
        a_s = "N/A" if ra is None else ("YES" if ra.found else ("T/O" if ra.timed_out else "NO"))
        c0_s = "YES" if r0.found else ("T/O" if r0.timed_out else "NO")
        print(f"  {name:16s} n={st.n_edges:2d} m={st.even_size-1:2d} | parity_blocks={str(pblock):5s} | alpha={a_s:3s} | f(c)=0:{c0_s:3s}")
        if r0.found and r0.labels is not None:
            print_labeled_tree(sig, r0.labels)
            if st.n_edges <= 16:
                lt = from_explicit(tr, r0.labels)
                ok_cat, d_cat, _, _ = reverse_reduce_to_caterpillar(lt, leaf_only=False, interval_only=False, max_states=4000)
                print(f"     reverse Type-1 to caterpillar: {ok_cat} (dist={d_cat})")


def test_single_branch_alpha_boundary() -> None:
    print("\n=== 2. Lemma 4.1: Single-Branch Alpha-Boundary (f(c)=0 alpha) Catalog (size <= 10) ===")
    for sz in range(3, 11):
        d3_branches = [b for b in branches_of_size(sz) if b and max(b) >= 1]
        ok_b = []
        fail_b = []
        for b in d3_branches:
            tr = build_tree((b,))
            # Alpha-boundary at c: alpha_orientation=1 (even=low) with f(c)=0!
            # (Equivalently by alpha-inversion, f(c)=|A|-1!)
            r1 = find_graceful(tr, fixed={0: 0}, alpha_orientation=1, break_complement_symmetry=False, max_nodes=100_000)
            if r1.found:
                ok_b.append(b)
            else:
                fail_b.append(b)
        print(f"  branch_size={sz:2d}: d3_branches={len(d3_branches):2d} | alpha(f(c)=0)={len(ok_b):2d}/{len(d3_branches):2d} | fails={fail_b}")


def has_contiguous_L3_graceful(sig: TreeSig, max_nodes: int = 100_000) -> tuple[bool, tuple[int, int] | None, list[int] | None]:
    """Check if tree `sig` admits ANY graceful labeling where f(L_3) is a single
    contiguous interval [L, R] of length |L_3|!
    """
    tr = build_tree(sig)
    n = tr.n_edges
    l3_verts = [v for v in range(tr.n_vertices) if tr.depth[v] == 3]
    ell = len(l3_verts)
    non_l3 = [v for v in range(tr.n_vertices) if tr.depth[v] != 3]

    # Try every possible interval [L, L+ell-1] for L in 0..n-ell+1 (by complement symmetry, L <= (n-ell+1)//2)
    # Wait: use a custom wrapper? Let's just use a quick specialized search or check via solver!
    # Actually we can restrict domains directly! Let's write a tiny exact check:
    all_mask = (1 << (n + 1)) - 1
    for L in range((n - ell + 1) // 2 + 1):
        R = L + ell - 1
        q_mask = ((1 << ell) - 1) << L
        out_mask = all_mask ^ q_mask
        # Run a quick backtracking over internal vertices in out_mask and L3 leaves in q_mask
        # Note: L1 and L2 leaves are ALSO in out_mask!
        res = _solve_with_l3_mask(tr, q_mask, out_mask, max_nodes=max_nodes)
        if res is not None:
            return True, (L, R), res
    return False, None, None


def _solve_with_l3_mask(tree: ExplicitTree, q_mask: int, out_mask: int, max_nodes: int) -> list[int] | None:
    """Specialized exact search where depth-3 vertices must be in q_mask and all others in out_mask."""
    n = tree.n_edges
    nv = tree.n_vertices
    internal = [v for v in range(nv) if tree.children[v]]
    leaf_by_p: list[list[int]] = [[] for _ in range(nv)]
    leaf_quota = [0] * nv
    leaf_mask = [0] * nv
    for v in range(nv):
        if v != 0 and not tree.children[v]:
            p = tree.parent[v]
            leaf_by_p[p].append(v)
            leaf_quota[p] += 1
            leaf_mask[p] = q_mask if tree.depth[v] == 3 else out_mask

    from solver import _solve_leaves

    order = sorted(internal, key=lambda v: (tree.depth[v], -len(tree.children[v]), v))
    placed: set[int] = set()
    prev_nbs = []
    for v in order:
        prev_nbs.append([nb for nb in tree.adj[v] if nb in placed])
        placed.add(v)
    labels = [-1] * nv
    budget = [max_nodes]
    k = len(order)

    def dfs(idx: int, uv: int, ue: int) -> bool:
        if budget[0] <= 0:
            return False
        if idx == k:
            return _solve_leaves(order, labels, leaf_quota, uv, ue, n, leaf_mask, leaf_by_p, budget)
        budget[0] -= 1
        v = order[idx]
        avail = out_mask & ~uv
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            tmp ^= lsb
            ne = ue
            ok = True
            for nb in prev_nbs[idx]:
                d = abs(x - labels[nb])
                if ne & (1 << d):
                    ok = False
                    break
                ne |= 1 << d
            if not ok:
                continue
            labels[v] = x
            if dfs(idx + 1, uv | (1 << x), ne):
                return True
        labels[v] = -1
        return False

    if dfs(0, 0, 0):
        return labels
    return None


def test_arch1_contiguous_L3() -> None:
    print("\n=== 3. Architecture 1 Test: Does EVERY Diam-6 Tree Admit Contiguous f(L_3)? ===")
    for n in range(6, 11):
        tot = 0
        ok = 0
        fails = []
        for sig in generate_diameter6_trees(n):
            tot += 1
            found, rng, _ = has_contiguous_L3_graceful(sig, max_nodes=80_000)
            if found:
                ok += 1
            else:
                fails.append(sig)
        print(f"  n={n:2d}: contiguous f(L_3) ok={ok:3d}/{tot:3d} (fails={len(fails)})")
        for s in fails[:5]:
            print(f"     FAIL contiguous f(L_3): {format_tree(s)}")

    # Specifically test [D3(t) | D3(t)] for t=2..6!
    print("  Testing [D3(t) | D3(t)] for t=2..6:")
    for t in range(2, 7):
        sig = canonicalize_tree([(t,), (t,)])
        found, rng, labs = has_contiguous_L3_graceful(sig, max_nodes=200_000)
        print(f"    D3({t})^2 (n={2*t+4:2d}): contiguous f(L_3)={found}, interval={rng}")
        if found and labs is not None:
            print_labeled_tree(sig, labs)


def test_diam4_exhaustive_c0() -> None:
    print("\n=== 4. Exhaustive Diameter-4 f(c)=0 Check (n=4..14) ===")
    # Diameter-4 tree: center c with >= 2 depth-2 stars and optional depth-1 leaves.
    for n in range(4, 15):
        # Generate partitions of n into parts >= 1 (branch size 1 = L1, size s+1 = S(s)) with >=2 parts >= 2
        trees: list[TreeSig] = []

        def gen(rem: int, max_p: int, cur: list[int]) -> None:
            if rem == 0:
                if sum(1 for p in cur if p >= 2) >= 2:
                    trees.append(canonicalize_tree([tuple([0] * (p - 1)) for p in cur]))
                return
            for p in range(min(rem, max_p), 0, -1):
                cur.append(p)
                gen(rem - p, p, cur)
                cur.pop()

        gen(n, n - 2, [])
        ok = 0
        fails = []
        for sig in trees:
            tr = build_tree(sig)
            r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=200_000)
            if r0.found:
                ok += 1
            else:
                fails.append(sig)
        print(f"  diam4 n={n:2d}: f(c)=0 {ok:3d}/{len(trees):3d} (fails={len(fails)})")
        for s in fails[:5]:
            print(f"     DIAM4 FAIL f(c)=0: {format_tree(s)}")


def test_spider3_even() -> None:
    print("\n=== 5. Checking spider_3^6 (n=18) for f(c)=0 vs general f(c) ===")
    sig = canonicalize_tree([(1,)] * 6)
    tr = build_tree(sig)
    # Try alpha labeling first!
    ra = find_alpha_labeling(tr, max_nodes=1_000_000)
    print(f"  spider_3^6 alpha: found={ra.found}, to={ra.timed_out}, nodes={ra.nodes}")
    if ra.found and ra.labels is not None:
        print_labeled_tree(sig, ra.labels)
    # Try f(c)=k for k=0..9 with 200k nodes each
    for k in range(0, 10):
        r = find_graceful(tr, fixed={0: k}, break_complement_symmetry=False, max_nodes=300_000)
        if r.found and r.labels is not None:
            print(f"  spider_3^6 f(c)={k}: FOUND (nodes={r.nodes})")
            print_labeled_tree(sig, r.labels)
            break
        else:
            print(f"  spider_3^6 f(c)={k}: {'T/O' if r.timed_out else 'NO'} (nodes={r.nodes})")


if __name__ == "__main__":
    test_prop1_family()
    test_single_branch_alpha_boundary()
    test_arch1_contiguous_L3()
    test_diam4_exhaustive_c0()
    test_spider3_even()
