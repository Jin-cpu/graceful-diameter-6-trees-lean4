"""Analyze exact Type-1 transfer paths across Open Gaps 1-4 and check exhaustive n=16 f(c)=0."""

from __future__ import annotations

import time
from diam6 import (
    TreeSig,
    build_tree,
    canonicalize_tree,
    format_tree,
    generate_diameter6_trees,
    tree_stats,
)
from solver import find_graceful
from transfers import LabeledTree, apply_type1, enumerate_type1_moves, from_explicit
from probe_structure import print_labeled_tree, reverse_reduce_to_caterpillar


def inspect_transfer_reduction(name: str, sig: TreeSig) -> None:
    tr = build_tree(sig)
    r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=400_000)
    if not r0.found or r0.labels is None:
        print(f"  {name}: f(c)=0 not found (to={r0.timed_out})")
        return
    print(f"\n--- {name}: {format_tree(sig)} (n={tr.n_edges}) ---")
    print_labeled_tree(sig, r0.labels)
    lt = from_explicit(tr, r0.labels)
    ok, d, cat, mvs = reverse_reduce_to_caterpillar(lt, leaf_only=False, interval_only=False, max_states=6000)
    if not ok or cat is None:
        print("  Reverse Type-1 -> caterpillar: NOT FOUND within 6000 states")
        return
    # Print forward path from caterpillar -> target!
    diam, centers = cat.diameter_and_centers()
    # Reconstruct forward moves (invert each move: v -> u with same moved set!)
    print(f"  Reduced to caterpillar (diam={diam}, centers={centers}, f(centers)={[cat.labels[x] for x in centers]}) in {d} Type-1 moves:")
    # Show caterpillar structure
    deg = [len(cat.adj[v]) for v in range(cat.n + 1)]
    non_leaves = [v for v in range(cat.n + 1) if deg[v] >= 2]
    spine_info = [(cat.labels[v], sorted(cat.labels[nb] for nb in cat.adj[v] if deg[nb] == 1)) for v in non_leaves]
    print(f"  Base caterpillar spine (label, leaves): {spine_info}")
    print("  Forward moves (caterpillar -> target):")
    cur = cat.copy()
    for step, mv in enumerate(reversed(mvs), 1):
        fu = cur.labels[mv.v]  # source in forward direction
        fv = cur.labels[mv.u]  # target in forward direction
        moved_vals = sorted(cur.labels[x] for x in mv.moved)
        moved_is_leaf = all(len(cur.adj[x]) == 1 for x in mv.moved)
        is_int = (moved_vals[-1] - moved_vals[0] + 1 == len(moved_vals))
        print(
            f"    step {step}: {fu:2d} -> {fv:2d} (sum={fu+fv:2d}), moved={moved_vals} "
            f"[leaf={moved_is_leaf}, interval={is_int}]"
        )
        # Apply forward move
        for x in mv.moved:
            cur.adj[mv.v].remove(x)
            cur.adj[x].remove(mv.v)
            cur.adj[mv.u].add(x)
            cur.adj[x].add(mv.u)


def check_deg2_c0_larger() -> None:
    """Test deg(c)=2 diameter-6 trees (analogous to Van Bussel's diam-4 [S(a)|S(b)]
    non-0-centered trees!) up to n=20 to see if ANY fail f(c)=0!
    """
    print("\n=== Testing deg(c)=2 Diameter-6 Families for Non-0-Centered Obstructions ===")
    cases: list[tuple[str, TreeSig]] = []
    # 1. [D3(a) | D3(b)] for 1 <= a <= b <= 8
    for a in range(1, 7):
        for b in range(a, 9):
            cases.append((f"D3({a})|D3({b})", canonicalize_tree([(a,), (b,)])))
    # 2. [D3(0^p, a) | D3(0^q, b)]
    for p, a, q, b in [
        (1, 1, 0, 1), (2, 1, 0, 1), (3, 1, 0, 1), (4, 1, 0, 1),
        (1, 2, 0, 1), (2, 2, 0, 1), (1, 1, 2, 1), (1, 2, 2, 2),
        (2, 1, 3, 1), (3, 2, 1, 1), (0, 1, 5, 1), (0, 2, 4, 2),
    ]:
        cases.append((
            f"D3(0^{p},{a})|D3(0^{q},{b})",
            canonicalize_tree([(0,) * p + (a,), (0,) * q + (b,)]),
        ))
    # 3. [D3(a,b) | D3(c,d)]
    for b1, b2 in [
        ((1, 1), (1, 2)), ((1, 1), (2, 2)), ((1, 2), (2, 2)),
        ((2, 2), (2, 2)), ((2, 2), (2, 3)), ((1, 3), (2, 2)),
        ((1, 1), (1, 1, 1)), ((2, 2), (1, 1, 1)), ((1, 2), (1, 1, 1)),
    ]:
        cases.append((f"D3{b1}|D3{b2}", canonicalize_tree([b1, b2])))

    fails = []
    tos = []
    for name, sig in cases:
        tr = build_tree(sig)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=300_000)
        if not r0.found:
            if r0.timed_out:
                tos.append((name, sig))
            else:
                fails.append((name, sig))
    print(f"  Tested {len(cases)} deg(c)=2 diam-6 trees: ok={len(cases)-len(fails)-len(tos)}, fails={len(fails)}, timeouts={len(tos)}")
    for name, sig in fails:
        print(f"    NON-0-CENTERED DIAM-6 FOUND!! {name}: {format_tree(sig)}")
    for name, sig in tos:
        print(f"    timeout: {name}: {format_tree(sig)}")


def check_n16_exhaustive_c0() -> None:
    print("\n=== Exhaustive n=16 Diameter-6 f(c)=0 Check ===")
    t0 = time.perf_counter()
    total = 0
    ok = 0
    fails = []
    timeouts = []
    for sig in generate_diameter6_trees(16):
        total += 1
        tr = build_tree(sig)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=150_000)
        if r0.found:
            ok += 1
        elif r0.timed_out:
            timeouts.append(sig)
        else:
            fails.append(sig)
    dt = time.perf_counter() - t0
    print(f"n=16 pass 1: total={total} | ok={ok}/{total} | fails={len(fails)} | timeouts={len(timeouts)} [{dt:.2f}s]")
    still_bad = []
    for s in fails + timeouts:
        tr = build_tree(s)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=2_000_000)
        if r0.found:
            ok += 1
        else:
            still_bad.append((s, r0.timed_out))
    print(f"n=16 final:  total={total} | f(c)=0 ok={ok}/{total} | unresolved={len(still_bad)}")
    for s, to in still_bad[:15]:
        print(f"   UNRESOLVED (to={to}): {format_tree(s)}")


def main() -> None:
    print("=== Inspecting Transfer Paths Across Open Gaps 1-4 ===")
    gap_cases = [
        ("Gap1+2_P1_n14", canonicalize_tree([(1, 1), (1, 1, 1, 1)])),
        ("Gap1+2+3_P1_n16", canonicalize_tree([(), (1, 1), (1, 1), (1, 1)])),
        ("Gap1+2_evenL2", canonicalize_tree([(2, 2), (2, 2)])),
        ("Gap1+2_mixedL2", canonicalize_tree([(1, 2), (1, 2)])),
        ("Gap3_sibL2_even", canonicalize_tree([(0, 0, 2), (0, 0, 2)])),
        ("Gap3_mixed_S_D3", canonicalize_tree([(0, 0), (0, 0), (2,), (2,)])),
        ("Gap2_odd_c_even_L1", canonicalize_tree([(1, 1), (1, 1), (1, 1)])),
        ("Gap2_odd_c_even_L1_L2", canonicalize_tree([(2, 2), (2, 2), (1, 1)])),
        ("Gap4_lobster_hard", canonicalize_tree([(0,), (0, 0), (0, 0, 2), (1, 2)])),
    ]
    for name, sig in gap_cases:
        inspect_transfer_reduction(name, sig)

    check_deg2_c0_larger()
    check_n16_exhaustive_c0()


if __name__ == "__main__":
    main()
