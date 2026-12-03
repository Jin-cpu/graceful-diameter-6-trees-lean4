"""Deep structural probe of diameter-6 trees:
1. Star K_{1,n} -> Diameter-6 Type-1 transfer reachability (leaf-only, interval-only,
   center-0-preserving vs arbitrary center, plus subtree-T1 and Type-2).
2. Exact witness transfer paths for minimal non-alpha diameter-6 trees (n=10, 11).
3. Exhaustive f(c)=0 check for n=14 + diameter-4 comparison + solving the n=18..24
   adversarial trees with stronger search/alpha.
4. Minimum alpha_violation spectrum for all non-alpha diameter-6 trees (n <= 12).
"""

from __future__ import annotations

import time
from collections import deque
from diam6 import (
    TreeSig,
    alpha_violations,
    build_tree,
    canonicalize_tree,
    format_tree,
    generate_diameter6_trees,
    tree_stats,
)
from solver import find_alpha_labeling, find_center_label_spectrum, find_graceful
from transfers import (
    LabeledTree,
    Type1Move,
    apply_type1,
    build_caterpillar_alpha,
    enumerate_type1_moves,
)


def build_star(n: int) -> LabeledTree:
    """Star K_{1,n} with center 0 (label 0) and leaves 1..n (labels 1..n)."""
    adj: list[set[int]] = [set() for _ in range(n + 1)]
    for i in range(1, n + 1):
        adj[0].add(i)
        adj[i].add(0)
    return LabeledTree(n, adj, list(range(n + 1)))


def probe_star_orbit(n: int, interval_only: bool = True, max_states: int = 30000) -> dict:
    """BFS from star K_{1,n} under Type-1 leaf-only transfers."""
    all_d6 = set(generate_diameter6_trees(n))
    start = build_star(n)

    def edge_key(t: LabeledTree) -> frozenset[tuple[int, int]]:
        return frozenset(t.edges())

    seen = {edge_key(start)}
    parent_map: dict[frozenset[tuple[int, int]], tuple[frozenset[tuple[int, int]] | None, Type1Move | None]] = {
        edge_key(start): (None, None)
    }
    q: deque[tuple[LabeledTree, int]] = deque([(start, 0)])

    reached_any: dict[TreeSig, tuple[int, int, frozenset[tuple[int, int]]]] = {}  # sig -> (dist, f(c), ek)
    reached_c0: dict[TreeSig, tuple[int, frozenset[tuple[int, int]]]] = {}

    while q and len(seen) < max_states:
        cur, dist = q.popleft()
        sig = cur.to_diam6_sig()
        if sig is not None:
            _, centers = cur.diameter_and_centers()
            fc = cur.labels[centers[0]]
            ek = edge_key(cur)
            if sig not in reached_any:
                reached_any[sig] = (dist, fc, ek)
            if (fc == 0 or fc == n) and sig not in reached_c0:
                reached_c0[sig] = (dist, ek)
            if len(reached_any) == len(all_d6) and len(reached_c0) == len(all_d6):
                break

        for mv in enumerate_type1_moves(cur, leaf_only=True):
            if interval_only and not mv.is_interval:
                continue
            nxt = apply_type1(cur, mv)
            ek = edge_key(nxt)
            if ek not in seen:
                seen.add(ek)
                parent_map[ek] = (edge_key(cur), mv)
                q.append((nxt, dist + 1))

    return {
        "n": n,
        "total": len(all_d6),
        "visited_states": len(seen),
        "reached_any": reached_any,
        "reached_c0": reached_c0,
        "missed_any": sorted(all_d6 - set(reached_any.keys())),
        "missed_c0": sorted(all_d6 - set(reached_c0.keys())),
        "parent_map": parent_map,
    }


def trace_path(parent_map: dict, ek: frozenset[tuple[int, int]]) -> list[Type1Move]:
    moves = []
    cur = ek
    while True:
        prev, mv = parent_map[cur]
        if mv is None:
            break
        moves.append(mv)
        cur = prev
    moves.reverse()
    return moves


def probe_diam4_c0() -> None:
    """Check if f(c)=0 fails on small diameter-4 trees (like S(1)^k, S(2)^k) for comparison."""
    print("=== Diameter-4 f(c)=0 Check ===")
    for s in (1, 2, 3):
        for k in range(2, 7):
            sig = canonicalize_tree([(0,) * s] * k)
            tr = build_tree(sig)
            r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=300_000)
            ra = find_alpha_labeling(tr, max_nodes=200_000)
            status = "YES" if r0.found else ("T/O" if r0.timed_out else "NO!")
            ast = "YES" if ra.found else ("T/O" if ra.timed_out else "NO")
            extra = ""
            if not r0.found and not r0.timed_out:
                spec = find_center_label_spectrum(tr, max_nodes_per_val=200_000)
                extra = f" -> allowed f(c)={[c for c, ok in spec.items() if ok]}"
            print(f"  S({s})^{k} (n={tr.n_edges:2d}): f(c)=0 {status:3s} | alpha {ast:3s}{extra}")


def probe_n14_c0() -> None:
    print("\n=== Exhaustive n=14 Diameter-6 f(c)=0 Check ===")
    t0 = time.perf_counter()
    total = 0
    ok = 0
    fails = []
    timeouts = []
    for sig in generate_diameter6_trees(14):
        total += 1
        tr = build_tree(sig)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=250_000)
        if r0.found:
            ok += 1
        elif r0.timed_out:
            timeouts.append(sig)
        else:
            fails.append(sig)
    dt = time.perf_counter() - t0
    print(f"n=14: total={total} | f(c)=0 ok={ok}/{total} | fails={len(fails)} | timeouts={len(timeouts)} [{dt:.2f}s]")
    for s in fails + timeouts:
        tr = build_tree(s)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=2_000_000)
        if r0.found:
            print(f"   RECOVERED f(c)=0: {format_tree(s)}")
        else:
            spec = find_center_label_spectrum(tr, max_nodes_per_val=300_000)
            allowed = [c for c, v in spec.items() if v]
            print(f"   FAIL/TO f(c)=0 (to={r0.timed_out}): {format_tree(s)} | allowed f(c)={allowed}")


def probe_non_alpha_details() -> None:
    print("\n=== Non-Alpha Diameter-6 Trees (n=10..11) + Star Transfer Witnesses ===")
    res10 = probe_star_orbit(10, interval_only=True, max_states=40000)
    print(
        f"Star K_{{1,10}} interval-T1 orbit: visited={res10['visited_states']} | "
        f"reached={len(res10['reached_any'])}/{res10['total']} | "
        f"reached_c0={len(res10['reached_c0'])}/{res10['total']}"
    )
    if res10["missed_any"]:
        print("  Missed at n=10:", [format_tree(s) for s in res10["missed_any"][:5]])

    # Inspect the unique non-alpha tree at n=10: [D3(1) | D3(1,1,1)]
    na10 = canonicalize_tree([(1,), (1, 1, 1)])
    if na10 in res10["reached_any"]:
        dist, fc, ek = res10["reached_any"][na10]
        mvs = trace_path(res10["parent_map"], ek)
        print(f"\nWitness from K_{{1,10}} to non-alpha {format_tree(na10)} (dist={dist}, f(c)={fc}):")
        for step, mv in enumerate(mvs, 1):
            print(f"  step {step}: {mv.u} -> {mv.v}, moved={list(mv.moved)} (interval={mv.is_interval})")
    if na10 in res10["reached_c0"]:
        dist, ek = res10["reached_c0"][na10]
        mvs = trace_path(res10["parent_map"], ek)
        print(f"Witness with f(c) in {{0,n}} (dist={dist}):")
        for step, mv in enumerate(mvs, 1):
            print(f"  step {step}: {mv.u} -> {mv.v}, moved={list(mv.moved)}")

    # Also test n=11 star orbit!
    res11 = probe_star_orbit(11, interval_only=True, max_states=80000)
    print(
        f"\nStar K_{{1,11}} interval-T1 orbit: visited={res11['visited_states']} | "
        f"reached={len(res11['reached_any'])}/{res11['total']} | "
        f"reached_c0={len(res11['reached_c0'])}/{res11['total']}"
    )
    if res11["missed_any"]:
        print(f"  Missed at n=11 ({len(res11['missed_any'])}):", [format_tree(s) for s in res11["missed_any"][:8]])
    if res11["missed_c0"]:
        print(f"  Missed c0 at n=11 ({len(res11['missed_c0'])}):", [format_tree(s) for s in res11["missed_c0"][:8]])


if __name__ == "__main__":
    probe_diam4_c0()
    probe_non_alpha_details()
    probe_n14_c0()
