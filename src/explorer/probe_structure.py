"""Deep structural probe of diameter-6 graceful labelings and reverse Type-1 reduction."""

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
    enumerate_type1_moves,
    from_explicit,
)


def reverse_reduce_to_caterpillar(
    lt: LabeledTree,
    leaf_only: bool = True,
    interval_only: bool = True,
    max_states: int = 8000,
) -> tuple[bool, int, LabeledTree | None, list[Type1Move]]:
    """BFS from a labeled tree (T, f) via Type-1 transfers to see if it reduces to
    a caterpillar (which in turn is always Type-1 reachable from star K_{1,n} if alpha!).
    """
    def edge_key(t: LabeledTree) -> frozenset[tuple[int, int]]:
        return frozenset(t.edges())

    start_ek = edge_key(lt)
    seen = {start_ek}
    parent: dict[frozenset[tuple[int, int]], tuple[frozenset[tuple[int, int]] | None, Type1Move | None]] = {
        start_ek: (None, None)
    }
    q: deque[tuple[LabeledTree, int]] = deque([(lt, 0)])

    while q and len(seen) < max_states:
        cur, dist = q.popleft()
        if cur.is_caterpillar():
            # Reconstruct path
            mvs = []
            ek = edge_key(cur)
            while True:
                prev, mv = parent[ek]
                if mv is None:
                    break
                mvs.append(mv)
                ek = prev
            mvs.reverse()
            return True, dist, cur, mvs
        for mv in enumerate_type1_moves(cur, leaf_only=leaf_only):
            if interval_only and not mv.is_interval:
                continue
            nxt = apply_type1(cur, mv)
            ek = edge_key(nxt)
            if ek not in seen:
                seen.add(ek)
                parent[ek] = (edge_key(cur), mv)
                q.append((nxt, dist + 1))
    return False, -1, None, []


def print_labeled_tree(sig: TreeSig, labels: list[int]) -> None:
    tr = build_tree(sig)
    c = labels[0]
    parts = []
    for u in tr.children[0]:
        fu = labels[u]
        kids = []
        for w in tr.children[u]:
            fw = labels[w]
            l3 = sorted(labels[z] for z in tr.children[w])
            if l3:
                kids.append(f"{fw}->{l3}")
            else:
                kids.append(f"{fw}")
        parts.append(f"{fu}:[{', '.join(kids)}]")
    v, orient = alpha_violations(tr, labels)
    print(f"  {format_tree(sig)} (n={tr.n_edges}, f(c)={c}, alpha_viol={v}): " + " | ".join(parts))


def main() -> None:
    # 1. Check the previously timed-out adversarial trees with upgraded solver!
    print("=== Upgraded Solver on Hard Adversarial Trees ===")
    hard = [
        ("spider_3^5", canonicalize_tree([(1,)] * 5)),
        ("spider_3^6", canonicalize_tree([(1,)] * 6)),
        ("spider_3^7", canonicalize_tree([(1,)] * 7)),
        ("spider_3^8", canonicalize_tree([(1,)] * 8)),
        ("sym_D3(3)^4", canonicalize_tree([(3,)] * 4)),
        ("sym_D3(4)^4", canonicalize_tree([(4,)] * 4)),
        ("sym_D3(5)^4", canonicalize_tree([(5,)] * 4)),
        ("D3(1,1)^4", canonicalize_tree([(1, 1)] * 4)),
        ("D3(2,2)^3", canonicalize_tree([(2, 2)] * 3)),
        ("D3(2,2,2)^2", canonicalize_tree([(2, 2, 2)] * 2)),
        ("S(1)^4+D3(1)^2", canonicalize_tree([(0,)] * 4 + [(1,), (1,)])),
        ("S(2)^3+D3(1)^2", canonicalize_tree([(0, 0)] * 3 + [(1,), (1,)])),
        ("S(3)^6(diam4)", canonicalize_tree([(0, 0, 0)] * 6)),
        ("S(1)^3+D3(1)^3", canonicalize_tree([(0,)] * 3 + [(1,)] * 3)),
        ("S(2)^2+D3(2)^2", canonicalize_tree([(0, 0)] * 2 + [(2,)] * 2)),
    ]
    for name, sig in hard:
        tr = build_tree(sig)
        t0 = time.perf_counter()
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=400_000)
        dt = time.perf_counter() - t0
        st = "YES" if r0.found else ("T/O" if r0.timed_out else "NO!")
        print(f"  {name:18s} (n={tr.n_edges:2d}): f(c)=0 {st:3s} (nodes={r0.nodes:7d}, {dt:.2f}s)")
        if r0.found and r0.labels is not None and tr.n_edges <= 18:
            print_labeled_tree(sig, r0.labels)

    # 2. Inspect reverse Type-1 reduction of the 2 missed n=11 trees and all 5 non-alpha n=11 trees!
    print("\n=== Reverse Type-1 Reduction of Key n=11 Trees ===")
    targets_11 = [
        canonicalize_tree([(0,), (1,), (1,), (1,)]),      # [S(1) | D3(1)^3] (missed by forward BFS cap)
        canonicalize_tree([(1,), (1,), (1, 1)]),          # [D3(1)^2 | D3(1,1)] (missed by forward BFS cap)
        canonicalize_tree([(0, 1, 1, 1), (1,)]),          # non-alpha n=11
        canonicalize_tree([(1,), (1, 1, 2)]),             # non-alpha n=11
        canonicalize_tree([(1, 1, 1), (2,)]),             # non-alpha n=11
        canonicalize_tree([(), (1,), (1, 1, 1)]),         # non-alpha n=11
        canonicalize_tree([(0,), (0, 0), (1,), (1,)]),    # non-alpha n=11
    ]
    for sig in targets_11:
        tr = build_tree(sig)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False)
        assert r0.found and r0.labels is not None
        lt = from_explicit(tr, r0.labels)
        ok_int, d_int, _, _ = reverse_reduce_to_caterpillar(lt, leaf_only=True, interval_only=True, max_states=5000)
        ok_sub = ok_int
        d_sub = d_int
        if not ok_int:
            ok_sub, d_sub, _, _ = reverse_reduce_to_caterpillar(lt, leaf_only=False, interval_only=False, max_states=5000)
        print(
            f"  {format_tree(sig):36s}: int-leaf-T1->cat={str(ok_int):5s}(d={d_int:2d}) | "
            f"any-T1->cat={str(ok_sub):5s}(d={d_sub:2d})"
        )
        print_labeled_tree(sig, r0.labels)

    # 3. Exhaustive n=15 f(c)=0 check!
    print("\n=== Exhaustive n=15 Diameter-6 f(c)=0 Check ===")
    t0 = time.perf_counter()
    total = 0
    ok = 0
    fails = []
    timeouts = []
    for sig in generate_diameter6_trees(15):
        total += 1
        tr = build_tree(sig)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=200_000)
        if r0.found:
            ok += 1
        elif r0.timed_out:
            timeouts.append(sig)
        else:
            fails.append(sig)
    dt = time.perf_counter() - t0
    print(f"n=15: total={total} | f(c)=0 ok={ok}/{total} | fails={len(fails)} | timeouts={len(timeouts)} [{dt:.2f}s]")
    for s in fails + timeouts[:10]:
        tr = build_tree(s)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=1_500_000)
        if r0.found:
            print(f"   RECOVERED f(c)=0: {format_tree(s)}")
        else:
            print(f"   STILL FAIL/TO (to={r0.timed_out}): {format_tree(s)}")


if __name__ == "__main__":
    main()
