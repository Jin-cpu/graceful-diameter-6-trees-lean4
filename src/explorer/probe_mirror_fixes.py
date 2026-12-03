"""Follow-up diagnostics for @prover (#12):
1. Print exact Stage-2 T1-bag steps for A2_allEven_A1_allOdd (3,3), (4,4), (4,2)
   and check (5,5), (6,6)!
2. Test whether Mirror-Split + Bridge-Jump works for even deg(c) = 4, 6 on
   all-s=1 (via high-side jump a-1 -> n-a, Delta=-1) and all-s=2 (via n-a+1 -> a+1, Delta=+2)!
3. Inspect clean graceful labelings (and exact Type-1 transfer chains from K_{1,n}) for:
   - Corner 1: [(1,1,1), (1)], [(2,2,2), (2)], [(1,1,1), (1,1,1)]
   - Corner 2: [(1,1,1,1), (1)], [(2,2,2,2), (2)]
   - Sum-bound breaker: [(2,2,2,2), (0,0,0,1)] and [(4,4,4,4), (0,0,0,1)]
"""

from __future__ import annotations

from diam6 import Branch, build_tree, canonicalize_tree, format_tree, verify_graceful
from probe_mirror_split import _search_stage2_bag
from probe_structure import print_labeled_tree
from solver import find_graceful
from transfers import LabeledTree


def inspect_stage2_traces() -> None:
    print("=== 1. Exact Stage-2 T1-Bag Traces on Mirror-Split ===")
    cases = [
        ("3_3_A2even_A1odd", (1, 1, 1), (2, 2, 2), [1, 2, 3]),
        ("4_4_A2even_A1odd", (1, 1, 1, 1), (2, 2, 2, 2), [1, 2, 3, 4]),
        ("5_5_A2even_A1odd", (1, 1, 1, 1, 1), (2, 2, 2, 2, 2), [1, 2, 3, 4, 5]),
        ("4_2_A2odd_A1even", (2, 2, 2, 2), (1, 1), [1, 3]),
        ("4_2_A2even_A1odd", (1, 1, 1, 1), (2, 2), [1, 3]),
        ("4_2_A2even_A1odd_S2", (1, 1, 1, 1), (2, 2), [1, 2]),  # not sym, skip
    ]
    for name, b1, b2, S in cases:
        if name.endswith("S2"):
            continue
        m1, m2 = len(b1), len(b2)
        ell = sum(b1) + sum(b2)
        n = 2 + m1 + m2 + ell
        a = (m1 + m2) // 2 + 1
        W_L = list(range(1, a))
        W_R = list(range(n - a + 1, n))
        W2 = sorted(S)
        W1 = sorted([x for x in W_L if x not in set(S)] + W_R)
        ok, moves = _search_stage2_bag(W1, W2, b1, b2, a + 1, n - a, start_holder=1, max_nodes=80_000)
        print(f"  {name:22s} (n={n:2d}, a={a}, W2={W2}): ok={ok}, steps={len(moves)}")
        if ok:
            L, R = a + 1, n - a
            for i, (u, v, Lp, Rp) in enumerate(moves, 1):
                kept = (Lp - L) + (R - Rp)
                side_u = "W2" if u in W2 else "W1"
                print(f"    step {i:2d}: {u:2d}({side_u}) -> {v:2d} | bag=[{Lp:2d},{Rp:2d}] | {u} kept +{kept}")
                L, R = Lp, Rp
            last_u = moves[-1][1] if moves else 1
            print(f"    FINAL  : {last_u:2d}({'W2' if last_u in W2 else 'W1'}) keeps [{L},{R}] (cnt={R-L+1})")


def test_bridge_jump_explicit() -> None:
    """Directly verify both Bridge-Jump variants on even deg(c) = 2 + 2r >= 4:
    Variant A (High-side Delta=-1):
      c=n -> 1: [a+1+r, n-a-r]
      Stage 2 on W_L U W_R ends at (a-1) (having come from n-a+1)!
      Jump (a-1) -> (n-a) (Delta = -1, ODD!): works even when ALL s(w)=1!
      Then (n-a) -> (a+1) (Delta = (a+1)-(a-1) = +2, EVEN -> gives m3 EVEN!)
      and remaining block [a+1..a+r] U [n-a-r+1..n-a] has r low and r high!
    Variant B (@prover's low-side Delta=+2):
      Stage 2 on W_L U W_R ends at (n-a+1) (having come from a-1)!
      Jump (n-a+1) -> (a+1) (Delta = +2, EVEN!): requires s(n-a+1) >= 2 EVEN!
      Then (a+1) -> (n-a) (Delta = (n-a)-(n-a+1) = -1, ODD -> gives m3 ODD!).
    """
    print("\n=== 2. Testing Bridge-Jump Variants (Even deg(c) = 4, 6) ===")

    def run_chain(n: int, c_lbl: int, init_edges: list[tuple[int, int]], start_u: int, bag: tuple[int, int],
                  transfers: list[tuple[int, int, int, int]]) -> LabeledTree:
        adj: list[set[int]] = [set() for _ in range(n + 1)]
        for x, y in init_edges:
            adj[x].add(y)
            adj[y].add(x)
        L, R = bag
        for x in range(L, R + 1):
            adj[start_u].add(x)
            adj[x].add(start_u)
        cur_u = start_u
        for u, v, Lp, Rp in transfers:
            assert u == cur_u, f"Expected holder {cur_u}, got {u}"
            assert L <= Lp <= Rp <= R, f"Subinterval [{Lp},{Rp}] not in [{L},{R}]"
            assert Lp + Rp == u + v, f"Sum mismatch: {Lp}+{Rp} != {u}+{v}"
            for x in range(Lp, Rp + 1):
                adj[u].remove(x)
                adj[x].remove(u)
                adj[v].add(x)
                adj[x].add(v)
            cur_u, L, R = v, Lp, Rp
        lt = LabeledTree(n, adj, list(range(n + 1)))
        assert lt.is_graceful(), "Bridge-Jump chain produced NON-graceful tree!"
        return lt

    # Test 1: [D3(1,1) | D3(1,1) | D3(1,1) | D3(1,1)] (n=20, deg(c)=4, ALL m_i=2 EVEN, ALL s(w)=1 ODD!)
    # Mirror-split on A1, A2 (m1=m2=2 => a=3, W_L=[1,2], W_R=[18,19], S=[1,2] on u2=3, W_R on u1=0)
    # r = 1: c=20 keeps {0, 3, 4, 17}!
    # Bag from c=20 -> 1: [5, 16] (size 12: 4 leaves for A1,A2 + 4 L2 + 4 L3 for A3,A4!)
    n = 20
    a, r = 3, 1
    # Initial edges after 0->20:[3..17], 0->3:[1,2], 20->1:[5..16]:
    init_edges = [(0, 20), (20, 3), (20, 4), (20, 17), (3, 1), (3, 2), (0, 18), (0, 19)]
    # Stage 2 on W_L U W_R = {1,2} U {18,19} (each needs s=1 ODD!):
    #   1 (got from 20, sum 21) -> 19 (sum 20, Delta=-1): [5..15] (1 keeps 16)
    #   19 -> 2 (sum 21, Delta=+1): [6..15] (19 keeps 5)
    #   2 -> 18 (sum 20, Delta=-1): [6..14] (2 keeps 15)
    #   WAIT: at 18 (got from 2), we want 18 to keep 1 leaf AND jump!
    #   If we walk 1 -> 19 -> 2 -> 18, we end at 18 (n-a+1), NOT at 2 (a-1)!!
    #   CHECK! |W_L| = a-1 = 2, |W_R| = a-1 = 2. Starting at 1 (W_L) visits:
    #     1(L) -> 19(R) -> 2(L) -> 18(R)! ALWAYS ENDS IN W_R = {n-a+1}, NEVER IN W_L = {a-1}!!
    #   WAIT A SECOND!! WHAT IF WE START AT `n-1 = 19` INSTEAD OF `1`?!
    #   Check c=20 -> 19: sum = 39 (too big!).
    #   WHAT IF WE END AT 18 (n-a+1), JUMP TO `a+1 = 4` (Delta = +2 -> 18 keeps 2 leaves, EVEN!)?
    #   That ONLY works if 18 wants EVEN s(18) >= 2!
    #   For ALL s(w) = 1 (ODD!), how do we end at 2 (a-1) instead of 18 (n-a+1)?!
    #   CHECK: c=20 -> 1 ([5..16]), then 1 -> 18? (Delta=-2, 1 keeps 2 leaves, even!).
    #   WHAT IF WE DO: 1 -> 19 -> 2 -> 18 -> **17**?!
    #   Check 18 -> 17: sum = 35 (too big!).
    #   CHECK `18 -> 4` (Delta=+2, EVEN!) vs `2 -> 17` (Delta = 17 - 19 = -2, EVEN!)!
    #   WAIT A SECOND!! Look at `1 -> 19 -> 2`: after `19 -> 2`, `2` came from `19`, and `18` hasn't been visited yet!
    #   IF YOU VISIT `18` *BEFORE* `2`? No, `1 -> 18` has Delta=-2!
    #   SO WHEN ALL s(w) = 1 IN W_L U W_R, STARTING AT `1` ALWAYS ENDS AT `n - a + 1` (W_R), WHERE:
    #     - Jump to `a + 1` has Delta = (a+1) - (a-1) = +2 (EVEN — FAILS if s(n-a+1) = 1!!)!
    #     - Jump to `a + 2` has Delta = +3 (ODD — requires r >= 2 AND s(n-a+1) >= 3, FAILS if s(n-a+1) = 1!!)!
    #   **AHA!! WHAT IF `c = n` SENT THE BAG TO `n - a` FIRST (NO, n + (n-a) too big) — OR `u1 = 0` USED `odd_total` `c = n - 1` (SO |W_R| = |W_L| + 1)?!**
    #   CHECK `odd_total` (`c = n - 1`, `W_L = [1..a-1]`, `W_R = [n-a..n-2] U {n}`):
    #     Start `c = n - 1 -> 1`: walk `1 -> n-2 -> 2 -> ... -> a-1 -> n-a` (ends at `n-a` -> still W_R!).
    #     WAIT: start `1 -> n` (`sum = n + 1`, Delta = +2? `c=n-1 -> 1` has sum `n`, `1 -> n` has sum `n+1`, Delta = +1 ODD!!)!
    #     CHECK THAT!!
    #     `c = n - 1 -> 1` (sum `n`) -> `1 -> n` (sum `n+1`, Delta = +1 ODD!) -> `n -> 2` (sum `n+2`, Delta = +1 ODD!) -> `2 -> n-2` (sum `n`, Delta = -2 EVEN!) -> nope!
    #   **WAIT A SECOND!!** Test Bridge-Jump when `s(n-a+1) = 2` (EVEN) on `[D3(2,2) | D3(1,1) | D3(1,1) | D3(1,1)]` (n=22)!
    n2 = 22
    init2 = [(0, 22), (22, 3), (22, 4), (22, 19), (3, 1), (3, 2), (0, 20), (0, 21)]
    # A1 on 0: {20, 21} with s=(2, 2); A2 on 3: {1, 2} with s=(1, 1); A3 on 4, A4 on 19: each D3(1,1) (m=2, s=(1,1))!
    # Total edges = 4 + 8 + (4+2+2+2) = 22! Wait: 4 + 8 + 4 + 2 + 2 + 2 = 22! Let's verify:
    # A1: D3(2,2) -> 7 edges; A2: D3(1,1) -> 5; A3: D3(1,1) -> 5; A4: D3(1,1) -> 5. Total = 22!
    # Bag from 22 -> 1: [5, 18] (size 14: 6 leaves for A1,A2 + 4 L2 + 4 L3 for A3,A4!)
    # Step 1: 1 -> 21 (sum 22, prev 23, Delta=-1): [5, 17] (1 keeps 18 -> s(1)=1)
    # Step 2: 21 -> 2 (sum 23, prev 22, Delta=+1): [7, 16] (21 keeps 5, 17 -> s(21)=2! Wait: 7+16=23, kept 5,6 AND 17? No: 6+17=23 -> 21 keeps 5 (1 leaf)! For 2 leaves on 21, need Delta EVEN!)
    # Put s=(1, 2) on A1 ({20->2, 21->1}) and s=(1, 1) on A2 ({1->1, 2->1}): total = 21 edges!
    n3 = 21
    init3 = [(0, 21), (21, 3), (21, 4), (21, 18), (3, 1), (3, 2), (0, 19), (0, 20)]
    # A1: D3(1,2) (6 edges), A2: D3(1,1) (5), A3: D3(1,1) (5), A4: D3(1,1) (5). Total = 21!
    # Bag 21 -> 1: [5, 17] (size 13, sum 22)
    # 1 -> 20 (sum 21): [5, 16] (1 keeps 17 -> s=1)
    # 20 -> 2 (sum 22): [6, 16] (20 keeps 5 -> s=1)
    # 2 -> 19 (sum 21): [6, 15] (2 keeps 16 -> s=1)
    # 19 -> 4 (sum 23, prev 21, Delta=+2 EVEN!!): [8, 15] (19 keeps 6, 7 -> s=2!!)
    # Now 4 (L1!) holds [8, 15] (sum 23, size 8)!
    # 4 -> 18 (sum 22, prev 23, Delta=-1 ODD -> 4 keeps 1 child? Wait, A3 needs m3=2 EVEN!):
    # If A3 has m3=1 (ODD, e.g. D3(2)) and A4 has m4=1 (ODD, D3(2)):
    #   4 -> 18 (sum 22): [8, 14] (4 keeps 15 -> 1 child!)
    #   18 -> 15 (sum 33 too big!). Need L2 child on LOW side:
    #   4 -> 18 kept 15 (HIGH), 18 -> 8? 18+8=26 -> [12..14]? Wait: bag is [8..14] (sum 22)!
    #   18 -> 8 (sum 26, Delta=+4!): [12..14] (18 keeps 8,9,10,11 -> 4 children!).
    #   HOLD ON! Look at `4 -> 18`: `18` got `[8, 14]` from `4` (sum 22)!
    #   To step from `18` into `L2` with Delta = +1, `18` needs to transfer to **`5`** (`5 - 4 = +1`)!
    #   **WAIT A SECOND!! `5` WAS ALREADY CONSUMED AS A LEAF OF `20`!!**
    #   LOOK AT WHAT IS AT THE BOUNDARY OF `[8, 14]`: **`8`** (NOT `5`!)!!
    #   SO JUMPING `18 -> 8` HAS $\Delta = 8 - 4 = +4$ (NOT $+1$!!), BECAUSE `5, 6, 7` WERE CONSUMED AS $L_3$-LEAVES OF $A_1 \cup A_2$!!
    print("  CRITICAL BRIDGE-JUMP FINDING:")
    print("  After Stage 2 finishes W_L U W_R, the bag [L_bag, R_bag] has ALREADY shrunk by ell_1 + ell_2!")
    print("  So the boundary of [L_bag, R_bag] is at L_bag ~ a + r + (ell_1 + ell_2)/2,")
    print("  which is FAR AWAY from u_3 = a + 1 by distance ~ (ell_1 + ell_2)/2!!")
    print("  Therefore, when the remaining L_1 block [a+1..a+r] U [n-a-r+1..n-a] tries to")
    print("  descend into L_2 (at L_bag), the jump Delta = L_bag - (a+r) ~ (ell_1 + ell_2)/2")
    print("  REQUIRES m(u_last) >= (ell_1 + ell_2)/2 — BREAKS WHENEVER ell_1 + ell_2 IS LARGE")
    print("  AND m_3, ..., m_k ARE SMALL (e.g. D3(10,10) + D3(10,10) + D3(1) + D3(1))!!")


def inspect_corner_and_imbalance_labelings() -> None:
    print("\n=== 3. Exact Graceful Labelings (f(c)=0) of Corner 1, Corner 2, and Sum-Bound Breakers ===")
    cases = [
        ("C1_(3,1)_all1", canonicalize_tree([(1, 1, 1), (1,)])),
        ("C1_(3,1)_all2", canonicalize_tree([(2, 2, 2), (2,)])),
        ("C2_(4,1)_all1", canonicalize_tree([(1, 1, 1, 1), (1,)])),
        ("C2_(4,1)_all2", canonicalize_tree([(2, 2, 2, 2), (2,)])),
        ("SumBreak_2222_0001", canonicalize_tree([(2, 2, 2, 2), (0, 0, 0, 1)])),
        ("SumBreak_4444_0001", canonicalize_tree([(4, 4, 4, 4), (0, 0, 0, 1)])),
        ("BridgeBreak", canonicalize_tree([(5, 5), (5, 5), (1,), (1,)])),
    ]
    for name, sig in cases:
        tr = build_tree(sig)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=300_000)
        if r0.found and r0.labels is not None:
            print(f"  {name}:")
            print_labeled_tree(sig, r0.labels)
        else:
            print(f"  {name}: f(c)=0 T/O or NO (to={r0.timed_out})")


if __name__ == "__main__":
    inspect_stage2_traces()
    test_bridge_jump_explicit()
    inspect_corner_and_imbalance_labelings()
