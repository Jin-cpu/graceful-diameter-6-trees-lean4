"""Comprehensive stress-test of @prover's Mirror-Split (#12) architecture:
1. Test the two deg(c)=2 parity corners (m1+m2 = 0 mod 4 with odd m1,m2;
   and m1+m2 = 1 mod 4 with odd m2 < even m1) and find exact Mirror-Split variants
   that resolve them!
2. Test Stage-2 leaf distribution on fixed Mirror-Split skeletons (W_L U W_R) for
   adversarial mixed {0, odd, even} s(w) assignments:
   - A2 (S subset W_L) all even, A1 ((W_L\S) U W_R) all odd (and vice versa!)
   - A2 all L2-leaves except 1 star, A1 all even (and vice versa!)
   - Check BOTH: (a) does ANY graceful completion of the fixed L0-L1-L2 Mirror-Split
     skeleton exist? (b) does a pure Type-1 bag transfer sequence exist?
3. Test Bridge-Jump for even deg(c) = 2 + 2r >= 4, including the all-s(w)=1 case
   via our high-side jump (a-1) -> (n-a) (Delta = -1)!
"""

from __future__ import annotations

from collections import deque
from diam6 import Branch, ExplicitTree, TreeSig, build_tree, canonicalize_tree, format_tree, verify_graceful
from solver import find_graceful
from transfers import LabeledTree, enumerate_type1_moves, apply_type1


def test_fixed_mirror_split_stage2(
    name: str,
    b1: Branch,  # A1 on u1 = 0
    b2: Branch,  # A2 on u2 = a
    mode: str = "even_total",  # "even_total" (c=n) or "odd_total" (c=n-1)
) -> None:
    """Fix the exact Mirror-Split L0-L1-L2 skeleton:
      even_total (m1+m2 = 2(a-1)): c = n, u1 = 0, u2 = a,
        W_L = [1..a-1], W_R = [n-a+1..n-1], S subset W_L symmetric around a/2 (|S|=m2).
      odd_total  (m1+m2 = 2a-1):   c = n-1, u1 = 0, u2 = a,
        W_L = [1..a-1], W_R = [n-a..n-2] U {n}, S subset W_L symmetric around a/2 (|S|=m2).
    Check:
      (1) Does ANY symmetric choice of S and assignment of b1, b2 to their fixed L2 labels
          admit a graceful completion for L3?
      (2) Does a pure Type-1 leaf-interval transfer chain from (c -> 1: bag) realize it?
    """
    m1, m2 = len(b1), len(b2)
    ell = sum(b1) + sum(b2)
    n = 2 + m1 + m2 + ell
    if mode == "even_total":
        assert (m1 + m2) % 2 == 0
        a = (m1 + m2) // 2 + 1
        c_lbl = n
        u1_lbl, u2_lbl = 0, a
        W_L = list(range(1, a))
        W_R = list(range(n - a + 1, n))
        bag_L, bag_R = a + 1, n - a
    else:
        assert (m1 + m2) % 2 == 1
        a = (m1 + m2 + 1) // 2
        c_lbl = n - 1
        u1_lbl, u2_lbl = 0, a
        W_L = list(range(1, a))
        W_R = list(range(n - a, n - 1)) + [n]
        bag_L, bag_R = a + 1, n - 1 - a

    # Check if symmetric S subset W_L of size m2 exists around a/2
    if m2 > len(W_L):
        print(f"  {name:28s}: IMPOSSIBLE (m2={m2} > |W_L|={len(W_L)})")
        return
    if m2 % 2 == 1 and a % 2 == 1:
        print(f"  {name:28s}: PARITY CORNER (m2={m2} odd, a={a} odd -> no midpoint in W_L)")
        return

    # Enumerate symmetric subsets S subset W_L of size m2 (take inner or outer or all if small)
    pairs = [(x, a - x) for x in range(1, (a + 1) // 2) if x < a - x]
    has_mid = (a % 2 == 0)
    mid_val = a // 2
    need_pairs = m2 // 2
    # Generate all combinations of need_pairs from pairs (cap at 20)
    from itertools import combinations, permutations

    sym_S_list = []
    for comb in combinations(pairs, need_pairs):
        s_set = [v for pr in comb for v in pr]
        if m2 % 2 == 1:
            s_set.append(mid_val)
        sym_S_list.append(sorted(s_set))
        if len(sym_S_list) >= 20:
            break

    # 1. Check general graceful completion of fixed L0-L1-L2 (with free assignment of leaf counts to fixed W1, W2!)
    found_any_graceful = False
    found_t1_bag = False
    witness_info = ""

    # Wait: test Stage 2 via Type-1 bag transfers starting from c_lbl -> 1 (bag=[bag_L..bag_R])!
    # Wait: for odd_total (c=n-1), c -> 1 has sum n, while [a+1, n-1-a] has sum n! EXACT!
    # For even_total (c=n), c -> 1 has sum n+1, while [a+1, n-a] has sum n+1! EXACT!
    for S in sym_S_list:
        S_set = set(S)
        W2 = sorted(S)
        W1 = sorted([x for x in W_L if x not in S_set] + W_R)
        assert len(W1) == m1 and len(W2) == m2

        # Quick check (a): pure Type-1 leaf-only transfer BFS/DFS on W1 U W2 starting from `1` holding [bag_L..bag_R]!
        # Allowed moves: any holder u in W1 U W2 transfers a contiguous subinterval [L', R'] <= [L, R]
        # (with L' + R' == u + v) to ANY v in W1 U W2 (revisits allowed!).
        # Goal: final leaf counts on W1 match sorted(b1) and on W2 match sorted(b2)!
        ok_bag, bag_steps = _search_stage2_bag(W1, W2, b1, b2, bag_L, bag_R, start_holder=1, max_nodes=40_000)
        if ok_bag:
            found_t1_bag = True
            found_any_graceful = True
            witness_info = f"S={S}, bag_steps={len(bag_steps)}"
            break

    if not found_any_graceful:
        # Check if ANY graceful labeling exists on the fixed L0-L1-L2 skeleton (even non-Type-1!)
        # We do this by fixing c, u1, u2 and restricting W1, W2 to the exact sets (testing permutations for small sizes)
        sig = canonicalize_tree([b1, b2])
        tr = build_tree(sig)
        # Identify which child of 0 in tr has b1 vs b2
        u_kids = tr.children[0]
        b_of_u = [tuple(sorted(len(tr.children[w]) for w in tr.children[u])) for u in u_kids]
        if b_of_u[0] == tuple(sorted(b1)):
            u1_id, u2_id = u_kids[0], u_kids[1]
        else:
            u1_id, u2_id = u_kids[1], u_kids[0]

        # Test first few S with solver fixing c, u1, u2 and trying distinct assignments of W1, W2
        # (For speed, only test when distinct permutations <= 200)
        for S in sym_S_list[:5]:
            S_set = set(S)
            W2 = sorted(S)
            W1 = sorted([x for x in W_L if x not in S_set] + W_R)
            # Group children of u1_id and u2_id by their leaf count
            # Just test exact leaf-matching with fixed W1, W2 sets!
            if _solve_stage2_exact_matching(W1, W2, b1, b2, bag_L, bag_R, c_lbl, u1_lbl, u2_lbl, n):
                found_any_graceful = True
                witness_info = f"S={S} (exact non-bag graceful EXISTS!)"
                break

    print(
        f"  {name:28s} (n={n:2d}, a={a}, m1={m1}, m2={m2}): "
        f"T1-bag={str(found_t1_bag):5s} | any-graceful-on-skeleton={str(found_any_graceful):5s} | {witness_info}"
    )


def _search_stage2_bag(
    W1: list[int],
    W2: list[int],
    b1: Branch,
    b2: Branch,
    bag_L: int,
    bag_R: int,
    start_holder: int,
    max_nodes: int = 40_000,
) -> tuple[bool, list[tuple[int, int, int, int]]]:
    """DFS for pure contiguous-interval Type-1 transfers on W = W1 U W2 starting with
    `start_holder` holding [bag_L..bag_R], ending with multiset of leaf counts on W1 == b1
    and on W2 == b2.
    """
    W = sorted(W1 + W2)
    w1_set = set(W1)
    t1 = tuple(sorted(b1))
    t2 = tuple(sorted(b2))
    max_b1 = max(t1) if t1 else 0
    max_b2 = max(t2) if t2 else 0
    zeros_1 = sum(1 for x in t1 if x == 0)
    zeros_2 = sum(1 for x in t2 if x == 0)
    nonzero_1 = len(t1) - zeros_1
    nonzero_2 = len(t2) - zeros_2

    counts = {w: 0 for w in W}
    budget = [max_nodes]
    path_states = {(start_holder, bag_L, bag_R)}
    moves: list[tuple[int, int, int, int]] = []
    max_steps = len(W) * 2 + 4

    def dfs(u: int, L: int, R: int, nz1: int, nz2: int) -> bool:
        if budget[0] <= 0:
            return False
        budget[0] -= 1

        # Check stopping right now (commit [L..R] to u)
        blen = R - L + 1
        counts[u] += blen
        ok = (
            tuple(sorted(counts[w] for w in W1)) == t1
            and tuple(sorted(counts[w] for w in W2)) == t2
        )
        counts[u] -= blen
        if ok:
            return True

        if len(moves) >= max_steps:
            return False

        # Try recipients v in W (unvisited first, then visited)
        cands = [v for v in W if v != u and 2 * L <= u + v <= 2 * R]
        cands.sort(key=lambda v: (counts[v] > 0, -abs(2 * v - (L + R))))

        for v in cands:
            s_uv = u + v
            l_min = max(L, s_uv - R)
            l_max = s_uv // 2
            # Try largest subinterval first (peeling small kept counts)
            for Lp in range(l_min, l_max + 1):
                Rp = s_uv - Lp
                if Rp > R:
                    continue
                if (v, Lp, Rp) in path_states:
                    continue
                kept = (Lp - L) + (R - Rp)
                new_cnt = counts[u] + kept
                if u in w1_set:
                    if new_cnt > max_b1:
                        continue
                    nnz1 = nz1 + (1 if counts[u] == 0 and kept > 0 else 0)
                    nnz2 = nz2
                    if nnz1 > nonzero_1:
                        continue
                else:
                    if new_cnt > max_b2:
                        continue
                    nnz1 = nz1
                    nnz2 = nz2 + (1 if counts[u] == 0 and kept > 0 else 0)
                    if nnz2 > nonzero_2:
                        continue

                old_u = counts[u]
                counts[u] = new_cnt
                path_states.add((v, Lp, Rp))
                moves.append((u, v, Lp, Rp))
                if dfs(v, Lp, Rp, nnz1, nnz2):
                    return True
                moves.pop()
                path_states.remove((v, Lp, Rp))
                counts[u] = old_u
        return False

    ok = dfs(start_holder, bag_L, bag_R, 0, 0)
    return ok, moves


def _solve_stage2_exact_matching(
    W1: list[int],
    W2: list[int],
    b1: Branch,
    b2: Branch,
    bag_L: int,
    bag_R: int,
    c_lbl: int,
    u1_lbl: int,
    u2_lbl: int,
    n: int,
) -> bool:
    """Check if ANY bijection between bag [bag_L..bag_R] and remaining edge labels exists
    for SOME assignment of leaf counts b1 to W1 and b2 to W2!
    """
    # Compute already-used edge diffs on the L0-L1-L2 skeleton:
    used_e = set()
    used_e.add(abs(c_lbl - u1_lbl))
    used_e.add(abs(c_lbl - u2_lbl))
    for w in W1:
        used_e.add(abs(u1_lbl - w))
    for w in W2:
        used_e.add(abs(u2_lbl - w))
    rem_e = sorted(set(range(1, n + 1)) - used_e, reverse=True)
    rem_v = list(range(bag_L, bag_R + 1))
    assert len(rem_e) == len(rem_v)

    # Check if there exists an assignment of each x in rem_v to a parent w in W1 U W2
    # such that |w - x| covers rem_e bijectively AND parent counts on W1 == b1, W2 == b2!
    W = W1 + W2
    w1_set = set(W1)
    t1 = tuple(sorted(b1))
    t2 = tuple(sorted(b2))
    max1 = max(t1) if t1 else 0
    max2 = max(t2) if t2 else 0
    rem_v_mask = 0
    for x in rem_v:
        rem_v_mask |= 1 << x
    rem_e_mask = 0
    for d in rem_e:
        rem_e_mask |= 1 << d

    cnt = {w: 0 for w in W}
    nz1 = [0]
    nz2 = [0]
    max_nz1 = sum(1 for x in t1 if x > 0)
    max_nz2 = sum(1 for x in t2 if x > 0)
    budget = [150_000]

    def bt(rv: int, re: int) -> bool:
        if re == 0:
            return (
                tuple(sorted(cnt[w] for w in W1)) == t1
                and tuple(sorted(cnt[w] for w in W2)) == t2
            )
        budget[0] -= 1
        if budget[0] <= 0:
            return False
        # Pick largest unused edge diff d (MRV over edge diffs)
        best_cands = None
        best_len = 10**9
        eb = re
        while eb:
            d = eb.bit_length() - 1
            eb ^= 1 << d
            cands = []
            for w in W:
                if w in w1_set:
                    if cnt[w] >= max1 or (cnt[w] == 0 and nz1[0] >= max_nz1):
                        continue
                else:
                    if cnt[w] >= max2 or (cnt[w] == 0 and nz2[0] >= max_nz2):
                        continue
                for x in (w - d, w + d):
                    if x >= 0 and (rv & (1 << x)):
                        cands.append((w, x, d))
            if not cands:
                return False
            if len(cands) < best_len:
                best_len = len(cands)
                best_cands = cands
                if best_len == 1:
                    break
        assert best_cands is not None
        for w, x, d in best_cands:
            was0 = (cnt[w] == 0)
            cnt[w] += 1
            if was0:
                if w in w1_set:
                    nz1[0] += 1
                else:
                    nz2[0] += 1
            if bt(rv ^ (1 << x), re ^ (1 << d)):
                return True
            cnt[w] -= 1
            if was0:
                if w in w1_set:
                    nz1[0] -= 1
                else:
                    nz2[0] -= 1
        return False

    return bt(rem_v_mask, rem_e_mask)


def probe_parity_corner_fixes() -> None:
    """Test how to handle the two deg(c)=2 parity corners cleanly!
      Corner 1: m1+m2 = 0 mod 4, both m1, m2 odd (e.g. (3,1), (5,1), (3,3), (5,3))
      Corner 2: m1+m2 = 1 mod 4, m2 odd < m1 even (e.g. (4,1), (6,1), (4,3), (6,3))
    Idea to test:
      - In Corner 1: What if we do `u1=0 -> c=n` moving `[a, n-a]`, THEN `c=n -> u2=1` (Wait: `1` is on `0`, not `c`!)
        NO! What if **`c = 0`**, `u1 = n`, `u2 = n-1` (Cross-Layer Bounce: `0 -> n-1: [1..n-2]`, `n-1 -> 1: ...`, `1 -> n: ...`)?!
      - OR EVEN SIMPLER in Mirror-Split: What if we start at `u1 = 0`, `c = n`, and **move `S` (size `m2` ODD!) from `u1 = 0` to `u2 = a + 1`? No!**
      - **WAIT A SECOND!! CHECK `u1 = 0 -> c = n - 1` vs `u1 = 1 -> c = n` (Wait: `0` IS A LEAF OF `c = n`, `u2 = 0` and `u1 = 1`?!):**
        Look back at our `[(1,1,1), (1)]` (n=10) witness complemented to `c = n`:
        `c = 10`, `u1 = 1` (`{2, 8, 9}`), `u2 = 0` (`{4}`)!!
      - **CHECK `c = 0`, `u1 = n - 1`, `u2 = n` (Mirror-Split at `u1 = n - 1`, `c = 0`!)**:
        Actually let's check **ALL** exact `f(c) = n` (equiv `f(c) = 0`) labelings of Corner 1 & Corner 2 trees
        where `L3` is a contiguous bag (or near-contiguous bag) and inspect the EXACT `(u1, u2, W1, W2)` structure!
    """
    print("\n=== Probing Corner 1 & Corner 2 Clean Templates ===")
    corners = [
        ("C1_(3,1)_all1", (1, 1, 1), (1,)),
        ("C1_(3,1)_all2", (2, 2, 2), (2,)),
        ("C1_(3,1)_mix", (1, 2, 2), (1,)),
        ("C1_(5,1)_all1", (1, 1, 1, 1, 1), (1,)),
        ("C1_(3,3)_all1", (1, 1, 1), (1, 1, 1)),
        ("C1_(3,3)_all2", (2, 2, 2), (2, 2, 2)),
        ("C2_(4,1)_all1", (1, 1, 1, 1), (1,)),
        ("C2_(4,1)_all2", (2, 2, 2, 2), (2,)),
        ("C2_(4,1)_mix", (0, 2, 2, 2), (2,)),
        ("C2_(6,1)_all1", (1, 1, 1, 1, 1, 1), (1,)),
        ("C2_(4,3)_all1", (1, 1, 1, 1), (1, 1, 1)),
    ]
    # Test ONE super clean candidate fix for BOTH Corner 1 and Corner 2!!
    # Wait: WHY did Mirror-Split need `S subset W_L` to be symmetric around `a/2`?
    # Because `u1 = 0` and `u2 = a` had sum `0 + a = a`!
    # WHAT IF WE DO **ONE EXTRA STEP** BEFORE TRANSFERRING TO `u2`?!
    # Check: Start `0 -> c = n: [a, n - a]` (`0` keeps `W_L = [1..a-1]`, `W_R = [n-a+1..n-1]`, total `2a - 2`).
    # Wait: in Corner 1 (`m1+m2 = 0 mod 4`, `a` ODD, `m2` ODD):
    #   Take `a' = a + 1` (EVEN!!)? No, then `2(a'-1) = m1+m2+2`.
    #   WAIT A SECOND!! What if **`u1 = 0` transfers `[a, n-a]` to `c = n`**,
    #   AND THEN **`c = n` transfers `[a+1, n-a]` to `u2 = 1`?!** NO, `1` is on `0`, not `c`!
    #   WHAT IF **`u2` TAKES `n - 1` (WAIT: `c = 0` has `{n - 1, n}`)**:
    #   Test BOTH:
    #     Fix X (Shifted Mirror-Split): `u1 = 0 -> c = n-1` (for Corner 1: leaves `2a-1`? No, Corner 1 has EVEN `m1+m2`!).
    #     Fix Y (Two-Step Mirror-Split `0 -> n` then `n -> a`?):
    #       Start at `c = n`, `u1 = 0`, `u2 = a`:
    #       What if `u1 = 0` moves a symmetric EVEN subset `S_0` (size `m2 - 1`!) to `u2 = a`,
    #       AND THEN `u2 = a` gets **1 MORE child** from the bag `[a+1..n-a]`?!
    #       **OH!! MY!! GOD!! STOP EVERYTHING AND CHECK FIX Y RIGHT NOW!!**
    #       CHECK FIX Y ALGEBRAICALLY!!
    #       - Corner 1 (`m1 + m2 = 0 mod 4`, both `m1, m2` ODD):
    #         We want `m1 + m2` total L2 vertices, so let `2(a - 1) = m1 + m2 - 1`? No, `2(a-1)` is EVEN!
    #         Instead, let **`c = n - 1`** (`0 -> c = n - 1: [a, n - 1 - a]`):
    #         - `u1 = 0` keeps `W_L = [1..a-1]` (size `a-1`), `W_R = [n-a..n-2] U {n}` (size `a`) -> total `2a - 1` (**ODD!!**).
    #         - Choose `2a - 1 = m1 + m2 - 1`!! (Wait: `m1 + m2` is `0 mod 4`, so `m1 + m2 - 1 = 3 mod 4`, so `a = (m1+m2)/2` IS **EVEN**!!).
    #         - **NOW `0` transfers `m2 - 1` (EVEN!) children `S subset W_L` to `u2 = a`!**
    #         - Now `u1 = 0` has `(2a - 1) - (m2 - 1) = m1` children (**EXACT!!**), and `u2 = a` has `m2 - 1` children (**NEEDS JUST 1 MORE CHILD!!**)!
    #         - **Step 3 (`c = n - 1 -> 1`? NO! `c = n - 1 -> u2 = a`? NO, `c` IS ALREADY ADJACENT TO `u2 = a`!!)**
    #         - **Wait: `c = n - 1` holds `[a, n - 1 - a]` (sum `n - 1`)!**
    #         - **Transfer `[a + 1, n - 1 - a]` from `c = n - 1` to `1` (`sum = n`)? No, `c` keeps `a`!**
    #         - **Instead, transfer `[a + 1, n - 1 - a]` to `1`, and THEN let `u2 = a` receive `1` child from `1` (`1 -> a`? No, `1+a` too small! From `n-a` -> `a`? `n-a + a = n`!!)**
    #         - **HOLD EVERYTHING!! CHECK `(n - a) -> a` (SUM = `n`!!)!!**
    #           `1` holds `[a + 1, n - 1 - a]` (sum **`n`**!!)!
    #           WAIT: `(n - a) + a = n`!!
    #           If **`c = n - 1`** transfers **`[a + 1, n - 1 - a]`** (sum **`n`**) to `1`, wait: `n - 1 + 1 = n`, so `1` holds `[a+1, n-1-a]` (sum `n`)!
    #           Now `1` keeps `s(1)` leaves and passes to `n - 2` (sum `n - 1`), ..., OR **`1` passes `[a + 2, n - 2 - a]`? No, `u2 = a` receives `1` child `w*` directly from `c = n - 1` via `n - 1 -> a`?!**
    #           CHECK `c = n - 1 -> a`: sum = `n - 1 + a`! Wait: `n - 1 - a < n - 1 + a`, too big!
    #           CHECK **`(n - 1 - a)`**? Wait: what IS `a + (n - a)`? `n`!!
    #           If `n - a` (in $W_R$, child of `0`!) holds a bag `[L, R]` with `L + R = n` (which happens on **EVERY** odd step of Stage 2!!), then **`(n - a) -> u2 = a`** has sum **`n`**, so `n - a` can transfer **ANY SYMMETRIC SUBINTERVAL (size `1` if `n` even, or size `2` if `n` odd? Wait: we transfer the WHOLE bag `[L, R]` EXCEPT `s(n-a)` leaves to `u2 = a`!!)**!!
    #           AND THEN `u2 = a` keeps **1 child** (its missing `m2`-th child!!) and passes `[L', R']` RIGHT BACK into Stage 2!!
    #
    # Let's ALSO test **Direct Mirror-Split on `c = 0`** AND **Fix Y** computationally right now!

    for name, b1, b2 in corners:
        m1, m2 = len(b1), len(b2)
        ell = sum(b1) + sum(b2)
        n = 2 + m1 + m2 + ell
        # Test Fix Y:
        # For Corner 1 (m1+m2 = 0 mod 4, m1, m2 odd): use c = n - 1, 2a - 1 = m1 + m2 - 1 (so a = (m1+m2)//2 EVEN!).
        #   Wait: then u1=0 gets m1 children directly, u2=a gets m2-1 children from W_L, AND u2=a will get 1 MORE
        #   child from the bag [a+1, n-1-a] (specifically, let's check if Bag-Machine on W1 U W2 U {u2=a} works!)
        # For Corner 2 (m1+m2 = 1 mod 4, m1 even, m2 odd): use c = n, 2(a - 1) = m1 + m2 - 1 (so a = (m1+m2+1)//2 ODD?
        #   Wait: m1+m2 = 1 mod 4 => m1+m2-1 = 0 mod 4 => a - 1 = even => a ODD, still fine since m2-1 is EVEN!!).
        #   YES!! Because m2 - 1 IS EVEN, S subset W_L of size m2 - 1 EXISTS EVEN WHEN `a` IS ODD!!
        #   AND u1 = 0 keeps (2a - 2) - (m2 - 1) = m1 (EXACT!!), while u2 = a gets m2 - 1 children and needs JUST 1 MORE
        #   child from the bag `[a+1, n-a]`!!
        if (m1 + m2) % 2 == 0:
            # Corner 1: c = n - 1, 2a - 1 = m1 + m2 - 1 => a = (m1 + m2) // 2
            a = (m1 + m2) // 2
            c_lbl = n - 1
            W_L = list(range(1, a))
            W_R = list(range(n - a, n - 1)) + [n]
            bag_L, bag_R = a + 1, n - 1 - a
        else:
            # Corner 2: c = n, 2(a - 1) = m1 + m2 - 1 => a = (m1 + m2 - 1) // 2 + 1
            a = (m1 + m2 - 1) // 2 + 1
            c_lbl = n
            W_L = list(range(1, a))
            W_R = list(range(n - a + 1, n))
            bag_L, bag_R = a + 1, n - a

        # Pick S subset W_L of EVEN size m2 - 1 (symmetric around a/2)
        pairs = [(x, a - x) for x in range(1, (a + 1) // 2) if x < a - x]
        need_p = (m2 - 1) // 2
        if need_p > len(pairs):
            print(f"  FixY {name:18s}: impossible (need {need_p} pairs, have {len(pairs)})")
            continue
        S = sorted(v for pr in pairs[:need_p] for v in pr)
        S_set = set(S)
        W2_init = sorted(S)
        W1 = sorted([x for x in W_L if x not in S_set] + W_R)
        assert len(W1) == m1 and len(W2_init) == m2 - 1

        # Now search a Type-1 bag sequence starting at holder `1` with [bag_L..bag_R],
        # where `u2 = a` is ALSO allowed to receive the bag ONCE to keep 1 child (a NEW L2 vertex w_new!)
        # and then pass the remaining bag on (and w_new becomes part of W2!)!
        ok, trace = _search_fixY(W1, W2_init, a, b1, b2, bag_L, bag_R, max_nodes=80_000)
        print(f"  FixY {name:18s} (n={n:2d}, c={c_lbl:2d}, a={a}): ok={str(ok):5s} | steps={len(trace) if ok else -1}")
        if ok and name in ("C1_(3,1)_all1", "C1_(3,1)_all2", "C2_(4,1)_all1", "C2_(4,1)_all2", "C1_(3,3)_all1"):
            for st in trace:
                print(f"     {st}")


def _search_fixY(
    W1: list[int],
    W2_init: list[int],
    u2_lbl: int,
    b1: Branch,
    b2: Branch,
    bag_L: int,
    bag_R: int,
    max_nodes: int = 80_000,
) -> tuple[bool, list[str]]:
    """Search pure Type-1 contiguous-interval transfers from holder `1` ([bag_L..bag_R]) where
    `u2_lbl` receives the bag once to deposit 1 new L2 vertex `w_new` (which joins W2!),
    and all W1 and W2_init U {w_new} end up with exact leaf multisets b1, b2!
    """
    t1 = tuple(sorted(b1))
    t2 = tuple(sorted(b2))
    max1 = max(t1) if t1 else 0
    max2 = max(t2) if t2 else 0
    w1_set = set(W1)
    counts: dict[int, int] = {w: 0 for w in W1 + W2_init}
    w2_list = list(W2_init)
    budget = [max_nodes]
    path_states = {(1, bag_L, bag_R, -1)}
    trace: list[str] = []
    max_steps = (len(W1) + len(W2_init) + 1) * 2 + 4

    def dfs(u: int, L: int, R: int, w_new: int) -> bool:
        if budget[0] <= 0:
            return False
        budget[0] -= 1

        blen = R - L + 1
        if u != u2_lbl and w_new != -1:
            counts[u] += blen
            ok = (
                tuple(sorted(counts[w] for w in W1)) == t1
                and tuple(sorted(counts[w] for w in w2_list)) == t2
            )
            counts[u] -= blen
            if ok:
                trace.append(f"FINAL: {u} keeps [{L}..{R}] (cnt={blen})")
                return True

        if len(trace) >= max_steps:
            return False

        # Candidate recipients: all existing L2 vertices, PLUS u2_lbl if w_new == -1!
        cands = [v for v in (W1 + w2_list) if v != u and 2 * L <= u + v <= 2 * R]
        if w_new == -1 and u != u2_lbl and 2 * L <= u + u2_lbl <= 2 * R:
            cands.append(u2_lbl)
        # If u == u2_lbl, u2_lbl MUST deposit exactly 1 child w_new and hand bag to either w_new or existing L2!
        if u == u2_lbl:
            # Recipients can be existing L2 OR either endpoint L or R (which becomes w_new!)
            cands = [v for v in (W1 + w2_list) if 2 * L <= u + v <= 2 * R]
            # Also L or R as new vertex!
            for ep in (L, R):
                if ep not in cands:
                    cands.append(ep)

        # Heuristic sort: prioritize hitting u2_lbl early if w_new == -1
        cands.sort(key=lambda v: (0 if (v == u2_lbl) else (1 if counts.get(v, 0) == 0 else 2), -abs(2 * v - (L + R))))

        for v in cands:
            s_uv = u + v
            l_min = max(L, s_uv - R)
            l_max = s_uv // 2
            if u == u2_lbl:
                # u2_lbl MUST keep EXACTLY 1 vertex (either L or R)!
                opts = []
                # Keep L (w_new = L): bag becomes [L+1, R], requires (L+1)+R == s_uv and v != L
                if L + 1 <= R and (L + 1) + R == s_uv and v != L:
                    opts.append((L + 1, R, L))
                # Keep R (w_new = R): bag becomes [L, R-1], requires L+(R-1) == s_uv and v != R
                if L <= R - 1 and L + (R - 1) == s_uv and v != R:
                    opts.append((L, R - 1, R))
                # Also if v == L and we keep L: v IS w_new! That's valid!
                if v == L and L + 1 <= R and (L + 1) + R == s_uv:
                    opts.append((L + 1, R, L))
                if v == R and L <= R - 1 and L + (R - 1) == s_uv:
                    opts.append((L, R - 1, R))
                for Lp, Rp, wn in set(opts):
                    if (v, Lp, Rp, wn) in path_states:
                        continue
                    w2_list.append(wn)
                    counts[wn] = 0
                    path_states.add((v, Lp, Rp, wn))
                    trace.append(f"u2={u} -> {v}: bag=[{Lp}..{Rp}], NEW L2 child w_new={wn} on u2!")
                    if dfs(v, Lp, Rp, wn):
                        return True
                    trace.pop()
                    path_states.remove((v, Lp, Rp, wn))
                    del counts[wn]
                    w2_list.pop()
            else:
                for Lp in range(l_min, l_max + 1):
                    Rp = s_uv - Lp
                    if Rp > R:
                        continue
                    if (v, Lp, Rp, w_new) in path_states:
                        continue
                    kept = (Lp - L) + (R - Rp)
                    new_cnt = counts[u] + kept
                    if u in w1_set:
                        if new_cnt > max1:
                            continue
                    else:
                        if new_cnt > max2:
                            continue
                    old_u = counts[u]
                    counts[u] = new_cnt
                    path_states.add((v, Lp, Rp, w_new))
                    trace.append(f"{u} -> {v}: bag=[{Lp}..{Rp}], {u} keeps +{kept} (tot={new_cnt})")
                    if dfs(v, Lp, Rp, w_new):
                        return True
                    trace.pop()
                    path_states.remove((v, Lp, Rp, w_new))
                    counts[u] = old_u
        return False

    ok = dfs(1, bag_L, bag_R, -1)
    return ok, trace


def main() -> None:
    print("=== 1. Adversarial Mixed {0, odd, even} s(w) Stage-2 Stress Test on Mirror-Split ===")
    adv_cases = [
        # (name, b1 (A1 on u1=0), b2 (A2 on u2=a), mode)
        ("A2_allOdd_A1_allEven_3_3", (2, 2, 2), (1, 1, 1), "even_total"),
        ("A2_allEven_A1_allOdd_3_3", (1, 1, 1), (2, 2, 2), "even_total"),
        ("A2_allOdd_A1_allEven_4_2", (2, 2, 2, 2), (1, 1), "even_total"),
        ("A2_allEven_A1_allOdd_4_2", (1, 1, 1, 1), (2, 2), "even_total"),
        ("A2_allEven_A1_allOdd_4_3", (1, 1, 1, 1), (2, 2, 2), "odd_total"),
        ("A2_allOdd_A1_allEven_4_3", (2, 2, 2, 2), (1, 1, 1), "odd_total"),
        ("A2_allEven_A1_allOdd_5_3", (1, 1, 1, 1, 1), (2, 2, 2), "even_total"),
        ("A2_allEven_A1_allOdd_4_4", (1, 1, 1, 1), (2, 2, 2, 2), "even_total"),
        ("A2_allOdd_A1_allEven_4_4", (2, 2, 2, 2), (1, 1, 1, 1), "even_total"),
        ("A2_L2leaves_A1_even_4_4", (2, 2, 2, 2), (0, 0, 0, 1), "even_total"),
        ("A1_L2leaves_A2_odd_4_4", (0, 0, 0, 2), (1, 1, 1, 1), "even_total"),
        ("A1_L2leaves_A2_even_4_2", (0, 0, 0, 2), (2, 2), "even_total"),
        ("A2_L2leaves_A1_odd_4_2", (1, 1, 1, 1), (0, 1), "even_total"),
        ("A1_manyL2_A2_manyL2", (0, 0, 0, 2, 2), (0, 0, 1), "even_total"),
        ("Prop1_n14_(1,1,1,1)_(1,1)", (1, 1, 1, 1), (1, 1), "even_total"),
        ("AllEven_(2,2,2,2)_(2,2)", (2, 2, 2, 2), (2, 2), "even_total"),
    ]
    for name, b1, b2, mode in adv_cases:
        test_fixed_mirror_split_stage2(name, b1, b2, mode)

    probe_parity_corner_fixes()


if __name__ == "__main__":
    main()
