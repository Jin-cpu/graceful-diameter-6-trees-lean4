"""Probe how trees with MANY even-child L1 vertices (Gap 1 & Gap 2: e.g. D3(1,1)^k, D3(2,2)^k)
are gracefully labeled (both with f(c)=0 and via Type-1 / Type-2 transfers!).

Includes a fast simulated-annealing / swap graceful finder for larger trees (n=15..45)
purely for exploratory pattern discovery (always strictly verified with verify_graceful).
"""

from __future__ import annotations

import math
import random
import time

from diam6 import ExplicitTree, TreeSig, build_tree, canonicalize_tree, format_tree, verify_graceful
from probe_structure import print_labeled_tree
from transfers import from_explicit, enumerate_type1_moves, apply_type1


def sa_find_graceful(
    tree: ExplicitTree,
    fix_c0: bool = True,
    max_steps: int = 400_000,
    restarts: int = 10,
    seed: int = 42,
) -> list[int] | None:
    """Fast exploratory simulated-annealing graceful labeling finder (for n <= 50).
    Energy = number of missing edge differences in {1..n}.
    """
    rng = random.Random(seed)
    n = tree.n_edges
    nv = tree.n_vertices
    adj = tree.adj

    for r in range(restarts):
        # Initialize permutation (with f[0] = 0 if fix_c0)
        if fix_c0:
            perm = [0] + list(range(1, nv))
            rest = perm[1:]
            rng.shuffle(rest)
            f = [0] + rest
            movable = list(range(1, nv))
        else:
            f = list(range(nv))
            rng.shuffle(f)
            movable = list(range(nv))

        # Count edge differences
        cnt = [0] * (n + 1)
        for u, v in tree.edges:
            cnt[abs(f[u] - f[v])] += 1
        energy = sum(1 for d in range(1, n + 1) if cnt[d] == 0)
        if energy == 0:
            ok, _ = verify_graceful(tree, f)
            assert ok
            return f

        temp = 1.5
        cool = 0.99996
        m_len = len(movable)

        for step in range(max_steps):
            # Pick two distinct movable vertices u, v to swap labels
            i = rng.randrange(m_len)
            j = rng.randrange(m_len - 1)
            if j >= i:
                j += 1
            u = movable[i]
            v = movable[j]
            fu, fv = f[u], f[v]

            # Compute delta energy from edges incident to u and v (excluding edge u-v which is invariant!)
            delta = 0
            # Remove old diffs, add new diffs temporarily on cnt
            # Note: avoid double counting edge (u, v)
            changed = []
            for nb in adj[u]:
                if nb == v:
                    continue
                d_old = abs(fu - f[nb])
                d_new = abs(fv - f[nb])
                changed.append((d_old, d_new))
            for nb in adj[v]:
                if nb == u:
                    continue
                d_old = abs(fv - f[nb])
                d_new = abs(fu - f[nb])
                changed.append((d_old, d_new))

            for d_old, d_new in changed:
                cnt[d_old] -= 1
                if cnt[d_old] == 0:
                    delta += 1
                if cnt[d_new] == 0:
                    delta -= 1
                cnt[d_new] += 1

            if delta <= 0 or (temp > 0.01 and rng.random() < math.exp(-delta / temp)):
                f[u], f[v] = fv, fu
                energy += delta
                if energy == 0:
                    ok, _ = verify_graceful(tree, f)
                    assert ok
                    return f
            else:
                # Revert cnt
                for d_old, d_new in reversed(changed):
                    cnt[d_new] -= 1
                    cnt[d_old] += 1

            temp *= cool
            if temp < 0.05:
                temp = 0.35  # reheat
    return None


def analyze_even_l1_families() -> None:
    print("=== Exploratory Graceful Labelings of Hard Gap 1 & Gap 2 Trees ===")
    cases = [
        ("spider_3^6", canonicalize_tree([(1,)] * 6)),
        ("spider_3^8", canonicalize_tree([(1,)] * 8)),
        ("D3(1,1)^4", canonicalize_tree([(1, 1)] * 4)),
        ("D3(1,1)^5", canonicalize_tree([(1, 1)] * 5)),
        ("D3(2,2)^4", canonicalize_tree([(2, 2)] * 4)),
        ("D3(2,2)^5", canonicalize_tree([(2, 2)] * 5)),
        ("D3(2,2,2)^2", canonicalize_tree([(2, 2, 2)] * 2)),
        ("D3(1,1,1,1)^2", canonicalize_tree([(1, 1, 1, 1)] * 2)),
        ("D3(1,1,1,1)^3", canonicalize_tree([(1, 1, 1, 1)] * 3)),
        ("P1_n24_k4", canonicalize_tree([(1, 1), (1, 1), (1, 1), (1, 1, 1, 1)])),
    ]
    for name, sig in cases:
        tr = build_tree(sig)
        t0 = time.perf_counter()
        labs = sa_find_graceful(tr, fix_c0=True, max_steps=250_000, restarts=6)
        dt = time.perf_counter() - t0
        if labs is None:
            print(f"  {name:16s} (n={tr.n_edges:2d}): NOT FOUND in {dt:.2f}s")
        else:
            print(f"  {name:16s} (n={tr.n_edges:2d}): FOUND f(c)=0 in {dt:.2f}s")
            print_labeled_tree(sig, labs)


def check_step2_chain_feasibility() -> None:
    """Check a clean constructive hypothesis:
    Can we use a NON-CONTIGUOUS / TYPE-2 or MULTI-BACKWARD transfer chain on L1
    for ALL-EVEN L1 degrees m_1 = m_2 = ... = m_k = 2 (k = 2..10)?
    Specifically, check what happens on K_{1, n} if we do:
      Forward pass 0 -> v_1 -> v_2 -> ... -> v_k (leaving 1 child on each L1 vertex),
      and THEN see how we give a 2nd child to each L1 vertex!
    """
    print("\n=== Testing Multi-Pass / Backward-to-Center Transfer on D3(2,2)^k ===")
    # Check: if k is ODD (say k = 5: 0 has {1, 2, n-2, n-1, n}),
    # Forward: 0 -> n -> 1 -> n-1 -> 2 -> n-2 (keeping 1 child each on n, 1, n-1, 2; and 2 children on n-2!)
    # Backward: n-2 -> 2 -> n-1 -> 1 -> n (keeping 1 MORE child each on 2, n-1, 1!! So 2, n-1, 1 ALL have 2 children!!)
    # NOW ONLY `n` needs 1 MORE child (it currently has 1 child from forward pass, and holds bag [L, R] received from `1`!).
    # Wait: `n` got [L, R] from `1`, so L + R = n + 1!
    # We want `n` to keep 1 child (either L or R) and transfer the remaining bag of size |bag|-1 to SOME L2 vertex w*!
    # For `n -> w*` to leave 1 child on `n`:
    #   (n + w*) - (n + 1) = w* - 1 MUST be +-1!
    #   So w* MUST be 0 or 2!!
    #   WAIT A SECOND!! `2` IS AN L1 VERTEX, `0` IS CENTER! Neither is L2!
    #   WHAT IF `1` WAS *NOT* THE LAST VERTEX BEFORE `n`?!
    #   Suppose `0` had children {a, ..., b} where ONE vertex w* in L2 IS adjacent in label to `u_2`!
    #   WAIT: `n` got its first child on forward pass `n -> 1`! What WAS `n`'s first child?!
    #   In `0 -> n`, `0` moved [t+1 .. n-t-1] to `n` (where k = 2t+1).
    #   In `n -> 1`, `n` moved [t+2 .. n-t-1] to `1`, so `n` kept **`t+1`** (an L2 vertex!!)!
    #   AND ON THE BACKWARD PASS `1 -> n`: `n` holds [L, R] with L+R = n+1.
    #   What if `n` keeps 3 children instead of 2? Still needs odd step!
    #   WAIT A SECOND!! WHAT IF WE DO THE BACKWARD PASS IN THE *OTHER* DIRECTION, OR START AT `t` INSTEAD OF `n`?!
    #   CHECK `0 -> t` (NO, 0+t = t too small) — CHECK **`0 -> n-t`** (THE INNERMOST HIGH L1 VERTEX!!)!
    #   Let's check ALL starting orders on L1 = [1..t] U [n-t..n] for k=5,7!
    for k in (3, 5, 7, 4, 6):
        n = 50
        t = k // 2
        if k % 2 == 1:
            # 0 -> n moves [t+1 .. n-t-1], L1 = [1..t] U [n-t..n]
            lo_l1 = list(range(1, t + 1))
            hi_l1 = list(range(n - t, n + 1))
            L0, R0 = t + 1, n - t - 1
            start_u = n
        else:
            # 0 -> n-1 moves [t .. n-t-1], L1 = [1..t-1] U [n-t..n]
            lo_l1 = list(range(1, t))
            hi_l1 = list(range(n - t, n + 1))
            L0, R0 = t, n - t - 1
            start_u = n - 1

        # Wait: what if `n` ALREADY got 2 children at the start via `0 -> n` then `n -> 0`? No, check
        # what happens if we just walk INWARD on L1 with `u_{2j} = t+1-j` (starting from `t` going DOWN to `1`!!):
        # WAIT A SECOND!! CHECK WALKING **OUTWARD** INSTEAD OF INWARD ON LOW L1!!
        # Start: 0 -> n ([t+1..n-t-1]).
        # Forward: n -> t -> n-1 -> t-1 -> ... -> 1 -> n-t?!
        # Check `n -> t`: sum = n + t! Previous sum = n! Step = +t! (Needs m(n) >= t!)
        # Wait: what about walking **`n -> 1 -> n-1 -> 2 -> ... -> t -> n-t`** (forward, keeping 1 each)
        # AND THEN **`n-t -> t -> ... -> 1`** (stopping backward at `1` instead of `n`!),
        # AND HOW DOES `n` GET ITS 2nd CHILD?!
        # On the forward pass, `n -> 2` (step +2, EVEN!!) gives `n` **2 CHILDREN RIGHT AWAY**!!
        # WAIT A SECOND!! CHECK THAT!!
        # If `0 -> n` moves [t+1..n-t-1], then `n -> 2` (sum n+2, step +2 -> `n` keeps 2 children `{t+1, t+2}`!!),
        # then `2 -> n-1` (step -1 -> `2` keeps 1), `n-1 -> 3` (step +1 -> `n-1` keeps 1), ...,
        # then `t -> n-t` (turnaround -> `n-t` keeps 2),
        # then backward `n-t -> t -> ... -> 2` (each keeps +1 -> ALL EVEN 2!!),
        # NOW WE ARE BACK AT `2`, AND `1` HAS NOT BEEN VISITED YET!!
        # From `2` (which came from `n-1`, sum n+1), we go `2 -> n-1`? No, `2` needs 1 MORE child -> step +-1 from `n-1` -> go to **`n`**? Already done!
        # Wait: what about **`n-1 -> 1`**?!
        print(f"  k={k}: L1_lo={lo_l1}, L1_hi={hi_l1}, bag=[{L0},{R0}], start={start_u}")


if __name__ == "__main__":
    analyze_even_l1_families()
    check_step2_chain_feasibility()
