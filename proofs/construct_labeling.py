"""Deterministic constructive graceful labeling algorithm for diameter-6 trees.

Exact executable implementation of Theorems 1 (1A-1C) and 2 (2A-2D) and
Lemmas 1-7 from `proofs/main_proof.md`.

STRICT RIGOR GUARANTEE:
- Zero backtracking, zero SAT/CP-SAT/MILP, zero randomness, zero search.
- Every branch directly executes the closed-form transfer or alpha-gluing
  construction proved in the corresponding Lemma/Theorem of `main_proof.md`.
- Exposes:
    * `construct_graceful_labeling(edges) -> dict[Hashable, int]`
    * `is_in_theorem_scope(edges) -> bool`
    * `classify_theorem_case(edges) -> str | None`
- Never mutates the input `edges` iterable; invariant under arbitrary
  relabeling/permutation of vertex identifiers.
"""

from __future__ import annotations

from typing import Hashable, Iterable, Sequence


Edge = tuple[Hashable, Hashable]
BranchSpec = tuple[int, tuple[int, ...]]  # (p_l2_leaves, descending_l3_star_sizes)


# =============================================================================
# 1. Core Transfer-Bag Engine (Lemma 1: Type-1 Reflection Transfers)
# =============================================================================
class TransferBag:
    """Deterministic Type-1 contiguous interval transfer state starting from K_{1, n}.

    Maintains a labeled tree on vertex labels {0, 1, ..., n} together with the
    current active holder `cur` and the contiguous leaf bag `[L, R]` attached
    to `cur`. Each `step(nxt, deposit)` executes Lemma 1: transferring the
    symmetric subinterval `[L2, R2]` with `L2 + R2 = cur + nxt` from `cur` to
    `nxt`, leaving `deposit = (L2 - L) + (R - R2)` leaves permanently on `cur`.
    """

    def __init__(self, n: int) -> None:
        self.n = n
        self.adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}
        for i in range(1, n + 1):
            self.adj[0].add(i)
            self.adj[i].add(0)
        self.cur = 0
        self.L = 1
        self.R = n

    def step(self, nxt: int, deposit: int) -> None:
        """Execute one Lemma 1 Type-1 interval transfer from self.cur to nxt."""
        if self.cur == 0 and self.L == 1 and self.R == self.n:
            # Initial transfer from K_{1, n} root 0:
            # Remaining leaves on 0 are [1..L2-1] U [R2+1..n] (including nxt!),
            # total count kept on 0 is (L2 - 1) + (n - R2) = deposit.
            diff = self.n + 1 - nxt
            if (deposit - diff) % 2 != 0 or deposit < abs(diff):
                raise AssertionError(
                    f"Initial Lemma 1 step 0->{nxt} failed: dep={deposit}, diff={diff}"
                )
            q0 = (deposit + diff) // 2
            p0 = (deposit - diff) // 2
            L2, R2 = 1 + p0, self.n - q0
        else:
            delta = (self.cur + nxt) - (self.L + self.R)
            if (deposit - delta) % 2 != 0 or deposit < abs(delta):
                raise AssertionError(
                    f"Lemma 1 step {self.cur}->{nxt} failed: dep={deposit}, "
                    f"delta={delta}, bag=[{self.L},{self.R}]"
                )
            p = (deposit + delta) // 2
            q = (deposit - delta) // 2
            L2, R2 = self.L + p, self.R - q

        if not (self.L <= L2 <= R2 <= self.R):
            raise AssertionError(
                f"Subinterval [{L2},{R2}] outside current bag [{self.L},{self.R}]"
            )
        if L2 <= nxt <= R2:
            raise AssertionError(f"Target nxt={nxt} lies inside transferred bag [{L2},{R2}]")
        if L2 + R2 != self.cur + nxt:
            raise AssertionError(f"Reflection sum failed: {L2}+{R2} != {self.cur}+{nxt}")

        for x in range(L2, R2 + 1):
            self.adj[self.cur].remove(x)
            self.adj[x].remove(self.cur)
            self.adj[nxt].add(x)
            self.adj[x].add(nxt)
        self.cur = nxt
        self.L, self.R = L2, R2


# =============================================================================
# 2. Universal Stage-2 Engines (Lemmas 5a, 5b, 5c, 5d)
# =============================================================================
def _stage2_all_odd(tb: TransferBag, chain: list[int], target_s: dict[int, int]) -> None:
    """Lemma 5a (Phase 1 only): Single forward pass for odd s(w) >= 1."""
    m = len(chain)
    if m < 1:
        raise AssertionError("Empty Stage-2 chain")
    for i in range(m - 1):
        tb.step(chain[i + 1], target_s[chain[i]])
    if tb.R - tb.L + 1 != target_s[chain[m - 1]]:
        raise AssertionError("Final odd-chain bag mismatch")


def _stage2_all_even(tb: TransferBag, chain: list[int], target_s: dict[int, int]) -> None:
    """Lemma 5a (Phase 2 only): Forward+Backward pass for even s(w) >= 2."""
    m = len(chain)
    if m < 1:
        raise AssertionError("Empty Stage-2 chain")
    if m == 1:
        if tb.R - tb.L + 1 != target_s[chain[0]]:
            raise AssertionError("Singleton even-chain bag mismatch")
        return
    for i in range(m - 1):
        tb.step(chain[i + 1], 1)
    tb.step(chain[m - 2], target_s[chain[m - 1]])
    for i in range(m - 2, 0, -1):
        tb.step(chain[i - 1], target_s[chain[i]] - 1)
    if tb.R - tb.L + 1 != target_s[chain[0]] - 1:
        raise AssertionError("Final even-chain bag mismatch")


def _stage2_prefix_odd_suffix_even(
    tb: TransferBag, chain: list[int], target_s: dict[int, int]
) -> None:
    """Lemma 5a (Full): Prefix of odd s(w) >= 1, suffix of even s(w) >= 2,
    followed by optional trailing s(w) == 0 L2-leaves (untouched by Stage 2)."""
    active = list(chain)
    while active and target_s[active[-1]] == 0:
        active.pop()
    if not active:
        raise AssertionError("No active non-leaf L2 vertices in Stage 2")
    o = 0
    while o < len(active) and target_s[active[o]] % 2 == 1:
        o += 1
    if not all(target_s[w] % 2 == 0 and target_s[w] >= 2 for w in active[o:]):
        raise AssertionError("Chain violates prefix-odd / suffix-even ordering")
    if o == len(active):
        _stage2_all_odd(tb, active, target_s)
        return
    for i in range(o):
        tb.step(active[i + 1], target_s[active[i]])
    _stage2_all_even(tb, active[o:], target_s)


def _stage2_from_left_plus_2(
    tb: TransferBag, wL0: int, wR0: int, k_L: int, k_R: int, target_s: dict[int, int]
) -> None:
    """Lemma 5b (Left): Starts at cur = wL0 + 1 with sum wL0 + wR0 + 2,
    zero-hole intervals W_L = [wL0 .. wL0 + k_L - 1] and W_R = [wR0 - k_R + 1 .. wR0],
    bal = k_L - k_R in {0, 1, 2}, k_L >= 2, k_R >= 1, all even s(w) >= 2
    (and target_s[wR0] >= 4 when (k_L, k_R) = (3, 1))."""
    bal = k_L - k_R
    if bal not in (0, 1, 2) or k_L < 2 or k_R < 1:
        raise AssertionError(f"Invalid Lemma 5b (Left) parameters: k_L={k_L}, k_R={k_R}")
    if k_R == 1:
        if bal == 1:
            tb.step(wR0, 1)
            tb.step(wL0, 1)
            tb.step(wR0, target_s[wL0])
            tb.step(wL0 + 1, target_s[wR0] - 1)
            if tb.R - tb.L + 1 != target_s[wL0 + 1] - 1:
                raise AssertionError("Lemma 5b (k_R=1, bal=1) final bag mismatch")
            return
        if bal == 2:
            if target_s[wR0] < 4:
                raise AssertionError("Lemma 5b (k_R=1, bal=2) requires target_s[wR0] >= 4")
            tb.step(wR0, 1)
            tb.step(wL0, 1)
            tb.step(wR0, target_s[wL0])
            tb.step(wL0 + 2, 2)
            tb.step(wR0, target_s[wL0 + 2])
            tb.step(wL0 + 1, target_s[wR0] - 3)
            if tb.R - tb.L + 1 != target_s[wL0 + 1] - 1:
                raise AssertionError("Lemma 5b (k_R=1, bal=2) final bag mismatch")
            return
        raise AssertionError("Lemma 5b (k_R=1, bal=0) impossible since k_L >= 2")

    # k_R >= 2: 5-step opening gadget finishing {wL0, wR0, wL0 + 1} -> cur = wR0 - 1
    tb.step(wR0, 1)
    tb.step(wL0, 1)
    tb.step(wR0, target_s[wL0])
    tb.step(wL0 + 1, target_s[wR0] - 1)
    tb.step(wR0 - 1, target_s[wL0 + 1] - 1)
    rem_L = list(range(wL0 + 2, wL0 + k_L))
    rem_R = list(range(wR0 - 1, wR0 - k_R, -1))
    if bal == 0:
        chain: list[int] = []
        for i in range(len(rem_L)):
            chain.append(rem_R[i])
            chain.append(rem_L[i])
        chain.append(rem_R[-1])
        _stage2_all_even(tb, chain, target_s)
    elif bal == 1:
        chain = []
        for i in range(len(rem_R)):
            chain.append(rem_R[i])
            chain.append(rem_L[i])
        _stage2_all_even(tb, chain, target_s)
    else:  # bal == 2
        tb.step(wL0 + 2, 1)
        tb.step(wR0 - 1, target_s[wL0 + 2])
        tb.step(wL0 + 3, target_s[wR0 - 1] - 1)
        chain = []
        for i in range(k_R - 2):
            chain.append(wL0 + 3 + i)
            chain.append(wR0 - 2 - i)
        chain.append(wL0 + k_L - 1)
        _stage2_all_even(tb, chain, target_s)


def _stage2_from_right_minus_2(
    tb: TransferBag, wL0: int, wR0: int, k_L: int, k_R: int, target_s: dict[int, int]
) -> None:
    """Lemma 5b (Right mirror): Starts at cur = wR0 - 1 with sum wL0 + wR0 - 2,
    zero-hole intervals W_L = [wL0 .. wL0 + k_L - 1] and W_R = [wR0 - k_R + 1 .. wR0],
    bal = k_L - k_R in {-2, -1, 0}, k_R >= 2, k_L >= 1, all even s(w) >= 2
    (and target_s[wL0] >= 4 when (k_L, k_R) = (1, 3))."""
    bal = k_L - k_R
    if bal not in (-2, -1, 0) or k_R < 2 or k_L < 1:
        raise AssertionError(f"Invalid Lemma 5b (Right) parameters: k_L={k_L}, k_R={k_R}")
    if k_L == 1:
        if bal == -1:
            tb.step(wL0, 1)
            tb.step(wR0, 1)
            tb.step(wL0, target_s[wR0])
            tb.step(wR0 - 1, target_s[wL0] - 1)
            if tb.R - tb.L + 1 != target_s[wR0 - 1] - 1:
                raise AssertionError("Lemma 5b-R (k_L=1, bal=-1) final bag mismatch")
            return
        if bal == -2:
            if target_s[wL0] < 4:
                raise AssertionError("Lemma 5b-R (k_L=1, bal=-2) requires target_s[wL0] >= 4")
            tb.step(wL0, 1)
            tb.step(wR0, 1)
            tb.step(wL0, target_s[wR0])
            tb.step(wR0 - 2, 2)
            tb.step(wL0, target_s[wR0 - 2])
            tb.step(wR0 - 1, target_s[wL0] - 3)
            if tb.R - tb.L + 1 != target_s[wR0 - 1] - 1:
                raise AssertionError("Lemma 5b-R (k_L=1, bal=-2) final bag mismatch")
            return
        raise AssertionError("Lemma 5b-R (k_L=1, bal=0) impossible since k_R >= 2")

    # k_L >= 2: 5-step mirror opening finishing {wR0, wL0, wR0 - 1} -> cur = wL0 + 1
    tb.step(wL0, 1)
    tb.step(wR0, 1)
    tb.step(wL0, target_s[wR0])
    tb.step(wR0 - 1, target_s[wL0] - 1)
    tb.step(wL0 + 1, target_s[wR0 - 1] - 1)
    rem_L = list(range(wL0 + 1, wL0 + k_L))
    rem_R = list(range(wR0 - 2, wR0 - k_R, -1))
    if bal == 0:
        chain: list[int] = []
        for i in range(len(rem_R)):
            chain.append(rem_L[i])
            chain.append(rem_R[i])
        chain.append(rem_L[-1])
        _stage2_all_even(tb, chain, target_s)
    elif bal == -1:
        chain = []
        for i in range(len(rem_L)):
            chain.append(rem_L[i])
            chain.append(rem_R[i])
        _stage2_all_even(tb, chain, target_s)
    else:  # bal == -2
        tb.step(wR0 - 2, 1)
        tb.step(wL0 + 1, target_s[wR0 - 2])
        tb.step(wR0 - 3, target_s[wL0 + 1] - 1)
        chain = []
        for i in range(k_L - 2):
            chain.append(wR0 - 3 - i)
            chain.append(wL0 + 2 + i)
        chain.append(wR0 - k_R + 1)
        _stage2_all_even(tb, chain, target_s)


def _stage2_h1_odd_hole_cross(
    tb: TransferBag,
    W_L_rem: list[int],
    W_R_hi: list[int],
    W_R_lo: list[int],
    target_s: dict[int, int],
) -> None:
    """Lemma 5c: Crosses a 1-element leaf-hole between W_R_hi (odd size h1 >= 1)
    and W_R_lo (size h2 >= 1) against W_L_rem (size h1 + h2 + 1), starting at
    cur = W_R_hi[0] with all even s(w) >= 2."""
    h1, h2 = len(W_R_hi), len(W_R_lo)
    if h1 % 2 != 1 or h2 < 1 or len(W_L_rem) != h1 + h2 + 1:
        raise AssertionError(
            f"Invalid Lemma 5c sizes: h1={h1}, h2={h2}, |W_L_rem|={len(W_L_rem)}"
        )
    for idx in range(0, h1 - 1, 2):
        r0, l0 = W_R_hi[idx], W_L_rem[idx]
        l1, r1, r2 = W_L_rem[idx + 1], W_R_hi[idx + 1], W_R_hi[idx + 2]
        tb.step(l0, 1)
        tb.step(r0, target_s[l0])
        tb.step(l1, target_s[r0] - 1)
        tb.step(r1, 1)
        tb.step(l1, target_s[r1])
        tb.step(r2, target_s[l1] - 1)
    rh, lh, lnxt = W_R_hi[h1 - 1], W_L_rem[h1 - 1], W_L_rem[h1]
    tb.step(lh, 1)
    tb.step(rh, target_s[lh])
    tb.step(lnxt, target_s[rh] - 1)
    tb.step(W_R_lo[0], target_s[lnxt])
    chain: list[int] = []
    for i in range(h2):
        chain.append(W_R_lo[i])
        chain.append(W_L_rem[h1 + 1 + i])
    _stage2_all_even(tb, chain, target_s)


def _solve_k1_s2_exact(a2: int, b2: int) -> dict[int, set[int]]:
    """Lemma 5d: Explicit closed-form 0-centered graceful labeling for
    D = 3, m = (2, 1, 1), s = ((a2, b2), (2,), (2,)) with even a2, b2 >= 2."""
    b = b2 // 2
    n = 11 + a2 + b2
    adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}

    def add(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    add(0, 2)
    add(0, n - 1)
    add(0, n)
    add(n - 1, 1)
    add(1, n - 5)
    add(1, n - 4)
    add(2, n - 2)
    add(n - 2, 5)
    add(n - 2, 6)
    add(n, 3)
    add(n, n - 3)
    y_lo = (n + 1) // 2 - b
    y_hi = (n - 1) // 2 + b
    Y = set(range(y_lo, y_hi + 1))
    for y in Y:
        add(n - 3, y)
    X = [4] + [x for x in range(7, n - 5) if x not in Y]
    for x in X:
        add(3, x)
    return adj


# =============================================================================
# 3. Helper: Target Assignment and Odd-Block Engine (Theorem 1A & 1C)
# =============================================================================
def _assign_targets_from_adj(
    tb: TransferBag, assigned: dict[int, tuple[int, ...]]
) -> dict[int, int]:
    target_s: dict[int, int] = {}
    for u, M_list in assigned.items():
        ws = sorted(w for w in tb.adj[u] if w != 0)
        if len(ws) != len(M_list):
            raise AssertionError(f"Child count mismatch at L1 vertex {u}")
        for w, sv in zip(ws, M_list):
            target_s[w] = sv
    return target_s


def _run_odd_block_all_even_s(
    tb: TransferBag,
    L_start: int,
    R_end: int,
    q_edge: int,
    odd_br: list[tuple[int, ...]],
    even_br: list[tuple[int, ...]],
    assigned: dict[int, tuple[int, ...]],
    L1_verts: list[int],
    wL0: int,
    wR0: int,
    prev_r_count: int = 0,
) -> None:
    """Unified 4-case Odd-Block Engine (Theorem 1A & Theorem 1C reduction target).

    Consumes remaining L1 vertices LEFT = [L_start .. q_edge] (size d) and
    RIGHT = [R_end - d .. R_end] (size d + 1), starting at cur = R_end with
    bag sum wL0 + wR0, and completes Stage 2 for all even s(w) >= 2.
    """
    O, E = len(odd_br), len(even_br)
    D_rem = O + E
    d = (D_rem - 1) // 2
    R_lo = R_end - d
    M_total = (
        sum(len(M) for M in assigned.values())
        + sum(len(M) for M in odd_br)
        + sum(len(M) for M in even_br)
    )

    if E % 4 == 0:
        t = E // 2
        e_idx = 0
        for p in range(0, t, 2):
            u, v = R_end - p, L_start + p
            v2, un, ua = L_start + p + 1, R_end - p - 1, R_end - p - 2
            Mu, Mv = even_br[e_idx], even_br[e_idx + 1]
            e_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, 1)
            tb.step(u, len(Mv))
            tb.step(v2, len(Mu) - 1)
            Mv2, Mun = even_br[e_idx], even_br[e_idx + 1]
            e_idx += 2
            assigned[v2] = Mv2
            assigned[un] = Mun
            tb.step(un, 1)
            tb.step(v2, len(Mun))
            tb.step(ua, len(Mv2) - 1)
        o_idx = 0
        for j in range(t, d):
            u, v = R_end - j, L_start + j
            Mu, Mv = odd_br[o_idx], odd_br[o_idx + 1]
            o_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, len(Mu))
            tb.step(u - 1, len(Mv))
        assigned[R_lo] = odd_br[o_idx]
        tb.step(wL0, len(odd_br[o_idx]))
        k = (M_total - 1) // 2
        chain: list[int] = []
        for i in range(k):
            chain.append(wL0 + i)
            chain.append(wR0 - i)
        chain.append(wL0 + k)
        _stage2_all_even(tb, chain, _assign_targets_from_adj(tb, assigned))

    elif E % 4 == 2:
        t = E // 2
        assigned[R_end] = odd_br[0]
        tb.step(L_start, len(odd_br[0]))
        o_idx, e_idx = 1, 0
        for p in range(t):
            if p % 2 == 0:
                v, u, u_exit = L_start + p, R_end - p - 1, R_end - p - 2
                Mv, Mu = even_br[e_idx], even_br[e_idx + 1]
                e_idx += 2
                assigned[v] = Mv
                assigned[u] = Mu
                tb.step(u, 1)
                tb.step(v, len(Mu))
                tb.step(u_exit, len(Mv) - 1)
            else:
                u, v, v_exit = R_end - p - 1, L_start + p, L_start + p + 1
                Mu, Mv = even_br[e_idx], even_br[e_idx + 1]
                e_idx += 2
                assigned[u] = Mu
                assigned[v] = Mv
                tb.step(v, 1)
                tb.step(u, len(Mv))
                tb.step(v_exit, len(Mu) - 1)
        for j in range(t, d):
            u, v = R_end - j - 1, L_start + j
            Mu, Mv = odd_br[o_idx], odd_br[o_idx + 1]
            o_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, len(Mu))
            tb.step(u - 1, len(Mv))
        k = (M_total - 1) // 2
        chain = []
        for i in range(k):
            chain.append(wR0 - i)
            chain.append(wL0 + i)
        chain.append(wR0 - k)
        _stage2_all_even(tb, chain, _assign_targets_from_adj(tb, assigned))

    elif E % 4 == 1:
        t = E // 2
        o_idx = 0
        for j in range(O // 2):
            u, v = R_end - j, L_start + j
            Mu, Mv = odd_br[o_idx], odd_br[o_idx + 1]
            o_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, len(Mu))
            tb.step(u - 1, len(Mv))
        b = O // 2
        e_idx = 0
        for p in range(0, t, 2):
            u, v = R_end - b - p, L_start + b + p
            v2, un, ua = L_start + b + p + 1, R_end - b - p - 1, R_end - b - p - 2
            Mu, Mv = even_br[e_idx], even_br[e_idx + 1]
            e_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, 1)
            tb.step(u, len(Mv))
            tb.step(v2, len(Mu) - 1)
            Mv2, Mun = even_br[e_idx], even_br[e_idx + 1]
            e_idx += 2
            assigned[v2] = Mv2
            assigned[un] = Mun
            tb.step(un, 1)
            tb.step(v2, len(Mun))
            tb.step(ua, len(Mv2) - 1)
        assigned[R_lo] = even_br[e_idx]
        tb.step(wL0 + 1, len(even_br[e_idx]))
        k = M_total // 2 - 1
        target_s = _assign_targets_from_adj(tb, assigned)
        _stage2_from_left_plus_2(tb, wL0, wR0, k + 2, k, target_s)

    else:  # E % 4 == 3
        if O >= 2:
            t = E // 2
            assigned[R_end] = odd_br[0]
            tb.step(L_start, len(odd_br[0]))
            o_idx, e_idx = 1, 0
            for p in range(t):
                if p % 2 == 0:
                    v, u, u_exit = L_start + p, R_end - p - 1, R_end - p - 2
                    Mv, Mu = even_br[e_idx], even_br[e_idx + 1]
                    e_idx += 2
                    assigned[v] = Mv
                    assigned[u] = Mu
                    tb.step(u, 1)
                    tb.step(v, len(Mu))
                    tb.step(u_exit, len(Mv) - 1)
                else:
                    u, v, v_exit = R_end - p - 1, L_start + p, L_start + p + 1
                    Mu, Mv = even_br[e_idx], even_br[e_idx + 1]
                    e_idx += 2
                    assigned[u] = Mu
                    assigned[v] = Mv
                    tb.step(v, 1)
                    tb.step(u, len(Mv))
                    tb.step(v_exit, len(Mu) - 1)
            for j in range(t, d - 1):
                u, v = R_end - j - 1, L_start + j
                Mu, Mv = odd_br[o_idx], odd_br[o_idx + 1]
                o_idx += 2
                assigned[u] = Mu
                assigned[v] = Mv
                tb.step(v, len(Mu))
                tb.step(u - 1, len(Mv))
            assigned[R_lo] = odd_br[o_idx]
            tb.step(q_edge, len(odd_br[o_idx]))
            assigned[q_edge] = even_br[e_idx]
            tb.step(wR0 - 1, len(even_br[e_idx]))
            k = M_total // 2 - 1
            target_s = _assign_targets_from_adj(tb, assigned)
            _stage2_from_right_minus_2(tb, wL0, wR0, k, k + 2, target_s)
        else:
            # O == 0: Pigeonhole choice of last branch so h1 is strictly odd
            tot_a = sum(len(M) // 2 for M in even_br)
            need_parity = (prev_r_count + tot_a) % 2
            pick = next(i for i, M in enumerate(even_br) if (len(M) // 2) % 2 == need_parity)
            ordered = [M for i, M in enumerate(even_br) if i != pick] + [even_br[pick]]
            t = E // 2
            e_idx = 0
            for p in range(t):
                if p % 2 == 0:
                    u, v, v_exit = R_end - p, L_start + p, L_start + p + 1
                    Mu, Mv = ordered[e_idx], ordered[e_idx + 1]
                    e_idx += 2
                    assigned[u] = Mu
                    assigned[v] = Mv
                    tb.step(v, 1)
                    tb.step(u, len(Mv))
                    tb.step(v_exit, len(Mu) - 1)
                else:
                    v, u, u_exit = L_start + p, R_end - p, R_end - p - 1
                    Mv, Mu = ordered[e_idx], ordered[e_idx + 1]
                    e_idx += 2
                    assigned[v] = Mv
                    assigned[u] = Mu
                    tb.step(u, 1)
                    tb.step(v, len(Mu))
                    tb.step(u_exit, len(Mv) - 1)
            assigned[R_lo] = ordered[e_idx]
            hole = tb.R
            tb.step(R_lo, 1)
            tb.step(wL0, len(ordered[e_idx]))
            L2_all = [w for u in L1_verts for w in tb.adj[u] if w != 0]
            W_L_rem = sorted(w for w in L2_all if w < tb.L and w != wL0)
            W_R_rem = sorted(w for w in L2_all if w > tb.R)
            W_R_hi = [x for x in reversed(W_R_rem) if x > hole]
            W_R_lo = [x for x in reversed(W_R_rem) if x < hole]
            target_s = _assign_targets_from_adj(tb, assigned)
            tb.step(wR0, target_s[wL0] - 1)
            _stage2_h1_odd_hole_cross(tb, W_L_rem, W_R_hi, W_R_lo, target_s)


# =============================================================================
# 4. Theorem 1A, 1B, 1C Constructors (All-Even s(w) >= 2, 0-Centered)
# =============================================================================
def _build_1A_odd_m_even_s(A_pure: list[tuple[int, ...]]) -> dict[int, set[int]]:
    """Theorem 1A: Odd m >= 3, k = 0, p_i = 0, arbitrary m_i >= 1, all even s(w) >= 2."""
    D = len(A_pure)
    odd_br = [M for M in A_pure if len(M) % 2 == 1]
    even_br = [M for M in A_pure if len(M) % 2 == 0]
    if D == 3 and len(even_br) == 1 and len(even_br[0]) == 2 and all(len(M) == 1 for M in odd_br):
        if odd_br[0][0] == 2 and odd_br[1][0] == 2:
            return _solve_k1_s2_exact(even_br[0][0], even_br[0][1])
        if odd_br[0][0] >= 4:
            odd_br = [odd_br[1], odd_br[0]]
    q = (D - 1) // 2
    n = sum(1 + sum(d + 1 for d in M) for M in A_pure)
    tb = TransferBag(n)
    tb.step(n, D)
    L1_verts = list(range(1, q + 1)) + list(range(n - q, n + 1))
    assigned: dict[int, tuple[int, ...]] = {}
    _run_odd_block_all_even_s(tb, 1, n, q, odd_br, even_br, assigned, L1_verts, q + 1, n - q - 1, 0)
    return tb.adj


def _check_1C_even_m_even_s(A_pure: list[tuple[int, ...]]) -> str | None:
    """Exact hypothesis check for Theorem 1C (even m >= 4, all m_i >= 2, all even s(w) >= 2)."""
    D = len(A_pure)
    if D % 2 != 0 or D < 4 or any(len(M) < 2 for M in A_pure):
        return None
    odd_br = [M for M in A_pure if len(M) % 2 == 1]
    even_br = [M for M in A_pure if len(M) % 2 == 0]
    O, E = len(odd_br), len(even_br)
    if E >= 5:
        if O == 0 and D % 4 == 0:
            tot_a = sum(len(M) // 2 for M in even_br)
            if not any((len(M) // 2) % 2 == tot_a % 2 for M in even_br):
                return None
        return "Thm1C_5even"
    if O >= 2 and E >= 1:
        if O == 2 and E == 4:
            r_odd = (len(odd_br[0]) + len(odd_br[1])) // 2
            tot_a = sum(len(M) // 2 for M in even_br)
            need = (r_odd + tot_a) % 2
            if not any((len(M) // 2) % 2 == need for M in even_br):
                return None
        return "Thm1C_3vert"
    if D == 4 and O == 0 and E == 4:
        tot_a = sum(len(M) // 2 for M in even_br)
        if any((len(M) // 2) % 2 == tot_a % 2 for M in even_br):
            return "Thm1C_D4_E4"
    return None


def _build_1C_even_m_even_s(A_pure: list[tuple[int, ...]], mode: str) -> dict[int, set[int]]:
    """Theorem 1C: Zero-hole opening gadgets for even m >= 4, all m_i >= 2, all even s(w) >= 2."""
    D = len(A_pure)
    q = D // 2
    odd_br = [M for M in A_pure if len(M) % 2 == 1]
    even_br = [M for M in A_pure if len(M) % 2 == 0]
    O, E = len(odd_br), len(even_br)
    n = sum(1 + sum(d + 1 for d in M) for M in A_pure)
    L1_verts = list(range(1, q)) + list(range(n - q, n + 1))

    if mode == "Thm1C_5even":
        if O == 0 and D % 4 == 0:
            tot_a = sum(len(M) // 2 for M in even_br)
            pick = next(i for i, M in enumerate(even_br) if (len(M) // 2) % 2 == tot_a % 2)
            rem_list = [M for i, M in enumerate(even_br) if i != pick] + [even_br[pick]]
            open5, rest_even = rem_list[:5], rem_list[5:]
        else:
            open5, rest_even = even_br[:5], even_br[5:]
        tb = TransferBag(n)
        tb.step(n - 1, D)
        M0, M1, M2, M3, M4 = open5
        assigned: dict[int, tuple[int, ...]] = {
            n - 1: M0, 1: M1, n: M2, 2: M3, n - 2: M4
        }
        tb.step(1, 1)
        tb.step(n, 1)
        tb.step(1, len(M2))
        tb.step(n - 1, len(M1) - 1)
        tb.step(2, len(M0) - 1)
        tb.step(n - 2, 1)
        tb.step(2, len(M4))
        tb.step(n - 3, len(M3) - 1)
        prev_r = sum(len(M) // 2 for M in open5)
        _run_odd_block_all_even_s(
            tb, 3, n - 3, q - 1, odd_br, rest_even, assigned, L1_verts, q, n - q - 1, prev_r
        )
        return tb.adj

    if mode == "Thm1C_3vert":
        if O == 2 and E == 4:
            r_odd = (len(odd_br[0]) + len(odd_br[1])) // 2
            tot_a = sum(len(M) // 2 for M in even_br)
            need = (r_odd + tot_a) % 2
            pick = next(i for i, M in enumerate(even_br) if (len(M) // 2) % 2 == need)
            open_e_idx = 0 if pick != 0 else 1
            open_e = even_br[open_e_idx]
            rest_even = [M for i, M in enumerate(even_br) if i != open_e_idx]
        else:
            open_e = even_br[0]
            rest_even = even_br[1:]
        tb = TransferBag(n)
        tb.step(n - 1, D)
        assigned = {n - 1: odd_br[0], 1: odd_br[1], n: open_e}
        tb.step(1, len(odd_br[0]))
        tb.step(n, 1)
        tb.step(1, len(open_e))
        tb.step(n - 2, len(odd_br[1]) - 1)
        prev_r = (len(odd_br[0]) + len(odd_br[1]) + len(open_e)) // 2
        _run_odd_block_all_even_s(
            tb, 2, n - 2, q - 1, odd_br[2:], rest_even, assigned, L1_verts, q, n - q - 1, prev_r
        )
        return tb.adj

    # mode == "Thm1C_D4_E4"
    tot_a = sum(len(M) // 2 for M in even_br)
    pick = next(i for i, M in enumerate(even_br) if (len(M) // 2) % 2 == tot_a % 2)
    ordered = [M for i, M in enumerate(even_br) if i != pick] + [even_br[pick]]
    tb = TransferBag(n)
    tb.step(n - 1, 4)
    assigned = {n - 1: ordered[0], 1: ordered[1], n: ordered[2], n - 2: ordered[3]}
    tb.step(1, 1)
    tb.step(n, 1)
    tb.step(1, len(ordered[2]))
    tb.step(n - 1, len(ordered[1]) - 1)
    tb.step(2, len(ordered[0]) - 1)
    hole = tb.R
    tb.step(n - 2, 1)
    tb.step(2, len(ordered[3]))
    L2_all = [w for u in L1_verts for w in tb.adj[u] if w != 0]
    W_L_rem = sorted(w for w in L2_all if w < tb.L and w != 2)
    W_R_rem = sorted(w for w in L2_all if w > tb.R)
    W_R_hi = [x for x in reversed(W_R_rem) if x > hole]
    W_R_lo = [x for x in reversed(W_R_rem) if x < hole]
    target_s = _assign_targets_from_adj(tb, assigned)
    tb.step(n - 3, target_s[2] - 1)
    _stage2_h1_odd_hole_cross(tb, W_L_rem, W_R_hi, W_R_lo, target_s)
    return tb.adj


def _finish_odd_B_block_from_R(
    tb: TransferBag,
    n0: int,
    q: int,
    base: int,
    B_odd: list[int],
    B_even: list[int],
    k_A: int,
    target_s: dict[int, int],
    parity: str,
) -> None:
    """Theorem 1B / 2A helper: Finishes an odd block of height-2 stars B_j on
    LEFT = [base+1 .. q], RIGHT = [n0-q .. n0-base] starting at cur = n0 - base (sum n0)."""
    O_B, E_B = len(B_odd), len(B_even)
    if E_B % 4 == 0:
        t_B = E_B // 2
        eb = 0
        for p in range(0, t_B, 2):
            u, v = n0 - base - p, base + p + 1
            v2, un, ua = base + p + 2, n0 - base - p - 1, n0 - base - p - 2
            tu, tv = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(v, 1)
            tb.step(u, tv)
            tb.step(v2, tu - 1)
            tv2, tun = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(un, 1)
            tb.step(v2, tun)
            tb.step(ua, tv2 - 1)
        ob = 0
        for j in range(base + t_B + 1, q + 1):
            tb.step(j, B_odd[ob])
            tb.step(n0 - j, B_odd[ob + 1])
            ob += 2
        tb.step(q + 1, B_odd[ob])
        chain = [x for i in range(k_A) for x in (q + 1 + i, n0 - q - 1 - i)]
        (_stage2_all_odd if parity == "odd" else _stage2_all_even)(tb, chain, target_s)
    elif E_B % 4 == 2:
        t_B = E_B // 2
        tb.step(base + 1, B_odd[0])
        ob, eb = 1, 0
        for p in range(t_B):
            if p % 2 == 0:
                v, u, u_exit = base + p + 1, n0 - base - p - 1, n0 - base - p - 2
                tv, tu = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(u, 1)
                tb.step(v, tu)
                tb.step(u_exit, tv - 1)
            else:
                u, v, v_exit = n0 - base - p - 1, base + p + 1, base + p + 2
                tu, tv = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(v, 1)
                tb.step(u, tv)
                tb.step(v_exit, tu - 1)
        for j in range(base + t_B + 1, q + 1):
            tb.step(j, B_odd[ob])
            tb.step(n0 - j - 1, B_odd[ob + 1])
            ob += 2
        chain = [x for i in range(k_A) for x in (n0 - q - 1 - i, q + 1 + i)]
        (_stage2_all_odd if parity == "odd" else _stage2_all_even)(tb, chain, target_s)
    elif E_B % 4 == 1:
        t_B = E_B // 2
        ob = 0
        for j in range(base + 1, base + O_B // 2 + 1):
            tb.step(j, B_odd[ob])
            tb.step(n0 - j, B_odd[ob + 1])
            ob += 2
        b2 = base + O_B // 2
        eb = 0
        for p in range(0, t_B, 2):
            u, v = n0 - b2 - p, b2 + p + 1
            v2, un, ua = b2 + p + 2, n0 - b2 - p - 1, n0 - b2 - p - 2
            tu, tv = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(v, 1)
            tb.step(u, tv)
            tb.step(v2, tu - 1)
            tv2, tun = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(un, 1)
            tb.step(v2, tun)
            tb.step(ua, tv2 - 1)
        tb.step(q + 2, B_even[eb])
        _stage2_from_left_plus_2(tb, q + 1, n0 - q - 1, k_A, k_A, target_s)
    else:  # E_B % 4 == 3
        if O_B >= 2:
            t_B = E_B // 2
            tb.step(base + 1, B_odd[0])
            ob, eb = 1, 0
            for p in range(t_B):
                if p % 2 == 0:
                    v, u, u_exit = base + p + 1, n0 - base - p - 1, n0 - base - p - 2
                    tv, tu = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(u, 1)
                    tb.step(v, tu)
                    tb.step(u_exit, tv - 1)
                else:
                    u, v, v_exit = n0 - base - p - 1, base + p + 1, base + p + 2
                    tu, tv = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(v, 1)
                    tb.step(u, tv)
                    tb.step(v_exit, tu - 1)
            for j in range(base + t_B + 1, q):
                tb.step(j, B_odd[ob])
                tb.step(n0 - j - 1, B_odd[ob + 1])
                ob += 2
            tb.step(q, B_odd[ob])
            tb.step(n0 - q - 2, B_even[eb])
            _stage2_from_right_minus_2(tb, q + 1, n0 - q - 1, k_A, k_A, target_s)
        else:
            t_B = E_B // 2
            eb = 0
            for p in range(t_B):
                if p % 2 == 0:
                    u, v, v_exit = n0 - base - p, base + p + 1, base + p + 2
                    tu, tv = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(v, 1)
                    tb.step(u, tv)
                    tb.step(v_exit, tu - 1)
                else:
                    v, u, u_exit = base + p + 1, n0 - base - p, n0 - base - p - 1
                    tv, tu = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(u, 1)
                    tb.step(v, tu)
                    tb.step(u_exit, tv - 1)
            tb.step(n0 - q, 1)
            tb.step(q + 1, B_even[eb])
            tb.step(n0 - q - 1, target_s[q + 1] - 1)
            chain = [
                x for i in range(k_A - 1) for x in (n0 - q - 1 - i, q + 2 + i)
            ] + [n0 - q - k_A]
            _stage2_all_even(tb, chain, target_s)


def _finish_odd_B_block_from_L(
    tb: TransferBag,
    n0: int,
    q: int,
    base_L: int,
    B_odd: list[int],
    B_even: list[int],
    k_A: int,
    target_s: dict[int, int],
    parity: str,
) -> None:
    """Exact mirror of _finish_odd_B_block_from_R: LEFT = [base_L .. q] (size d+1),
    RIGHT = [n0-q .. n0-base_L-1] (size d), starting at cur = base_L (sum n0)."""
    O_B, E_B = len(B_odd), len(B_even)
    d = q - base_L
    R_top = n0 - base_L - 1
    if E_B % 4 == 0:
        t_B = E_B // 2
        eb = 0
        for p in range(0, t_B, 2):
            v, u = base_L + p, R_top - p
            u2, vn, va = R_top - p - 1, base_L + p + 1, base_L + p + 2
            tv, tu = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(u, 1)
            tb.step(v, tu)
            tb.step(u2, tv - 1)
            tu2, tvn = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(vn, 1)
            tb.step(u2, tvn)
            tb.step(va, tu2 - 1)
        ob = 0
        for j in range(t_B, d):
            v, u = base_L + j, R_top - j
            tb.step(u, B_odd[ob])
            tb.step(v + 1, B_odd[ob + 1])
            ob += 2
        tb.step(n0 - q - 1, B_odd[ob])
        chain = [x for i in range(k_A) for x in (n0 - q - 1 - i, q + 1 + i)]
        (_stage2_all_odd if parity == "odd" else _stage2_all_even)(tb, chain, target_s)
    elif E_B % 4 == 2:
        t_B = E_B // 2
        tb.step(R_top, B_odd[0])
        ob, eb = 1, 0
        for p in range(t_B):
            if p % 2 == 0:
                u, v, v_exit = R_top - p, base_L + p + 1, base_L + p + 2
                tu, tv = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(v, 1)
                tb.step(u, tv)
                tb.step(v_exit, tu - 1)
            else:
                v, u, u_exit = base_L + p + 1, R_top - p, R_top - p - 1
                tv, tu = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(u, 1)
                tb.step(v, tu)
                tb.step(u_exit, tv - 1)
        for j in range(t_B, d):
            v, u = base_L + j + 1, R_top - j
            tb.step(u, B_odd[ob])
            tb.step(v + 1, B_odd[ob + 1])
            ob += 2
        chain = [x for i in range(k_A) for x in (q + 1 + i, n0 - q - 1 - i)]
        (_stage2_all_odd if parity == "odd" else _stage2_all_even)(tb, chain, target_s)
    elif E_B % 4 == 1:
        t_B = E_B // 2
        ob = 0
        for j in range(O_B // 2):
            v, u = base_L + j, R_top - j
            tb.step(u, B_odd[ob])
            tb.step(v + 1, B_odd[ob + 1])
            ob += 2
        off = O_B // 2
        eb = 0
        for p in range(0, t_B, 2):
            v, u = base_L + off + p, R_top - off - p
            u2, vn, va = R_top - off - p - 1, base_L + off + p + 1, base_L + off + p + 2
            tv, tu = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(u, 1)
            tb.step(v, tu)
            tb.step(u2, tv - 1)
            tu2, tvn = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(vn, 1)
            tb.step(u2, tvn)
            tb.step(va, tu2 - 1)
        tb.step(n0 - q - 2, B_even[eb])
        _stage2_from_right_minus_2(tb, q + 1, n0 - q - 1, k_A, k_A, target_s)
    else:  # E_B % 4 == 3
        if O_B >= 2:
            t_B = E_B // 2
            tb.step(R_top, B_odd[0])
            ob, eb = 1, 0
            for p in range(t_B):
                if p % 2 == 0:
                    u, v, v_exit = R_top - p, base_L + p + 1, base_L + p + 2
                    tu, tv = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(v, 1)
                    tb.step(u, tv)
                    tb.step(v_exit, tu - 1)
                else:
                    v, u, u_exit = base_L + p + 1, R_top - p, R_top - p - 1
                    tv, tu = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(u, 1)
                    tb.step(v, tu)
                    tb.step(u_exit, tv - 1)
            for j in range(t_B, d - 1):
                v, u = base_L + j + 1, R_top - j
                tb.step(u, B_odd[ob])
                tb.step(v + 1, B_odd[ob + 1])
                ob += 2
            tb.step(n0 - q, B_odd[ob])
            tb.step(q + 2, B_even[eb])
            _stage2_from_left_plus_2(tb, q + 1, n0 - q - 1, k_A, k_A, target_s)
        else:
            t_B = E_B // 2
            eb = 0
            for p in range(t_B):
                if p % 2 == 0:
                    v, u, u_exit = base_L + p, R_top - p, R_top - p - 1
                    tv, tu = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(u, 1)
                    tb.step(v, tu)
                    tb.step(u_exit, tv - 1)
                else:
                    u, v, v_exit = R_top - p, base_L + p, base_L + p + 1
                    tu, tv = B_even[eb], B_even[eb + 1]
                    eb += 2
                    tb.step(v, 1)
                    tb.step(u, tv)
                    tb.step(v_exit, tu - 1)
            tb.step(q, 1)
            tb.step(n0 - q - 1, B_even[eb])
            tb.step(q + 1, target_s[n0 - q - 1] - 1)
            chain = [
                x for i in range(k_A - 1) for x in (q + 1 + i, n0 - q - 2 - i)
            ] + [q + k_A]
            _stage2_all_even(tb, chain, target_s)


def _check_B_stars_odd_D(
    A_pure: list[tuple[int, ...]], B_stars: list[int], parity: str
) -> str | None:
    """Exact hypothesis check for Theorems 1B (even s) & 2A-B (odd s) with k >= 1."""
    m, k_B = len(A_pure), len(B_stars)
    if (m + k_B) % 2 != 1 or k_B < 1:
        return None
    O_A = sum(1 for M in A_pure if len(M) % 2 == 1)
    E_A = m - O_A
    E_B = sum(1 for t in B_stars if t % 2 == 0)
    if E_A % 2 != 0:
        return None
    if E_A % 4 == 0 and O_A % 2 == 0:
        k_A = sum(len(M) for M in A_pure) // 2
        if parity == "odd" and E_B % 2 != 0:
            return None
        if parity == "even" and E_B % 2 == 1 and k_A < 2:
            return None
        return "B1"
    if E_A % 4 == 2 and O_A % 2 == 0 and O_A >= 2:
        k_A = sum(len(M) for M in A_pure) // 2
        if parity == "odd" and E_B % 2 != 0:
            return None
        if parity == "even" and E_B % 2 == 1 and k_A < 2:
            return None
        return "B2"
    if E_A % 4 == 0 and O_A % 2 == 1:
        k_R = (sum(len(M) for M in A_pure) - 1) // 2
        k_L = k_R + 1
        if parity == "odd" and E_B % 4 != 0:
            return None
        if parity == "even" and E_B % 4 not in (0, 1):
            return None
        if parity == "even" and E_B % 4 == 1 and (k_L < 2 or k_R < 1):
            return None
        return "B3"
    if E_A % 4 == 2 and O_A % 2 == 1:
        k_L = (sum(len(M) for M in A_pure) - 1) // 2
        k_R = k_L + 1
        if parity == "odd" and E_B % 4 != 0:
            return None
        if parity == "even" and E_B % 4 not in (0, 1):
            return None
        if parity == "even" and E_B % 4 == 1 and (k_R < 2 or k_L < 1):
            return None
        return "B4"
    return None


def _build_B_stars_odd_D(
    A_pure: list[tuple[int, ...]], B_stars: list[int], parity: str, case_id: str
) -> dict[int, set[int]]:
    """Executes Theorems 1B & 2A (k >= 1 height-2 stars placed last in Stage 1)."""
    m, k_B = len(A_pure), len(B_stars)
    D = m + k_B
    q = (D - 1) // 2
    A_odd = [M for M in A_pure if len(M) % 2 == 1]
    A_even = [M for M in A_pure if len(M) % 2 == 0]
    B_odd = [t for t in B_stars if t % 2 == 1]
    B_even = [t for t in B_stars if t % 2 == 0]
    O_A, E_A = len(A_odd), len(A_even)
    O_B, E_B = len(B_odd), len(B_even)
    n0 = sum(1 + sum(d + 1 for d in M) for M in A_pure) + sum(1 + t for t in B_stars)

    if case_id == "B1":
        k_A = sum(len(M) for M in A_pure) // 2
        tb = TransferBag(n0)
        tb.step(n0, D)
        assigned_A: dict[int, tuple[int, ...]] = {}
        t_A = E_A // 2
        e_idx = 0
        for p in range(0, t_A, 2):
            u, v, v2, un, ua = n0 - p, p + 1, p + 2, n0 - p - 1, n0 - p - 2
            Mu, Mv = A_even[e_idx], A_even[e_idx + 1]
            e_idx += 2
            assigned_A[u] = Mu
            assigned_A[v] = Mv
            tb.step(v, 1)
            tb.step(u, len(Mv))
            tb.step(v2, len(Mu) - 1)
            Mv2, Mun = A_even[e_idx], A_even[e_idx + 1]
            e_idx += 2
            assigned_A[v2] = Mv2
            assigned_A[un] = Mun
            tb.step(un, 1)
            tb.step(v2, len(Mun))
            tb.step(ua, len(Mv2) - 1)
        o_idx = 0
        for j in range(t_A + 1, t_A + O_A // 2 + 1):
            u, v = n0 - j + 1, j
            Mu, Mv = A_odd[o_idx], A_odd[o_idx + 1]
            o_idx += 2
            assigned_A[u] = Mu
            assigned_A[v] = Mv
            tb.step(v, len(Mu))
            tb.step(n0 - j, len(Mv))
        target_s = _assign_targets_from_adj(tb, assigned_A)
        _finish_odd_B_block_from_R(tb, n0, q, t_A + O_A // 2, B_odd, B_even, k_A, target_s, parity)
        return tb.adj

    if case_id == "B2":
        k_A = sum(len(M) for M in A_pure) // 2
        tb = TransferBag(n0)
        tb.step(n0, D)
        assigned_A = {n0: A_odd[0]}
        tb.step(1, len(A_odd[0]))
        t_A = E_A // 2
        o_idx, e_idx = 1, 0
        for p in range(t_A):
            if p % 2 == 0:
                v, u, u_exit = p + 1, n0 - p - 1, n0 - p - 2
                Mv, Mu = A_even[e_idx], A_even[e_idx + 1]
                e_idx += 2
                assigned_A[v] = Mv
                assigned_A[u] = Mu
                tb.step(u, 1)
                tb.step(v, len(Mu))
                tb.step(u_exit, len(Mv) - 1)
            else:
                u, v, v_exit = n0 - p - 1, p + 1, p + 2
                Mu, Mv = A_even[e_idx], A_even[e_idx + 1]
                e_idx += 2
                assigned_A[u] = Mu
                assigned_A[v] = Mv
                tb.step(v, 1)
                tb.step(u, len(Mv))
                tb.step(v_exit, len(Mu) - 1)
        assigned_A[n0 - t_A - 1] = A_odd[o_idx]
        o_idx += 1
        tb.step(t_A + 1, len(assigned_A[n0 - t_A - 1]))
        for j in range((O_A - 2) // 2):
            v, u = t_A + 1 + j, n0 - t_A - 2 - j
            Mv, Mu = A_odd[o_idx], A_odd[o_idx + 1]
            o_idx += 2
            assigned_A[v] = Mv
            assigned_A[u] = Mu
            tb.step(u, len(Mv))
            tb.step(v + 1, len(Mu))
        target_s = _assign_targets_from_adj(tb, assigned_A)
        base_L = t_A + 1 + (O_A - 2) // 2
        _finish_odd_B_block_from_L(tb, n0, q, base_L, B_odd, B_even, k_A, target_s, parity)
        return tb.adj

    if case_id == "B3":
        k_R = (sum(len(M) for M in A_pure) - 1) // 2
        k_L = k_R + 1
        tb = TransferBag(n0)
        tb.step(n0, D)
        assigned_A = {}
        t_A = E_A // 2
        e_idx = 0
        for p in range(0, t_A, 2):
            u, v, v2, un, ua = n0 - p, p + 1, p + 2, n0 - p - 1, n0 - p - 2
            Mu, Mv = A_even[e_idx], A_even[e_idx + 1]
            e_idx += 2
            assigned_A[u] = Mu
            assigned_A[v] = Mv
            tb.step(v, 1)
            tb.step(u, len(Mv))
            tb.step(v2, len(Mu) - 1)
            Mv2, Mun = A_even[e_idx], A_even[e_idx + 1]
            e_idx += 2
            assigned_A[v2] = Mv2
            assigned_A[un] = Mun
            tb.step(un, 1)
            tb.step(v2, len(Mun))
            tb.step(ua, len(Mv2) - 1)
        o_idx = 0
        for j in range(t_A + 1, t_A + (O_A - 1) // 2 + 1):
            u, v = n0 - j + 1, j
            Mu, Mv = A_odd[o_idx], A_odd[o_idx + 1]
            o_idx += 2
            assigned_A[u] = Mu
            assigned_A[v] = Mv
            tb.step(v, len(Mu))
            tb.step(n0 - j, len(Mv))
        b_u = n0 - (t_A + (O_A - 1) // 2)
        b_v = t_A + (O_A - 1) // 2 + 1
        assigned_A[b_u] = A_odd[o_idx]
        tb.step(b_v, len(A_odd[o_idx]))
        target_s = _assign_targets_from_adj(tb, assigned_A)
        if E_B % 4 == 0:
            ob = 0
            for j in range(O_B // 2):
                v, u = b_v + j, b_u - 1 - j
                tb.step(u, B_odd[ob])
                tb.step(v + 1, B_odd[ob + 1])
                ob += 2
            eb = 0
            off = O_B // 2
            for p in range(0, E_B // 2, 2):
                v, u = b_v + off + p, b_u - 1 - off - p
                un, v2, v3 = b_u - 2 - off - p, b_v + off + p + 1, b_v + off + p + 2
                tv, tu = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(u, 1)
                tb.step(v, tu)
                tb.step(un, tv - 1)
                tun, tv2 = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(v2, 1)
                tb.step(un, tv2)
                tb.step(v3, tun - 1)
            chain = [x for i in range(k_R) for x in (q + 1 + i, n0 - q - 1 - i)] + [q + 1 + k_R]
            (_stage2_all_odd if parity == "odd" else _stage2_all_even)(tb, chain, target_s)
        else:  # E_B % 4 == 1
            ob = 0
            for j in range((O_B - 1) // 2):
                v, u = b_v + j, b_u - 1 - j
                tb.step(u, B_odd[ob])
                tb.step(v + 1, B_odd[ob + 1])
                ob += 2
            off = (O_B - 1) // 2
            eb = 0
            for p in range(0, E_B // 2, 2):
                v, u = b_v + off + p, b_u - 1 - off - p
                un, v2, v3 = b_u - 2 - off - p, b_v + off + p + 1, b_v + off + p + 2
                tv, tu = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(u, 1)
                tb.step(v, tu)
                tb.step(un, tv - 1)
                tun, tv2 = B_even[eb], B_even[eb + 1]
                eb += 2
                tb.step(v2, 1)
                tb.step(un, tv2)
                tb.step(v3, tun - 1)
            tb.step(n0 - q, B_odd[ob])
            tb.step(q + 2, B_even[eb])
            _stage2_from_left_plus_2(tb, q + 1, n0 - q - 1, k_L, k_R, target_s)
        return tb.adj

    # case_id == "B4"
    k_L = (sum(len(M) for M in A_pure) - 1) // 2
    k_R = k_L + 1
    tb = TransferBag(n0)
    tb.step(n0, D)
    assigned_A = {n0: A_odd[0]}
    tb.step(1, len(A_odd[0]))
    t_A = E_A // 2
    o_idx, e_idx = 1, 0
    for p in range(t_A):
        if p % 2 == 0:
            v, u, u_exit = p + 1, n0 - p - 1, n0 - p - 2
            Mv, Mu = A_even[e_idx], A_even[e_idx + 1]
            e_idx += 2
            assigned_A[v] = Mv
            assigned_A[u] = Mu
            tb.step(u, 1)
            tb.step(v, len(Mu))
            tb.step(u_exit, len(Mv) - 1)
        else:
            u, v, v_exit = n0 - p - 1, p + 1, p + 2
            Mu, Mv = A_even[e_idx], A_even[e_idx + 1]
            e_idx += 2
            assigned_A[u] = Mu
            assigned_A[v] = Mv
            tb.step(v, 1)
            tb.step(u, len(Mv))
            tb.step(v_exit, len(Mu) - 1)
    for j in range((O_A - 1) // 2):
        u, v = n0 - t_A - 1 - j, t_A + 1 + j
        Mu, Mv = A_odd[o_idx], A_odd[o_idx + 1]
        o_idx += 2
        assigned_A[u] = Mu
        assigned_A[v] = Mv
        tb.step(v, len(Mu))
        tb.step(u - 1, len(Mv))
    target_s = _assign_targets_from_adj(tb, assigned_A)
    b_u = n0 - t_A - 1 - (O_A - 1) // 2
    b_v = t_A + 1 + (O_A - 1) // 2
    if E_B % 4 == 0:
        ob = 0
        for j in range(O_B // 2):
            u, v = b_u - j, b_v + j
            tb.step(v, B_odd[ob])
            tb.step(u - 1, B_odd[ob + 1])
            ob += 2
        eb = 0
        off = O_B // 2
        for p in range(0, E_B // 2, 2):
            u, v = b_u - off - p, b_v + off + p
            v2, un, u3 = b_v + off + p + 1, b_u - off - p - 1, b_u - off - p - 2
            tu, tv = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(v, 1)
            tb.step(u, tv)
            tb.step(v2, tu - 1)
            tv2, tun = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(un, 1)
            tb.step(v2, tun)
            tb.step(u3, tv2 - 1)
        chain = [x for i in range(k_L) for x in (n0 - q - 1 - i, q + 1 + i)] + [n0 - q - 1 - k_L]
        (_stage2_all_odd if parity == "odd" else _stage2_all_even)(tb, chain, target_s)
    else:  # E_B % 4 == 1
        ob = 0
        for j in range((O_B - 1) // 2):
            u, v = b_u - j, b_v + j
            tb.step(v, B_odd[ob])
            tb.step(u - 1, B_odd[ob + 1])
            ob += 2
        off = (O_B - 1) // 2
        eb = 0
        for p in range(0, E_B // 2, 2):
            u, v = b_u - off - p, b_v + off + p
            v2, un, u3 = b_v + off + p + 1, b_u - off - p - 1, b_u - off - p - 2
            tu, tv = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(v, 1)
            tb.step(u, tv)
            tb.step(v2, tu - 1)
            tv2, tun = B_even[eb], B_even[eb + 1]
            eb += 2
            tb.step(un, 1)
            tb.step(v2, tun)
            tb.step(u3, tv2 - 1)
        tb.step(q, B_odd[ob])
        tb.step(n0 - q - 2, B_even[eb])
        _stage2_from_right_minus_2(tb, q + 1, n0 - q - 1, k_L, k_R, target_s)
    return tb.adj


# =============================================================================
# 5. Theorem 2A, Lemma 7 (4-State Automaton) & Theorem 2B (Mixed-Parity Odd D)
# =============================================================================
def _build_2A_odd_m_odd_s(A_pure: list[tuple[int, ...]]) -> dict[int, set[int]]:
    """Theorem 2A (k = 0): Odd m >= 3, even E_A, all odd s(w) >= 1, f(c) = 0."""
    D = len(A_pure)
    odd_br = [M for M in A_pure if len(M) % 2 == 1]
    even_br = [M for M in A_pure if len(M) % 2 == 0]
    E = len(even_br)
    q = (D - 1) // 2
    n = sum(1 + sum(d + 1 for d in M) for M in A_pure)
    tb = TransferBag(n)
    tb.step(n, D)
    assigned: dict[int, tuple[int, ...]] = {}
    M_total = sum(len(M) for M in A_pure)
    if E % 4 == 0:
        t = E // 2
        e_idx = 0
        for p in range(0, t, 2):
            u, v, v2, un, ua = n - p, p + 1, p + 2, n - p - 1, n - p - 2
            Mu, Mv = even_br[e_idx], even_br[e_idx + 1]
            e_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, 1)
            tb.step(u, len(Mv))
            tb.step(v2, len(Mu) - 1)
            Mv2, Mun = even_br[e_idx], even_br[e_idx + 1]
            e_idx += 2
            assigned[v2] = Mv2
            assigned[un] = Mun
            tb.step(un, 1)
            tb.step(v2, len(Mun))
            tb.step(ua, len(Mv2) - 1)
        o_idx = 0
        for j in range(t + 1, q + 1):
            u, v = n - j + 1, j
            Mu, Mv = odd_br[o_idx], odd_br[o_idx + 1]
            o_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, len(Mu))
            tb.step(n - j, len(Mv))
        assigned[n - q] = odd_br[o_idx]
        tb.step(q + 1, len(odd_br[o_idx]))
        k = (M_total - 1) // 2
        chain = [x for i in range(k) for x in (q + 1 + i, n - q - 1 - i)] + [q + 1 + k]
        _stage2_all_odd(tb, chain, _assign_targets_from_adj(tb, assigned))
    else:  # E % 4 == 2
        t = E // 2
        assigned[n] = odd_br[0]
        tb.step(1, len(odd_br[0]))
        o_idx, e_idx = 1, 0
        for p in range(t):
            if p % 2 == 0:
                v, u, u_exit = p + 1, n - p - 1, n - p - 2
                Mv, Mu = even_br[e_idx], even_br[e_idx + 1]
                e_idx += 2
                assigned[v] = Mv
                assigned[u] = Mu
                tb.step(u, 1)
                tb.step(v, len(Mu))
                tb.step(u_exit, len(Mv) - 1)
            else:
                u, v, v_exit = n - p - 1, p + 1, p + 2
                Mu, Mv = even_br[e_idx], even_br[e_idx + 1]
                e_idx += 2
                assigned[u] = Mu
                assigned[v] = Mv
                tb.step(v, 1)
                tb.step(u, len(Mv))
                tb.step(v_exit, len(Mu) - 1)
        for j in range(t + 1, q + 1):
            u, v = n - j, j
            Mu, Mv = odd_br[o_idx], odd_br[o_idx + 1]
            o_idx += 2
            assigned[u] = Mu
            assigned[v] = Mv
            tb.step(v, len(Mu))
            tb.step(n - j - 1, len(Mv))
        k = (M_total - 1) // 2
        chain = [x for i in range(k) for x in (n - q - 1 - i, q + 1 + i)] + [n - q - 1 - k]
        _stage2_all_odd(tb, chain, _assign_targets_from_adj(tb, assigned))
    return tb.adj


# Lemma 7: Exact 4-State Automaton {R0, L1, Rm1, L0}
# States encode (side, L_lo + R_hi - n0, sum - n0, bal):
#   "R0" : cur=R_hi, R_hi+L_lo = n0+1, sum = n0,   bal = 0
#   "L1" : cur=L_lo, R_hi+L_lo = n0,   sum = n0+1, bal = +1
#   "Rm1": cur=R_hi, R_hi+L_lo = n0,   sum = n0-1, bal = -1
#   "L0" : cur=L_lo, R_hi+L_lo = n0-1, sum = n0,   bal = 0
_STATE_BAL: dict[str, int] = {"R0": 0, "L1": 1, "Rm1": -1, "L0": 0}


def _automaton_group_transition(state: str, O_g: int, E_g: int) -> str | None:
    """Lemma 7 exact closed-form transition of a group (O_g, E_g) with even E_g."""
    if E_g % 2 != 0:
        return None
    if E_g % 4 == 0:
        if O_g % 2 == 0:
            return state
        return {"R0": "L1", "L1": "R0", "Rm1": "L0", "L0": "Rm1"}[state]
    # E_g % 4 == 2
    if state == "L1":
        return "Rm1" if O_g % 2 == 0 else "L0"
    if state == "Rm1":
        return "L1" if O_g % 2 == 0 else "R0"
    if O_g < 1:
        return None
    if state == "R0":
        return "Rm1" if O_g % 2 == 1 else "L0"
    # state == "L0"
    return "L1" if O_g % 2 == 1 else "R0"


def _decompose_mixed_groups(
    A_specs: list[BranchSpec], B_stars: list[int]
) -> list[tuple[str, list[BranchSpec]]] | None:
    """Partition branches into the canonical ordered groups of Theorem 2B."""
    pure_odd: list[BranchSpec] = []
    pure_even: list[BranchSpec] = []
    mixed_pure: list[BranchSpec] = []
    l2_branches: list[BranchSpec] = []
    for sp in A_specs:
        p_l2, stars = sp
        if p_l2 > 0:
            l2_branches.append(sp)
        elif all(s % 2 == 1 for s in stars):
            pure_odd.append(sp)
        elif all(s % 2 == 0 for s in stars):
            pure_even.append(sp)
        else:
            mixed_pure.append(sp)
    if len(l2_branches) > 1 or len(mixed_pure) > 1:
        return None
    if l2_branches and (mixed_pure or pure_even):
        if any(s % 2 == 1 for s in l2_branches[0][1]):
            return None
    groups: list[tuple[str, list[BranchSpec]]] = []
    if pure_odd:
        groups.append(("odd_A", pure_odd))
    if mixed_pure:
        groups.append(("mix_A", mixed_pure))
    if pure_even:
        groups.append(("even_A", pure_even))
    if l2_branches:
        groups.append(("l2_A", l2_branches))
    if B_stars:
        groups.append(("B", [(t, ()) for t in B_stars]))
    for _, glist in groups:
        if sum(1 for p, st in glist if (p + len(st)) % 2 == 0) % 2 != 0:
            return None
    return groups


def _check_2B_automaton(
    A_specs: list[BranchSpec], B_stars: list[int]
) -> tuple[list[tuple[str, list[BranchSpec]]], str] | None:
    """Exact Lemma 7 algebraic check for Theorem 2B (mixed-parity odd D >= 3)."""
    D = len(A_specs) + len(B_stars)
    if D % 2 != 1 or D < 3:
        return None
    groups = _decompose_mixed_groups(A_specs, B_stars)
    if groups is None:
        return None
    state = "R0"
    a_boundaries: list[str] = ["R0"]
    for gname, glist in groups:
        O_g = sum(1 for p, st in glist if (p + len(st)) % 2 == 1)
        E_g = len(glist) - O_g
        nxt = _automaton_group_transition(state, O_g, E_g)
        if nxt is None:
            return None
        state = nxt
        if gname != "B":
            a_boundaries.append(state)
    if state == "L1":
        if all(_STATE_BAL[s] in (0, 1) for s in a_boundaries):
            return groups, "L1"
    elif state == "Rm1":
        if all(_STATE_BAL[s] in (-1, 0) for s in a_boundaries):
            return groups, "Rm1"
    return None


def _build_2B_automaton(
    A_specs: list[BranchSpec],
    B_stars: list[int],
    groups: list[tuple[str, list[BranchSpec]]],
    end_state: str,
) -> dict[int, set[int]]:
    """Executes the exact 4-state automaton walk (Lemma 7) + Lemma 5a Stage 2."""
    D = len(A_specs) + len(B_stars)
    q = (D - 1) // 2
    n0 = (
        sum(1 + p + len(st) + sum(st) for p, st in A_specs)
        + sum(1 + t for t in B_stars)
    )
    tb = TransferBag(n0)
    tb.step(n0, D)
    L_lo, R_hi = 1, n0
    state = "R0"
    assigned: dict[int, tuple[str, BranchSpec]] = {}

    def step_odd(gname: str, sp: BranchSpec) -> None:
        nonlocal L_lo, R_hi, state
        d = sp[0] + len(sp[1])
        if state in ("R0", "Rm1"):
            u = R_hi
            nxt = L_lo if L_lo <= q else q + 1
            assigned[u] = (gname, sp)
            tb.step(nxt, d)
            R_hi -= 1
            state = "L1" if state == "R0" else "L0"
        else:
            v = L_lo
            nxt = R_hi if R_hi >= n0 - q else n0 - q - 1
            assigned[v] = (gname, sp)
            tb.step(nxt, d)
            L_lo += 1
            state = "R0" if state == "L1" else "Rm1"

    def step_even_pair(gname: str, sp1: BranchSpec, sp2: BranchSpec) -> None:
        nonlocal L_lo, R_hi, state
        d1, d2 = sp1[0] + len(sp1[1]), sp2[0] + len(sp2[1])
        if state == "L1":
            v, u, u_exit = L_lo, R_hi, R_hi - 1
            assigned[v] = (gname, sp1)
            assigned[u] = (gname, sp2)
            tb.step(u, 1)
            tb.step(v, d2)
            tb.step(u_exit, d1 - 1)
            L_lo += 1
            R_hi -= 1
            state = "Rm1"
        elif state == "Rm1":
            u, v, v_exit = R_hi, L_lo, L_lo + 1
            assigned[u] = (gname, sp1)
            assigned[v] = (gname, sp2)
            tb.step(v, 1)
            tb.step(u, d2)
            tb.step(v_exit, d1 - 1)
            R_hi -= 1
            L_lo += 1
            state = "L1"
        else:
            raise AssertionError(f"step_even_pair requires L1 or Rm1, got {state}")

    def step_even_4tuple(
        gname: str, s1: BranchSpec, s2: BranchSpec, s3: BranchSpec, s4: BranchSpec
    ) -> None:
        nonlocal L_lo, R_hi
        d1, d2 = s1[0] + len(s1[1]), s2[0] + len(s2[1])
        d3, d4 = s3[0] + len(s3[1]), s4[0] + len(s4[1])
        if state == "R0":
            u, v, v2, un, ua = R_hi, L_lo, L_lo + 1, R_hi - 1, R_hi - 2
            assigned[u] = (gname, s1)
            assigned[v] = (gname, s2)
            tb.step(v, 1)
            tb.step(u, d2)
            tb.step(v2, d1 - 1)
            assigned[v2] = (gname, s3)
            assigned[un] = (gname, s4)
            tb.step(un, 1)
            tb.step(v2, d4)
            tb.step(ua, d3 - 1)
            R_hi -= 2
            L_lo += 2
        elif state == "L0":
            v, u, u2, vn, va = L_lo, R_hi, R_hi - 1, L_lo + 1, L_lo + 2
            assigned[v] = (gname, s1)
            assigned[u] = (gname, s2)
            tb.step(u, 1)
            tb.step(v, d2)
            tb.step(u2, d1 - 1)
            assigned[u2] = (gname, s3)
            assigned[vn] = (gname, s4)
            tb.step(vn, 1)
            tb.step(u2, d4)
            tb.step(va, d3 - 1)
            L_lo += 2
            R_hi -= 2
        else:
            step_even_pair(gname, s1, s2)
            step_even_pair(gname, s3, s4)

    for gname, glist in groups:
        g_odd = [sp for sp in glist if (sp[0] + len(sp[1])) % 2 == 1]
        g_even = [sp for sp in glist if (sp[0] + len(sp[1])) % 2 == 0]
        if len(g_even) % 4 == 0:
            for idx in range(0, len(g_even), 4):
                step_even_4tuple(
                    gname, g_even[idx], g_even[idx + 1], g_even[idx + 2], g_even[idx + 3]
                )
            for sp in g_odd:
                step_odd(gname, sp)
        else:  # len(g_even) % 4 == 2
            if state in ("R0", "L0"):
                step_odd(gname, g_odd.pop(0))
            for idx in range(0, len(g_even), 2):
                step_even_pair(gname, g_even[idx], g_even[idx + 1])
            for sp in g_odd:
                step_odd(gname, sp)

    if state != end_state or L_lo != q + 1 or R_hi != n0 - q - 1:
        raise AssertionError("Lemma 7 automaton did not terminate at expected exit state")

    W_L_A = sorted(
        w for u, (gn, _) in assigned.items() if gn != "B" for w in tb.adj[u] if w != 0 and w < tb.L
    )
    W_R_A = sorted(
        w for u, (gn, _) in assigned.items() if gn != "B" for w in tb.adj[u] if w != 0 and w > tb.R
    )
    k_L, k_R = len(W_L_A), len(W_R_A)
    if end_state == "L1":
        chain = [x for i in range(k_R) for x in (q + 1 + i, n0 - q - 1 - i)]
        if k_L > k_R:
            chain.append(q + k_L)
    else:
        chain = [x for i in range(k_L) for x in (n0 - q - 1 - i, q + 1 + i)]
        if k_R > k_L:
            chain.append(n0 - q - k_R)

    pos = {w: idx for idx, w in enumerate(chain)}
    target_s: dict[int, int] = {}
    for u, (gn, (p_l2, stars)) in assigned.items():
        if gn == "B":
            continue
        ws = sorted((w for w in tb.adj[u] if w != 0), key=lambda w: pos[w])
        vals = [s for s in stars if s % 2 == 1] + [s for s in stars if s % 2 == 0] + [0] * p_l2
        for w, sv in zip(ws, vals):
            target_s[w] = sv
    _stage2_prefix_odd_suffix_even(tb, chain, target_s)
    return tb.adj


# =============================================================================
# 6. Theorem 2C (Mixed-Parity Mirror-Split) & Lemma 6 (Single-Branch 0-Centered)
# =============================================================================
def _build_symmetric_S_prefix_split(
    a: int, m2: int, L_pre: int, o2: int
) -> list[int] | None:
    """Theorem 2C closed-form construction of symmetric S subset [1..a-1] of size m2
    with exactly o2 elements in [1..L_pre]."""
    has_mid = a % 2 == 0
    mid_pt = a // 2
    mid_in_pre = has_mid and (mid_pt <= L_pre)
    if m2 % 2 == 1:
        if not has_mid:
            return None
        use_mid = True
        rem_pairs = (m2 - 1) // 2
        need_pre = o2 - (1 if mid_in_pre else 0)
    else:
        use_mid = False
        rem_pairs = m2 // 2
        need_pre = o2
    if need_pre < 0 or rem_pairs < 0:
        return None

    type2: list[tuple[int, int]] = []
    type1: list[tuple[int, int]] = []
    type0: list[tuple[int, int]] = []
    for x in range(1, (a + 1) // 2):
        y = a - x
        if x == y:
            continue
        if y <= L_pre:
            type2.append((x, y))
        elif x <= L_pre:
            type1.append((x, y))
        else:
            type0.append((x, y))
    n2, n1, n0 = len(type2), len(type1), len(type0)
    lo = max(0, (need_pre - n1 + 1) // 2, need_pre - rem_pairs)
    hi = min(n2, need_pre // 2, n0 + need_pre - rem_pairs)
    if lo > hi:
        return None
    c2 = lo
    c1 = need_pre - 2 * c2
    c0 = rem_pairs - c2 - c1
    S: list[int] = [mid_pt] if use_mid else []
    for x, y in type2[:c2] + type1[:c1] + type0[:c0]:
        S.extend([x, y])
    return S


def _check_2C_mirror_split(
    A_specs: list[BranchSpec],
) -> tuple[int, int, list[int]] | None:
    """Exact hypothesis check for Theorem 2C (m = 2, k = 0, Mirror-Split)."""
    if len(A_specs) != 2:
        return None
    for idx1, idx2 in ((0, 1), (1, 0)):
        p1, st1 = A_specs[idx1]
        p2, st2 = A_specs[idx2]
        if p2 != 0 or p1 > 1:
            continue
        m1, m2 = p1 + len(st1), len(st2)
        M = m1 + m2
        if M % 2 != 0 or m2 > m1:
            continue
        a = M // 2 + 1
        o1 = sum(1 for s in st1 if s % 2 == 1)
        o2 = sum(1 for s in st2 if s % 2 == 1)
        L_pre = (o1 + o2 + 1) // 2
        S = _build_symmetric_S_prefix_split(a, m2, L_pre, o2)
        if S is not None:
            return idx1, idx2, S
    return None


def _build_2C_mirror_split(
    A_specs: list[BranchSpec], idx1: int, idx2: int, S: list[int]
) -> dict[int, set[int]]:
    """Executes Theorem 2C (Mirror-Split + Lemma 5a Stage 2 + complement -> f(c)=0)."""
    p1, st1 = A_specs[idx1]
    _, st2 = A_specs[idx2]
    m1, m2 = p1 + len(st1), len(st2)
    M = m1 + m2
    a = M // 2 + 1
    O_tot = sum(1 for s in st1 if s % 2 == 1) + sum(1 for s in st2 if s % 2 == 1)
    n = 2 + M + sum(st1) + sum(st2)
    adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}
    for i in range(1, n + 1):
        adj[0].add(i)
        adj[i].add(0)

    def move(u: int, v: int, xs: list[int]) -> None:
        for x in xs:
            adj[u].remove(x)
            adj[x].remove(u)
            adj[v].add(x)
            adj[x].add(v)

    move(0, n, list(range(a, n - a + 1)))
    move(0, a, S)
    move(n, 1, list(range(a + 1, n - a + 1)))
    chain = [x for i in range(1, a) for x in (i, n - i)]
    S_set = set(S)
    it2_odd = iter(s for s in st2 if s % 2 == 1)
    it2_even = iter(s for s in st2 if s % 2 == 0)
    it1_odd = iter(s for s in st1 if s % 2 == 1)
    it1_even = iter(s for s in st1 if s % 2 == 0)
    target_s: dict[int, int] = {}
    for idx, w in enumerate(chain):
        if idx < O_tot:
            target_s[w] = next(it2_odd) if w in S_set else next(it1_odd)
        elif idx < M - p1:
            target_s[w] = next(it2_even) if w in S_set else next(it1_even)
        else:
            target_s[w] = 0
    tb = TransferBag(n)
    tb.adj = adj
    tb.cur = 1
    tb.L, tb.R = a + 1, n - a
    _stage2_prefix_odd_suffix_even(tb, chain, target_s)
    # Complement label map v -> n - v shifts center from n to 0
    return {n - u: {n - v for v in nbrs} for u, nbrs in tb.adj.items()}


def _check_lemma6_single_branch(sp: BranchSpec) -> tuple[str, int, int] | None:
    """Exact hypothesis check for Lemma 6 (0-centered single branch T' = {c} U A_1)."""
    p_l2, stars = sp
    m_plus = len(stars)
    m1 = p_l2 + m_plus
    if m_plus == 1:
        return ("cat", 1, 0)
    if m1 % 2 == 1:
        return ("odd_m1", (m1 + 1) // 2, (m1 - 1) // 2)
    if m1 >= 4 and all(s % 2 == 0 and s >= 2 for s in stars):
        max_L, max_R = m1 // 2 + 1, m1 // 2 - 1
        for bal in (0, 1, 2):
            if (m_plus - bal) % 2 == 0:
                kr = (m_plus - bal) // 2
                kl = kr + bal
                if 2 <= kl <= max_L and 1 <= kr <= max_R:
                    if not (kr == 1 and bal == 2 and max(stars) < 4):
                        return ("even_m1", kl, kr)
    return None


def _build_lemma6_single_branch(
    sp: BranchSpec, mode: str, k_L: int, k_R: int
) -> dict[int, set[int]]:
    """Executes Lemma 6: 0-centered graceful labeling of T' = {c} U A_1."""
    p_l2, stars = sp
    m_plus = len(stars)
    m1 = p_l2 + m_plus
    n = 1 + m1 + sum(stars)
    if mode == "cat":
        s, ell = stars[0], p_l2
        adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}

        def add(u: int, v: int) -> None:
            adj[u].add(v)
            adj[v].add(u)

        a1, w1 = ell + s + 2, ell + 1
        add(0, a1)
        add(a1, w1)
        for j in range(1, ell + 1):
            add(a1, j)
        for j in range(1, s + 1):
            add(w1, ell + 1 + j)
        return adj

    if mode == "odd_m1":
        tb = TransferBag(n)
        tb.step(n, 1)
        tb.step(1, m1)
        chain = [x for i in range(k_R) for x in (1 + i, n - 1 - i)] + [k_L]
        ordered_s = (
            [s for s in stars if s % 2 == 1]
            + [s for s in stars if s % 2 == 0]
            + [0] * p_l2
        )
        target_s = {w: sv for w, sv in zip(chain, ordered_s)}
        _stage2_prefix_odd_suffix_even(tb, chain, target_s)
        return tb.adj

    # mode == "even_m1"
    tb = TransferBag(n)
    tb.step(n, 1)
    tb.step(2, m1)
    W_L = list(range(1, k_L + 1))
    W_R = list(range(n - k_R, n))
    stars_ord = list(stars)
    if k_R == 1 and k_L - k_R == 2:
        hi_idx = next(i for i, sv in enumerate(stars_ord) if sv >= 4)
        stars_ord[0], stars_ord[hi_idx] = stars_ord[hi_idx], stars_ord[0]
        ws = [n - 1] + W_L
    else:
        ws = W_L + W_R
    target_s = {w: sv for w, sv in zip(ws, stars_ord)}
    _stage2_from_left_plus_2(tb, 1, n - 1, k_L, k_R, target_s)
    return tb.adj


# =============================================================================
# 7. Lemma 2 (Free Leaf Peeling) & Lemma 3 (General Alpha-Wrapping)
# =============================================================================
def _apply_free_leaf_peeling(
    adj0: dict[int, set[int]], r: int
) -> tuple[dict[int, set[int]], int]:
    """Lemma 2: Attaches r >= 0 leaves to center 0 at labels n0+1 .. n0+r."""
    n0 = len(adj0) - 1
    adj: dict[int, set[int]] = {u: set(vs) for u, vs in adj0.items()}
    for x in range(n0 + 1, n0 + r + 1):
        adj[x] = {0}
        adj[0].add(x)
    return adj, 0


def _apply_general_alpha_wrapping(
    adj_core: dict[int, set[int]], ell_wrap: int, s_wrap: int, r_leaves: int
) -> tuple[dict[int, set[int]], int]:
    """Lemma 3: Glues T_wrap (1 caterpillar branch with ell_wrap L2-leaves and
    s_wrap L3-leaves, OR 1 height-2 star with ell_wrap leaves when s_wrap == 0,
    plus r_leaves leaves at c) onto 0-centered adj_core."""
    n_core = len(adj_core) - 1
    if s_wrap > 0:
        X_size = ell_wrap + 2
        n_w = ell_wrap + s_wrap + r_leaves + 2
        a0 = ell_wrap + s_wrap + 2
        w0 = ell_wrap + 1
        edges_w: list[tuple[int, int]] = [(0, a0), (a0, w0)]
        for j in range(1, ell_wrap + 1):
            edges_w.append((a0, j))
        for j in range(1, s_wrap + 1):
            edges_w.append((w0, ell_wrap + 1 + j))
        for t in range(1, r_leaves + 1):
            edges_w.append((0, ell_wrap + s_wrap + 2 + t))
    else:
        X_size = ell_wrap + 1
        n_w = ell_wrap + r_leaves + 1
        b0 = ell_wrap + 1
        edges_w = [(0, b0)]
        for j in range(1, ell_wrap + 1):
            edges_w.append((b0, j))
        for t in range(1, r_leaves + 1):
            edges_w.append((0, ell_wrap + 1 + t))

    shift_c = X_size - 1
    n_tot = n_core + n_w
    adj: dict[int, set[int]] = {i: set() for i in range(n_tot + 1)}
    for u, vs in adj_core.items():
        for v in vs:
            adj[u + shift_c].add(v + shift_c)
    for u, v in edges_w:
        gu = (shift_c - u) if u < X_size else (X_size + n_w - u + n_core)
        gv = (shift_c - v) if v < X_size else (X_size + n_w - v + n_core)
        adj[gu].add(gv)
        adj[gv].add(gu)
    return adj, shift_c


# =============================================================================
# 8. Tree Parsing, Scope Classification, and Isomorphism Mapping
# =============================================================================
def _parse_diameter6_tree(edges: Sequence[Edge]):
    """Validate diameter-6 tree structure and decompose around its unique center c."""
    edge_list = list(edges)
    if not edge_list:
        raise ValueError("Empty edge list")
    adj: dict[Hashable, list[Hashable]] = {}
    for u, v in edge_list:
        if u == v:
            raise ValueError(f"Self-loop detected at {u}")
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    n_verts = len(adj)
    if len(edge_list) != n_verts - 1:
        raise ValueError("Graph is not a tree (edge count != |V| - 1)")
    # Verify connectivity and find unique center by peeling leaves round by round
    deg = {u: len(vs) for u, vs in adj.items()}
    rem = set(adj.keys())
    leaves = [u for u, d in deg.items() if d == 1]
    rounds = 0
    while len(rem) > 2:
        if not leaves:
            raise ValueError("Graph contains a cycle or is disconnected")
        nxt: list[Hashable] = []
        for u in leaves:
            rem.remove(u)
            for v in adj[u]:
                if v in rem:
                    deg[v] -= 1
                    if deg[v] == 1:
                        nxt.append(v)
        leaves = nxt
        rounds += 1
    if len(rem) != 1 or rounds != 3:
        raise ValueError(f"Tree does not have diameter 6 (rem={len(rem)}, radius={rounds})")
    c = next(iter(rem))

    A_nodes: list[tuple[Hashable, list[Hashable], list[tuple[Hashable, list[Hashable]]]]] = []
    B_nodes: list[tuple[Hashable, list[Hashable]]] = []
    r_nodes: list[Hashable] = []
    for u in adj[c]:
        ch_u = [w for w in adj[u] if w != c]
        if not ch_u:
            r_nodes.append(u)
            continue
        l2_leaves: list[Hashable] = []
        l2_stars: list[tuple[Hashable, list[Hashable]]] = []
        for w in ch_u:
            ch_w = [x for x in adj[w] if x != u]
            if not ch_w:
                l2_leaves.append(w)
            else:
                for x in ch_w:
                    if len(adj[x]) != 1:
                        raise ValueError("Tree depth exceeds 3 from center")
                l2_stars.append((w, ch_w))
        if not l2_stars:
            B_nodes.append((u, l2_leaves))
        else:
            A_nodes.append((u, l2_leaves, l2_stars))
    if len(A_nodes) < 2:
        raise ValueError("Diameter-6 tree must have at least 2 height-3 branches")
    return c, A_nodes, B_nodes, r_nodes


def _classify_core_0_centered(
    A_specs: list[BranchSpec], B_stars: list[int]
) -> tuple[str, object] | None:
    """Exact deterministic dispatch among our 0-centered Theorems 1A-1C, 2A-2C, Lemma 6."""
    m, k_B = len(A_specs), len(B_stars)
    if m == 0:
        return None
    if m == 1 and k_B == 0:
        info = _check_lemma6_single_branch(A_specs[0])
        if info is not None:
            return ("Lemma6", info)
        return None

    if all(p == 0 for p, _ in A_specs):
        A_pure = [st for _, st in A_specs]
        all_even = all(all(s % 2 == 0 and s >= 2 for s in M) for M in A_pure)
        all_odd = all(all(s % 2 == 1 and s >= 1 for s in M) for M in A_pure)
        if all_even:
            if k_B == 0 and m % 2 == 1 and m >= 3:
                return ("Thm1A", A_pure)
            if k_B == 0 and m % 2 == 0 and m >= 4:
                mode = _check_1C_even_m_even_s(A_pure)
                if mode is not None:
                    return ("Thm1C", (A_pure, mode))
            if k_B >= 1 and (m + k_B) % 2 == 1:
                cid = _check_B_stars_odd_D(A_pure, B_stars, "even")
                if cid is not None:
                    return ("Thm1B", (A_pure, B_stars, "even", cid))
        if all_odd:
            if k_B == 0 and m % 2 == 1 and m >= 3:
                if sum(1 for M in A_pure if len(M) % 2 == 0) % 2 == 0:
                    return ("Thm2A", A_pure)
            if k_B >= 1 and (m + k_B) % 2 == 1:
                cid = _check_B_stars_odd_D(A_pure, B_stars, "odd")
                if cid is not None:
                    return ("Thm2A_B", (A_pure, B_stars, "odd", cid))

    if m == 2 and k_B == 0:
        ms = _check_2C_mirror_split(A_specs)
        if ms is not None:
            return ("Thm2C", ms)

    if (m + k_B) % 2 == 1 and (m + k_B) >= 3:
        auto = _check_2B_automaton(A_specs, B_stars)
        if auto is not None:
            return ("Thm2B", auto)

    return None


def _execute_core_0_centered(
    A_specs: list[BranchSpec], B_stars: list[int], tag: str, payload: object
) -> dict[int, set[int]]:
    if tag == "Lemma6":
        mode, k_L, k_R = payload  # type: ignore[misc]
        return _build_lemma6_single_branch(A_specs[0], mode, k_L, k_R)
    if tag == "Thm1A":
        return _build_1A_odd_m_even_s(payload)  # type: ignore[arg-type]
    if tag == "Thm1C":
        A_pure, mode = payload  # type: ignore[misc]
        return _build_1C_even_m_even_s(A_pure, mode)
    if tag in ("Thm1B", "Thm2A_B"):
        A_pure, B_st, parity, cid = payload  # type: ignore[misc]
        return _build_B_stars_odd_D(A_pure, B_st, parity, cid)
    if tag == "Thm2A":
        return _build_2A_odd_m_odd_s(payload)  # type: ignore[arg-type]
    if tag == "Thm2C":
        idx1, idx2, S = payload  # type: ignore[misc]
        return _build_2C_mirror_split(A_specs, idx1, idx2, S)
    if tag == "Thm2B":
        groups, end_state = payload  # type: ignore[misc]
        return _build_2B_automaton(A_specs, B_stars, groups, end_state)
    raise AssertionError(f"Unknown core tag: {tag}")


def _map_labeled_adj_to_original(
    c: Hashable, A_nodes, B_nodes, r_nodes, adj_lbl: dict[int, set[int]], center_lbl: int
) -> dict[Hashable, int]:
    """Deterministic structural isomorphism transferring integer labels back to input IDs."""
    lbl_A = []
    lbl_B = []
    lbl_r = []
    for u in sorted(adj_lbl[center_lbl]):
        ch_u = [w for w in sorted(adj_lbl[u]) if w != center_lbl]
        if not ch_u:
            lbl_r.append(u)
            continue
        l2_l: list[int] = []
        l2_s: list[tuple[int, list[int]]] = []
        for w in ch_u:
            ch_w = [x for x in sorted(adj_lbl[w]) if x != u]
            if not ch_w:
                l2_l.append(w)
            else:
                l2_s.append((w, ch_w))
        if not l2_s:
            lbl_B.append((u, l2_l))
        else:
            lbl_A.append((u, l2_l, l2_s))

    mapping: dict[Hashable, int] = {c: center_lbl}
    for orig_r, lr in zip(r_nodes, lbl_r):
        mapping[orig_r] = lr
    for (ou, ol), (lu, ll) in zip(
        sorted(B_nodes, key=lambda item: len(item[1])),
        sorted(lbl_B, key=lambda item: len(item[1])),
    ):
        mapping[ou] = lu
        for ow, lw in zip(ol, ll):
            mapping[ow] = lw

    def sig_A(item) -> tuple[int, tuple[int, ...]]:
        _, l2l, l2s = item
        return (len(l2l), tuple(sorted(len(xs) for _, xs in l2s)))

    for (ou, ol2, os2), (lu, ll2, ls2) in zip(
        sorted(A_nodes, key=sig_A), sorted(lbl_A, key=sig_A)
    ):
        mapping[ou] = lu
        for ow, lw in zip(ol2, ll2):
            mapping[ow] = lw
        for (ow, oxs), (lw, lxs) in zip(
            sorted(os2, key=lambda p: len(p[1])),
            sorted(ls2, key=lambda p: len(p[1])),
        ):
            mapping[ow] = lw
            for ox, lx in zip(oxs, lxs):
                mapping[ox] = lx
    return mapping


def _select_route(A_specs: list[BranchSpec], B_specs: list[int]):
    """Exact priority selection among Route 1 (Direct 0-centered + Lemma 2),
    Route 2 (Theorem 2D wrapping 1 caterpillar A-branch + Lemma 3), and
    Route 3 (Theorem 2D wrapping 1 height-2 star B-branch + Lemma 3)."""
    core = _classify_core_0_centered(A_specs, B_specs)
    if core is not None:
        return ("direct", core, None)

    for i, (p_l2, stars) in enumerate(A_specs):
        if len(stars) == 1:
            rem_A = [A_specs[j] for j in range(len(A_specs)) if j != i]
            core = _classify_core_0_centered(rem_A, B_specs)
            if core is not None:
                return ("wrap_A", core, (i, p_l2, stars[0]))

    for j, t_j in enumerate(B_specs):
        rem_B = B_specs[:j] + B_specs[j + 1:]
        core = _classify_core_0_centered(A_specs, rem_B)
        if core is not None:
            return ("wrap_B", core, (j, t_j, 0))

    return None


# =============================================================================
# 9. Public API
# =============================================================================
def classify_theorem_case(edges: Iterable[Edge]) -> str | None:
    """Return the proved Theorem/Lemma case tag covering `edges`, or None if outside scope."""
    _, A_nodes, B_nodes, _ = _parse_diameter6_tree(list(edges))
    A_specs: list[BranchSpec] = [
        (len(l2l), tuple(sorted((len(xs) for _, xs in l2s), reverse=True)))
        for _, l2l, l2s in A_nodes
    ]
    B_specs = [len(l2l) for _, l2l in B_nodes]
    route = _select_route(A_specs, B_specs)
    if route is None:
        return None
    kind, (tag, _), _ = route
    if kind == "direct":
        return tag
    return f"Thm2D_{kind}_onto_{tag}"


def is_in_theorem_scope(edges: Iterable[Edge]) -> bool:
    """Return True iff the diameter-6 tree satisfies the explicit hypotheses of Theorems 1-2."""
    return classify_theorem_case(edges) is not None


def construct_graceful_labeling(edges: Iterable[Edge]) -> dict[Hashable, int]:
    """Construct a graceful labeling f: V(T) -> {0, ..., n} for any diameter-6 tree
    satisfying Theorems 1-2 of `proofs/main_proof.md`.

    Raises ValueError if the input is not a diameter-6 tree or lies outside the
    proved hypotheses of Theorems 1-2.
    """
    edge_list = list(edges)
    c, A_nodes, B_nodes, r_nodes = _parse_diameter6_tree(edge_list)
    r = len(r_nodes)
    A_specs: list[BranchSpec] = [
        (len(l2l), tuple(sorted((len(xs) for _, xs in l2s), reverse=True)))
        for _, l2l, l2s in A_nodes
    ]
    B_specs = [len(l2l) for _, l2l in B_nodes]
    route = _select_route(A_specs, B_specs)
    if route is None:
        raise ValueError(
            "Input diameter-6 tree lies outside the hypotheses of Theorems 1-2 "
            f"(A_specs={A_specs}, B_specs={B_specs}, r={r})"
        )
    kind, (tag, payload), wrap_info = route
    if kind == "direct":
        adj0 = _execute_core_0_centered(A_specs, B_specs, tag, payload)
        adj_full, c_lbl = _apply_free_leaf_peeling(adj0, r)
    elif kind == "wrap_A":
        idx_a, ell_w, s_w = wrap_info  # type: ignore[misc]
        rem_A = [A_specs[j] for j in range(len(A_specs)) if j != idx_a]
        adj0 = _execute_core_0_centered(rem_A, B_specs, tag, payload)
        adj_full, c_lbl = _apply_general_alpha_wrapping(adj0, ell_w, s_w, r)
    else:  # wrap_B
        idx_b, t_w, _ = wrap_info  # type: ignore[misc]
        rem_B = B_specs[:idx_b] + B_specs[idx_b + 1:]
        adj0 = _execute_core_0_centered(A_specs, rem_B, tag, payload)
        adj_full, c_lbl = _apply_general_alpha_wrapping(adj0, t_w, 0, r)

    return _map_labeled_adj_to_original(c, A_nodes, B_nodes, r_nodes, adj_full, c_lbl)
