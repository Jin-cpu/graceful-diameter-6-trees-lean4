"""Deterministic zero-search Shift-Reflect Mod-2 and E1-E5 constructors.

The last-arm and one-gap extensions for all-odd D = 4t + 2 are described
in shift_reflect_pin.md. The former places the center at 1, the latter at 0.

Implements the proved theorems from GracefulDiam6.ShiftReflectCore and
GracefulDiam6.ShiftReflect (Lean 4.36.0):
  1. Closed-form Shift-Reflect Mod-2 partitions (`SRPart`) via the 7 elementary
     O(1) transitions, 3 macro-steps, and 7 outer-shell peeling operators:
       - `peel_even_d0`, `peel_even_d1` (all-even arms at delta in {0, 1}),
       - `sr_uniform11_part` (`[[1, 1]] * D` for all `D >= 2`),
       - `sr_Ege1_branch1..4` (universal 2-state `E >= 1` pure-`s=1` automaton),
       - `sr_delta1_evenO`, `sr_delta1_oddO_*` (`delta = +1` shallow-star core),
       - `sr_E0_4t_base_part`, `sr_all_odd_D4t_part` (all-odd `D = 4t`),
       - `sr_pinned_2k_part` (`{1, 4k} subset B_0`),
       - `sr_odd_center_A0_part` (`{mid, mid + 1} subset A_0`).
  2. Even-shift, odd-shift deep, and odd-shift shallow-star Mod-2 embeddings
     (`sr_even_shift_graceful`, `sr_odd_shift_graceful`, `sr_odd_shallow_graceful`),
     yielding `uniform11_graceful`, `pure_s1_even_graceful`,
     `pure_s1_Ege1_b1..b4_graceful`, and `pure_s1_D4t_graceful`.
  3. Boundary and rewrite Corollaries E1-E5:
       - E1 (`sr_e1_b0_kcut_graceful`): `(g = 1, k = 2M + 1)`-cut at `b_0`,
       - E2 (`sr_e2_wrap_starB`, `sr_e2_wrap_caterpillar`, `sr_e2_max_arm_leaves`),
       - E3 (`sr_e3_transfer_graceful`, `sr_e3_family_graceful`),
       - E4 (`sr_e4_twin_pump_graceful`, `sr_e4_family_graceful`),
       - E5 (`sr_e5_uniform_isKCut`, `sr_e5_uniform_kcut_graceful`, plus
         `LeafBatchExt.kCut_preserves_ends` interior single-star pumping).

Zero recursion, zero backtracking, zero randomness, zero lookup tables.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Hashable, Iterable

if __package__:
    from . import construct_labeling as base, kcut_closure as kc
else:
    import construct_labeling as base
    import kcut_closure as kc

CanonKey = tuple[int, tuple[tuple[int, ...], ...]]
LabeledEdge = tuple[int, int]
Plan = tuple[str, int, int, tuple[LabeledEdge, ...]]


def verify_sr_partition(A: list[list[int]], B: list[list[int]], delta: int = 0) -> bool:
    """Exact O(M) check of `SRPart A B delta` (`u_hit` and `d_hit` bijections on `{1..M}`)."""
    M = sum(len(x) for x in A) + sum(len(x) for x in B)
    us = [u for x in A for u in x] + [u for x in B for u in x]
    ds = (
        [M + 1 + delta + p - u for p, Ap in enumerate(A) for u in Ap]
        + [r + u for r, Br in enumerate(B) for u in Br]
    )
    return (
        len(us) == M
        and set(us) == set(range(1, M + 1))
        and len(ds) == M
        and set(ds) == set(range(1, M + 1))
    )


def peel_even_shells(
    cur_a: list[int],
    cur_b: list[int],
    A_out: list[list[int]],
    B_out: list[list[int]],
    delta: int,
    off: int,
) -> int:
    """Peel all even outer 2-layers from `cur_a, cur_b` (`delta in {0, 1}`)."""
    while sum(cur_a) + sum(cur_b) > 0:
        qa = sum(1 for x in cur_a if x >= 2)
        qb = sum(1 for x in cur_b if x >= 2)
        if not (all(cur_a[i] >= 2 for i in range(qa)) and all(cur_b[i] >= 2 for i in range(qb))):
            raise ValueError(f"Non-prefix even layer: a={cur_a}, b={cur_b}")
        m = sum(cur_a) + sum(cur_b)
        if qa == 0 and qb == 1:
            B_out[0].extend([off + 1, off + m])
            cur_b[0] -= 2
            off += 1
        elif qa == 1 and qb == 0 and delta == 0:
            A_out[0].extend([off + 1, off + m])
            cur_a[0] -= 2
            off += 1
        elif qa == qb and qa >= 1:
            q = qa
            if delta == 1:
                for r_i in range(q):
                    B_out[r_i].extend([off + 1 + r_i, off + m - 2 * q + 1 + r_i])
                for p_i in range(q):
                    A_out[p_i].extend([off + 2 * q - p_i, off + m - p_i])
            elif delta == 0:
                for r_i in range(q):
                    B_out[r_i].extend([off + 1 + r_i, off + m - 2 * q + 2 + r_i])
                A_out[0].extend([off + 2 * q, off + m - 2 * q + 1])
                for p_i in range(1, q):
                    A_out[p_i].extend([off + 2 * q - p_i, off + m + 1 - p_i])
            else:
                raise ValueError(f"Unsupported delta={delta}")
            for i in range(q):
                cur_a[i] -= 2
                cur_b[i] -= 2
            off += 2 * q
        elif qb == qa + 1 and qa >= 1:
            q = qa
            if delta == 1:
                for r_i in range(q + 1):
                    B_out[r_i].extend([off + 1 + r_i, off + m - 2 * q + r_i])
                for p_i in range(q):
                    A_out[p_i].extend([off + 2 * q + 1 - p_i, off + m - p_i])
            elif delta == 0:
                for r_i in range(q + 1):
                    B_out[r_i].append(off + 1 + r_i)
                base_off = m - 2 * q
                if q % 2 == 0:
                    for j in range(q // 2):
                        B_out[2 * j].append(off + base_off + 3 + 2 * j)
                        B_out[2 * j + 1].append(off + base_off + 2 * j)
                    B_out[q].append(off + base_off + q)
                else:
                    for j in range((q - 1) // 2):
                        B_out[2 * j].append(off + base_off + 3 + 2 * j)
                        B_out[2 * j + 1].append(off + base_off + 2 * j)
                    B_out[q - 1].append(off + base_off + q + 1)
                    B_out[q].append(off + base_off + q - 1)
                A_out[0].extend([off + 2 * q + 1, off + m - 2 * q + 1])
                for p_i in range(1, q):
                    A_out[p_i].extend([off + 2 * q + 1 - p_i, off + m + 1 - p_i])
            else:
                raise ValueError(f"Unsupported delta={delta}")
            for i in range(q):
                cur_a[i] -= 2
            for i in range(q + 1):
                cur_b[i] -= 2
            off += 2 * q + 1
        elif qa == qb + 1 and qb >= 1 and delta == 0:
            q = qb
            for r_i in range(q):
                B_out[r_i].extend([off + 1 + r_i, off + m - 2 * q + 1 + r_i])
            A_out[0].extend([off + 2 * q + 1, off + m - 2 * q])
            for p_i in range(1, q + 1):
                A_out[p_i].extend([off + 2 * q + 1 - p_i, off + m + 1 - p_i])
            for i in range(q + 1):
                cur_a[i] -= 2
            for i in range(q):
                cur_b[i] -= 2
            off += 2 * q + 1
        else:
            raise ValueError(f"Unsupported even layer qa={qa}, qb={qb}, delta={delta}")
    return off


def solve_even_delta01(a: list[int], b: list[int], delta: int) -> tuple[list[list[int]], list[list[int]]]:
    cur_a, cur_b = list(a), list(b)
    A: list[list[int]] = [[] for _ in a]
    B: list[list[int]] = [[] for _ in b]
    peel_even_shells(cur_a, cur_b, A, B, delta, 0)
    return A, B


def _shell_one_layer_delta0(
    q_a: int, q_b: int, m: int, off: int, A: list[list[int]], B: list[list[int]]
) -> int:
    if q_a == 0 and q_b == 1:
        B[0].extend([off + 1, off + m])
        return off + 1
    if q_a == 1 and q_b == 0:
        A[0].extend([off + 1, off + m])
        return off + 1
    if q_a == q_b and q_a >= 1:
        q = q_a
        for r_i in range(q):
            B[r_i].extend([off + 1 + r_i, off + m - 2 * q + 2 + r_i])
        A[0].extend([off + 2 * q, off + m - 2 * q + 1])
        for p_i in range(1, q):
            A[p_i].extend([off + 2 * q - p_i, off + m + 1 - p_i])
        return off + 2 * q
    if q_b == q_a + 1 and q_a >= 1:
        q = q_a
        for r_i in range(q + 1):
            B[r_i].append(off + 1 + r_i)
        base_off = m - 2 * q
        if q % 2 == 0:
            for j in range(q // 2):
                B[2 * j].append(off + base_off + 3 + 2 * j)
                B[2 * j + 1].append(off + base_off + 2 * j)
            B[q].append(off + base_off + q)
        else:
            for j in range((q - 1) // 2):
                B[2 * j].append(off + base_off + 3 + 2 * j)
                B[2 * j + 1].append(off + base_off + 2 * j)
            B[q - 1].append(off + base_off + q + 1)
            B[q].append(off + base_off + q - 1)
        A[0].extend([off + 2 * q + 1, off + m - 2 * q + 1])
        for p_i in range(1, q):
            A[p_i].extend([off + 2 * q + 1 - p_i, off + m + 1 - p_i])
        return off + 2 * q + 1
    if q_a == q_b + 1 and q_b >= 1:
        q = q_b
        for r_i in range(q):
            B[r_i].extend([off + 1 + r_i, off + m - 2 * q + 1 + r_i])
        A[0].extend([off + 2 * q + 1, off + m - 2 * q])
        for p_i in range(1, q + 1):
            A[p_i].extend([off + 2 * q + 1 - p_i, off + m + 1 - p_i])
        return off + 2 * q + 1
    raise ValueError(f"Unsupported layer ({q_a}, {q_b})")


class _SRBuilder:
    """Explicit O(M) elementary transition trace for the 2-state Shift-Reflect automaton."""

    def __init__(self, a: list[int], b: list[int], delta: int):
        self.a = list(a)
        self.b = list(b)
        self.delta = delta
        self.ops: list = []

    def M(self) -> int:
        return sum(self.a) + sum(self.b)

    def B0_2(self) -> None:
        m = self.M()
        assert self.b[0] >= 2
        self.b[0] -= 2

        def mp(sA, sB, m=m):
            nA = [[u + 1 for u in x] for x in sA]
            nB = [[u + 1 for u in x] for x in sB]
            nB[0].extend([1, m])
            return nA, nB

        self.ops.append(mp)

    def B0_M(self) -> None:
        m = self.M()
        assert self.b[0] >= 1
        self.b[0] -= 1
        self.delta += 1

        def mp(sA, sB, m=m):
            nB = [list(x) for x in sB]
            nB[0].append(m)
            return [list(x) for x in sA], nB

        self.ops.append(mp)

    def B0_1(self) -> None:
        assert self.b[0] >= 1
        self.b[0] -= 1
        self.delta -= 1

        def mp(sA, sB):
            nA = [[u + 1 for u in x] for x in sA]
            nB = [[u + 1 for u in x] for x in sB]
            nB[0].append(1)
            return nA, nB

        self.ops.append(mp)

    def A0_2(self) -> None:
        m = self.M()
        assert self.delta == 0 and self.a[0] >= 2
        self.a[0] -= 2

        def mp(sA, sB, m=m):
            nA = [[u + 1 for u in x] for x in sA]
            nA[0].extend([1, m])
            nB = [[u + 1 for u in x] for x in sB]
            return nA, nB

        self.ops.append(mp)

    def drop_a0(self) -> None:
        assert self.a[0] == 0
        self.a = self.a[1:]
        self.delta += 1
        self.ops.append(lambda sA, sB: ([[]] + sA, sB))

    def drop_b0_d0(self) -> None:
        m = self.M()
        assert self.delta == 0 and self.b[0] == 0 and self.a[0] >= 1
        self.a[0] -= 1
        self.b = self.b[1:]

        def mp(sA, sB, m=m):
            nA = [list(x) for x in sA]
            nA[0].append(m)
            return nA, [[]] + sB

        self.ops.append(mp)

    def drop_b0_d1(self) -> None:
        m = self.M()
        assert self.delta == 1 and self.b[0] == 1 and self.a[0] >= 1
        self.a[0] -= 1
        self.b = self.b[1:]
        self.delta = 0

        def mp(sA, sB, m=m):
            nA = [[u + 1 for u in x] for x in sA]
            nA[0].append(m)
            nB = [[1]] + [[u + 1 for u in x] for x in sB]
            return nA, nB

        self.ops.append(mp)

    def drop_odd_even_d0(self) -> None:
        while self.b[0] >= 2:
            self.B0_2()
        self.drop_b0_d0()
        while self.a[0] >= 2:
            self.A0_2()
        self.drop_a0()

    def drop_odd_odd_d1(self) -> None:
        while self.b[0] >= 3:
            self.B0_2()
        self.drop_b0_d1()
        while self.a[0] >= 2:
            self.A0_2()
        self.drop_a0()

    def drop_even_a0_d0(self) -> None:
        while self.a[0] >= 2:
            self.A0_2()
        self.drop_a0()

    def unwind(self, sA: list[list[int]], sB: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
        for mp in reversed(self.ops):
            sA, sB = mp(sA, sB)
        return sA, sB


def solve_sr_even_arms(arms: list[int]) -> tuple[list[int], list[int], list[list[int]], list[list[int]]] | None:
    if len(arms) < 2 or any(x < 2 or x % 2 != 0 for x in arms):
        return None
    evens = sorted(arms, reverse=True)
    D = len(evens)
    b = [evens[i] for i in range(0, D, 2)]
    a = [evens[i] for i in range(1, D, 2)]
    A, B = solve_even_delta01(a, b, delta=0)
    return a, b, A, B


def solve_sr_universal_Ege1(
    arms: list[int],
    *,
    pin_odd_first: int | None = None,
    pin_even_first: int | None = None,
    pin_odd_second: int | None = None,
    pin_even_second: int | None = None,
) -> tuple[list[int], list[int], list[list[int]], list[list[int]]] | None:
    D = len(arms)
    if D < 2 or any(x < 1 for x in arms):
        return None
    evens = sorted([x for x in arms if x % 2 == 0], reverse=True)
    odds = sorted([x for x in arms if x % 2 == 1], reverse=True)
    E, O = len(evens), len(odds)
    if E == 0:
        return None
    if O == 0:
        return solve_sr_even_arms(arms)

    def move_to_front(lst: list[int], val: int, pos: int) -> None:
        if pos < len(lst) and val in lst[pos:]:
            idx = lst.index(val, pos)
            lst[pos], lst[idx] = lst[idx], lst[pos]

    if pin_odd_first is not None:
        move_to_front(odds, pin_odd_first, 0)
    if pin_odd_second is not None:
        move_to_front(odds, pin_odd_second, 1)
    if pin_even_first is not None:
        move_to_front(evens, pin_even_first, 0)
    if pin_even_second is not None:
        move_to_front(evens, pin_even_second, 1)

    if O % 2 == 1:
        t = (O - 1) // 2
        rem_e = sorted(evens[1:], reverse=True)
        rem_e_b = [rem_e[i] for i in range(0, len(rem_e), 2)]
        rem_e_a = [rem_e[i] for i in range(1, len(rem_e), 2)]
        a = [odds[0]] + odds[1 : 1 + t] + rem_e_a
        b = [evens[0]] + odds[1 + t :] + rem_e_b
        st = _SRBuilder(a, b, 0)
        st.drop_odd_even_d0()
        for _ in range(t):
            st.drop_odd_odd_d1()
        if not st.a and len(st.b) == 1:
            sA, sB = [], [list(range(1, st.b[0] + 1))]
        else:
            sA, sB = solve_even_delta01(st.a, st.b, delta=1)
        A, B = st.unwind(sA, sB)
        return a, b, A, B

    t = O // 2
    if E == 1:
        a = odds[:t]
        b = [evens[0]] + odds[t:]
        st = _SRBuilder(a, b, 0)
        st.B0_M()
        for _ in range(t):
            st.drop_odd_odd_d1()
        sA, sB = [], [list(range(1, st.b[0] + 1))]
        A, B = st.unwind(sA, sB)
        return a, b, A, B

    if E % 2 == 0:
        rem_e = sorted(evens[1:], reverse=True)
        rem_e_b = [rem_e[i] for i in range(0, len(rem_e), 2)]
        rem_e_a = [rem_e[i] for i in range(1, len(rem_e), 2)]
        a = [evens[0]] + odds[:t] + rem_e_a
        b = odds[t:] + rem_e_b
        st = _SRBuilder(a, b, 0)
        st.drop_even_a0_d0()
        for _ in range(t):
            st.drop_odd_odd_d1()
        if not st.a and len(st.b) == 1:
            sA, sB = [], [list(range(1, st.b[0] + 1))]
        else:
            sA, sB = solve_even_delta01(st.a, st.b, delta=1)
        A, B = st.unwind(sA, sB)
        return a, b, A, B

    rem_e = sorted(evens[3:], reverse=True)
    rem_e_b = [rem_e[i] for i in range(0, len(rem_e), 2)]
    rem_e_a = [rem_e[i] for i in range(1, len(rem_e), 2)]
    a = [odds[0]] + odds[1:t] + [evens[1]] + rem_e_a
    b = [evens[0]] + odds[t : 2 * t - 1] + [odds[2 * t - 1], evens[2]] + rem_e_b
    st = _SRBuilder(a, b, 0)
    st.drop_odd_even_d0()
    for _ in range(t - 1):
        st.drop_odd_odd_d1()
    while st.b[0] >= 3:
        st.B0_2()
    st.drop_b0_d1()
    st.drop_odd_even_d0()
    sA, sB = solve_even_delta01(st.a, st.b, delta=1)
    A, B = st.unwind(sA, sB)
    return a, b, A, B


def solve_sr_delta1(arms: list[int]) -> tuple[list[int], list[int], list[list[int]], list[list[int]]] | None:
    D = len(arms)
    if D < 1 or any(x < 1 for x in arms):
        return None
    evens = sorted([x for x in arms if x % 2 == 0], reverse=True)
    odds = sorted([x for x in arms if x % 2 == 1], reverse=True)
    E, O = len(evens), len(odds)

    if O % 2 == 0:
        t = O // 2
        eb = [evens[i] for i in range(0, E, 2)]
        ea = [evens[i] for i in range(1, E, 2)]
        a = odds[:t] + ea
        b = odds[t:] + eb
        st = _SRBuilder(a, b, 1)
        for _ in range(t):
            st.drop_odd_odd_d1()
        if not st.a and len(st.b) == 1:
            sA, sB = [], [list(range(1, st.b[0] + 1))]
        else:
            sA, sB = solve_even_delta01(st.a, st.b, delta=1)
        A, B = st.unwind(sA, sB)
        return a, b, A, B

    t = (O - 1) // 2
    if E == 0:
        a = odds[:t]
        b = odds[t:]
        st = _SRBuilder(a, b, 1)
        for _ in range(t):
            st.drop_odd_odd_d1()
        sA, sB = [], [list(range(1, st.b[0] + 1))]
        A, B = st.unwind(sA, sB)
        return a, b, A, B
    if E == 1:
        return None
    if E % 2 == 0:
        rem_e = sorted(evens[2:], reverse=True)
        eb = [rem_e[i] for i in range(0, len(rem_e), 2)]
        ea = [rem_e[i] for i in range(1, len(rem_e), 2)]
        a = [evens[0]] + odds[:t] + ea
        b = [odds[2 * t], evens[1]] + odds[t : 2 * t] + eb
        st = _SRBuilder(a, b, 1)
        while st.b[0] >= 3:
            st.B0_2()
        st.drop_b0_d1()
        st.drop_odd_even_d0()
        for _ in range(t):
            st.drop_odd_odd_d1()
        sA, sB = solve_even_delta01(st.a, st.b, delta=1)
        A, B = st.unwind(sA, sB)
        return a, b, A, B

    rem_e = sorted(evens[2:], reverse=True)
    eb = [rem_e[i] for i in range(0, len(rem_e), 2)]
    ea = [rem_e[i] for i in range(1, len(rem_e), 2)]
    a = [evens[1]] + odds[: t + 1] + ea
    b = [evens[0]] + odds[t + 1 :] + eb
    st = _SRBuilder(a, b, 1)
    st.B0_1()
    st.drop_even_a0_d0()
    for _ in range(t + 1):
        st.drop_odd_odd_d1()
    if not st.a and len(st.b) == 1:
        sA, sB = [], [list(range(1, st.b[0] + 1))]
    else:
        sA, sB = solve_even_delta01(st.a, st.b, delta=1)
    A, B = st.unwind(sA, sB)
    return a, b, A, B


def build_E0_4t_base(t: int) -> tuple[list[int], list[int]]:
    assert t >= 1
    if t == 1:
        return [2, 4], [1, 3]
    if t == 2:
        return [7, 3, 6, 8], [1, 2, 4, 5]
    q = 2 * t
    B = [1 + r_i for r_i in range(t)] + [2 + r_i for r_i in range(t, q)]
    A = [0] * q
    if t % 2 == 1:
        A[t - 1] = t + 1
        A[1] = 2 * t + 2
        A[t] = 3 * t + 3
        for p_i in range(t + 1, q):
            A[p_i] = 4 * t + 2 - p_i
        for j in range((t - 1) // 2):
            A[2 * j] = 4 * t - 1 - 2 * j
        for j in range(1, (t - 1) // 2):
            A[2 * j + 1] = 4 * t + 2 - 2 * j
        return A, B

    s = t // 2
    A[t - 1] = t + 1
    A[2] = 2 * t + 2
    for p_i in range(t + 2, q):
        A[p_i] = 4 * t + 2 - p_i
    A[1] = 3 * t + 2 * s
    A[2 * s + 1] = 3 * t + 2
    for j in range(1, s - 1):
        A[2 * j + 1] = 3 * t + 2 * (s - j)
    A[0] = 3 * t + 2 * (s - 1) - 1
    if s == 2:
        A[4] = 3 * t + 3
    elif s % 2 == 1:
        r_cnt = (s - 1) // 2
        for m in range(1, r_cnt):
            A[4 * m] = 3 * t + 2 * (s - 1 - 2 * m) - 1
            A[4 * m + 2] = 3 * t + 2 * (s + 2 - 2 * m) - 1
        A[2 * (s - 1)] = 3 * t + 1
        A[2 * s] = 3 * t + 5
    else:
        r_cnt = s // 2
        for m in range(1, r_cnt - 1):
            A[4 * m] = 3 * t + 2 * (s - 1 - 2 * m) - 1
            A[4 * m + 2] = 3 * t + 2 * (s + 2 - 2 * m) - 1
        A[2 * (s - 2)] = 3 * t + 1
        A[2 * (s - 1)] = 3 * t + 7
        A[2 * s] = 3 * t + 3
    return A, B


def solve_sr_all_odd_D4t(arms: list[int]) -> tuple[list[int], list[int], list[list[int]], list[list[int]]] | None:
    D = len(arms)
    if D == 0 or D % 4 != 0 or any(x < 1 or x % 2 == 0 for x in arms):
        return None
    odds = sorted(arms, reverse=True)
    b = [odds[i] for i in range(0, D, 2)]
    a = [odds[i] for i in range(1, D, 2)]
    q = D // 2
    A: list[list[int]] = [[] for _ in range(q)]
    B: list[list[int]] = [[] for _ in range(q)]
    cur_a = [x - 1 for x in a]
    cur_b = [x - 1 for x in b]
    rem_M = sum(a) + sum(b)
    off = 0
    while sum(cur_a) + sum(cur_b) > 0:
        qa = sum(1 for x in cur_a if x >= 2)
        qb = sum(1 for x in cur_b if x >= 2)
        off = _shell_one_layer_delta0(qa, qb, rem_M, off, A, B)
        for i in range(qa):
            cur_a[i] -= 2
        for i in range(qb):
            cur_b[i] -= 2
        rem_M -= 2 * (qa + qb)
    assert rem_M == D
    baseA, baseB = build_E0_4t_base(D // 4)
    for p_i in range(q):
        A[p_i].append(off + baseA[p_i])
    for r_i in range(q):
        B[r_i].append(off + baseB[r_i])
    return a, b, A, B


def _last_arm_slots(arms: list[int]) -> tuple[list[list[int]], list[list[int]]]:
    """Remove one unit star on the shortest arm, keeping its root even if empty."""
    sizes = sorted(arms, reverse=True)
    t = len(sizes) // 4
    q = 2 * t + 1
    A: list[list[int]] = [[] for _ in range(q)]
    B: list[list[int]] = [[] for _ in range(q)]
    # Each nonempty layer is a prefix in B0,A0,B1,A1,... order.
    # Scan its right boundary only once across all layers.
    width = len(sizes)
    m = sum(sizes) - 1
    off = 0
    for layer in range(1, sizes[0] // 2 + 1):
        while sizes[width - 1] < 2 * layer + 1:
            width -= 1
        off = _shell_one_layer_delta0(width // 2, (width + 1) // 2, m, off, A, B)
        m -= 2 * width
    # Unit base of size 4t+1. A[2t] has no slot in this base.
    for p in range(2 * t):
        u = 4 * t + 1 - p if p < t else (t + 2 if p == t else 4 * t + 2 - p)
        A[p].append(off + u)
        B[p].append(off + p + (2 if p < t else 3))
    B[-1].append(off + 1)
    return A, B


def _one_gap_slots(arms: list[int]) -> tuple[list[list[int]], list[list[int]]]:
    """Use the center leaf as B0. The last real B row absorbs the residual interval."""
    q = len(arms) // 2
    A: list[list[int]] = [[] for _ in range(q)]
    B: list[list[int]] = [[] for _ in range(q + 1)]
    lo, hi = 1, sum(arms)
    for i in range(q):
        if i:
            # At delta=1 peel the B pairs, then the two opposite endpoints.
            for _ in range(arms[q + i - 1] // 2):
                B[i].extend((lo, hi))
                lo += 1
                hi -= 1
            B[i].append(lo)
            lo += 1
        # At i=0 the empty B row costs only the upper endpoint, in A0.
        A[i].append(hi)
        hi -= 1
        for _ in range(arms[i] // 2):
            A[i].extend((lo, hi))
            lo += 1
            hi -= 1
    B[-1].extend(range(lo, hi + 1))
    return A, B


def all_odd_d4t2_edges(arms: list[int], r: int) -> list[LabeledEdge]:
    """All positive odd unit-star quotas, D = 4t+2, any number of center leaves."""
    if r < 0 or len(arms) % 4 != 2 or any(x < 1 or x % 2 == 0 for x in arms):
        raise ValueError("Expected 4t+2 positive odd quotas and r >= 0")
    if r:
        return _attach_at_0(build_sr_edges(*_one_gap_slots(arms)), r - 1)
    core = build_sr_edges(*_last_arm_slots(arms))
    return kc.lift_at_max_edges(len(core), core, 0, 1)


def solve_sr_pinned_2k_B0_1M(k: int) -> tuple[list[int], list[int], list[list[int]], list[list[int]]]:
    assert k >= 2
    A = [[2 * k, 4 * k - 1]] + [[2 * k - p_i, 4 * k - 1 - p_i] for p_i in range(1, k)]
    B = [[1, 4 * k]] + [[1 + r_i, 2 * k + r_i] for r_i in range(1, k)]
    return [2] * k, [2] * k, A, B


def solve_sr_odd_center_A0(arms_even: list[int], a0_odd: int) -> tuple[list[int], list[int], list[list[int]], list[list[int]]] | None:
    if a0_odd < 3 or a0_odd % 2 == 0 or len(arms_even) % 2 == 0:
        return None
    if any(x < 2 or x % 2 != 0 for x in arms_even):
        return None
    evens = sorted(arms_even, reverse=True)
    D = len(evens) + 1
    k = D // 2
    b = [evens[i] for i in range(0, len(evens), 2)]
    rem_a = [evens[i] for i in range(1, len(evens), 2)]
    a = [a0_odd] + rem_a
    cur_a = [a0_odd - 1] + list(rem_a)
    cur_b = list(b)
    if cur_a[0] < cur_b[0] and (len(cur_a) == 1 or cur_a[0] < cur_a[1]):
        return None
    A: list[list[int]] = [[] for _ in range(k)]
    B: list[list[int]] = [[] for _ in range(k)]
    rem_M = sum(a) + sum(b)
    off = 0
    while sum(cur_a) + sum(cur_b) > 0:
        qa = sum(1 for x in cur_a if x >= 2)
        qb = sum(1 for x in cur_b if x >= 2)
        if not (all(cur_a[i] >= 2 for i in range(qa)) and all(cur_b[i] >= 2 for i in range(qb))):
            return None
        if abs(qa - qb) > 1 or (qa == 0 and qb == 0):
            return None
        off = _shell_one_layer_delta0(qa, qb, rem_M, off, A, B)
        for i in range(qa):
            cur_a[i] -= 2
        for i in range(qb):
            cur_b[i] -= 2
        rem_M -= 2 * (qa + qb)
    if rem_M != 1:
        return None
    A[0].append(off + 1)
    return a, b, A, B


def build_sr_edges(
    A: list[list[int]],
    B: list[list[int]],
    *,
    p0_even_h: int = 0,
    p0_odd_h: int | None = None,
    twin_pump_q: int = 0,
    transfers_A: list[tuple[int, int]] | None = None,
) -> list[LabeledEdge]:
    M = sum(len(x) for x in A) + sum(len(x) for x in B)
    tA = {v: u for u, v in (transfers_A or [])}
    edges: list[LabeledEdge] = []
    b_lbls: list[int] = []
    a_lbls: list[int] = []

    if p0_odd_h is None:
        h = p0_even_h
        for p_i, Ap in enumerate(A):
            ap = 2 * (M + h + 1 + p_i)
            a_lbls.append(ap)
            edges.append((0, ap))
            for u in Ap:
                w = 2 * (u + h)
                z = 2 * (M + h - u) + 1
                edges.append((ap, w))
                if u in tA:
                    edges.append((2 * (tA[u] + h), z))
                else:
                    edges.append((w, z))
        for r_i, Br in enumerate(B):
            br = 2 * (M + h + r_i) + 1
            b_lbls.append(br)
            edges.append((0, br))
            for u in Br:
                w = 2 * (M + h - u) + 1
                z = 2 * (u + h)
                edges.append((br, w))
                edges.append((w, z))
        if h > 0:
            b0 = b_lbls[0]
            for leaf in range(1, 2 * h + 1):
                edges.append((b0, leaf))
        if twin_pump_q > 0:
            assert 1 in B[0] and M in B[0]
            t_cut = 2 * (M + h)
            sh = 2 * twin_pump_q
            edges = [(u + sh if u > t_cut else u, v + sh if v > t_cut else v) for u, v in edges]
            w_hi = t_cut - 1
            w_lo = 2 * h + 1
            for j in range(twin_pump_q):
                edges.append((w_hi, t_cut + 1 + 2 * j))
                edges.append((w_lo, t_cut + 2 + 2 * j))
    else:
        assert twin_pump_q == 0
        h = p0_odd_h
        for p_i, Ap in enumerate(A):
            ap = 2 * (M + h + 1 + p_i)
            a_lbls.append(ap)
            edges.append((0, ap))
            for u in Ap:
                w = 2 * (u + h)
                z = 2 * (M + h + 1 - u) + 1
                edges.append((ap, w))
                if u in tA:
                    edges.append((2 * (tA[u] + h), z))
                else:
                    edges.append((w, z))
        for r_i, Br in enumerate(B):
            br = 2 * (M + h + 1 + r_i) + 1
            b_lbls.append(br)
            edges.append((0, br))
            for u in Br:
                w = 2 * (M + h + 1 - u) + 1
                z = 2 * (u + h)
                edges.append((br, w))
                edges.append((w, z))
        a0 = a_lbls[0]
        for leaf in range(1, 2 * h + 2):
            edges.append((a0, leaf))
    return edges


def _apply_kcut_at(edges: list[LabeledEdge], g: int, k: int, side: str, t: int) -> list[LabeledEdge]:
    if t <= 0:
        return list(edges)
    out = [(u + t if u >= g else u, v + t if v >= g else v) for u, v in edges]
    anc = (g - k) if side == "L" else (g + k - 1 + t)
    for x in range(g, g + t):
        out.append((anc, x))
    return out


def _attach_at_0(edges: list[LabeledEdge], count: int) -> list[LabeledEdge]:
    out = list(edges)
    n = len(out)
    for _ in range(count):
        n += 1
        out.append((0, n))
    return out


def _complement(edges: list[LabeledEdge]) -> list[LabeledEdge]:
    n = len(edges)
    return [(n - u, n - v) for u, v in edges]


def _wrap_shallow_on_0(edges: list[LabeledEdge], t: int) -> list[LabeledEdge]:
    out = _attach_at_0(edges, 1)
    out = _complement(out)
    return _attach_at_0(out, t)


def _wrap_caterpillar_on_0(edges: list[LabeledEdge], p_leaves: int, s_leaves: int) -> list[LabeledEdge]:
    out = _attach_at_0(edges, 1)
    out = _complement(out)
    out = _attach_at_0(out, p_leaves + 1)
    out = _complement(out)
    return _attach_at_0(out, s_leaves)


def _solve_pure_s1_sr_with_pin(
    arms: list[int],
    *,
    need_b0: int | None = None,
    need_a0: int | None = None,
    need_last: int | None = None,
) -> tuple[list[int], list[int], list[list[int]], list[list[int]]] | None:
    D = len(arms)
    if D < 2 or any(x < 1 for x in arms):
        return None

    def matches(res):
        if res is None:
            return False
        a, b, A, B = res
        if not verify_sr_partition(A, B, delta=0):
            return False
        if need_b0 is not None and b[0] != need_b0:
            return False
        if need_a0 is not None and a[0] != need_a0:
            return False
        if need_last is not None:
            last_val = a[-1] if D % 2 == 0 else b[-1]
            if last_val != need_last:
                return False
        return True

    if all(x % 2 == 0 for x in arms):
        res = solve_sr_even_arms(arms)
        return res if matches(res) else None

    if all(x % 2 == 1 for x in arms):
        if D % 4 == 0:
            res = solve_sr_all_odd_D4t(arms)
            return res if matches(res) else None
        return None

    pin_val = need_b0 if need_b0 is not None else (need_a0 if need_a0 is not None else need_last)
    if pin_val is None:
        res = solve_sr_universal_Ege1(arms)
        return res if matches(res) else None
    kwargs_list: list[dict[str, int]] = [{}]
    if pin_val % 2 == 0:
        kwargs_list.append({"pin_even_first": pin_val})
        kwargs_list.append({"pin_even_second": pin_val})
    else:
        kwargs_list.append({"pin_odd_first": pin_val})
        kwargs_list.append({"pin_odd_second": pin_val})
    for kw in kwargs_list:
        res = solve_sr_universal_Ege1(arms, **kw)
        if matches(res):
            return res
    return None


def _verify_sr_plan(tag: str, tk: CanonKey, edges: list[LabeledEdge]) -> Plan | None:
    """Verify exact gracefulness (`{0..n}` vertices, `{1..n}` differences) and target `CanonKey`."""
    n = kc.key_num_edges(tk)
    if len(edges) != n:
        return None
    diffs = {abs(u - v) for u, v in edges}
    if len(diffs) != n or min(diffs, default=0) != 1 or max(diffs, default=0) != n:
        return None
    chk = kc.adj_to_canon_d6_center(n, edges)
    if chk is None or chk[0] != tk:
        return None
    return (tag, n, chk[1], tuple(edges))


def _solve_sr_routes(tk: CanonKey) -> Plan | None:
    r, branches = tk
    if (r < 2 and len(branches) % 4 == 2
            and all(len(br) % 2 == 1 and all(s == 1 for s in br) for br in branches)):
        tag = "sr_one_gap" if r else "sr_last_arm"
        return _verify_sr_plan(tag, tk, all_odd_d4t2_edges([len(br) for br in branches], r))
    shallows = sorted([len(br) for br in branches if not any(s > 0 for s in br)])
    deep = [
        (br.count(0), sorted([s for s in br if s > 0], reverse=True))
        for br in branches
        if any(s > 0 for s in br)
    ]
    if len(deep) < 2:
        return None

    def try_pure_s1_with_optional_p(
        deep_list: list[tuple[int, list[int]]],
        r_c: int,
        wrap_spec: tuple | None = None,
    ) -> Plan | None:
        if any(any(s != 1 for s in pos) for _, pos in deep_list):
            return None
        p_arms = [(i, p_i, len(pos)) for i, (p_i, pos) in enumerate(deep_list) if p_i > 0]
        arms = [len(pos) for _, pos in deep_list]
        D = len(arms)
        if D < 2:
            return None

        def finalize_c0(base_tag: str, edges: list[LabeledEdge]) -> Plan | None:
            out = _attach_at_0(edges, r_c)
            tag = base_tag
            if wrap_spec is not None:
                if wrap_spec[0] == "sh":
                    out = _wrap_shallow_on_0(out, wrap_spec[1])
                    tag = "e2_wrap_starB"
                else:
                    out = _wrap_caterpillar_on_0(out, wrap_spec[1], wrap_spec[2])
                    tag = "e2_wrap_cat"
            return _verify_sr_plan(tag, tk, out)

        if len(p_arms) == 0:
            res = _solve_pure_s1_sr_with_pin(arms)
            if res is not None:
                _, _, A, B = res
                tag0 = "uniform11" if all(x == 2 for x in arms) else "pure_s1"
                return finalize_c0(tag0, build_sr_edges(A, B))
            return None

        if len(p_arms) == 1:
            _, p_val, m_val = p_arms[0]
            res = _solve_pure_s1_sr_with_pin(arms, need_b0=m_val)
            if res is not None:
                _, _, A, B = res
                edges = build_sr_edges(A, B)
                M = sum(arms)
                edges = _apply_kcut_at(edges, 1, 2 * M + 1, "R", p_val)
                hit = finalize_c0("e1_b0_kcut", edges)
                if hit is not None:
                    return hit
            if p_val % 2 == 1 and D % 2 == 0:
                res = _solve_pure_s1_sr_with_pin(arms, need_a0=m_val)
                if res is not None:
                    _, _, A, B = res
                    edges = build_sr_edges(A, B, p0_odd_h=(p_val - 1) // 2)
                    hit = finalize_c0("odd_shift", edges)
                    if hit is not None:
                        return hit
            if r_c == 0 and wrap_spec is None:
                res = _solve_pure_s1_sr_with_pin(arms, need_last=m_val)
                if res is not None:
                    _, _, A, B = res
                    edges = _attach_at_0(_complement(build_sr_edges(A, B)), p_val)
                    hit = _verify_sr_plan("e2_max_arm", tk, edges)
                    if hit is not None:
                        return hit
        return None

    # 1a: k_shallow == 0
    if len(shallows) == 0:
        hit = try_pure_s1_with_optional_p(deep, r)
        if hit is not None:
            return hit
        if r == 0:
            specials = [
                i for i, (p_i, pos) in enumerate(deep) if p_i > 0 or any(s != 1 for s in pos)
            ]
            if len(specials) == 1:
                si = specials[0]
                p_i, pos = deep[si]
                if len(pos) >= 2 and all(s == 1 for s in pos[1:]):
                    s_extra = pos[0]
                    m_last = len(pos) - 1
                    base_arms = [
                        m_last if j == si else len(deep[j][1]) for j in range(len(deep))
                    ]
                    res = _solve_pure_s1_sr_with_pin(base_arms, need_last=m_last)
                    if res is not None:
                        _, _, A, B = res
                        edges = build_sr_edges(A, B)
                        out = kc.lift_at_max_edges(len(edges), edges, p_i, s_extra)
                        hit = _verify_sr_plan("e2_max_arm_lift", tk, out)
                        if hit is not None:
                            return hit
        for idx in sorted(
            range(len(deep)),
            key=lambda i: (0 if deep[i][1][0] >= 2 else 1, -deep[i][0]),
        ):
            p_i, pos = deep[idx]
            if len(pos) == 1 and len(deep) >= 3:
                rest = [deep[j] for j in range(len(deep)) if j != idx]
                hit = try_pure_s1_with_optional_p(rest, r, wrap_spec=("cat", p_i, pos[0]))
                if hit is not None:
                    return hit

    # 1b: k_shallow == 1
    if len(shallows) == 1:
        t_sh = shallows[0]
        hit = try_pure_s1_with_optional_p(deep, r, wrap_spec=("sh", t_sh))
        if hit is not None:
            return hit
        if t_sh % 2 == 1:
            h_sh = (t_sh - 1) // 2
            wrap_cands: list[tuple[list[tuple[int, list[int]]], tuple | None]] = [(deep, None)]
            if len(deep) >= 3:
                for idx in sorted(
                    range(len(deep)),
                    key=lambda i: (0 if deep[i][1][0] >= 2 else 1, -deep[i][0]),
                ):
                    p_i, pos = deep[idx]
                    if len(pos) == 1:
                        wrap_cands.append(
                            ([deep[j] for j in range(len(deep)) if j != idx], ("cat", p_i, pos[0]))
                        )
            for d_sub, wspec in wrap_cands:
                if any(p_i > 0 or any(s != 1 for s in pos) for p_i, pos in d_sub):
                    continue
                arms = [len(pos) for _, pos in d_sub]
                res = solve_sr_delta1(arms)
                if res is not None and verify_sr_partition(res[2], res[3], delta=1):
                    _, _, A1, B1 = res
                    edges = build_sr_edges([[]] + A1, B1, p0_odd_h=h_sh)
                    edges = _attach_at_0(edges, r)
                    tag = "odd_shallow"
                    if wspec is not None:
                        edges = _wrap_caterpillar_on_0(edges, wspec[1], wspec[2])
                        tag = "e2_wrap_cat"
                    hit = _verify_sr_plan(tag, tk, edges)
                    if hit is not None:
                        return hit

    # 1c: k_shallow == 2 with at least one odd shallow star
    if len(shallows) == 2 and any(t % 2 == 1 for t in shallows):
        odd_idx = 0 if shallows[0] % 2 == 1 else 1
        t_odd = shallows[odd_idx]
        t_other = shallows[1 - odd_idx]
        if all(p_i == 0 and all(s == 1 for s in pos) for p_i, pos in deep):
            arms = [len(pos) for _, pos in deep]
            res = solve_sr_delta1(arms)
            if res is not None and verify_sr_partition(res[2], res[3], delta=1):
                _, _, A1, B1 = res
                edges = build_sr_edges([[]] + A1, B1, p0_odd_h=(t_odd - 1) // 2)
                edges = _wrap_shallow_on_0(_attach_at_0(edges, r), t_other)
                hit = _verify_sr_plan("odd_shallow", tk, edges)
                if hit is not None:
                    return hit

    # 2: Lemma E4 — Twin-star pumping [1 + q, 1 + q, 1^{b_0 - 2}, 0^{2h}]
    def try_twin_pump(
        deep_list: list[tuple[int, list[int]]],
        r_c: int,
        wrap_spec: tuple | None = None,
    ) -> Plan | None:
        D = len(deep_list)
        if D < 2:
            return None
        specials = [i for i, (p_i, pos) in enumerate(deep_list) if p_i > 0 or any(s != 1 for s in pos)]
        if len(specials) != 1:
            return None
        p_i, pos = deep_list[specials[0]]
        if p_i % 2 != 0 or len(pos) < 2:
            return None
        q = pos[0] - 1
        if q < 1 or pos[1] != 1 + q or any(s != 1 for s in pos[2:]):
            return None
        h = p_i // 2
        arms = [len(p) for _, p in deep_list]
        m0 = len(pos)
        M = sum(arms)
        sr = None
        if D % 2 == 0 and D >= 4 and all(x == 2 for x in arms):
            sr = solve_sr_pinned_2k_B0_1M(D // 2)
        else:
            cand = _solve_pure_s1_sr_with_pin(arms, need_b0=m0)
            if cand is not None and 1 in cand[3][0] and M in cand[3][0]:
                sr = cand
        if sr is None or not verify_sr_partition(sr[2], sr[3], delta=0):
            return None
        _, _, A, B = sr
        edges = build_sr_edges(A, B, p0_even_h=h, twin_pump_q=q)
        out = _attach_at_0(edges, r_c)
        if wrap_spec is not None:
            if wrap_spec[0] == "sh":
                out = _wrap_shallow_on_0(out, wrap_spec[1])
            else:
                out = _wrap_caterpillar_on_0(out, wrap_spec[1], wrap_spec[2])
        return _verify_sr_plan("e4_twin_pump", tk, out)

    if len(shallows) == 0:
        hit = try_twin_pump(deep, r)
        if hit is not None:
            return hit
        for idx in range(len(deep)):
            p_i, pos = deep[idx]
            if len(pos) == 1 and len(deep) >= 3:
                hit = try_twin_pump(
                    [deep[j] for j in range(len(deep)) if j != idx], r, ("cat", p_i, pos[0])
                )
                if hit is not None:
                    return hit
    elif len(shallows) == 1:
        hit = try_twin_pump(deep, r, ("sh", shallows[0]))
        if hit is not None:
            return hit

    # 3: Lemma E3 — (1, 1) -> (2, 0) Type-1 leaf transfer inside A_0
    def try_e3_odd_A0(
        deep_list: list[tuple[int, list[int]]],
        r_c: int,
        wrap_spec: tuple | None = None,
    ) -> Plan | None:
        D = len(deep_list)
        if D < 2 or D % 2 != 0:
            return None
        specials = [i for i, (p_i, pos) in enumerate(deep_list) if p_i > 0 or any(s != 1 for s in pos)]
        if len(specials) != 1:
            return None
        si = specials[0]
        p_i, pos = deep_list[si]
        if p_i < 2 or p_i % 2 != 0:
            return None
        if pos[0] != 2 or any(s != 1 for s in pos[1:]):
            return None
        a0_odd = len(pos) + 1
        if a0_odd < 3 or a0_odd % 2 == 0:
            return None
        other_arms = [len(deep_list[j][1]) for j in range(D) if j != si]
        sr = solve_sr_odd_center_A0(other_arms, a0_odd)
        if sr is None or not verify_sr_partition(sr[2], sr[3], delta=0):
            return None
        _, _, A, B = sr
        M = a0_odd + sum(other_arms)
        mid = (M + 1) // 2
        u0, v0 = mid + 1, mid
        if u0 not in A[0] or v0 not in A[0] or u0 + 3 * v0 != 2 * M + 3:
            return None
        h = (p_i - 2) // 2
        edges = build_sr_edges(A, B, p0_odd_h=h, transfers_A=[(u0, v0)])
        out = _attach_at_0(edges, r_c)
        if wrap_spec is not None:
            if wrap_spec[0] == "sh":
                out = _wrap_shallow_on_0(out, wrap_spec[1])
            else:
                out = _wrap_caterpillar_on_0(out, wrap_spec[1], wrap_spec[2])
        return _verify_sr_plan("e3_transfer", tk, out)

    if len(shallows) == 0:
        hit = try_e3_odd_A0(deep, r)
        if hit is not None:
            return hit
    elif len(shallows) == 1:
        hit = try_e3_odd_A0(deep, r, ("sh", shallows[0]))
        if hit is not None:
            return hit

    # 4: Lemma E5 — Single-star interior k-cut pump on a pure-s=1 SR labeling
    if len(shallows) <= 1 and all(p_i == 0 for p_i, _ in deep):
        big = [(i, j, s) for i, (_, pos) in enumerate(deep) for j, s in enumerate(pos) if s >= 2]
        if len(big) == 1:
            bi, _, s_big = big[0]
            t_pump = s_big - 1
            arms = [len(pos) for _, pos in deep]
            target_m = arms[bi]
            sr = _solve_pure_s1_sr_with_pin(arms)
            if sr is not None:
                a, b, A, B = sr
                edges = build_sr_edges(A, B)
                M = sum(arms)
                n0 = len(edges)
                w_to_m: dict[int, int] = {}
                for p_i, Ap in enumerate(A):
                    for u in Ap:
                        w_to_m[2 * u] = a[p_i]
                for r_i, Br in enumerate(B):
                    for u in Br:
                        w_to_m[2 * (M - u) + 1] = b[r_i]
                for g, k_cut in kc.find_kcuts(n0, edges):
                    for side, anc in (("L", g - k_cut), ("R", g + k_cut - 1)):
                        if w_to_m.get(anc) == target_m:
                            out = _apply_kcut_at(edges, g, k_cut, side, t_pump)
                            out = _attach_at_0(out, r)
                            if len(shallows) == 1:
                                out = _wrap_shallow_on_0(out, shallows[0])
                            hit = _verify_sr_plan("e5_kcut", tk, out)
                            if hit is not None:
                                return hit

    return None


def select_core(tk: CanonKey) -> Plan | None:
    """Direct Shift-Reflect core query for 1-step KCutClosure."""
    if not kc.is_diam6_key(tk):
        return None
    return _solve_sr_routes(tk)


@lru_cache(maxsize=256)
def select(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    tk = kc.canon_key(r, bs)
    if not kc.is_diam6_key(tk):
        return None
    return _solve_sr_routes(tk)


def build(plan: Plan) -> tuple[dict[int, set[int]], int]:
    _, n, center_lbl, edges_tuple = plan
    adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}
    for u, v in edges_tuple:
        adj[u].add(v)
        adj[v].add(u)
    return adj, center_lbl


def construct_graceful_labeling(edges: Iterable[tuple[Hashable, Hashable]]) -> dict[Hashable, int]:
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    es = list(edges)
    orig, bs = ext._parse(es)
    r = len(orig[-1])
    plan = select(tuple(bs), r)
    if plan is None:
        raise ValueError(f"Outside ShiftReflect scope: {bs!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))
