"""Deterministic zero-MRV Zero-Gap Two-Cursor Automaton constructors (Theorems T1-T5).

Implements the proved theorems from GracefulDiam6.TwoCursorCerts,
GracefulDiam6.TwoCursorWalk, GracefulDiam6.TwoCursorStage2, and
GracefulDiam6.TwoCursor (Lean 4.36.0):
  1. Zero-gap c=0 Stage-2 diameter-4 skeleton builder (`build_stage2_zero_gap`)
     across odd D >= 3 (`odd_D`) and the 6 closed-form even-D gadgets
     (`G1_RDRLUU`, `G2_RDRLURURLU`, `G3_RDRULURU`, `G5_D4_even`, `G6_D8_odd`,
     `G7_D4_3e1o`), producing an exact interior k-cut `(g0, k, u0, v0)` with
     100% contiguous Stage-3 host intervals `[a2 .. g0 - 1]` and `[g0 .. b2]`.
  2. Finite-state 14-state (`S_0`) + entry state `(-1, 1)` Two-Cursor Automaton
     at `q_min = 3` (1,173 certified rules: `T1`, `T1b`, `T3`) and `q_min = 2`
     (1,205 certified rules: `T2`, `T4`, `T5`), lifted to arbitrary star sizes
     `s(w) >= q_min` via the Wiggle Lemma (`expand_wiggles`).
  3. Free center-leaf attachment (`r >= 0`) and endpoint alpha-wrapping of an
     arbitrary reserved odd shallow star `B_{t_0}` (`t_0 >= 1`).

Zero MRV, zero backtracking, zero randomness.
"""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path
from typing import Hashable, Iterable
import zlib

if __package__:
    from . import construct_labeling as base, kcut_closure as kc
else:
    import construct_labeling as base
    import kcut_closure as kc

TABLE = Path(__file__).resolve().parents[1] / "certificates" / "two_cursor.txt.z"

CanonKey = tuple[int, tuple[tuple[int, ...], ...]]
LabeledEdge = tuple[int, int]
Plan = tuple[str, int, int, tuple[LabeledEdge, ...]]
StateTuple = tuple[tuple[int], tuple[int], int, int]

S0_ALL: set[StateTuple] = {
    ((0,), (0,), -2, 0), ((0,), (0,), -1, 0), ((0,), (0,), 0, -2), ((0,), (0,), 0, -1),
    ((0,), (1,), -2, 0), ((0,), (1,), -1, 0), ((0,), (1,), 0, -2), ((0,), (1,), 0, -1),
    ((1,), (0,), -2, 0), ((1,), (0,), -1, 0), ((1,), (0,), 0, -2), ((1,), (0,), 0, -1),
    ((1,), (1,), -2, 0), ((1,), (1,), 0, -2),
}


def sym_state(st: StateTuple) -> StateTuple:
    return (st[1], st[0], st[3], st[2])


def sym_path(path: str) -> str:
    return path.translate(str.maketrans("UDRL", "RLUD"))


def par_ok_seq(qL: list[int] | tuple[int, ...], qR: list[int] | tuple[int, ...], u0: int, v0: int) -> bool:
    QL, QR = sum(qL), sum(qR)
    lhs = sum(q * (i - u0) for i, q in enumerate(qL)) + sum(q * (j - v0) for j, q in enumerate(qR))
    return (lhs - QL * QR) % 2 == 0


def rep_val(p: int, qmin: int) -> int:
    return qmin if (qmin % 2 == p) else qmin + 1


def verify_rule_indep(
    cL: tuple[int],
    cR: tuple[int],
    cu: int,
    cv: int,
    pL: tuple[int, ...],
    pR: tuple[int, ...],
    qmin: int,
    du: int,
    dv: int,
    nst: StateTuple,
    path: str,
) -> None:
    qL = list(cL) + [rep_val(p, qmin) for p in pL]
    qR = list(cR) + [rep_val(p, qmin) for p in pR]
    qL0, qR0 = list(qL), list(qR)
    u, v = cu + 1, cv + 1
    for ch in path:
        if ch in ("U", "D"):
            if not (0 <= u < len(qL) and qL[u] > 0):
                raise ValueError(f"Invalid vertical move in rule: {path}")
            qL[u] -= 1
            v += 1 if ch == "U" else -1
        else:
            if not (0 <= v < len(qR) and qR[v] > 0):
                raise ValueError(f"Invalid horizontal move in rule: {path}")
            qR[v] -= 1
            u += 1 if ch == "R" else -1
    if any(qL[i] != 0 for i in range(du)) or any(qR[j] != 0 for j in range(dv)):
        raise ValueError("Unconsumed prefix in transition rule")
    if any(qL[i] != qL0[i] for i in range(du + 1, len(qL))):
        raise ValueError("Mutated untouched L suffix in transition rule")
    if any(qR[j] != qR0[j] for j in range(dv + 1, len(qR))):
        raise ValueError("Mutated untouched R suffix in transition rule")
    for i in range(1, du + 1):
        if qL[i] >= qL0[i]:
            raise ValueError(f"L[{i}] not strictly touched")
    for j in range(1, dv + 1):
        if qR[j] >= qR0[j]:
            raise ValueError(f"R[{j}] not strictly touched")
    if ((qL[du],), (qR[dv],), u - (du + 1), v - (dv + 1)) != nst:
        raise ValueError("Post-state mismatch in transition rule")


def verify_end_indep(
    cL: tuple[int],
    cR: tuple[int],
    cu: int,
    cv: int,
    pL: tuple[int, ...],
    pR: tuple[int, ...],
    qmin: int,
    path: str,
) -> None:
    qL = list(cL) + [rep_val(p, qmin) for p in pL]
    qR = list(cR) + [rep_val(p, qmin) for p in pR]
    u, v = cu + 1, cv + 1
    for ch in path:
        if ch in ("U", "D"):
            if not (0 <= u < len(qL) and qL[u] > 0):
                raise ValueError(f"Invalid vertical move in endgame: {path}")
            qL[u] -= 1
            v += 1 if ch == "U" else -1
        else:
            if not (0 <= v < len(qR) and qR[v] > 0):
                raise ValueError(f"Invalid horizontal move in endgame: {path}")
            qR[v] -= 1
            u += 1 if ch == "R" else -1
    if any(x != 0 for x in qL) or any(y != 0 for y in qR):
        raise ValueError("Endgame did not zero all quotas")


def expand_wiggles(
    qL_rep: list[int],
    qR_rep: list[int],
    qL_actual: list[int],
    qR_actual: list[int],
    su: int,
    sv: int,
    path: str,
    nL_touch: int,
    nR_touch: int,
) -> str:
    exL = [(qL_actual[i] - qL_rep[i]) if i < nL_touch else 0 for i in range(len(qL_rep))]
    exR = [(qR_actual[j] - qR_rep[j]) if j < nR_touch else 0 for j in range(len(qR_rep))]
    if not (all(e >= 0 and e % 2 == 0 for e in exL) and all(e >= 0 and e % 2 == 0 for e in exR)):
        raise ValueError("Invalid wiggle parity or sign")
    u, v = su, sv
    out: list[str] = []
    for ch in path:
        if ch in ("U", "D"):
            if 0 <= u < len(exL) and exL[u] > 0:
                out.append("UD" * (exL[u] // 2))
                exL[u] = 0
            out.append(ch)
            v += 1 if ch == "U" else -1
        else:
            if 0 <= v < len(exR) and exR[v] > 0:
                out.append("RL" * (exR[v] // 2))
                exR[v] = 0
            out.append(ch)
            u += 1 if ch == "R" else -1
    if any(e != 0 for e in exL) or any(e != 0 for e in exR):
        raise ValueError("Untouched wiggle excess")
    return "".join(out)


def _parse_st(tok: str) -> StateTuple:
    a, b, c, d = (int(x) for x in tok.split(","))
    return ((a,), (b,), c, d)


def _parse_bits(tok: str) -> tuple[int, ...]:
    return tuple(int(c) for c in tok)


class TwoCursorAutomaton:
    def __init__(self, qmin: int) -> None:
        self.qmin = qmin
        self.eq_table: dict[tuple[StateTuple, tuple[int, ...], tuple[int, ...]], tuple[int, int, StateTuple, str]] = {}
        self.sh1_table: dict[tuple[StateTuple, tuple[int, ...], tuple[int, ...]], tuple[int, int, StateTuple, str]] = {}
        self.sh2_table: dict[tuple[StateTuple, tuple[int, ...], tuple[int, ...]], tuple[int, int, StateTuple, str]] = {}
        self.end_table: dict[tuple[StateTuple, tuple[int, ...], tuple[int, ...]], str] = {}

    def add_trans(
        self,
        rkind: str,
        st: StateTuple,
        pL: tuple[int, ...],
        pR: tuple[int, ...],
        du: int,
        dv: int,
        nst: StateTuple,
        path: str,
    ) -> None:
        verify_rule_indep(*st, pL, pR, self.qmin, du, dv, nst, path)
        if rkind in ("eq_rules", "ent0_rules"):
            self.eq_table[(st, pL, pR)] = (du, dv, nst, path)
            self.eq_table[(sym_state(st), pR, pL)] = (dv, du, sym_state(nst), sym_path(path))
        elif rkind == "sh1_rules":
            self.sh1_table[(st, pL, pR)] = (du, dv, nst, path)
        elif rkind == "sh2_rules":
            self.sh2_table[(st, pL, pR)] = (du, dv, nst, path)
        else:
            raise ValueError(f"Unknown rule kind: {rkind}")

    def add_end(self, st: StateTuple, pL: tuple[int, ...], pR: tuple[int, ...], path: str) -> None:
        verify_end_indep(*st, pL, pR, self.qmin, path)
        self.end_table[(st, pL, pR)] = path
        self.end_table[(sym_state(st), pR, pL)] = sym_path(path)

    def _apply(
        self,
        st: StateTuple,
        qL: list[int],
        qR: list[int],
        iL: int,
        iR: int,
        du: int,
        dv: int,
        nst: StateTuple,
        path: str,
        wL: int,
        wR: int,
        out: list[str],
    ) -> tuple[StateTuple, int, int]:
        qm = self.qmin
        cL, cR, cu, cv = st
        qL_act = [cL[0]] + qL[iL : iL + wL]
        qR_act = [cR[0]] + qR[iR : iR + wR]
        qL_rep = [cL[0]] + [rep_val(x % 2, qm) for x in qL[iL : iL + wL]]
        qR_rep = [cR[0]] + [rep_val(y % 2, qm) for y in qR[iR : iR + wR]]
        out.append(expand_wiggles(qL_rep, qR_rep, qL_act, qR_act, cu + 1, cv + 1, path, du + 1, dv + 1))
        return nst, iL + du, iR + dv

    def _finish_end(self, st: StateTuple, qL: list[int], qR: list[int], iL: int, iR: int, out: list[str]) -> str | None:
        qm = self.qmin
        pL = tuple(x % 2 for x in qL[iL:])
        pR = tuple(y % 2 for y in qR[iR:])
        path = self.end_table.get((st, pL, pR))
        if path is None:
            return None
        cL, cR, cu, cv = st
        qL_act = [cL[0]] + qL[iL:]
        qR_act = [cR[0]] + qR[iR:]
        qL_rep = [cL[0]] + [rep_val(p, qm) for p in pL]
        qR_rep = [cR[0]] + [rep_val(p, qm) for p in pR]
        out.append(
            expand_wiggles(
                qL_rep,
                qR_rep,
                qL_act,
                qR_act,
                cu + 1,
                cv + 1,
                path,
                len(qL) - iL + 1,
                len(qR) - iR + 1,
            )
        )
        return "".join(out)

    def solve_nonneg_diff(self, qL: list[int], qR: list[int], u0: int, v0: int) -> str | None:
        kL, kR = len(qL), len(qR)
        if kR - kL not in (0, 1, 2):
            return None
        if not par_ok_seq(qL, qR, u0, v0):
            return None
        if not (all(x >= self.qmin for x in qL) and all(y >= self.qmin for y in qR)):
            return None
        st: StateTuple = ((0,), (0,), u0, v0)
        iL = 0
        iR = 0
        out: list[str] = []
        while True:
            rL = kL - iL
            rR = kR - iR
            d = rR - rL
            if rL <= 4 and rR <= 6:
                ans = self._finish_end(st, qL, qR, iL, iR, out)
                if ans is not None:
                    return ans
            if d == 0:
                if rL < 3:
                    return self._finish_end(st, qL, qR, iL, iR, out)
                pL = (qL[iL] % 2, qL[iL + 1] % 2)
                pR = (qR[iR] % 2, qR[iR + 1] % 2)
                tr = self.eq_table.get((st, pL, pR))
                if tr is None:
                    return None
                st, iL, iR = self._apply(st, qL, qR, iL, iR, *tr, 2, 2, out)
            elif d == 1:
                hit = None
                for wL, wR in ((2, 3), (3, 4)):
                    if rL >= wL and rR >= wR:
                        key = (
                            st,
                            tuple(qL[iL + t] % 2 for t in range(wL)),
                            tuple(qR[iR + t] % 2 for t in range(wR)),
                        )
                        if key in self.sh1_table:
                            hit = (self.sh1_table[key], wL, wR)
                            break
                if hit is None:
                    return self._finish_end(st, qL, qR, iL, iR, out)
                (du, dv, nst, path), wL, wR = hit
                if rL - du < 1:
                    return self._finish_end(st, qL, qR, iL, iR, out)
                st, iL, iR = self._apply(st, qL, qR, iL, iR, du, dv, nst, path, wL, wR, out)
            elif d == 2:
                hit = None
                for wL, wR in ((2, 3), (3, 4), (4, 5)):
                    if rL >= wL and rR >= wR:
                        key = (
                            st,
                            tuple(qL[iL + t] % 2 for t in range(wL)),
                            tuple(qR[iR + t] % 2 for t in range(wR)),
                        )
                        if key in self.sh2_table:
                            hit = (self.sh2_table[key], wL, wR)
                            break
                if hit is None:
                    return self._finish_end(st, qL, qR, iL, iR, out)
                (du, dv, nst, path), wL, wR = hit
                if rL - du < 1:
                    return self._finish_end(st, qL, qR, iL, iR, out)
                st, iL, iR = self._apply(st, qL, qR, iL, iR, du, dv, nst, path, wL, wR, out)
            else:
                return None

    def solve(self, qL: list[int], qR: list[int], u0: int, v0: int) -> str | None:
        if len(qR) >= len(qL):
            return self.solve_nonneg_diff(qL, qR, u0, v0)
        res = self.solve_nonneg_diff(qR, qL, v0, u0)
        return None if res is None else sym_path(res)


@lru_cache(maxsize=1)
def _load_automata() -> tuple[TwoCursorAutomaton, TwoCursorAutomaton]:
    text = zlib.decompress(TABLE.read_bytes()).decode("ascii")
    a3 = TwoCursorAutomaton(3)
    a2 = TwoCursorAutomaton(2)
    for line in text.splitlines():
        if not line:
            continue
        parts = line.split()
        aut = a3 if parts[0] == "Q3" else a2
        rkind = parts[1]
        st = _parse_st(parts[2])
        pL = _parse_bits(parts[3])
        pR = _parse_bits(parts[4])
        if rkind == "end_rules":
            path = "" if parts[5] == "." else parts[5]
            aut.add_end(st, pL, pR, path)
        else:
            du = int(parts[5])
            dv = int(parts[6])
            nst = _parse_st(parts[7])
            path = parts[8]
            aut.add_trans(rkind, st, pL, pR, du, dv, nst, path)
    return a3, a2


def expand_wiggles_s2(
    qL_base: list[int],
    qR_base: list[int],
    qL_act: list[int],
    qR_act: list[int],
    u0: int,
    v0: int,
    path: str,
) -> str:
    return expand_wiggles(qL_base, qR_base, qL_act, qR_act, u0, v0, path, len(qL_base), len(qR_base))


def _run_odd_tail(
    odds_in: list[int],
    evens_in: list[int],
    nL: int,
    nR: int,
) -> tuple[list[int], list[int], str] | None:
    if nR != nL + 1 or len(odds_in) + len(evens_in) != nL + nR:
        return None
    qL: list[int] = [0] * nL
    qR: list[int] = [0] * nR
    odds = list(odds_in)
    evens = list(evens_in)
    iL = 0
    iR = 0
    side = "R"
    moves: list[str] = []

    if (len(evens) // 2) % 2 == 1 and len(odds) >= 1 and (nL - iL) + (nR - iR) >= 3:
        o = odds.pop()
        qR[iR] = o
        moves.append("RL" * ((o - 1) // 2) + "R")
        iR += 1
        side = "L"

    stop_for_3even = len(odds) == 0 and len(evens) % 4 == 3
    while len(evens) >= (5 if stop_for_3even else 2) and iL < nL and iR < nR and (nL - iL) + (nR - iR) >= 3:
        e1 = evens.pop()
        e2 = evens.pop()
        if side == "R":
            qR[iR] = e1
            qL[iL] = e2
            moves.append("R")
            moves.append("UD" * (e2 // 2))
            moves.append("RL" * ((e1 - 2) // 2) + "R")
            iL += 1
            iR += 1
            side = "L"
        else:
            qL[iL] = e1
            qR[iR] = e2
            moves.append("U")
            moves.append("RL" * (e2 // 2))
            moves.append("UD" * ((e1 - 2) // 2) + "U")
            iL += 1
            iR += 1
            side = "R"

    if stop_for_3even:
        e_l = evens.pop()
        e_r0 = evens.pop()
        e_r1 = evens.pop()
        qL[iL] = e_l
        qR[iR] = e_r0
        qR[iR + 1] = e_r1
        moves.append(expand_wiggles_s2([2], [2, 2], [e_l], [e_r0, e_r1], -1, 0, "RURLDR"))
        return qL, qR, "".join(moves)

    if len(evens) == 2 and len(odds) == 0 and (nL - iL) == 1 and (nR - iR) == 1:
        e1 = evens.pop()
        e2 = evens.pop()
        qL[iL] = e1
        qR[iR] = e2
        if side == "L":
            moves.append("U" + "RL" * (e2 // 2) + "UD" * ((e1 - 2) // 2) + "U")
        else:
            moves.append("R" + "UD" * (e1 // 2) + "RL" * ((e2 - 2) // 2) + "R")
        return qL, qR, "".join(moves)

    while (nL - iL) + (nR - iR) > 1:
        if not odds:
            return None
        o = odds.pop()
        if side == "R":
            qR[iR] = o
            moves.append("RL" * ((o - 1) // 2) + "R")
            iR += 1
            side = "L"
        else:
            qL[iL] = o
            moves.append("UD" * ((o - 1) // 2) + "U")
            iL += 1
            side = "R"

    rem_vals = odds + evens
    if len(rem_vals) != 1:
        return None
    last_v = rem_vals[0]
    if iL < nL:
        qL[iL] = last_v
        moves.append(("UD" * ((last_v - 1) // 2) + "U") if last_v % 2 == 1 else ("UD" * ((last_v - 2) // 2) + "UU"))
    else:
        qR[iR] = last_v
        moves.append(("RL" * ((last_v - 1) // 2) + "R") if last_v % 2 == 1 else ("RL" * ((last_v - 2) // 2) + "RR"))
    return qL, qR, "".join(moves)


def stage2_admissible_ds(ds: list[int]) -> bool:
    D = len(ds)
    if D < 3:
        return False
    if D % 2 == 1:
        return True
    odds = [d for d in ds if d % 2 == 1]
    evens = [d for d in ds if d % 2 == 0]
    if len(evens) >= 1 and len(odds) >= 2 and max(odds) >= 3:
        return True
    if len(evens) >= 5 and D >= 6:
        return True
    if len(evens) >= 3 and len(odds) >= 2 and D >= 6:
        return True
    if D == 4 and len(evens) == 4 and max(evens) >= 4:
        return True
    if D == 4 and len(evens) == 3 and len(odds) == 1 and max(evens) >= 4:
        return True
    if D == 8 and len(odds) == 8 and sum(1 for d in odds if d >= 3) >= 4:
        return True
    return False


def build_stage2_zero_gap(arm_ids: list[int], arm_ds: dict[int, int], s_pairs: int = 0) -> dict | None:
    D = len(arm_ids)
    M = sum(arm_ds[a] for a in arm_ids)
    m = D + 2 * s_pairs + M
    if D < 3:
        return None

    odds = sorted((a for a in arm_ids if arm_ds[a] % 2 == 1), key=lambda a: (arm_ds[a], a))
    evens = sorted((a for a in arm_ids if arm_ds[a] % 2 == 0), key=lambda a: (arm_ds[a], a))

    if D % 2 == 1:
        p = D // 2
        a2, b2 = p + 1, m - p - 1
        a2_bag, b2_bag = p + s_pairs + 1, m - p - s_pairs - 1
        shallow_L = list(range(p + 1, p + s_pairs + 1))
        shallow_R = list(range(m - p - 1, m - p - s_pairs - 1, -1))
        res = _run_odd_tail([arm_ds[a] for a in odds], [arm_ds[a] for a in evens], p, p + 1)
        if res is None:
            return None
        qL_d, qR_d, path = res
        u_start, v_start = -1, 0
        gadget = "odd_D"
    else:
        p = D // 2
        a2, b2 = p, m - p - 1
        a2_bag, b2_bag = p + s_pairs, m - p - s_pairs - 1
        shallow_L = list(range(p, p + s_pairs))
        shallow_R = list(range(m - p - 1, m - p - s_pairs - 1, -1))
        u_start, v_start = -1, 1
        if len(evens) >= 1 and len(odds) >= 2 and arm_ds[odds[-1]] >= 3:
            o_big = arm_ds[odds.pop()]
            o_sm = arm_ds[odds.pop(0)]
            e_one = arm_ds[evens.pop(0)]
            pre_L = [o_big]
            pre_R = [e_one, o_sm]
            pre_path = expand_wiggles_s2([3], [2, 1], pre_L, pre_R, -1, 1, "RDRLUU")
            tail = _run_odd_tail([arm_ds[a] for a in odds], [arm_ds[a] for a in evens], p - 2, p - 1)
            if tail is None:
                return None
            qL_d = pre_L + tail[0]
            qR_d = pre_R + tail[1]
            path = pre_path + tail[2]
            gadget = "G1_RDRLUU"
        elif len(evens) >= 5 and p >= 3:
            es = [arm_ds[evens.pop()] for _ in range(5)]
            pre_L = [es[0], es[1]]
            pre_R = [es[2], es[3], es[4]]
            pre_path = expand_wiggles_s2([2, 2], [2, 2, 2], pre_L, pre_R, -1, 1, "RDRLURURLU")
            tail = _run_odd_tail([arm_ds[a] for a in odds], [arm_ds[a] for a in evens], p - 3, p - 2)
            if tail is None:
                return None
            qL_d = pre_L + tail[0]
            qR_d = pre_R + tail[1]
            path = pre_path + tail[2]
            gadget = "G2_RDRLURURLU"
        elif len(evens) >= 3 and len(odds) >= 2 and p >= 3:
            es = [arm_ds[evens.pop()] for _ in range(3)]
            os_ = [arm_ds[odds.pop()] for _ in range(2)]
            pre_L = [es[0], es[1]]
            pre_R = [os_[0], es[2], os_[1]]
            pre_path = expand_wiggles_s2([2, 2], [1, 2, 1], pre_L, pre_R, -1, 1, "RDRULURU")
            tail = _run_odd_tail([arm_ds[a] for a in odds], [arm_ds[a] for a in evens], p - 3, p - 2)
            if tail is None:
                return None
            qL_d = pre_L + tail[0]
            qR_d = pre_R + tail[1]
            path = pre_path + tail[2]
            gadget = "G3_RDRULURU"
        elif D == 4 and len(evens) == 4 and arm_ds[evens[-1]] >= 4:
            e_big = arm_ds[evens.pop()]
            qL_d = [e_big]
            qR_d = [arm_ds[evens[0]], arm_ds[evens[1]], arm_ds[evens[2]]]
            path = expand_wiggles_s2([4], [2, 2, 2], qL_d, qR_d, -1, 1, "RURLDDRLUR")
            gadget = "G5_D4_even"
        elif D == 4 and len(evens) == 3 and len(odds) == 1 and arm_ds[evens[-1]] >= 4:
            e_big = arm_ds[evens.pop()]
            qL_d = [e_big]
            qR_d = [arm_ds[evens[0]], arm_ds[odds[0]], arm_ds[evens[1]]]
            path = expand_wiggles_s2([4], [2, 1, 2], qL_d, qR_d, -1, 1, "RDRLUURLU")
            gadget = "G7_D4_3e1o"
        elif D == 8 and len(odds) == 8 and sum(1 for a in odds if arm_ds[a] >= 3) >= 4:
            o_big = [arm_ds[odds.pop()] for _ in range(3)]
            r4 = arm_ds[odds.pop()]
            o_rest = [arm_ds[a] for a in odds]
            qL_d = o_big
            qR_d = o_rest + [r4]
            pre = expand_wiggles_s2([3, 3, 3], [1, 1, 1, 1], o_big, o_rest, -1, 1, "RUUDRDDRUUULU")
            path = pre + "RL" * ((r4 - 3) // 2) + "RRR"
            gadget = "G6_D8_odd"
        else:
            return None

    by_d: dict[int, list[int]] = {}
    for a in arm_ids:
        by_d.setdefault(arm_ds[a], []).append(a)
    l1_label: dict[int, int] = {}
    arm_at_L: dict[int, int] = {}
    arm_at_R: dict[int, int] = {}
    for i, d in enumerate(qL_d):
        a = by_d[d].pop()
        l1_label[a] = i + 1
        arm_at_L[i] = a
    for j, d in enumerate(qR_d):
        a = by_d[d].pop()
        l1_label[a] = m - j
        arm_at_R[j] = a

    A, B = a2_bag, b2_bag
    u, v = u_start, v_start
    d_lo = A - (u + 1)
    l2_labels: dict[int, list[int]] = {a: [] for a in arm_ids}
    for ch in path:
        if ch == "U":
            l2_labels[arm_at_L[u]].append(B)
            B -= 1
            v += 1
        elif ch == "D":
            l2_labels[arm_at_L[u]].append(A)
            A += 1
            d_lo += 1
            v -= 1
        elif ch == "R":
            l2_labels[arm_at_R[v]].append(A)
            A += 1
            u += 1
        elif ch == "L":
            l2_labels[arm_at_R[v]].append(B)
            B -= 1
            d_lo += 1
            u -= 1
        else:
            raise ValueError(f"Unknown Stage-2 move: {ch}")
    if A != B + 1:
        return None
    g0 = A
    k = d_lo
    u0 = u + 1
    v0 = m - v
    return {
        "m": m,
        "D": D,
        "M": M,
        "s_pairs": s_pairs,
        "l1_label": l1_label,
        "l2_labels": {a: sorted(xs) for a, xs in l2_labels.items()},
        "shallow_L": shallow_L,
        "shallow_R": shallow_R,
        "a2_bag": a2_bag,
        "b2_bag": b2_bag,
        "a2": a2,
        "b2": b2,
        "g0": g0,
        "k": k,
        "u0": u0,
        "v0": v0,
        "gadget": gadget,
    }


def is_q2_degenerate_parity(qL: list[int], qR: list[int], cu: int, cv: int) -> bool:
    if len(qL) > len(qR):
        qL, qR, cu, cv = qR, qL, cv, cu
    kL, kR = len(qL), len(qR)
    if kR - kL != 2 or kL % 2 == 0 or kL < 3:
        return False
    pL = [x % 2 for x in qL]
    pR = [y % 2 for y in qR]
    if pR[-1] != 1:
        return False
    if (cu, cv) == (-1, 0):
        return all(pL[i] == 0 for i in range(1, kL, 2)) and all(pR[j] == 0 for j in range(0, kR - 1))
    if (cu, cv) == (-2, 0):
        return (
            all(pL[i] == 0 for i in range(1, kL, 2))
            and pR[0] == 1
            and all(pR[j] == 0 for j in range(1, kR - 1))
        )
    if (cu, cv) == (-1, 1):
        if pR[0] == 1 and pR[1] == 1 and all(pR[j] == 0 for j in range(2, kR - 2)):
            if all(pL[i] == 0 for i in range(1, kL, 2)) and pR[-2] == 0:
                return True
            if kL == 3 and pL == [0, 0, 0] and pR == [1, 1, 0, 1, 1]:
                return True
    return False


def _get_q_seqs(s2: dict, qbx: dict[int, int]) -> tuple[list[int], list[int], int, int]:
    a2, b2, g0 = s2["a2"], s2["b2"], s2["g0"]
    qL = [qbx[x] for x in range(a2, g0)]
    qR = [qbx[y] for y in range(b2, g0 - 1, -1)]
    return qL, qR, s2["u0"] - a2, b2 - s2["v0"]


def assign_quotas_deterministic(
    arm_stars: dict[int, tuple[int, ...]],
    s2: dict,
    core_shallows: list[int],
    qmin: int,
) -> dict[int, int] | None:
    sh_labels: list[int] = s2["shallow_L"] + s2["shallow_R"]
    arm_ids = sorted(arm_stars.keys())

    def ok_assign(qbx: dict[int, int]) -> bool:
        qL, qR, cu, cv = _get_q_seqs(s2, qbx)
        if not par_ok_seq(qL, qR, cu, cv):
            return False
        if qmin == 2 and is_q2_degenerate_parity(qL, qR, cu, cv):
            return False
        return True

    for rev in (False, True):
        qbx: dict[int, int] = {}
        for z, t in zip(sh_labels, sorted(core_shallows, reverse=rev)):
            qbx[z] = t
        for a in arm_ids:
            xs = s2["l2_labels"][a]
            ss = sorted(arm_stars[a], reverse=rev)
            for x, s in zip(xs, ss):
                qbx[x] = s
        if ok_assign(qbx):
            return qbx
        for a in arm_ids:
            xs = s2["l2_labels"][a]
            for i in range(len(xs)):
                for j in range(i + 1, len(xs)):
                    x1, x2 = xs[i], xs[j]
                    if qbx[x1] % 2 == qbx[x2] % 2:
                        continue
                    qbx[x1], qbx[x2] = qbx[x2], qbx[x1]
                    if ok_assign(qbx):
                        return qbx
                    qbx[x1], qbx[x2] = qbx[x2], qbx[x1]
        for i in range(len(sh_labels)):
            for j in range(i + 1, len(sh_labels)):
                x1, x2 = sh_labels[i], sh_labels[j]
                if qbx[x1] % 2 == qbx[x2] % 2:
                    continue
                qbx[x1], qbx[x2] = qbx[x2], qbx[x1]
                if ok_assign(qbx):
                    return qbx
                qbx[x1], qbx[x2] = qbx[x2], qbx[x1]
        by_d: dict[int, list[int]] = {}
        for a in arm_ids:
            by_d.setdefault(len(s2["l2_labels"][a]), []).append(a)
        for alist in by_d.values():
            if len(alist) < 2:
                continue
            for i in range(len(alist)):
                for j in range(i + 1, len(alist)):
                    xs1 = s2["l2_labels"][alist[i]]
                    xs2 = s2["l2_labels"][alist[j]]
                    ss1 = [qbx[x] for x in xs1]
                    ss2 = [qbx[x] for x in xs2]
                    for x, s in zip(xs1, ss2):
                        qbx[x] = s
                    for x, s in zip(xs2, ss1):
                        qbx[x] = s
                    if ok_assign(qbx):
                        return qbx
                    for x, s in zip(xs1, ss1):
                        qbx[x] = s
                    for x, s in zip(xs2, ss2):
                        qbx[x] = s
    return None


def alpha_wrap_starB(
    core_edges: list[LabeledEdge], m_core: int, t: int, r: int
) -> tuple[list[LabeledEdge], int]:
    """`TransferAlgebra.lemma3_alpha_wrap_starB` (center shifted from `0` to `t`)."""
    n = m_core + t + r + 1
    out: list[LabeledEdge] = [(u + t, v + t) for u, v in core_edges]
    out.append((t, n))
    for x in range(t):
        out.append((n, x))
    for x in range(m_core + t + 1, m_core + t + r + 1):
        out.append((t, x))
    return out, t


def emit_full_edges(
    s2: dict,
    qbx: dict[int, int],
    path: str,
    r_center: int,
    wrap_t: int | None,
) -> tuple[list[LabeledEdge], int]:
    m, a2, b2, g0, k, u0, v0 = (
        s2["m"],
        s2["a2"],
        s2["b2"],
        s2["g0"],
        s2["k"],
        s2["u0"],
        s2["v0"],
    )
    L = sum(qbx.values())
    edges: list[LabeledEdge] = []
    for a, xl in s2["l1_label"].items():
        xl_s = xl if xl < g0 else xl + L
        edges.append((0, xl_s))
        for xw in s2["l2_labels"][a]:
            xw_s = xw if xw < g0 else xw + L
            edges.append((xl_s, xw_s))
    for zs in s2["shallow_L"] + s2["shallow_R"]:
        zs_s = zs if zs < g0 else zs + L
        edges.append((0, zs_s))

    A, B = g0, g0 + L - 1
    u, v = u0 - a2, b2 - v0
    d_lo = k
    for ch in path:
        if ch == "U":
            edges.append((a2 + u, B))
            B -= 1
            v += 1
        elif ch == "D":
            edges.append((a2 + u, A))
            A += 1
            d_lo += 1
            v -= 1
        elif ch == "R":
            edges.append((b2 - v + L, A))
            A += 1
            u += 1
        elif ch == "L":
            edges.append((b2 - v + L, B))
            B -= 1
            d_lo += 1
            u -= 1
    m_core = m + L
    if wrap_t is not None:
        return alpha_wrap_starB(edges, m_core, wrap_t, r_center)
    for x in range(m_core + 1, m_core + r_center + 1):
        edges.append((0, x))
    return edges, 0


def _verify_tc_plan(tag: str, tk: CanonKey, edges: list[LabeledEdge], _center_hint: int) -> Plan | None:
    n = kc.key_num_edges(tk)
    if len(edges) != n:
        return None
    if {abs(u - v) for u, v in edges} != set(range(1, n + 1)):
        return None
    chk = kc.adj_to_canon_d6_center(n, edges)
    if chk is None or chk[0] != tk:
        return None
    return (tag, n, chk[1], tuple(edges))


def _solve_tc_routes(tk: CanonKey) -> Plan | None:
    r, bs = tk
    deep: list[tuple[int, ...]] = []
    shallows: list[int] = []
    for b in bs:
        p_i = b.count(0)
        pos = tuple(x for x in b if x > 0)
        if not pos:
            shallows.append(p_i)
        else:
            if p_i > 0:
                return None
            deep.append(pos)
    if len(deep) < 3:
        return None
    shallows.sort()
    arm_ids = list(range(len(deep)))
    arm_ds = {i: len(deep[i]) for i in arm_ids}
    arm_stars = {i: deep[i] for i in arm_ids}
    if not stage2_admissible_ds([arm_ds[i] for i in arm_ids]):
        return None

    all_s = [s for pos in deep for s in pos]
    min_s = min(all_s)
    wrap_t: int | None = None
    core_sh = list(shallows)
    if len(core_sh) % 2 == 1:
        wrap_t = core_sh.pop(0)
    s_pairs = len(core_sh) // 2
    M_tot = sum(arm_ds.values()) + 2 * s_pairs

    a3, a2 = _load_automata()

    # 1. q_min = 3 family: T1 (syntactic complete), T1b (complete), T3 (with shallow stars)
    if min_s >= 3 and M_tot >= 6 and all(t >= 3 for t in core_sh):
        s2 = build_stage2_zero_gap(arm_ids, arm_ds, s_pairs=s_pairs)
        if s2 is not None:
            qbx = assign_quotas_deterministic(arm_stars, s2, core_sh, 3)
            if qbx is not None:
                qL, qR, cu, cv = _get_q_seqs(s2, qbx)
                path = a3.solve(qL, qR, cu, cv)
                if path is not None:
                    edges, c_lbl = emit_full_edges(s2, qbx, path, r, wrap_t)
                    if not shallows:
                        is_syn = all(s % 2 == 0 for s in all_s) or any(
                            len(pos) >= 3 and any(s % 2 == 0 for s in pos) and any(s % 2 == 1 for s in pos)
                            for pos in deep
                        )
                        tag = "T1_syntactic" if is_syn else "T1b_complete"
                    else:
                        tag = "T3_shallow"
                    hit = _verify_tc_plan(tag, tk, edges, c_lbl)
                    if hit is not None:
                        return hit

    # 2. q_min = 2 family: T2 (complete) and T4 (with shallow stars)
    if min_s >= 2 and M_tot >= 6 and all(t >= 2 for t in core_sh):
        s2 = build_stage2_zero_gap(arm_ids, arm_ds, s_pairs=s_pairs)
        if s2 is not None:
            qbx = assign_quotas_deterministic(arm_stars, s2, core_sh, 2)
            if qbx is not None:
                qL, qR, cu, cv = _get_q_seqs(s2, qbx)
                path = a2.solve(qL, qR, cu, cv)
                if path is not None:
                    edges, c_lbl = emit_full_edges(s2, qbx, path, r, wrap_t)
                    tag = "T2_complete" if not shallows else "T4_shallow"
                    hit = _verify_tc_plan(tag, tk, edges, c_lbl)
                    if hit is not None:
                        return hit

    # 3. Corollary T5: Matched (1, 1)^t outer-prefix peeling + T4 on >= 2 tail
    if M_tot >= 6:
        s2 = build_stage2_zero_gap(arm_ids, arm_ds, s_pairs=s_pairs)
        if s2 is not None:
            a2_, b2_, g0 = s2["a2"], s2["b2"], s2["g0"]
            cu0, cv0 = s2["u0"] - a2_, b2_ - s2["v0"]
            if (cu0, cv0) in ((-1, 0), (0, -1)):
                swap_lr = (cu0, cv0) == (0, -1)
                sh_labels = sorted(
                    s2["shallow_L"] + s2["shallow_R"],
                    key=lambda z: (z - a2_) if z < g0 else (b2_ - z),
                )
                qbx_t5: dict[int, int] = {}
                for z, t in zip(sh_labels, sorted(core_sh)):
                    qbx_t5[z] = t
                arm_xs: dict[int, list[int]] = {}
                for i in arm_ids:
                    xs = sorted(
                        s2["l2_labels"][i],
                        key=lambda z: (z - a2_) if z < g0 else (b2_ - z),
                    )
                    arm_xs[i] = xs
                    for x, s in zip(xs, sorted(arm_stars[i])):
                        qbx_t5[x] = s

                def _try_t5_assign(cand: dict[int, int]) -> tuple[int, list[int], list[int]] | None:
                    qL, qR, _, _ = _get_q_seqs(s2, cand)
                    if swap_lr:
                        qL, qR = qR, qL
                    t_pref = 0
                    while t_pref < min(len(qL), len(qR)) and qL[t_pref] == 1 and qR[t_pref] == 1:
                        t_pref += 1
                    if t_pref < 1:
                        return None
                    remL, remR = qL[t_pref:], qR[t_pref:]
                    if (
                        len(remL) >= 2
                        and len(remR) >= 2
                        and all(x >= 2 for x in remL)
                        and all(y >= 2 for y in remR)
                        and par_ok_seq(remL, remR, -1, 0)
                        and not is_q2_degenerate_parity(remL, remR, -1, 0)
                    ):
                        return t_pref, remL, remR
                    return None

                t5_ok = _try_t5_assign(qbx_t5)
                if t5_ok is None:
                    for i in arm_ids:
                        xs = arm_xs[i]
                        for u_i in range(len(xs)):
                            for v_i in range(u_i + 1, len(xs)):
                                x1, x2 = xs[u_i], xs[v_i]
                                if qbx_t5[x1] % 2 == qbx_t5[x2] % 2:
                                    continue
                                qbx_t5[x1], qbx_t5[x2] = qbx_t5[x2], qbx_t5[x1]
                                t5_ok = _try_t5_assign(qbx_t5)
                                if t5_ok is not None:
                                    break
                                qbx_t5[x1], qbx_t5[x2] = qbx_t5[x2], qbx_t5[x1]
                            if t5_ok is not None:
                                break
                        if t5_ok is not None:
                            break
                if t5_ok is not None:
                    t_pref, remL, remR = t5_ok
                    tail_p = a2.solve(remL, remR, -1, 0)
                    if tail_p is not None:
                        full_p = "RU" * t_pref + tail_p
                        if swap_lr:
                            full_p = sym_path(full_p)
                        edges, c_lbl = emit_full_edges(s2, qbx_t5, full_p, r, wrap_t)
                        hit = _verify_tc_plan("T5_prefix", tk, edges, c_lbl)
                        if hit is not None:
                            return hit

    return None


def select_core(tk: CanonKey) -> Plan | None:
    """Direct Two-Cursor core query for 1-step KCutClosure."""
    if not kc.is_diam6_key(tk):
        return None
    return _solve_tc_routes(tk)


@lru_cache(maxsize=256)
def select(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    tk = kc.canon_key(r, bs)
    if not kc.is_diam6_key(tk):
        return None
    return _solve_tc_routes(tk)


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
        raise ValueError(f"Outside TwoCursor scope: {bs!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))
