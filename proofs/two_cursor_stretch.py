"""Extended Zero-Gap Two-Cursor Automaton (TwoCursor-Stretch, Theorems T6, T6b, T7, T8).

Pure deterministic, zero-backtracking, zero-recursion, zero-while graceful
labeling constructor for diameter-6 trees extending `proofs.two_cursor` (T1-T5):

  1. 4-symbol alphabet {0, 1, 2_e, 3_o} (0 = L2-leaf / unused slot, 1 = exact
     s(w) = 1 star, 2 = even s(w) >= 2, 3 = odd s(w) >= 3), lifted to arbitrary
     s(w) >= 2 of the same parity by the Wiggle Lemma (`UD`/`RL` splicing on
     first touch of each consumed cell with q >= 2).
  2. Exact minimal-width rule table (`certificates/two_cursor_stretch.txt.z`,
     2,438 canonical rules modulo L <-> R symmetry: 1,531 transitions on
     (du, dv) in {0, 1, 2}^2 \\ {(0, 0)} + 704 irreducible transitions in
     {(1, 3), (3, 1), (2, 3), (3, 2)} into S_0, plus 203 irreducible endgames
     for wL + wR <= 5 on {0,1,2,3} and (3, 3) on {1,2,3}). Every single rule is
     independently verified from first principles on load.
  3. Closed-form Zero-Run Jump macros for skipping contiguous runs of z >= 1
     zeros (clamped to `max_skew` so each call emits O(1) moves and runs in O(1)
     overhead), plus leading skipped-slot removal at (-1, 1)/(1, -1) and
     trailing-zero trimming.
  4. Theorem T6b closed-form constructor (`_try_wm_closed_form`) solving the
     witness family W_m for all even m >= 8 (and its generalization with
     arbitrary even s(w) >= 2, arbitrary opposite-parity balanced-1 middle pairs,
     arbitrary r >= 0 center leaves, and k in {0, 1} shallow star) using 10
     constant-size prefix/loop/suffix words verified from first principles on
     load; W_4 and W_6 are handled directly by the DFA.
  5. Extended zero-gap c = 0 Stage-2 k-cut skeletons:
       - `G8_all_odd_r1`: even D >= 4, all d_i odd, at least four d_i >= 3, and
         r >= 1 (places one center leaf as static d = 0 inner R-slot, finishing
         with wiggle-expanded `RUDRLURRLUUU` at (-1, 1)).
       - `G9_D4_2223`: non-2-cursor exact c = 0 k-cut (g0 = 6, k = 5, cur = (-1, 0))
         for D = 4, ds = [2, 2, 2, 3] (arbitrary r >= 0 and star sizes s(w)).
       - `G10_D4_2222`: non-2-cursor exact c = 0 k-cut (g0 = 7, k = 5, cur = (0, -2))
         for D = 4, ds = [2, 2, 2, 2] (arbitrary r >= 0 and star sizes s(w)).
       - Shallow-star promotion: treats shallow stars B_t as all-zero arms (0,)*t
         when the bare deep-arm multiset is Stage-2-inadmissible.
  6. Two deterministic Stage-3 engines over the exact same 2,438-rule table:
       - `solve_edges_dfa` (T6b closed form, then pure single-state greedy DFA
         with 2-step bounded lookahead, zero DP, zero backtracking).
       - `solve_edges` (runs the pure DFA first; falls back to bounded-skew
         14-state layered forward transducer scan, |skew| <= 6, <= 182
         states/layer, O(n) in Stage 3, zero backtracking).

Complexity: Stage-3 DFA and bounded-skew transducer are strictly O(n) with
`jz` clamped to `max_skew`. `_apply_entry_guard_and_parity` checks at most 8
bucket representatives per arm via an O(1) mod-2 parity-delta formula (O(M log M)
with per-arm slot sorting). `_assign_qbx_mode`, `_assign_global_alt`, and
`_assign_global_1_align` are O(M log M). `_assign_zero_align` (run only when
L2-leaves are present, sum p_i > 0) uses O(sum d_i^2) <= O(n^2) greedy selection.

Formalized in `GracefulDiam6.TwoCursorStretchCerts`,
`GracefulDiam6.TwoCursorStretch`, and `GracefulDiam6.TwoCursorStretchWm`
(Lean 4.36.0), reusing `proofs.two_cursor`.
"""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path
from typing import Hashable, Iterable
import zlib

if __package__:
    from . import construct_labeling as base, kcut_closure as kc, two_cursor as tc
else:
    import construct_labeling as base
    import kcut_closure as kc
    import two_cursor as tc

TABLE = Path(__file__).resolve().parents[1] / "certificates" / "two_cursor_stretch.txt.z"

CanonKey = tuple[int, tuple[tuple[int, ...], ...]]
LabeledEdge = tuple[int, int]
Plan = tuple[str, int, int, tuple[LabeledEdge, ...]]
StateTuple = tuple[tuple[int], tuple[int], int, int]
SymTuple = tuple[int, ...]

S0_ALL: set[StateTuple] = set(tc.S0_ALL)
ENTRY_STATES: set[StateTuple] = S0_ALL | {((0,), (0,), -1, 1), ((0,), (0,), 1, -1)}

ST_RANK: dict[StateTuple, int] = {
    ((0,), (0,), -1, 0): 0,
    ((0,), (0,), 0, -1): 0,
    ((0,), (1,), 0, -1): 1,
    ((1,), (0,), -1, 0): 1,
    ((0,), (1,), 0, -2): 2,
    ((1,), (0,), -2, 0): 2,
    ((0,), (1,), -1, 0): 3,
    ((1,), (0,), 0, -1): 3,
    ((1,), (1,), -2, 0): 4,
    ((1,), (1,), 0, -2): 4,
    ((0,), (0,), -2, 0): 5,
    ((0,), (0,), 0, -2): 5,
    ((0,), (1,), -2, 0): 6,
    ((1,), (0,), 0, -2): 6,
}

# Verified non-2-cursor exact c=0 k-cut Stage-2 skeletons for D=4.
# G9: m=13, L1={1, 11, 12, 13}, d=(2, 2, 3, 2), [a2,b2]=[2,10], g0=6, k=5, (u0,v0)=(1,10).
_G9_ASSIGN: dict[int, int] = {
    2: 11, 3: 13, 4: 11, 5: 13, 6: 1, 7: 1, 8: 12, 9: 12, 10: 12,
}
# G10: m=12, L1={1, 10, 11, 12}, d=(2, 2, 2, 2), [a2,b2]=[2,9], g0=7, k=5, (u0,v0)=(2,11).
_G10_ASSIGN: dict[int, int] = {
    2: 10, 3: 12, 4: 1, 5: 10, 6: 12, 7: 11, 8: 1, 9: 11,
}

_WIN_PAIRS: tuple[tuple[int, int], ...] = (
    (0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (1, 2), (2, 1), (2, 2),
    (1, 3), (3, 1), (2, 3), (3, 2),
)

# Verified constant-size Stage-3 witness words for Theorem T6b (generalized W_m).
# All 10 words are independently verified from first principles inside load_rules().
_WM_A_ST_A: StateTuple = ((0,), (1,), -1, 0)
_WM_A_ST_B: StateTuple = ((0,), (1,), 0, -1)
_WM_A_PRE_A = "ULURDRUURRULURURDRUURURURRULURRULURRUURDRUU"
_WM_A_PRE_B = "ULUURDRURULURRUURDRUURURRULURRUURDRUURDRUUR"
_WM_A_LOOP_A = "RDRUUR"
_WM_A_LOOP_B = "RULURU"
_WM_A_SUF = "RDRUURUDRU"

_WM_B_ST_A: StateTuple = ((0,), (0,), -1, 0)
_WM_B_ST_B: StateTuple = ((0,), (0,), 0, -1)
_WM_B_PRE_A = "UURURURLURRURLULURRURURLURURUDRURUDRURUURDRURURURLURURUDRURURLURURUDRURURLU"
_WM_B_PRE_B = "UURURURLULURRURURLURURUDRURUURDRUDRURURULURRURURUDRURURLURURUDRURURLURURUDR"
_WM_B_LOOP_A = "RURUDR"
_WM_B_LOOP_B = "URURLU"
_WM_B_SUF = "RUDRURURDRU"

_MODES_COMP: tuple[str, ...] = (
    "side_spread_hi",
    "stagger_hl",
    "side_spread_lo",
    "side_desc",
    "side_asc",
    "out_desc",
    "out_asc",
)

_MODES_MIX: tuple[str, ...] = (
    "side_spread_hi",
    "stagger_hl",
    "stagger_lh",
    "zeros_one_side",
    "zeros_all_L",
    "zeros_all_R",
    "side_spread_lo",
    "side_desc",
    "side_asc",
    "out_desc",
    "out_asc",
)


def sym_val(x: int) -> int:
    """Map star leaf count x >= 0 to 4-symbol class in {0, 1, 2, 3}."""
    if x <= 1:
        return x
    return 2 if x % 2 == 0 else 3


def _parse_st(tok: str) -> StateTuple:
    a, b, c, d = (int(x) for x in tok.split(","))
    return ((a,), (b,), c, d)


def _parse_syms(tok: str) -> SymTuple:
    if tok == ".":
        return ()
    vals = tuple(int(ch) for ch in tok)
    if any(v not in (0, 1, 2, 3) for v in vals):
        raise ValueError(f"Invalid symbol token: {tok!r}")
    return vals


def verify_trans_rule(st: StateTuple, pL: SymTuple, pR: SymTuple, nst: StateTuple, path: str) -> None:
    """Independently verify an exact minimal-width 4-symbol transition rule."""
    if st not in ENTRY_STATES or nst not in S0_ALL:
        raise ValueError(f"Rule state outside domain: {st} -> {nst}")
    du, dv = len(pL), len(pR)
    if du + dv == 0:
        raise ValueError("Zero-advance transition rule")
    cL, cR, cu, cv = st
    qL = [cL[0], *pL]
    qR = [cR[0], *pR]
    qL0 = list(qL)
    qR0 = list(qR)
    u, v = cu + 1, cv + 1
    for ch in path:
        if ch in ("U", "D"):
            if not (0 <= u < len(qL) and qL[u] > 0):
                raise ValueError(f"Invalid vertical move in rule: {st} {pL} {pR} {path}")
            qL[u] -= 1
            v += 1 if ch == "U" else -1
        elif ch in ("R", "L"):
            if not (0 <= v < len(qR) and qR[v] > 0):
                raise ValueError(f"Invalid horizontal move in rule: {st} {pL} {pR} {path}")
            qR[v] -= 1
            u += 1 if ch == "R" else -1
        else:
            raise ValueError(f"Invalid move character: {ch!r}")
    if any(qL[i] != 0 for i in range(du)) or any(qR[j] != 0 for j in range(dv)):
        raise ValueError("Unconsumed prefix cell in transition rule")
    for i in range(1, du + 1):
        if qL0[i] >= 2 and qL[i] >= qL0[i]:
            raise ValueError(f"L[{i}] with q>=2 not strictly touched (breaks Wiggle Lemma)")
    for j in range(1, dv + 1):
        if qR0[j] >= 2 and qR[j] >= qR0[j]:
            raise ValueError(f"R[{j}] with q>=2 not strictly touched (breaks Wiggle Lemma)")
    got = ((qL[du],), (qR[dv],), u - (du + 1), v - (dv + 1))
    if got != nst:
        raise ValueError(f"Post-state mismatch: got {got}, expected {nst}")


def verify_end_rule(st: StateTuple, pL: SymTuple, pR: SymTuple, path: str) -> None:
    """Independently verify a 4-symbol endgame rule."""
    if st not in ENTRY_STATES:
        raise ValueError(f"Endgame state outside domain: {st}")
    cL, cR, cu, cv = st
    qL = [cL[0], *pL]
    qR = [cR[0], *pR]
    u, v = cu + 1, cv + 1
    for ch in path:
        if ch in ("U", "D"):
            if not (0 <= u < len(qL) and qL[u] > 0):
                raise ValueError(f"Invalid vertical move in endgame: {st} {pL} {pR} {path}")
            qL[u] -= 1
            v += 1 if ch == "U" else -1
        elif ch in ("R", "L"):
            if not (0 <= v < len(qR) and qR[v] > 0):
                raise ValueError(f"Invalid horizontal move in endgame: {st} {pL} {pR} {path}")
            qR[v] -= 1
            u += 1 if ch == "R" else -1
        else:
            raise ValueError(f"Invalid move character: {ch!r}")
    if any(x != 0 for x in qL) or any(y != 0 for y in qR):
        raise ValueError("Endgame rule did not zero all quotas")


def _verify_static_kcut(m: int, l1: list[int], assign: dict[int, int], a2: int, b2: int, g0: int, k: int) -> None:
    edges = [(0, v) for v in l1] + [(v, x) for x, v in assign.items()]
    if len(edges) != m or {abs(u - v) for u, v in edges} != set(range(1, m + 1)):
        raise ValueError("Static Stage-2 skeleton is not graceful")
    cross = {abs(u - v) for u, v in edges if min(u, v) < g0 <= max(u, v)}
    if cross != set(range(k, m + 1)):
        raise ValueError("Static Stage-2 skeleton fails k-cut property")
    if set(assign.keys()) != set(range(a2, b2 + 1)):
        raise ValueError("Static Stage-2 skeleton L2 is not contiguous")


class StretchTable:
    """Verified 4-symbol minimal-width transition and endgame lookup table."""

    def __init__(self) -> None:
        self.trans: dict[tuple[StateTuple, SymTuple, SymTuple], tuple[tuple[StateTuple, str], ...]] = {}
        self.ends: dict[tuple[StateTuple, SymTuple, SymTuple], str] = {}
        self.n_canon_trans: int = 0
        self.n_canon_ends: int = 0


def _wm_sim_g2(
    pre_l: tuple[int, int], pre_r: tuple[int, int, int]
) -> tuple[int, dict[tuple[str, int], list[tuple[str, int]]]]:
    path = tc.expand_wiggles_s2([2, 2], [2, 2, 2], list(pre_l), list(pre_r), -1, 1, "RDRLURURLU")
    u, v = -1, 1
    i_l = 0
    i_r = 0
    slots: dict[tuple[str, int], list[tuple[str, int]]] = {}
    for ch in path:
        if ch in ("U", "D"):
            ow = ("L", u)
            slots.setdefault(ow, []).append(("R", i_r) if ch == "U" else ("L", i_l))
            if ch == "U":
                i_r += 1
                v += 1
            else:
                i_l += 1
                v -= 1
        else:
            ow = ("R", v)
            slots.setdefault(ow, []).append(("L", i_l) if ch == "R" else ("R", i_r))
            if ch == "R":
                i_l += 1
                u += 1
            else:
                i_r += 1
                u -= 1
    if i_l != i_r:
        raise ValueError("G2 prefix simulation is not balanced")
    return i_l, slots


def _wm_fill_prefix(
    pre_l: tuple[int, int],
    pre_r: tuple[int, int, int],
    is_11_in_g2: bool,
    swap: tuple[tuple[str, int], tuple[str, int]],
) -> tuple[list[int], list[int]]:
    n_pre, slots = _wm_sim_g2(pre_l, pre_r)
    q_l = [0] * n_pre
    q_r = [0] * n_pre
    for ow, sc in slots.items():
        d = pre_l[ow[1]] if ow[0] == "L" else pre_r[ow[1]]
        n2, n1 = (0, 2) if (is_11_in_g2 and d == 2) else (d // 2, d // 2)
        w2 = [x for x in sc if x[1] % 2 == 0]
        w1 = [x for x in sc if x[1] % 2 != 0]
        k2 = min(len(w2), n2)
        k1 = min(len(w1), n1)
        for sd, idx in w2[:k2]:
            if sd == "L":
                q_l[idx] = 2
            else:
                q_r[idx] = 2
        for sd, idx in w1[:k1]:
            if sd == "L":
                q_l[idx] = 1
            else:
                q_r[idx] = 1
        for (sd, idx), val in zip(w2[k2:] + w1[k1:], [2] * (n2 - k2) + [1] * (n1 - k1)):
            if sd == "L":
                q_l[idx] = val
            else:
                q_r[idx] = val
    (s1, x1), (s2_, x2) = swap
    if not any((s1, x1) in sc and (s2_, x2) in sc for sc in slots.values()):
        raise ValueError("T6b prefix swap crosses distinct arms")
    v1 = q_l[x1] if s1 == "L" else q_r[x1]
    v2 = q_l[x2] if s2_ == "L" else q_r[x2]
    if s1 == "L":
        q_l[x1] = v2
    else:
        q_r[x1] = v2
    if s2_ == "L":
        q_l[x2] = v1
    else:
        q_r[x2] = v1
    return q_l, q_r


def _verify_wm_witnesses() -> None:
    """Verify all 10 fixed prefix/loop/suffix witness words of Theorem T6b."""
    ent: StateTuple = ((0,), (0,), 1, -1)
    qla, qra = _wm_fill_prefix((2, 4), (8, 6, 10), True, (("L", 0), ("L", 1)))
    qlb, qrb = _wm_fill_prefix((2, 4), (8, 6, 10), True, (("R", 0), ("L", 1)))
    verify_trans_rule(ent, tuple(qla), tuple(qra), _WM_A_ST_A, _WM_A_PRE_A)
    verify_trans_rule(ent, tuple(qlb), tuple(qrb), _WM_A_ST_B, _WM_A_PRE_B)
    verify_trans_rule(_WM_A_ST_A, (1, 2), (1, 2), _WM_A_ST_B, _WM_A_LOOP_A)
    verify_trans_rule(_WM_A_ST_B, (1, 2), (1, 2), _WM_A_ST_A, _WM_A_LOOP_B)
    verify_end_rule(_WM_A_ST_A, (1, 2, 2, 1), (1, 2), _WM_A_SUF)

    ent_b: StateTuple = ((0,), (0,), 0, -2)
    qla_b, qra_b = _wm_fill_prefix((6, 8), (10, 12, 14), False, (("R", 0), ("R", 3)))
    qlb_b, qrb_b = _wm_fill_prefix((6, 8), (10, 12, 14), False, (("R", 0), ("L", 1)))
    verify_trans_rule(ent_b, tuple(qla_b), tuple(qra_b), _WM_B_ST_A, _WM_B_PRE_A)
    verify_trans_rule(ent_b, tuple(qlb_b), tuple(qrb_b), _WM_B_ST_B, _WM_B_PRE_B)
    verify_trans_rule(_WM_B_ST_A, (1, 2), (1, 2), _WM_B_ST_B, _WM_B_LOOP_A)
    verify_trans_rule(_WM_B_ST_B, (1, 2), (1, 2), _WM_B_ST_A, _WM_B_LOOP_B)
    verify_end_rule(_WM_B_ST_A, (2, 1, 1, 1, 1), (2, 2, 1), _WM_B_SUF)


@lru_cache(maxsize=1)
def load_rules() -> StretchTable:
    """Load and independently verify all canonical rules and T6b/G9/G10 witnesses."""
    _verify_static_kcut(13, [1, 11, 12, 13], _G9_ASSIGN, 2, 10, 6, 5)
    _verify_static_kcut(12, [1, 10, 11, 12], _G10_ASSIGN, 2, 9, 7, 5)
    _verify_wm_witnesses()

    tbl = StretchTable()
    raw_t: dict[tuple[StateTuple, SymTuple, SymTuple], dict[StateTuple, str]] = {}
    text = zlib.decompress(TABLE.read_bytes()).decode("ascii")
    for line in text.splitlines():
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        kind = parts[0]
        if kind == "T":
            st = _parse_st(parts[1])
            pL = _parse_syms(parts[2])
            pR = _parse_syms(parts[3])
            nst = _parse_st(parts[4])
            path = "" if parts[5] == "." else parts[5]
            verify_trans_rule(st, pL, pR, nst, path)
            raw_t.setdefault((st, pL, pR), {})[nst] = path
            mst = tc.sym_state(st)
            raw_t.setdefault((mst, pR, pL), {})[tc.sym_state(nst)] = tc.sym_path(path)
            tbl.n_canon_trans += 1
        elif kind == "E":
            st = _parse_st(parts[1])
            pL = _parse_syms(parts[2])
            pR = _parse_syms(parts[3])
            path = "" if parts[4] == "." else parts[4]
            verify_end_rule(st, pL, pR, path)
            tbl.ends[(st, pL, pR)] = path
            tbl.ends[(tc.sym_state(st), pR, pL)] = tc.sym_path(path)
            tbl.n_canon_ends += 1
        else:
            raise ValueError(f"Unknown rule kind: {kind!r}")

    for key, nst_map in raw_t.items():
        tbl.trans[key] = tuple(sorted(nst_map.items(), key=lambda kv: (ST_RANK[kv[0]], len(kv[1]), kv[1])))
    return tbl


def _strip_trailing_zeros(q: list[int]) -> list[int]:
    end = len(q)
    for idx in range(len(q) - 1, -1, -1):
        if q[idx] != 0:
            break
        end = idx
    return q[:end]


def _zero_run_len(q: list[int], start: int, limit: int) -> int:
    cnt = 0
    stop = min(len(q), start + max(0, limit))
    for idx in range(start, stop):
        if q[idx] != 0:
            break
        cnt += 1
    return cnt


def _zero_jump_moves(
    st: StateTuple, qL: list[int], qR: list[int], iL: int, iR: int, max_skew: int
) -> list[tuple[int, int, StateTuple, str]]:
    """Closed-form algebraic transitions skipping contiguous runs of z >= 1 zeros.

    Every candidate jump length is clamped so the post-jump skew satisfies
    |niR - niL| <= max_skew, keeping per-call scan and fan-out O(max_skew) = O(1).
    """
    cL, cR, cu, cv = st[0][0], st[1][0], st[2], st[3]
    kL, kR = len(qL), len(qR)
    out: list[tuple[int, int, StateTuple, str]] = []

    if cv == 0 and cL == 0 and cR == 0 and iR < kR and qR[iR] >= 2 and iL < kL and qL[iL] == 0:
        lo = max(1, iR + 1 - iL - max_skew)
        hi_sk = iR + 1 - iL + max_skew
        if lo <= hi_sk:
            z = _zero_run_len(qL, iL, hi_sk)
            q = qR[iR]
            for jz in range(lo, min(z, hi_sk) + 1):
                need = jz - cu
                if need >= 1 and q >= need:
                    ex = q - need
                    out.append((jz, 1, ((0,), (ex % 2,), 0, -1), "RL" * (ex // 2) + "R" * need))

    if cu == 0 and cL == 0 and cR == 0 and iL < kL and qL[iL] >= 2 and iR < kR and qR[iR] == 0:
        lo = max(1, iL + 1 - iR - max_skew)
        hi_sk = iL + 1 - iR + max_skew
        if lo <= hi_sk:
            z = _zero_run_len(qR, iR, hi_sk)
            q = qL[iL]
            for jz in range(lo, min(z, hi_sk) + 1):
                need = jz - cv
                if need >= 1 and q >= need:
                    ex = q - need
                    out.append((1, jz, ((ex % 2,), (0,), -1, 0), "UD" * (ex // 2) + "U" * need))

    if cu == 0 and cv == -1 and cR == 1 and cL == 0 and iL < kL and qL[iL] == 0 and abs(iR - (iL + 1)) <= max_skew:
        out.append((1, 0, ((0,), (0,), 0, -1), "R"))
    if cv == 0 and cu == -1 and cL == 1 and cR == 0 and iR < kR and qR[iR] == 0 and abs((iR + 1) - iL) <= max_skew:
        out.append((0, 1, ((0,), (0,), -1, 0), "U"))

    if cv == 0 and cL == 0 and cR == 1 and cu in (-1, -2) and iR < kR and iL < kL and qL[iL] == 0:
        lo_z = max(1, iR - iL - max_skew)
        hi_z = iR - iL + max_skew
        if lo_z <= hi_z:
            z = _zero_run_len(qL, iL, hi_z + 1)
            need = z - cu
            q = qR[iR]
            if lo_z <= z <= hi_z and iL + z < kL and qL[iL + z] >= 1 and q >= need and (q - need) % 2 == 0:
                ex2 = qL[iL + z] - 1
                word = "RL" * ((q - need) // 2) + "R" * need + "UD" * (ex2 // 2) + "DR"
                out.append((z + 1, 1, ((ex2 % 2,), (0,), 0, -2), word))

    if cu == 0 and cR == 0 and cL == 1 and cv in (-1, -2) and iL < kL and iR < kR and qR[iR] == 0:
        lo_z = max(1, iL - iR - max_skew)
        hi_z = iL - iR + max_skew
        if lo_z <= hi_z:
            z = _zero_run_len(qR, iR, hi_z + 1)
            need = z - cv
            q = qL[iL]
            if lo_z <= z <= hi_z and iR + z < kR and qR[iR + z] >= 1 and q >= need and (q - need) % 2 == 0:
                ex2 = qR[iR + z] - 1
                word = "UD" * ((q - need) // 2) + "U" * need + "RL" * (ex2 // 2) + "LU"
                out.append((1, z + 1, ((0,), (ex2 % 2,), -2, 0), word))

    return out


def _prepare_tape(
    qL_in: list[int], qR_in: list[int], u0: int, v0: int
) -> tuple[list[int], list[int], int, int] | None:
    qL = list(qL_in)
    qR = list(qR_in)
    if (u0, v0) == (-1, 1) and qR and qR[0] == 0:
        qR = qR[1:]
        v0 = 0
    elif (u0, v0) == (1, -1) and qL and qL[0] == 0:
        qL = qL[1:]
        u0 = 0
    qL = _strip_trailing_zeros(qL)
    qR = _strip_trailing_zeros(qR)
    if not tc.par_ok_seq(qL, qR, u0, v0):
        return None
    if ((0,), (0,), u0, v0) not in ENTRY_STATES:
        return None
    return qL, qR, u0, v0


def _iter_table_moves(
    tbl: StretchTable, st: StateTuple, sL: SymTuple, sR: SymTuple, iL: int, iR: int
) -> list[tuple[int, int, StateTuple, str]]:
    rL = len(sL) - iL
    rR = len(sR) - iR
    out: list[tuple[int, int, StateTuple, str]] = []
    for du, dv in _WIN_PAIRS:
        if rL < du or rR < dv:
            continue
        entries = tbl.trans.get((st, sL[iL : iL + du], sR[iR : iR + dv]))
        if entries is not None:
            for nst, path in entries:
                out.append((du, dv, nst, path))
    return out


def _expand_step(
    st: StateTuple,
    sL: SymTuple,
    sR: SymTuple,
    qL: list[int],
    qR: list[int],
    iL: int,
    iR: int,
    du: int,
    dv: int,
    path: str,
) -> str:
    cL, cR, cu, cv = st
    return tc.expand_wiggles(
        [cL[0], *sL[iL : iL + du]],
        [cR[0], *sR[iR : iR + dv]],
        [cL[0], *qL[iL : iL + du]],
        [cR[0], *qR[iR : iR + dv]],
        cu + 1,
        cv + 1,
        path,
        du + 1,
        dv + 1,
    )


def solve_stage3_dfa(
    qL_in: list[int],
    qR_in: list[int],
    u0: int,
    v0: int,
    tbl: StretchTable,
    *,
    skew_cap: int = 2,
    clean_first: bool = False,
) -> str | None:
    """Pure single-state O(n) greedy DFA with 2-step bounded lookahead (zero DP)."""
    prep = _prepare_tape(qL_in, qR_in, u0, v0)
    if prep is None:
        return None
    qL, qR, cu0, cv0 = prep
    kL, kR = len(qL), len(qR)
    if kL == 0 and kR == 0:
        return ""
    sL = tuple(sym_val(x) for x in qL)
    sR = tuple(sym_val(y) for y in qR)
    trans = tbl.trans
    ends = tbl.ends

    def _is_end(st: StateTuple, iL: int, iR: int) -> bool:
        rL = kL - iL
        rR = kR - iR
        if rL <= 3 and rR <= 3 and rL + rR <= 6:
            return (st, sL[iL:], sR[iR:]) in ends
        return False

    dfa_jump_skew = max(6, skew_cap + 4)

    def _alive1(st: StateTuple, iL: int, iR: int) -> bool:
        if _is_end(st, iL, iR):
            return True
        if _zero_jump_moves(st, qL, qR, iL, iR, dfa_jump_skew):
            return True
        rL = kL - iL
        rR = kR - iR
        for du, dv in _WIN_PAIRS:
            if rL >= du and rR >= dv and (st, sL[iL : iL + du], sR[iR : iR + dv]) in trans:
                return True
        return False

    def _alive2(st: StateTuple, iL: int, iR: int) -> bool:
        if _is_end(st, iL, iR):
            return True
        for du, dv, nst, _ in _zero_jump_moves(st, qL, qR, iL, iR, dfa_jump_skew):
            if _alive1(nst, iL + du, iR + dv):
                return True
        for du, dv, nst, _ in _iter_table_moves(tbl, st, sL, sR, iL, iR):
            if _alive1(nst, iL + du, iR + dv):
                return True
        return False

    st: StateTuple = ((0,), (0,), cu0, cv0)
    iL = 0
    iR = 0
    out: list[str] = []
    for _ in range(kL + kR + 2):
        rL = kL - iL
        rR = kR - iR
        if rL <= 3 and rR <= 3 and rL + rR <= 6:
            ep = ends.get((st, sL[iL:], sR[iR:]))
            if ep is not None:
                out.append(_expand_step(st, sL, sR, qL, qR, iL, iR, rL, rR, ep))
                return "".join(out)
        best_sc = None
        best_mv: tuple[int, int, StateTuple, str, bool] | None = None
        for du, dv, nst, ew in _zero_jump_moves(st, qL, qR, iL, iR, dfa_jump_skew):
            niL, niR = iL + du, iR + dv
            ndiff = abs((kR - niR) - (kL - niL))
            a2 = 0 if _alive2(nst, niL, niR) else 1
            a1 = 0 if (a2 == 0 or _alive1(nst, niL, niR)) else 1
            pri = ST_RANK[nst] if clean_first else (1 if ndiff > skew_cap else 0)
            sc = (a1, a2, pri, ndiff, ST_RANK[nst], -(du + dv), len(ew), ew)
            if best_sc is None or sc < best_sc:
                best_sc = sc
                best_mv = (du, dv, nst, ew, True)
        for du, dv, nst, path in _iter_table_moves(tbl, st, sL, sR, iL, iR):
            niL, niR = iL + du, iR + dv
            ndiff = abs((kR - niR) - (kL - niL))
            a2 = 0 if _alive2(nst, niL, niR) else 1
            a1 = 0 if (a2 == 0 or _alive1(nst, niL, niR)) else 1
            pri = ST_RANK[nst] if clean_first else (1 if ndiff > skew_cap else 0)
            sc = (a1, a2, pri, ndiff, ST_RANK[nst], -(du + dv), len(path), path)
            if best_sc is None or sc < best_sc:
                best_sc = sc
                best_mv = (du, dv, nst, path, False)
        if best_mv is None:
            return None
        du, dv, nst, word, is_raw = best_mv
        if is_raw:
            out.append(word)
        else:
            out.append(_expand_step(st, sL, sR, qL, qR, iL, iR, du, dv, word))
        st = nst
        iL += du
        iR += dv
    return None


def solve_stage3_transducer(
    qL_in: list[int],
    qR_in: list[int],
    u0: int,
    v0: int,
    tbl: StretchTable,
    *,
    max_skew: int = 6,
) -> str | None:
    """O(n) bounded-skew 14-state forward transducer scan (zero backtracking/while)."""
    prep = _prepare_tape(qL_in, qR_in, u0, v0)
    if prep is None:
        return None
    qL, qR, cu0, cv0 = prep
    kL, kR = len(qL), len(qR)
    if kL == 0 and kR == 0:
        return ""
    sL = tuple(sym_val(x) for x in qL)
    sR = tuple(sym_val(y) for y in qR)
    ends = tbl.ends

    # Layer s = iL + iR strictly increases because every transition has du + dv >= 1.
    layers: list[dict[tuple[int, StateTuple], tuple[int, int, StateTuple, int, int, str, bool] | None]] = [
        {} for _ in range(kL + kR + 1)
    ]
    layers[0][(0, ((0,), (0,), cu0, cv0))] = None
    goal: tuple[int, int, StateTuple, str] | None = None

    for s in range(kL + kR + 1):
        cur = layers[s]
        if not cur:
            continue
        for iL, st in sorted(cur.keys()):
            iR = s - iL
            rL = kL - iL
            rR = kR - iR
            if rL <= 3 and rR <= 3 and rL + rR <= 6:
                ep = ends.get((st, sL[iL:], sR[iR:]))
                if ep is not None:
                    goal = (s, iL, st, ep)
                    break
            for du, dv, nst, ew in _zero_jump_moves(st, qL, qR, iL, iR, max_skew):
                niL, niR = iL + du, iR + dv
                if abs(niR - niL) > max_skew:
                    continue
                nxt_layer = layers[niL + niR]
                if (niL, nst) not in nxt_layer:
                    nxt_layer[(niL, nst)] = (s, iL, st, du, dv, ew, True)
            for du, dv, nst, path in _iter_table_moves(tbl, st, sL, sR, iL, iR):
                niL, niR = iL + du, iR + dv
                if abs(niR - niL) > max_skew:
                    continue
                nxt_layer = layers[niL + niR]
                if (niL, nst) not in nxt_layer:
                    nxt_layer[(niL, nst)] = (s, iL, st, du, dv, path, False)
        if goal is not None:
            break

    if goal is None:
        return None
    gs, giL, gst, ep = goal
    giR = gs - giL
    segs: list[str] = [_expand_step(gst, sL, sR, qL, qR, giL, giR, kL - giL, kR - giR, ep)]
    cs, ciL, cst = gs, giL, gst
    for _ in range(kL + kR + 2):
        rec = layers[cs][(ciL, cst)]
        if rec is None:
            break
        ps, piL, pst, du, dv, word, is_raw = rec
        if is_raw:
            segs.append(word)
        else:
            segs.append(_expand_step(pst, sL, sR, qL, qR, piL, ps - piL, du, dv, word))
        cs, ciL, cst = ps, piL, pst
    segs.reverse()
    return "".join(segs)


def build_stage2_g8_all_odd_r1(arm_ids: list[int], arm_ds: dict[int, int], s_pairs: int = 0) -> dict | None:
    """Even D >= 4, all d_i odd, at least four d_i >= 3; consumes 1 center leaf at m - p."""
    D = len(arm_ids)
    if D < 4 or D % 2 != 0:
        return None
    if any(arm_ds[a] % 2 == 0 for a in arm_ids):
        return None
    big = [a for a in arm_ids if arm_ds[a] >= 3]
    if len(big) < 4:
        return None
    p = D // 2
    M = sum(arm_ds[a] for a in arm_ids)
    m = (D + 1) + 2 * s_pairs + M
    a2, b2 = p + 1, m - p - 1
    a2_bag, b2_bag = p + s_pairs + 1, m - p - s_pairs - 1
    shL = list(range(p + 1, p + s_pairs + 1))
    shR = list(range(m - p - 1, m - p - s_pairs - 1, -1))
    term = big[:4]
    term_set = set(term)
    rest = [a for a in arm_ids if a not in term_set]
    qLa = rest[: p - 2] + term[:2]
    qRa = rest[p - 2 :] + term[2:4]
    l1_label: dict[int, int] = {}
    arm_at_L: dict[int, int] = {}
    arm_at_R: dict[int, int] = {}
    for i, a in enumerate(qLa):
        l1_label[a] = i + 1
        arm_at_L[i] = a
    for j, a in enumerate(qRa):
        l1_label[a] = m - j
        arm_at_R[j] = a
    moves: list[str] = []
    for k in range(p - 2):
        moves.append("RL" * ((arm_ds[qRa[k]] - 1) // 2) + "R")
        moves.append("UD" * ((arm_ds[qLa[k]] - 1) // 2) + "U")
    moves.append(
        tc.expand_wiggles_s2(
            [3, 3],
            [3, 3],
            [arm_ds[term[0]], arm_ds[term[1]]],
            [arm_ds[term[2]], arm_ds[term[3]]],
            -1,
            0,
            "RUDRLURRLUUU",
        )
    )
    A, B = a2_bag, b2_bag
    u, v = -1, 0
    d_lo = A - (u + 1)
    l2_labels: dict[int, list[int]] = {a: [] for a in arm_ids}
    for ch in "".join(moves):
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
        else:
            l2_labels[arm_at_R[v]].append(B)
            B -= 1
            d_lo += 1
            u -= 1
    if A != B + 1:
        return None
    return {
        "m": m,
        "D": D,
        "M": M,
        "s_pairs": s_pairs,
        "l1_label": l1_label,
        "l2_labels": {a: sorted(xs) for a, xs in l2_labels.items()},
        "shallow_L": shL,
        "shallow_R": shR,
        "center_leaf_lbl": m - p,
        "a2_bag": a2_bag,
        "b2_bag": b2_bag,
        "a2": a2,
        "b2": b2,
        "g0": A,
        "k": d_lo,
        "u0": u + 1,
        "v0": m - v,
        "gadget": "G8_all_odd_r1",
    }


def build_stage2_g9_2223(arm_ids: list[int], arm_ds: dict[int, int], rot: int = 0) -> dict | None:
    """Exact non-2-cursor c=0 k-cut skeleton for D=4, ds=[2, 2, 2, 3]."""
    if len(arm_ids) != 4:
        return None
    by_d = sorted(arm_ids, key=lambda a: (arm_ds[a], a))
    if [arm_ds[a] for a in by_d] != [2, 2, 2, 3]:
        return None
    a2s = by_d[:3]
    shift = rot % 3
    a2s = a2s[shift:] + a2s[:shift]
    a3 = by_d[3]
    l1_label = {a2s[0]: 1, a2s[1]: 11, a3: 12, a2s[2]: 13}
    lbl_to_arm = {v: k for k, v in l1_label.items()}
    l2_labels: dict[int, list[int]] = {a: [] for a in arm_ids}
    for x, l1v in _G9_ASSIGN.items():
        l2_labels[lbl_to_arm[l1v]].append(x)
    return {
        "m": 13,
        "D": 4,
        "M": 9,
        "s_pairs": 0,
        "l1_label": l1_label,
        "l2_labels": {a: sorted(xs) for a, xs in l2_labels.items()},
        "shallow_L": [],
        "shallow_R": [],
        "a2_bag": 2,
        "b2_bag": 10,
        "a2": 2,
        "b2": 10,
        "g0": 6,
        "k": 5,
        "u0": 1,
        "v0": 10,
        "gadget": "G9_D4_2223",
    }


def build_stage2_g10_2222(arm_ids: list[int], arm_ds: dict[int, int], rot: int = 0) -> dict | None:
    """Exact non-2-cursor c=0 k-cut skeleton for D=4, ds=[2, 2, 2, 2]."""
    if len(arm_ids) != 4:
        return None
    by_d = sorted(arm_ids, key=lambda a: (arm_ds[a], a))
    if [arm_ds[a] for a in by_d] != [2, 2, 2, 2]:
        return None
    shift = rot % 4
    by_d = by_d[shift:] + by_d[:shift]
    l1_label = {by_d[0]: 1, by_d[1]: 10, by_d[2]: 11, by_d[3]: 12}
    lbl_to_arm = {v: k for k, v in l1_label.items()}
    l2_labels: dict[int, list[int]] = {a: [] for a in arm_ids}
    for x, l1v in _G10_ASSIGN.items():
        l2_labels[lbl_to_arm[l1v]].append(x)
    return {
        "m": 12,
        "D": 4,
        "M": 8,
        "s_pairs": 0,
        "l1_label": l1_label,
        "l2_labels": {a: sorted(xs) for a, xs in l2_labels.items()},
        "shallow_L": [],
        "shallow_R": [],
        "a2_bag": 2,
        "b2_bag": 9,
        "a2": 2,
        "b2": 9,
        "g0": 7,
        "k": 5,
        "u0": 2,
        "v0": 11,
        "gadget": "G10_D4_2222",
    }


def _spread_assign(vals: list[int], hi_first: bool) -> list[int]:
    sa = sorted(vals, reverse=hi_first)
    n = len(sa)
    out = [0] * n
    half = (n + 1) // 2
    out[0::2] = sa[:half]
    out[1::2] = sa[half:]
    return out


def _apply_entry_guard_and_parity(
    dp: list[tuple[int, ...]],
    s2: dict,
    qbx: dict[int, int],
    sh_labels: list[int],
    flip_front: bool,
    prefer_zero_entry: bool,
) -> dict[int, int] | None:
    a2, b2, g0 = s2["a2"], s2["b2"], s2["g0"]
    cu, cv = s2["u0"] - a2, b2 - s2["v0"]
    arm_ids = list(range(len(dp)))

    def _dist_out(z: int) -> int:
        return (z - a2) if z < g0 else (b2 - z)

    def _ensure_ge2(lbl: int) -> None:
        if qbx[lbl] >= 2:
            return
        if lbl in sh_labels:
            for z in sh_labels:
                if qbx[z] >= 2:
                    qbx[lbl], qbx[z] = qbx[z], qbx[lbl]
                    return
            return
        for a in arm_ids:
            xs = s2["l2_labels"][a]
            if lbl not in xs:
                continue
            for x in xs:
                if qbx[x] >= 2:
                    qbx[lbl], qbx[x] = qbx[x], qbx[lbl]
                    return
            for b in arm_ids:
                if b != a and len(s2["l2_labels"][b]) == len(xs):
                    xsb = s2["l2_labels"][b]
                    if any(qbx[x] >= 2 for x in xsb):
                        va = [qbx[x] for x in xs]
                        vb = [qbx[x] for x in xsb]
                        for x, v in zip(xs, vb):
                            qbx[x] = v
                        for x, v in zip(xsb, va):
                            qbx[x] = v
                        for x in xs:
                            if qbx[x] >= 2:
                                qbx[lbl], qbx[x] = qbx[x], qbx[lbl]
                                return
            return

    def _ensure_ge1(lbl: int) -> None:
        if qbx[lbl] >= 1:
            return
        for a in arm_ids:
            xs = s2["l2_labels"][a]
            if lbl in xs:
                for x in xs:
                    if qbx[x] >= 1:
                        qbx[lbl], qbx[x] = qbx[x], qbx[lbl]
                        return
                return

    def _try_put_zero(lbl: int) -> None:
        if qbx[lbl] == 0:
            return
        for a in arm_ids:
            xs = s2["l2_labels"][a]
            if lbl in xs:
                for x in reversed(xs):
                    if qbx[x] == 0:
                        qbx[lbl], qbx[x] = qbx[x], qbx[lbl]
                        return
                return

    locked: set[int] = set()
    if (cu, cv) == (0, -2) and a2 < g0:
        _ensure_ge2(a2)
        locked.add(a2)
    elif (cu, cv) == (-2, 0) and g0 <= b2:
        _ensure_ge2(b2)
        locked.add(b2)
    elif (cu, cv) == (-1, 0) and g0 <= b2:
        _ensure_ge1(b2)
        locked.add(b2)
    elif (cu, cv) == (0, -1) and a2 < g0:
        _ensure_ge1(a2)
        locked.add(a2)
    elif (cu, cv) == (-1, 1) and g0 <= b2:
        if prefer_zero_entry:
            _try_put_zero(b2)
        if qbx[b2] != 0 and b2 - 1 >= g0:
            _ensure_ge2(b2 - 1)
            locked.add(b2 - 1)
        elif qbx[b2] == 0 and b2 - 1 >= g0:
            _ensure_ge1(b2 - 1)
            locked.add(b2 - 1)
        locked.add(b2)
    elif (cu, cv) == (1, -1) and a2 < g0:
        if prefer_zero_entry:
            _try_put_zero(a2)
        if qbx[a2] != 0 and a2 + 1 < g0:
            _ensure_ge2(a2 + 1)
            locked.add(a2 + 1)
        elif qbx[a2] == 0 and a2 + 1 < g0:
            _ensure_ge1(a2 + 1)
            locked.add(a2 + 1)
        locked.add(a2)

    qL = [qbx[x] for x in range(a2, g0)]
    qR = [qbx[y] for y in range(b2, g0 - 1, -1)]
    if tc.par_ok_seq(qL, qR, cu, cv):
        return qbx

    # Single deterministic parity-fixing swap using O(1) mod-2 delta check on at most
    # 8 bucket representatives (side, idx % 2, q % 2) per arm (stops at FIRST valid swap).
    base_opp = (sum(qL) + sum(qR) - cu - cv + 1) & 1

    def _first_flip_swap(xs_ord: list[int], allow_lock: bool) -> tuple[int, int] | None:
        reps: list[tuple[int, bool, int, int]] = []
        seen_b: set[tuple[bool, int, int]] = set()
        for x in xs_ord:
            if not allow_lock and x in locked:
                continue
            sd = x < g0
            idx_p = ((x - a2) if sd else (b2 - x)) & 1
            qp = qbx[x] & 1
            bk = (sd, idx_p, qp)
            if bk not in seen_b:
                seen_b.add(bk)
                reps.append((x, sd, idx_p, qp))
                if len(reps) == 8:
                    break
        for i in range(len(reps)):
            x1, s1, i1, p1 = reps[i]
            for j in range(i + 1, len(reps)):
                x2, s2_, i2, p2 = reps[j]
                if p1 == p2:
                    continue
                flips = ((i1 ^ i2) == 1) if s1 == s2_ else (((i1 + i2 + base_opp) & 1) == 1)
                if flips:
                    return (x1, x2)
        return None

    a_iter = arm_ids if flip_front else list(reversed(arm_ids))
    for allow_lock in (False, True):
        for a in a_iter:
            xs = sorted(s2["l2_labels"][a], key=_dist_out, reverse=not flip_front)
            hit = _first_flip_swap(xs, allow_lock)
            if hit is not None:
                x1, x2 = hit
                qbx[x1], qbx[x2] = qbx[x2], qbx[x1]
                return qbx
        hit = _first_flip_swap(sh_labels, allow_lock)
        if hit is not None:
            x1, x2 = hit
            qbx[x1], qbx[x2] = qbx[x2], qbx[x1]
            return qbx
    return None


def _assign_qbx_mode(
    dp: list[tuple[int, ...]],
    s2: dict,
    sh_c: list[int],
    mode: str,
    flip_front: bool,
    prefer_zero_entry: bool,
) -> dict[int, int] | None:
    a2, b2, g0 = s2["a2"], s2["b2"], s2["g0"]
    sh_labels = sorted(
        list(s2["shallow_L"]) + list(s2["shallow_R"]),
        key=lambda z: (z - a2) if z < g0 else (b2 - z),
    )
    qbx: dict[int, int] = {z: t for z, t in zip(sh_labels, sorted(sh_c, reverse=True))}
    for i, vals_t in enumerate(dp):
        xs_all = s2["l2_labels"][i]
        xsL = sorted(x for x in xs_all if x < g0)
        xsR = sorted((x for x in xs_all if x >= g0), reverse=True)
        vals = list(vals_t)
        sd = sorted(vals, reverse=True)
        if mode in ("side_spread_hi", "side_spread_lo", "stagger_hl", "stagger_lh", "side_desc", "side_asc"):
            src = sorted(vals) if mode == "side_asc" else sd
            vL: list[int] = []
            vR: list[int] = []
            for idx, v in enumerate(src):
                if len(vL) < len(xsL) and (len(vR) >= len(xsR) or idx % 2 == 0):
                    vL.append(v)
                else:
                    vR.append(v)
            if mode == "side_spread_hi":
                vL, vR = _spread_assign(vL, True), _spread_assign(vR, True)
            elif mode == "side_spread_lo":
                vL, vR = _spread_assign(vL, False), _spread_assign(vR, False)
            elif mode == "stagger_hl":
                vL, vR = _spread_assign(vL, True), _spread_assign(vR, False)
            elif mode == "stagger_lh":
                vL, vR = _spread_assign(vL, False), _spread_assign(vR, True)
            for x, s in zip(xsL, vL):
                qbx[x] = s
            for x, s in zip(xsR, vR):
                qbx[x] = s
        elif mode in ("zeros_one_side", "zeros_all_L", "zeros_all_R"):
            zs = [0] * vals.count(0)
            pos = [v for v in sd if v > 0]
            vL = []
            vR = []
            put_L = (i % 2 == 0) if mode == "zeros_one_side" else (mode == "zeros_all_L")
            for v in zs:
                if (put_L and len(vL) < len(xsL)) or len(vR) >= len(xsR):
                    vL.append(v)
                else:
                    vR.append(v)
            for v in pos:
                if (put_L and len(vR) < len(xsR)) or len(vL) >= len(xsL):
                    vR.append(v)
                else:
                    vL.append(v)
            for x, s in zip(xsL, _spread_assign(vL, True)):
                qbx[x] = s
            for x, s in zip(xsR, _spread_assign(vR, True)):
                qbx[x] = s
        else:
            xs = sorted(xs_all, key=lambda z: (z - a2) if z < g0 else (b2 - z))
            for x, s in zip(xs, sd if "desc" in mode else sorted(vals)):
                qbx[x] = s
    return _apply_entry_guard_and_parity(dp, s2, qbx, sh_labels, flip_front, prefer_zero_entry)


def _assign_zero_align(
    dp: list[tuple[int, ...]],
    s2: dict,
    sh_c: list[int],
    flip_front: bool,
    z_side_pref: int,
) -> dict[int, int] | None:
    """Single-pass deterministic assignment placing 0s opposite >=2 and apart."""
    a2, b2, g0 = s2["a2"], s2["b2"], s2["g0"]
    nL = g0 - a2
    nR = b2 - g0 + 1
    qL_arr: list[int | None] = [None] * nL
    qR_arr: list[int | None] = [None] * nR
    sh_labels = sorted(
        list(s2["shallow_L"]) + list(s2["shallow_R"]),
        key=lambda z: (z - a2) if z < g0 else (b2 - z),
    )
    qbx: dict[int, int] = {}

    def _set(x: int, v: int) -> None:
        qbx[x] = v
        if x < g0:
            qL_arr[x - a2] = v
        else:
            qR_arr[b2 - x] = v

    def _opp_val(x: int) -> int | None:
        if x < g0:
            idx = x - a2
            return qR_arr[idx] if idx < nR else None
        idx = b2 - x
        return qL_arr[idx] if idx < nL else None

    def _adj_zeros(x: int) -> int:
        cnt = 0
        if x < g0:
            idx = x - a2
            if idx > 0 and qL_arr[idx - 1] == 0:
                cnt += 1
            if idx + 1 < nL and qL_arr[idx + 1] == 0:
                cnt += 1
        else:
            idx = b2 - x
            if idx > 0 and qR_arr[idx - 1] == 0:
                cnt += 1
            if idx + 1 < nR and qR_arr[idx + 1] == 0:
                cnt += 1
        return cnt

    def _opp_near_low(x: int) -> int:
        if x < g0:
            idx = x - a2
            vals = [qR_arr[t] for t in range(max(0, idx - 1), min(nR, idx + 2)) if qR_arr[t] is not None]
        else:
            idx = b2 - x
            vals = [qL_arr[t] for t in range(max(0, idx - 1), min(nL, idx + 2)) if qL_arr[t] is not None]
        return sum(2 if v == 0 else (1 if v == 1 else 0) for v in vals)

    def _dist_out(x: int) -> int:
        return (x - a2) if x < g0 else (b2 - x)

    for z, t in zip(sh_labels, sorted(sh_c, reverse=True)):
        _set(z, t)

    arm_order = sorted(range(len(dp)), key=lambda i: (-dp[i].count(0), -len(dp[i]), i))
    for i in arm_order:
        avail = list(s2["l2_labels"][i])
        zs = dp[i].count(0)
        pos = sorted((v for v in dp[i] if v > 0), reverse=True)
        for _ in range(zs):
            best_x = min(
                avail,
                key=lambda x: (
                    1 if _dist_out(x) == 0 else 0,
                    _adj_zeros(x),
                    _opp_near_low(x),
                    0 if ((ov := _opp_val(x)) is not None and ov >= 3) else (1 if (ov is not None and ov >= 2) else 2),
                    (0 if x < g0 else 1) if z_side_pref == 1 else ((0 if x >= g0 else 1) if z_side_pref == 2 else 0),
                    -_dist_out(x),
                    x,
                ),
            )
            _set(best_x, 0)
            avail.remove(best_x)
        for v in pos:
            if v >= 2:
                best_x = min(avail, key=lambda x: (-_opp_near_low(x), -_adj_zeros(x), _dist_out(x), x))
            else:
                best_x = min(avail, key=lambda x: (_opp_near_low(x), _adj_zeros(x), _dist_out(x), x))
            _set(best_x, v)
            avail.remove(best_x)
    return _apply_entry_guard_and_parity(dp, s2, qbx, sh_labels, flip_front, True)


def _assign_global_alt(
    dp: list[tuple[int, ...]],
    s2: dict,
    sh_c: list[int],
    p_l: int,
    p_r: int,
    flip_front: bool,
) -> dict[int, int] | None:
    """O(M log M) placement targeting global tape-index parity (p_l on L, p_r on R)."""
    a2, b2, g0 = s2["a2"], s2["b2"], s2["g0"]
    sh_labels = sorted(
        list(s2["shallow_L"]) + list(s2["shallow_R"]),
        key=lambda z: (z - a2) if z < g0 else (b2 - z),
    )
    qbx: dict[int, int] = {z: t for z, t in zip(sh_labels, sorted(sh_c, reverse=True))}
    for i, vals in enumerate(dp):
        wh: list[int] = []
        wl: list[int] = []
        for x in s2["l2_labels"][i]:
            idx = (x - a2) if x < g0 else (b2 - x)
            tgt = p_l if x < g0 else p_r
            if (idx & 1) == tgt:
                wh.append(x)
            else:
                wl.append(x)
        hi = sorted((v for v in vals if v >= 2), reverse=True)
        lo = sorted((v for v in vals if v <= 1), reverse=True)
        nh = min(len(wh), len(hi))
        nl = min(len(wl), len(lo))
        for k in range(nh):
            qbx[wh[k]] = hi[k]
        for k in range(nl):
            qbx[wl[k]] = lo[k]
        for x, v in zip(wh[nh:] + wl[nl:], hi[nh:] + lo[nl:]):
            qbx[x] = v
    return _apply_entry_guard_and_parity(dp, s2, qbx, sh_labels, flip_front, True)


def _assign_global_1_align(
    dp: list[tuple[int, ...]],
    s2: dict,
    sh_c: list[int],
    outer_ones: bool,
    flip_front: bool,
) -> dict[int, int] | None:
    """O(M log M) deterministic placement aligning 1s opposite 1s and 0s opposite >=2."""
    a2, b2, g0 = s2["a2"], s2["b2"], s2["g0"]
    n_l = g0 - a2
    n_r = b2 - g0 + 1
    q_la: list[int | None] = [None] * n_l
    q_ra: list[int | None] = [None] * n_r
    sh_labels = sorted(
        list(s2["shallow_L"]) + list(s2["shallow_R"]),
        key=lambda z: (z - a2) if z < g0 else (b2 - z),
    )
    qbx: dict[int, int] = {}

    def _set(x: int, v: int) -> None:
        qbx[x] = v
        if x < g0:
            q_la[x - a2] = v
        else:
            q_ra[b2 - x] = v

    def _dist(x: int) -> int:
        return (x - a2) if x < g0 else (b2 - x)

    def _opp(x: int) -> int | None:
        if x < g0:
            idx = x - a2
            return q_ra[idx] if idx < n_r else None
        idx = b2 - x
        return q_la[idx] if idx < n_l else None

    for z, t in zip(sh_labels, sorted(sh_c, reverse=not outer_ones)):
        _set(z, t)

    for i, vals in enumerate(dp):
        xs = s2["l2_labels"][i]
        n0 = vals.count(0)
        n1 = vals.count(1)
        ge2 = sorted((v for v in vals if v >= 2), reverse=True)

        # Stage 1: place 0s preferring opp >= 2, innermost first (placing 0 never creates opp >= 2).
        z_hi = sorted((x for x in xs if (ov := _opp(x)) is not None and ov >= 2), key=lambda x: (-_dist(x), x))
        z_lo = sorted((x for x in xs if (ov := _opp(x)) is None or ov < 2), key=lambda x: (-_dist(x), x))
        z_ord = z_hi + z_lo
        for x in z_ord[:n0]:
            _set(x, 0)
        rem1 = z_ord[n0:]

        # Stage 2: place 1s preferring opp == 1, then None/>=2, then 0.
        # Unpaired same-dist partners in o_mid share the same key (kdist, x) consecutively, so
        # picking the first immediately makes its partner the sole promoted opp == 1 slot next.
        b_o0 = sorted((x for x in rem1 if _opp(x) == 1), key=lambda x: (_dist(x) if outer_ones else -_dist(x), x))
        b_o1 = sorted(
            (x for x in rem1 if (ov := _opp(x)) is None or ov >= 2),
            key=lambda x: (_dist(x) if outer_ones else -_dist(x), x),
        )
        b_o2 = sorted((x for x in rem1 if _opp(x) == 0), key=lambda x: (_dist(x) if outer_ones else -_dist(x), x))
        o_ord = b_o0 + b_o1 + b_o2
        for x in o_ord[:n1]:
            _set(x, 1)
        rem2 = o_ord[n1:]

        # Stage 3: place >=2 descending, preferring opp == 0, then opp >= 2, then None/1.
        b_g0 = sorted((x for x in rem2 if _opp(x) == 0), key=lambda x: (_dist(x) if outer_ones else -_dist(x), x))
        b_g1 = sorted(
            (x for x in rem2 if (ov := _opp(x)) is not None and ov >= 2),
            key=lambda x: (_dist(x) if outer_ones else -_dist(x), x),
        )
        b_g2 = sorted(
            (x for x in rem2 if (ov := _opp(x)) is None or ov == 1),
            key=lambda x: (_dist(x) if outer_ones else -_dist(x), x),
        )
        for x, v in zip(b_g0 + b_g1 + b_g2, ge2):
            _set(x, v)

    return _apply_entry_guard_and_parity(dp, s2, qbx, sh_labels, flip_front, True)


def _try_wm_closed_form(tk: CanonKey) -> Plan | None:
    """Theorem T6b: exact closed-form O(n) constructor for generalized W_m (all even m >= 8).

    Covers every diameter-6 tree consisting of:
      - one arm (1, 1),
      - m - 1 balanced-1 even-degree arms (each with d_i/2 ones and d_i/2 even >= 2),
        containing anchor degrees {2, 4, 6, 8, 10} (Case A) or {2, 4, 6, 8, 10, 12, 14}
        (Case B), with the remaining arms forming 2q pairs (e1, e2) satisfying
        e1 % 4 == 0 and e2 % 4 == 2 (q >= 1 for Case A; q >= 0 for Case B),
      - arbitrary r >= 0 center leaves and k in {0, 1} shallow star B_{t_0}.
    """
    r, bs = tk
    deep = [tuple(sorted(b)) for b in bs if any(x > 0 for x in b)]
    sh_raw = sorted(len(b) for b in bs if not any(x > 0 for x in b))
    if len(sh_raw) > 1 or any(t == 0 for t in sh_raw):
        return None
    if len(deep) < 8 or len(deep) % 2 != 0:
        return None

    arm_11: tuple[int, ...] | None = None
    bal_by_d: dict[int, list[tuple[int, ...]]] = {}
    for b in deep:
        if arm_11 is None and b == (1, 1):
            arm_11 = b
            continue
        d = len(b)
        if d % 2 != 0:
            return None
        n1 = b.count(1)
        if n1 != d // 2 or any(x != 1 and (x < 2 or x % 2 != 0) for x in b):
            return None
        bal_by_d.setdefault(d, []).append(b)
    if arm_11 is None:
        return None

    wrap_t: int | None = sh_raw[0] if sh_raw else None

    for case in ("A", "B"):
        req = (2, 4, 6, 8, 10) if case == "A" else (2, 4, 6, 8, 10, 12, 14)
        if any(len(bal_by_d.get(d, ())) < 1 for d in req):
            continue
        pools = {d: list(vs) for d, vs in bal_by_d.items()}
        picked = {d: pools[d].pop(0) for d in req}
        rem_0: list[tuple[int, ...]] = []
        rem_2: list[tuple[int, ...]] = []
        for d in sorted(pools):
            if d % 4 == 0:
                rem_0.extend(pools[d])
            else:
                rem_2.extend(pools[d])
        n_pairs = len(rem_0)
        if len(rem_2) != n_pairs or n_pairs % 2 != 0:
            continue
        if case == "A" and n_pairs < 2:
            continue

        if case == "A":
            pre_l_arms = [arm_11, picked[4]]
            pre_r_arms = [picked[8], picked[6], picked[10]]
            pre_l_d, pre_r_d = (2, 4), (8, 6, 10)
            n_pre = 15
        else:
            pre_l_arms = [picked[6], picked[8]]
            pre_r_arms = [picked[10], picked[12], picked[14]]
            pre_l_d, pre_r_d = (6, 8), (10, 12, 14)
            n_pre = 25

        s2_moves = [tc.expand_wiggles_s2([2, 2], [2, 2, 2], list(pre_l_d), list(pre_r_d), -1, 1, "RDRLURURLU")]
        l_arms = list(pre_l_arms)
        r_arms = list(pre_r_arms)
        sum_pairs = 0
        side = "R"
        for k in range(n_pairs):
            a1, a2_arm = rem_0[k], rem_2[k]
            e1, e2 = len(a1), len(a2_arm)
            sum_pairs += e1 + e2
            if side == "R":
                r_arms.append(a1)
                l_arms.append(a2_arm)
                s2_moves.append("R" + "UD" * (e2 // 2) + "RL" * ((e1 - 2) // 2) + "R")
                side = "L"
            else:
                l_arms.append(a1)
                r_arms.append(a2_arm)
                s2_moves.append("U" + "RL" * (e2 // 2) + "UD" * ((e1 - 2) // 2) + "U")
                side = "R"

        if case == "A":
            r_arms.append(picked[2])
            s2_moves.append("RR")
        else:
            l_arms.append(picked[4])
            r_arms.extend([picked[2], arm_11])
            s2_moves.append(tc.expand_wiggles_s2([2], [2, 2], [4], [2, 2], -1, 0, "RURLDR"))

        all_arms = l_arms + r_arms
        deg_cnt = len(all_arms)
        total_m = sum(len(a) for a in all_arms)
        p_half = deg_cnt // 2
        mm = deg_cnt + total_m
        a2, b2 = p_half, mm - p_half - 1
        l1_label: dict[int, int] = {}
        at_l: dict[int, int] = {}
        at_r: dict[int, int] = {}
        for i in range(len(l_arms)):
            l1_label[i] = i + 1
            at_l[i] = i
        for j in range(len(r_arms)):
            aid = len(l_arms) + j
            l1_label[aid] = mm - j
            at_r[j] = aid

        cur_a, cur_b = a2, b2
        u, v = -1, 1
        d_lo = cur_a - (u + 1)
        l2_labels: dict[int, list[int]] = {i: [] for i in range(deg_cnt)}
        for ch in "".join(s2_moves):
            if ch == "U":
                l2_labels[at_l[u]].append(cur_b)
                cur_b -= 1
                v += 1
            elif ch == "D":
                l2_labels[at_l[u]].append(cur_a)
                cur_a += 1
                d_lo += 1
                v -= 1
            elif ch == "R":
                l2_labels[at_r[v]].append(cur_a)
                cur_a += 1
                u += 1
            else:
                l2_labels[at_r[v]].append(cur_b)
                cur_b -= 1
                d_lo += 1
                u -= 1
        if cur_a != cur_b + 1:
            continue
        g0 = cur_a
        n_mid_half = sum_pairs // 2
        c_blocks = n_mid_half // 2
        rem_blocks = (c_blocks - 1) if case == "A" else c_blocks
        use_b = (rem_blocks & 1) == 1

        if case == "A":
            swap = (("R", 0), ("L", 1)) if use_b else (("L", 0), ("L", 1))
            qlp, qrp = _wm_fill_prefix(pre_l_d, pre_r_d, True, swap)
            w_pre = _WM_A_PRE_B if use_b else _WM_A_PRE_A
            w_mid = (
                (_WM_A_LOOP_B + (_WM_A_LOOP_A + _WM_A_LOOP_B) * ((rem_blocks - 1) // 2))
                if use_b
                else ((_WM_A_LOOP_A + _WM_A_LOOP_B) * (rem_blocks // 2))
            )
            full_w_rep = w_pre + w_mid + _WM_A_SUF
            q_rep: dict[int, int] = {}
            for i in range(n_pre):
                q_rep[a2 + i] = qlp[i]
                q_rep[b2 - i] = qrp[i]
            for k in range(n_mid_half):
                idx = n_pre + k
                val = 2 if (idx & 1) == 0 else 1
                q_rep[a2 + idx] = val
                q_rep[b2 - idx] = val
            q_rep[a2 + n_pre + n_mid_half] = 2
            q_rep[a2 + n_pre + n_mid_half + 1] = 1
        else:
            swap = (("R", 0), ("L", 1)) if use_b else (("R", 0), ("R", 3))
            qlp, qrp = _wm_fill_prefix(pre_l_d, pre_r_d, False, swap)
            w_pre = _WM_B_PRE_B if use_b else _WM_B_PRE_A
            w_mid = (
                (_WM_B_LOOP_B + (_WM_B_LOOP_A + _WM_B_LOOP_B) * ((rem_blocks - 1) // 2))
                if use_b
                else ((_WM_B_LOOP_A + _WM_B_LOOP_B) * (rem_blocks // 2))
            )
            full_w_rep = w_pre + w_mid + _WM_B_SUF
            q_rep = {}
            for i in range(n_pre):
                q_rep[a2 + i] = qlp[i]
                q_rep[b2 - i] = qrp[i]
            for k in range(n_mid_half):
                idx = n_pre + k
                val = 2 if (idx & 1) == 0 else 1
                q_rep[a2 + idx] = val
                q_rep[b2 - idx] = val
            for i, val in enumerate((2, 1, 1, 1, 1)):
                q_rep[a2 + n_pre + n_mid_half + i] = val
            for j, val in enumerate((2, 2, 1)):
                q_rep[b2 - (n_pre + n_mid_half + j)] = val

        # Lift each representative 2-slot to the arm's actual even star sizes >= 2.
        q_act: dict[int, int] = {}
        ok_lift = True
        for aid, arm in enumerate(all_arms):
            evens = sorted(x for x in arm if x >= 2)
            slots_a = sorted(l2_labels[aid])
            ptr = 0
            for x in slots_a:
                if q_rep[x] == 2:
                    if ptr >= len(evens):
                        ok_lift = False
                        break
                    q_act[x] = evens[ptr]
                    ptr += 1
                else:
                    q_act[x] = 1
            if not ok_lift or ptr != len(evens):
                ok_lift = False
                break
        if not ok_lift:
            continue

        u0 = u + 1
        v0 = mm - v
        cu0 = u0 - a2
        cv0 = b2 - v0
        exp_cur = (1, -1) if case == "A" else (0, -2)
        if (cu0, cv0) != exp_cur:
            continue
        ql_rep = [q_rep[x] for x in range(a2, g0)]
        qr_rep = [q_rep[y] for y in range(b2, g0 - 1, -1)]
        ql_act = [q_act[x] for x in range(a2, g0)]
        qr_act = [q_act[y] for y in range(b2, g0 - 1, -1)]
        full_w = tc.expand_wiggles(ql_rep, qr_rep, ql_act, qr_act, cu0, cv0, full_w_rep, len(ql_rep), len(qr_rep))
        s2_dict = {
            "m": mm,
            "D": deg_cnt,
            "M": total_m,
            "s_pairs": 0,
            "l1_label": l1_label,
            "l2_labels": {aid: sorted(xs) for aid, xs in l2_labels.items()},
            "shallow_L": [],
            "shallow_R": [],
            "a2_bag": a2,
            "b2_bag": b2,
            "a2": a2,
            "b2": b2,
            "g0": g0,
            "k": d_lo,
            "u0": u0,
            "v0": v0,
            "gadget": f"T6b_Wm_{case}",
        }
        edges, c_lbl = tc.emit_full_edges(s2_dict, q_act, full_w, r, wrap_t)
        hit = _verify_plan(f"TC_T6b_Wm_{case}", tk, edges, c_lbl)
        if hit is not None:
            return hit
    return None


def _emit_full_edges_ext(
    s2: dict, qbx: dict[int, int], path: str, r_rem: int, wrap_t: int | None
) -> tuple[list[LabeledEdge], int]:
    edges, c_lbl = tc.emit_full_edges(s2, qbx, path, r_rem, wrap_t)
    cl = s2.get("center_leaf_lbl")
    if cl is not None:
        total_l = sum(qbx.values())
        g0 = s2["g0"]
        cl_s = cl if cl < g0 else cl + total_l
        if wrap_t is not None:
            edges.append((wrap_t, cl_s + wrap_t))
        else:
            edges.append((0, cl_s))
    return edges, c_lbl


def _verify_plan(tag: str, tk: CanonKey, edges: list[LabeledEdge], _c_hint: int) -> Plan | None:
    n = kc.key_num_edges(tk)
    if len(edges) != n:
        return None
    if {abs(u - v) for u, v in edges} != set(range(1, n + 1)):
        return None
    chk = kc.adj_to_canon_d6_center(n, edges)
    if chk is None or chk[0] != tk:
        return None
    return (tag, n, chk[1], tuple(edges))


def _solve_core(tk: CanonKey, *, use_transducer: bool) -> Plan | None:
    r, bs = tk
    deep_raw = [tuple(sorted(b)) for b in bs if any(x > 0 for x in b)]
    sh_raw = sorted(len(b) for b in bs if not any(x > 0 for x in b))
    if len(deep_raw) < 3 or any(t == 0 for t in sh_raw):
        return None
    has_zeros = any(0 in b for b in deep_raw)
    tbl = load_rules()

    hit_wm = _try_wm_closed_form(tk)
    if hit_wm is not None:
        return hit_wm

    d_ord_zdesc = sorted(
        deep_raw,
        key=lambda b: (len(b), -b.count(0), -sum(1 for x in b if x >= 2), b),
    )
    configs: list[tuple[list[tuple[int, ...]], list[int]]] = [
        (d_ord_zdesc, sh_raw),
        (list(reversed(d_ord_zdesc)), sh_raw),
    ]
    if has_zeros:
        d_ord_zasc = sorted(deep_raw, key=lambda b: (len(b), b.count(0), b))
        configs.append((d_ord_zasc, sh_raw))
    if len(sh_raw) >= 2:
        configs.append((d_ord_zdesc + [(0,) * t for t in sh_raw], []))

    modes = _MODES_MIX if has_zeros else _MODES_COMP
    z_prefs = (False, True) if has_zeros else (False,)

    prepared: list[tuple[dict, int, int | None, list[tuple[dict[int, int], list[int], list[int]]]]] = []
    for dp, sh_list in configs:
        sh_c = list(sh_list)
        wrap_t: int | None = sh_c.pop(0) if len(sh_c) % 2 == 1 else None
        sp = len(sh_c) // 2
        arm_ids = list(range(len(dp)))
        arm_ds = {i: len(dp[i]) for i in arm_ids}
        s2_cands: list[tuple[dict, int]] = []
        s2 = tc.build_stage2_zero_gap(arm_ids, arm_ds, s_pairs=sp)
        if s2 is not None:
            s2_cands.append((s2, r))
        else:
            if r >= 1:
                sg8 = build_stage2_g8_all_odd_r1(arm_ids, arm_ds, s_pairs=sp)
                if sg8 is not None:
                    s2_cands.append((sg8, r - 1))
            if sp == 0 and len(arm_ids) == 4:
                for rot in (0, 1, 2):
                    sg9 = build_stage2_g9_2223(arm_ids, arm_ds, rot=rot)
                    if sg9 is not None:
                        s2_cands.append((sg9, r))
                for rot in (0, 1, 2, 3):
                    sg10 = build_stage2_g10_2222(arm_ids, arm_ds, rot=rot)
                    if sg10 is not None:
                        s2_cands.append((sg10, r))

        for s2_cur, r_rem in s2_cands:
            a2, b2, g0 = s2_cur["a2"], s2_cur["b2"], s2_cur["g0"]
            qbx_list: list[tuple[dict[int, int], list[int], list[int]]] = []
            seen_q: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()

            def _add_q(cand: dict[int, int] | None) -> None:
                if cand is None:
                    return
                q_l = [cand[x] for x in range(a2, g0)]
                q_r = [cand[y] for y in range(b2, g0 - 1, -1)]
                key = (tuple(q_l), tuple(q_r))
                if key not in seen_q:
                    seen_q.add(key)
                    qbx_list.append((cand, q_l, q_r))

            for pref_z in z_prefs:
                for ff in (False, True):
                    for mode in modes:
                        _add_q(_assign_qbx_mode(dp, s2_cur, sh_c, mode, ff, pref_z))
            if has_zeros or any(0 in b for b in dp):
                for zp in (0, 1, 2):
                    for ff in (False, True):
                        _add_q(_assign_zero_align(dp, s2_cur, sh_c, ff, zp))
            for p_l in (0, 1):
                for p_r in (0, 1):
                    for ff in (False, True):
                        _add_q(_assign_global_alt(dp, s2_cur, sh_c, p_l, p_r, ff))
            for outer_ones in (True, False):
                for ff in (False, True):
                    _add_q(_assign_global_1_align(dp, s2_cur, sh_c, outer_ones, ff))
            if qbx_list:
                prepared.append((s2_cur, r_rem, wrap_t, qbx_list))

    def _run_engine(engine: str) -> Plan | None:
        for s2_cur, r_rem, wrap_t, qbx_list in prepared:
            a2, b2 = s2_cur["a2"], s2_cur["b2"]
            cu, cv = s2_cur["u0"] - a2, b2 - s2_cur["v0"]
            for qbx, qL, qR in qbx_list:
                if engine == "dfa":
                    path = solve_stage3_dfa(qL, qR, cu, cv, tbl, skew_cap=2, clean_first=False)
                    if path is None:
                        path = solve_stage3_dfa(qL, qR, cu, cv, tbl, skew_cap=3, clean_first=True)
                else:
                    path = solve_stage3_transducer(qL, qR, cu, cv, tbl, max_skew=6)
                if path is not None:
                    edges, c_lbl = _emit_full_edges_ext(s2_cur, qbx, path, r_rem, wrap_t)
                    tag = f"TC_{engine}_{s2_cur['gadget']}"
                    hit = _verify_plan(tag, tk, edges, c_lbl)
                    if hit is not None:
                        return hit
        return None

    hit = _run_engine("dfa")
    if hit is not None or not use_transducer:
        return hit
    return _run_engine("transducer")


def select_core(tk: CanonKey) -> Plan | None:
    """Direct canonical-key query for KCutClosure or unified dispatch."""
    if not kc.is_diam6_key(tk):
        return None
    return _solve_core(tk, use_transducer=True)


@lru_cache(maxsize=256)
def select_dfa(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    """Select a plan using ONLY T6b + the pure single-state greedy DFA (zero DP)."""
    tk = kc.canon_key(r, bs)
    if not kc.is_diam6_key(tk):
        return None
    return _solve_core(tk, use_transducer=False)


@lru_cache(maxsize=256)
def select(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    """Select a plan (T6b + pure DFA first, then 14-state bounded-skew transducer)."""
    tk = kc.canon_key(r, bs)
    if not kc.is_diam6_key(tk):
        return None
    return _solve_core(tk, use_transducer=True)


def build(plan: Plan) -> tuple[dict[int, set[int]], int]:
    _, n, center_lbl, edges_tuple = plan
    adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}
    for u, v in edges_tuple:
        adj[u].add(v)
        adj[v].add(u)
    return adj, center_lbl


def _parse_edges(es: list[tuple[Hashable, Hashable]]):
    c, aa, bb, rr = base._parse_diameter6_tree(es)
    bs = [
        tuple(sorted(len(leaves) for _, leaves in stars)) + (0,) * len(p)
        for _, p, stars in aa
    ] + [(0,) * len(xs) for _, xs in bb]
    return (c, aa, bb, rr), tuple(bs), len(rr)


def solve_edges_dfa(edges: Iterable[tuple[Hashable, Hashable]]) -> dict[Hashable, int] | None:
    """Return graceful labeling via pure DFA (zero DP), or None if outside scope."""
    es = list(edges)
    orig, bs, r = _parse_edges(es)
    plan = select_dfa(bs, r)
    if plan is None:
        return None
    return base._map_labeled_adj_to_original(*orig, *build(plan))


def solve_edges(edges: Iterable[tuple[Hashable, Hashable]]) -> dict[Hashable, int] | None:
    """Return graceful labeling (DFA + 14-state bounded-skew transducer), or None."""
    es = list(edges)
    orig, bs, r = _parse_edges(es)
    plan = select(bs, r)
    if plan is None:
        return None
    return base._map_labeled_adj_to_original(*orig, *build(plan))


def construct_graceful_labeling(edges: Iterable[tuple[Hashable, Hashable]]) -> dict[Hashable, int]:
    """Repo-compatible entry point; raises ValueError outside scope."""
    out = solve_edges(edges)
    if out is None:
        raise ValueError("Outside TwoCursor-Stretch scope")
    return out
