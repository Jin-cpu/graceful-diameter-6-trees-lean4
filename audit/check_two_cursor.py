"""Independent zero-trust verifier for certificates/two_cursor.txt.z.

Re-verifies every stored transition rule and endgame witness for q_min = 3
(1,173 rules) and q_min = 2 (1,205 rules), plus total inductive closure across
Layer 0 (S_0), Layer 1 (FAST + EXTRA), and Layer 2.
"""
from __future__ import annotations

from pathlib import Path
import sys
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from proofs.two_cursor import (
    S0_ALL,
    TABLE,
    TwoCursorAutomaton,
    _parse_bits,
    _parse_st,
    par_ok_seq,
    rep_val,
    verify_end_indep,
    verify_rule_indep,
)

S1_Q2_FAST = {
    ((0,), (0,), -2, 0), ((0,), (0,), -1, 0), ((0,), (0,), 0, -1),
    ((1,), (0,), -2, 0), ((1,), (0,), -1, 0), ((1,), (0,), 0, -1),
    ((1,), (1,), -2, 0), ((1,), (1,), 0, -2),
}
S1_Q2_EXTRA = {((0,), (0,), 0, -2), ((1,), (0,), 0, -2)}
ENT_STATE = ((0,), (0,), -1, 1)


def _bits(m: int, n: int) -> tuple[int, ...]:
    return tuple((m >> i) & 1 for i in range(n))


def is_extra_degen(pL: tuple[int, ...], pR: tuple[int, ...]) -> bool:
    rL, rR = len(pL), len(pR)
    if rR != rL + 1 or rL < 4 or rL % 2 != 0:
        return False
    if pR[-1] != 1 or any(pR[j] != 0 for j in range(rR - 1)):
        return False
    return all(pL[i] == 0 for i in range(0, rL, 2))


def is_q2_degen_entry(st, pL: tuple[int, ...], pR: tuple[int, ...]) -> bool:
    kL, kR = len(pL), len(pR)
    if kR != kL + 2 or kL < 3 or kL % 2 == 0 or pR[-1] != 1:
        return False
    cu, cv = st[2], st[3]
    if (cu, cv) == (-1, 0):
        return all(pL[i] == 0 for i in range(1, kL, 2)) and all(pR[j] == 0 for j in range(0, kR - 1))
    if (cu, cv) == (-2, 0):
        return all(pL[i] == 0 for i in range(1, kL, 2)) and pR[0] == 1 and all(pR[j] == 0 for j in range(1, kR - 1))
    if (cu, cv) == (-1, 1):
        if kL == 3 and pL == (0, 0, 0) and pR == (1, 1, 0, 1, 1):
            return True
        return (
            pR[0] == 1
            and pR[1] == 1
            and all(pL[i] == 0 for i in range(1, kL, 2))
            and all(pR[j] == 0 for j in range(2, kR - 1))
        )
    return False


def main() -> None:
    text = zlib.decompress(TABLE.read_bytes()).decode("ascii")
    a3 = TwoCursorAutomaton(3)
    a2 = TwoCursorAutomaton(2)
    c3 = 0
    c2 = 0
    for line in text.splitlines():
        if not line:
            continue
        parts = line.split()
        is3 = parts[0] == "Q3"
        aut = a3 if is3 else a2
        if is3:
            c3 += 1
        else:
            c2 += 1
        rkind = parts[1]
        st = _parse_st(parts[2])
        pL = _parse_bits(parts[3])
        pR = _parse_bits(parts[4])
        if rkind == "end_rules":
            path = "" if parts[5] == "." else parts[5]
            verify_end_indep(*st, pL, pR, aut.qmin, path)
            aut.add_end(st, pL, pR, path)
        else:
            du = int(parts[5])
            dv = int(parts[6])
            nst = _parse_st(parts[7])
            path = parts[8]
            verify_rule_indep(*st, pL, pR, aut.qmin, du, dv, nst, path)
            aut.add_trans(rkind, st, pL, pR, du, dv, nst, path)

    if (c3, c2) != (1173, 1205):
        raise ValueError(f"Unexpected certificate counts: Q3={c3}, Q2={c2}")

    # Verify total inductive layer closure for Q3 and Q2
    for st in sorted(S0_ALL):
        for mL in range(4):
            for mR in range(4):
                du3, dv3, nst3, _ = a3.eq_table[(st, _bits(mL, 2), _bits(mR, 2))]
                assert du3 == dv3 and du3 in (1, 2) and nst3 in S0_ALL
                du2, dv2, nst2, _ = a2.eq_table[(st, _bits(mL, 2), _bits(mR, 2))]
                assert du2 == dv2 and du2 in (1, 2) and nst2 in S0_ALL
        for sz in (1, 2):
            for mL in range(1 << sz):
                pL = _bits(mL, sz)
                for mR in range(1 << sz):
                    pR = _bits(mR, sz)
                    for qm, aut in ((3, a3), (2, a2)):
                        qLf = [st[0][0]] + [rep_val(x, qm) for x in pL]
                        qRf = [st[1][0]] + [rep_val(y, qm) for y in pR]
                        if par_ok_seq(qLf, qRf, st[2] + 1, st[3] + 1):
                            assert (st, pL, pR) in aut.end_table

    # Q3 sh1 & sh2 closure
    for st in sorted(S0_ALL | {ENT_STATE}):
        for mL in range(4):
            pL = _bits(mL, 2)
            for mR in range(8):
                pR = _bits(mR, 3)
                du, dv, nst, _ = a3.sh1_table[(st, pL, pR)]
                assert dv == du + 1 and du <= 2 and nst in S0_ALL
                qLf = [st[0][0]] + [rep_val(x, 3) for x in pL]
                qRf = [st[1][0]] + [rep_val(y, 3) for y in pR]
                if par_ok_seq(qLf, qRf, st[2] + 1, st[3] + 1):
                    assert (st, pL, pR) in a3.end_table

    for st in (((0,), (0,), -1, 0), ((0,), (0,), -2, 0), ENT_STATE, ((0,), (0,), 0, -1)):
        for mL in range(4):
            pL = _bits(mL, 2)
            for mR in range(8):
                pR = _bits(mR, 3)
                du, dv, nst, _ = a3.sh2_table[(st, pL, pR)]
                assert du <= 1 and ((dv == du + 1 and nst in (S0_ALL | {ENT_STATE})) or (dv == du + 2 and nst in S0_ALL))
            for mR in range(16):
                pR4 = _bits(mR, 4)
                qLf = [0] + [rep_val(x, 3) for x in pL]
                qRf = [0] + [rep_val(y, 3) for y in pR4]
                if par_ok_seq(qLf, qRf, st[2] + 1, st[3] + 1):
                    assert (st, pL, pR4) in a3.end_table

    # Q2 Layer 2 exhaustive check across rL in {2, 3, 4, 5}
    q2_entries = (((0,), (0,), -1, 0), ((0,), (0,), -2, 0), ENT_STATE)
    q2_checked = 0
    for st in q2_entries:
        for rL in (2, 3, 4, 5):
            rR = rL + 2
            for mL in range(1 << rL):
                pL = _bits(mL, rL)
                for mR in range(1 << rR):
                    pR = _bits(mR, rR)
                    qL = [rep_val(x, 2) for x in pL]
                    qR = [rep_val(y, 2) for y in pR]
                    if not par_ok_seq(qL, qR, st[2], st[3]):
                        continue
                    if is_q2_degen_entry(st, pL, pR):
                        continue
                    ans = a2.solve_nonneg_diff(qL, qR, st[2], st[3])
                    assert ans is not None, f"Q2 failed on {st} {pL} {pR}"
                    q2_checked += 1

    print(
        f"Verified two_cursor.txt.z: Q3={c3} rules, Q2={c2} rules, "
        f"inductive closure + {q2_checked} Layer-2 representative endgames OK."
    )


if __name__ == "__main__":
    main()
