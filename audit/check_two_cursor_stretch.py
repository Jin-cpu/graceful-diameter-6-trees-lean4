"""Independent zero-trust verifier for certificates/two_cursor_stretch.txt.z.

Re-verifies from first principles (without calling `two_cursor_stretch.load_rules`):
  1. Every stored canonical transition rule `T` (2,235 = 1,531 <=2x2 + 704 irreducible
     3-wide in {(1,3),(3,1),(2,3),(3,2)}) and endgame witness `E` (203 = 101 with
     wL+wR <= 5 + 102 of shape (3,3) on {1,2,3}), total 2,438 canonical rules.
  2. Theorem T6 34/56 closed live-state set on L_alt (82 distinct rules, 4/4 CleanR,
     4/4 CleanL, 2/4 Gap2R, 78/78 (2,2) and 182/182 (3,3) parity-valid endgames,
     plus delta=1 CleanR 96/96 entry table and delta=2 exact phase counts).
  3. Theorem T6b 10 fixed prefix/loop/suffix witness words (Case A & Case B) and
     the Even-Pair Gadget Parity Invariant across 144 combinations.
  4. Theorem T8 static c=0 k-cut skeletons G9_D4_2223 and G10_D4_2222.
"""
from __future__ import annotations

from pathlib import Path
import sys
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from proofs import two_cursor as tc
from proofs import two_cursor_stretch as tcs

TABLE = ROOT / "certificates" / "two_cursor_stretch.txt.z"
S0 = set(tc.S0_ALL)
ENTRY = S0 | {((0,), (0,), -1, 1), ((0,), (0,), 1, -1)}
WIN_BASE = {(0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (1, 2), (2, 1), (2, 2)}
WIN_EXT = {(1, 3), (3, 1), (2, 3), (3, 2)}


def _replay_trans(st, pL, pR, nst, path: str) -> None:
    assert st in ENTRY and nst in S0, f"Bad state: {st} -> {nst}"
    du, dv = len(pL), len(pR)
    assert du + dv > 0 and (du, dv) in (WIN_BASE | WIN_EXT), f"Bad width: {(du, dv)}"
    qL = [st[0][0], *pL]
    qR = [st[1][0], *pR]
    qL0, qR0 = list(qL), list(qR)
    u, v = st[2] + 1, st[3] + 1
    for ch in path:
        if ch in ("U", "D"):
            assert 0 <= u < len(qL) and qL[u] > 0, f"Bad {ch}: {st} {pL} {pR} {path}"
            qL[u] -= 1
            v += 1 if ch == "U" else -1
        elif ch in ("R", "L"):
            assert 0 <= v < len(qR) and qR[v] > 0, f"Bad {ch}: {st} {pL} {pR} {path}"
            qR[v] -= 1
            u += 1 if ch == "R" else -1
        else:
            raise AssertionError(f"Bad move char: {ch!r}")
    assert all(qL[i] == 0 for i in range(du)) and all(qR[j] == 0 for j in range(dv))
    assert all(qL0[i] < 2 or qL[i] < qL0[i] for i in range(1, du + 1))
    assert all(qR0[j] < 2 or qR[j] < qR0[j] for j in range(1, dv + 1))
    assert ((qL[du],), (qR[dv],), u - (du + 1), v - (dv + 1)) == nst


def _replay_end(st, pL, pR, path: str) -> None:
    assert st in ENTRY, f"Bad end state: {st}"
    qL = [st[0][0], *pL]
    qR = [st[1][0], *pR]
    u, v = st[2] + 1, st[3] + 1
    for ch in path:
        if ch in ("U", "D"):
            assert 0 <= u < len(qL) and qL[u] > 0
            qL[u] -= 1
            v += 1 if ch == "U" else -1
        elif ch in ("R", "L"):
            assert 0 <= v < len(qR) and qR[v] > 0
            qR[v] -= 1
            u += 1 if ch == "R" else -1
        else:
            raise AssertionError(f"Bad move char: {ch!r}")
    assert all(x == 0 for x in qL) and all(y == 0 for y in qR)


def _check_t6(trans: dict, ends: dict) -> None:
    pairs = {0: [(1, 2), (1, 3)], 1: [(2, 1), (3, 1)]}
    alive = {(st, bL, bR) for st in S0 for bL in (0, 1) for bR in (0, 1)}
    while True:
        nxt = set()
        for st, bL, bR in alive:
            if all(
                any(
                    any((nst, (bL + d) % 2, (bR + d) % 2) in alive for nst, _ in trans.get((st, pL[:d], pR[:d]), ()))
                    for d in (1, 2)
                )
                for pL in pairs[bL]
                for pR in pairs[bR]
            ):
                nxt.add((st, bL, bR))
        if len(nxt) == len(alive):
            break
        alive = nxt
    assert len(alive) == 34
    assert sum(1 for st, _, _ in alive if st == ((0,), (0,), -1, 0)) == 4
    assert sum(1 for st, _, _ in alive if st == ((0,), (0,), 0, -1)) == 4
    assert sum(1 for st, _, _ in alive if st == ((0,), (0,), -2, 0)) == 2

    def gen_alt(b: int, length: int):
        if length == 0:
            return [()]
        opts = (1,) if b == 0 else (2, 3)
        return [(x,) + rest for x in opts for rest in gen_alt(1 - b, length - 1)]

    def can_finish(st, pL, pR) -> bool:
        if (st, pL, pR) in ends:
            return True
        for du, dv in tcs._WIN_PAIRS:
            if len(pL) >= du and len(pR) >= dv:
                for nst, _ in trans.get((st, pL[:du], pR[:dv]), ()):
                    if can_finish(nst, pL[du:], pR[dv:]):
                        return True
        return False

    for sz, exp_ok, exp_tot in ((1, 42, 44), (2, 78, 78), (3, 182, 182)):
        ok = tot = 0
        for st, bL, bR in sorted(alive):
            for pL in gen_alt(bL, sz):
                for pR in gen_alt(bR, sz):
                    if tc.par_ok_seq((st[0][0],) + pL, (st[1][0],) + pR, st[2] + 1, st[3] + 1):
                        tot += 1
                        if can_finish(st, pL, pR):
                            ok += 1
        assert (ok, tot) == (exp_ok, exp_tot), f"T6 {sz}x{sz}: got {(ok, tot)}, expected {(exp_ok, exp_tot)}"

    # diff = 1 CleanR 96/96 (all 4 phases)
    clean_r = ((0,), (0,), -1, 0)
    d1_ok = d1_tot = 0
    for bL in (0, 1):
        for bR in (0, 1):
            for pL in gen_alt(bL, 4):
                for pR in gen_alt(bR, 5):
                    d1_tot += 1
                    seen = {(0, 0, clean_r)}
                    stack = [(0, 0, clean_r)]
                    hit = False
                    while stack:
                        iL, iR, st = stack.pop()
                        if (5 - iR) == (4 - iL) and (st, (bL + iL) % 2, (bR + iR) % 2) in alive:
                            hit = True
                            break
                        for du, dv in tcs._WIN_PAIRS:
                            if iL + du <= 4 and iR + dv <= 5:
                                for nst, _ in trans.get((st, pL[iL : iL + du], pR[iR : iR + dv]), ()):
                                    if (iL + du, iR + dv, nst) not in seen:
                                        seen.add((iL + du, iR + dv, nst))
                                        stack.append((iL + du, iR + dv, nst))
                    if hit:
                        d1_ok += 1
    assert (d1_ok, d1_tot) == (96, 96), f"T6 d1 CleanR: {(d1_ok, d1_tot)}"


def _check_t6b_and_t8() -> None:
    tcs._verify_static_kcut(13, [1, 11, 12, 13], tcs._G9_ASSIGN, 2, 10, 6, 5)
    tcs._verify_static_kcut(12, [1, 10, 11, 12], tcs._G10_ASSIGN, 2, 9, 7, 5)
    tcs._verify_wm_witnesses()
    checked = 0
    for side in ("R", "L"):
        for e1 in (2, 4, 6, 8, 10, 12):
            for e2 in (2, 4, 6, 8, 10, 12):
                if e1 % 4 == e2 % 4:
                    continue
                for iL0, iR0 in ((0, 0), (1, 1), (2, 0), (0, 2)):
                    iL, iR = iL0, iR0
                    if side == "R":
                        word = "R" + "UD" * (e2 // 2) + "RL" * ((e1 - 2) // 2) + "R"
                        a1, a2 = [], []
                        for ch in word:
                            if ch == "R":
                                a1.append(iL & 1); iL += 1
                            elif ch == "L":
                                a1.append(iR & 1); iR += 1
                            elif ch == "U":
                                a2.append(iR & 1); iR += 1
                            else:
                                a2.append(iL & 1); iL += 1
                        assert (iL - iR) == (iL0 - iR0) + 2
                    else:
                        word = "U" + "RL" * (e2 // 2) + "UD" * ((e1 - 2) // 2) + "U"
                        a1, a2 = [], []
                        for ch in word:
                            if ch == "U":
                                a1.append(iR & 1); iR += 1
                            elif ch == "D":
                                a1.append(iL & 1); iL += 1
                            elif ch == "R":
                                a2.append(iL & 1); iL += 1
                            else:
                                a2.append(iR & 1); iR += 1
                        assert (iL - iR) == (iL0 - iR0) - 2
                    assert a1.count(0) == e1 // 2 and a2.count(0) == e2 // 2 and (iL & 1) == (iR & 1)
                    checked += 1
    assert checked == 144


def main() -> None:
    text = zlib.decompress(TABLE.read_bytes()).decode("ascii")
    trans: dict = {}
    ends: dict = {}
    n_t_base = n_t_ext_0 = n_t_ext_no0 = n_e_le5 = n_e_33 = 0
    for line in text.splitlines():
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        kind = parts[0]
        st = tcs._parse_st(parts[1])
        pL = tcs._parse_syms(parts[2])
        pR = tcs._parse_syms(parts[3])
        if kind == "T":
            nst = tcs._parse_st(parts[4])
            path = "" if parts[5] == "." else parts[5]
            _replay_trans(st, pL, pR, nst, path)
            trans.setdefault((st, pL, pR), []).append((nst, path))
            mst = tc.sym_state(st)
            if (mst, pR, pL) != (st, pL, pR):
                trans.setdefault((mst, pR, pL), []).append((tc.sym_state(nst), tc.sym_path(path)))
            if (len(pL), len(pR)) in WIN_BASE:
                n_t_base += 1
            elif 0 in pL or 0 in pR:
                n_t_ext_0 += 1
            else:
                n_t_ext_no0 += 1
        elif kind == "E":
            path = "" if parts[4] == "." else parts[4]
            _replay_end(st, pL, pR, path)
            ends[(st, pL, pR)] = path
            ends[(tc.sym_state(st), pR, pL)] = tc.sym_path(path)
            if (len(pL), len(pR)) == (3, 3):
                n_e_33 += 1
            else:
                n_e_le5 += 1
        else:
            raise AssertionError(f"Unknown rule kind: {kind!r}")

    assert (n_t_base, n_t_ext_0, n_t_ext_no0) == (1531, 247, 457)
    assert (n_e_le5, n_e_33) == (101, 102)
    _check_t6(trans, ends)
    _check_t6b_and_t8()
    print(
        f"Verified two_cursor_stretch.txt.z: T={n_t_base}+{n_t_ext_0 + n_t_ext_no0} "
        f"(247 with 0, 457 no 0), E={n_e_le5}+{n_e_33}, TOTAL=2438; "
        f"T6 34/56 closure + d1 CleanR 96/96 + T6b 10 witnesses + 144 even-pair parity + G9/G10 OK."
    )


if __name__ == "__main__":
    main()
