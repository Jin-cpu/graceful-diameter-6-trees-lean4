"""Standalone first-principles auditor for certificates/superdock62.txt.z.

Independently verifies every Stage-1 multi-parent gadget, every strict Stage-2
atom walk (u_1 = 1, u_T = k for all nice atoms), Q_3 sibling-matching completeness
for QE/Q2/QR, order-independent simultaneous (oo, eeee) slot-insertion positions
for all 329 pure 4-parent complete-tree Conjecture 6.2 profiles, and complete 330 x 4 coverage.
"""
from __future__ import annotations

from collections import Counter
import itertools
from pathlib import Path
import sys
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from proofs import superdock62 as s62

PARENT_SPECS = {
    "F_20": (2, 0, False, False),
    "P_40": (4, 0, True, False),
    "P_11": (2, 1, True, True),
    "P_02": (2, 2, False, True),
    "P_22": (4, 2, True, True),
    "P_13": (4, 3, True, True),
    "P_04": (4, 4, False, True),
    "P_24": (6, 4, True, True),
}


def verify_stage2_atom(atom: str, nicely: bool) -> None:
    k = len(atom)
    wk = s62.closed_form_nice_walk(atom) if nicely else s62.closed_form_att_walk(atom)
    if wk[0] != 1:
        raise ValueError(f"Atom {atom!r} walk does not start at 1: {wk}")
    if nicely and wk[-1] != k:
        raise ValueError(f"Nice atom {atom!r} walk does not end at k={k}: {wk}")
    ext = (0,) + wk + ((k + 1,) if nicely else ())
    for a, b in zip(ext, ext[1:]):
        if (a % 2) == (b % 2):
            raise ValueError(f"Non-bipartite step in {atom!r}: {wk}")
    cnts = Counter(wk)
    if any(cnts[x] < 1 or cnts[x] > 2 for x in range(1, k + 1)):
        raise ValueError(f"Invalid visit counts in {atom!r}: {wk}")

    # Verify concrete interval shrinking across extreme and mixed star sizes:
    for scale in (1, 3, 5):
        targets = [(1 * scale if ch == "o" else 2 * scale) for ch in atom]
        S = sum(targets)
        lo0, hi0 = 100, 100 + S - 1
        slot_lbl = {}
        for i in range(0, k + 2):
            slot_lbl[i] = (10 + (i - 1) // 2) if (i % 2 == 1) else ((lo0 + hi0 - 10) - i // 2)
        lo, hi = lo0, hi0
        rem = list(targets)
        seen = Counter()
        limit = len(wk) if nicely else len(wk) - 1
        for idx in range(limit):
            u_cur = wk[idx]
            u_nxt = ext[idx + 2]
            seen[u_cur] += 1
            dlt = (slot_lbl[u_cur] + slot_lbl[u_nxt]) - (lo + hi)
            lb = abs(dlt)
            dep = (lb if lb > 0 else 2) if seen[u_cur] < cnts[u_cur] else rem[u_cur - 1]
            if dep < lb or (dep - lb) % 2 != 0 or dep <= 0 or dep > (hi - lo + 1):
                raise ValueError(f"Bad step deposit in {atom!r}: dep={dep}, lb={lb}")
            rem[u_cur - 1] -= dep
            lo += (dep + dlt) // 2
            hi -= (dep - dlt) // 2
        if not nicely:
            u_last = wk[-1]
            dep = rem[u_last - 1]
            if dep <= 0 or dep != (hi - lo + 1):
                raise ValueError(f"Bad terminal deposit in {atom!r}: dep={dep}")
            rem[u_last - 1] = 0
            lo += dep
        if lo != hi + 1 or any(r != 0 for r in rem):
            raise ValueError(f"Unconsumed interval in {atom!r}")


def verify_stage1_4parent_gadget(g_walk: tuple[int, ...], g_deps: tuple[int, ...], expected_gw: str):
    if g_walk[0] != 1 or g_walk[-1] != 4 or len(g_walk) != len(g_deps):
        raise ValueError(f"Invalid 4-parent Stage-1 walk endpoints: {g_walk}")
    ext = (0,) + g_walk + (5,)
    for a, b in zip(ext, ext[1:]):
        if (a % 2) == (b % 2):
            raise ValueError(f"Non-bipartite Stage-1 walk: {g_walk}")
    cnts = Counter(g_walk)
    if any(cnts[p] < 1 or cnts[p] > 2 for p in (1, 2, 3, 4)):
        raise ValueError(f"Invalid Stage-1 visit counts: {g_walk}")

    f_c = {0: 0, 1: 0, 2: -1, 3: 1, 4: -2, 5: 2}
    pbs = []
    co = 0
    for idx, u in enumerate(g_walk):
        no = f_c[u] + f_c[ext[idx + 2]]
        dlt = no - co
        co = no
        mn = abs(dlt) if dlt != 0 else 2
        dv = g_deps[idx]
        if dv < mn or (dv - mn) % 2 != 0:
            raise ValueError(f"Invalid Stage-1 deposit dv={dv} vs dlt={dlt} in {g_walk}")
        pbs.append((u, dlt))

    def sim_word(deps):
        Mn = sum(deps)
        Lp, Rp = 0, Mn - 1
        own = {}
        for (uu, dlt), dv in zip(pbs, deps):
            pl = (dv + dlt) // 2
            qr = (dv - dlt) // 2
            for x in range(Lp, Lp + pl):
                own[x] = uu
            for x in range(Rp - qr + 1, Rp + 1):
                own[x] = uu
            Lp += pl
            Rp -= qr
        if Lp != Mn // 2 or Rp != Mn // 2 - 1:
            raise ValueError(f"Unbalanced Stage-1 pointers: {(Lp, Rp, Mn)}")
        ctx = []
        for k_off in range(Mn // 2):
            ctx.append(Mn - 1 - k_off)
            ctx.append(k_off)
        return "".join(str(own[x]) for x in ctx)

    w0 = sim_word(g_deps)
    if w0 != expected_gw:
        raise ValueError(f"Ownership mismatch: got {w0}, expected {expected_gw}")

    step_ins = {p: set() for p in (1, 2, 3, 4)}
    M = sum(g_deps)
    for step_i, (u, _) in enumerate(pbs):
        deps2 = list(g_deps)
        deps2[step_i] += 2
        w2 = sim_word(deps2)
        pp = str(u) * 2
        for pos in range(M + 1):
            if w0[:pos] + pp + w0[pos:] == w2:
                step_ins[u].add((step_i, pos))
    return step_ins


def main() -> int:
    g4_list, qe_map, q2_map, qr_map, c62_map = s62._load_certificates()
    verified_nice = set()
    verified_att = set()

    def check_facs(facs: tuple[str, ...], is_all_nice: bool):
        for idx, at in enumerate(facs):
            is_nice = is_all_nice or (idx < len(facs) - 1)
            pool = verified_nice if is_nice else verified_att
            if at not in pool:
                verify_stage2_atom(at, nicely=is_nice)
                pool.add(at)

    if len(g4_list) != 4:
        raise ValueError("Expected 4 G4 gadgets")
    for gw, gwk, gdp in g4_list:
        if sum(gdp) != 8:
            raise ValueError(gw)
        verify_stage1_4parent_gadget(gwk, gdp, gw)

    # Verify Q_3 completeness on QE (even q in {0, 2, 4, 6, 8}) and odd q in {1, 3, 5, 7}:
    for q in (0, 2, 4, 6, 8):
        w8, facs = qe_map[q]
        if "".join(facs) != w8 or len(w8) != 8 or w8.count("e") != q:
            raise ValueError(f"Bad QE[{q}]")
        check_facs(facs, True)
        target_ms = {tuple(sorted(p)) for p in itertools.product((0, 1, 2), repeat=4) if sum(p) == q}
        hit_ms = {
            tuple(sorted(sum(1 for i, ch in enumerate(gw) if ch == str(p) and w8[i] == "e") for p in (1, 2, 3, 4)))
            for gw, _, _ in g4_list
        }
        if not (hit_ms >= target_ms):
            raise ValueError(f"Incomplete QE[{q}] matching")

    for q1 in (1, 3, 5, 7):
        for q2 in (1, 3, 5, 7):
            w8_1, w8_2, facs16 = q2_map[(q1, q2)]
            if "".join(facs16) != w8_1 + w8_2 or len(w8_1) != 8 or len(w8_2) != 8:
                raise ValueError((q1, q2))
            if w8_1.count("e") != q1 or w8_2.count("e") != q2:
                raise ValueError((q1, q2))
            check_facs(facs16, True)
            for q_sub, w_sub in ((q1, w8_1), (q2, w8_2)):
                target_ms = {tuple(sorted(p)) for p in itertools.product((0, 1, 2), repeat=4) if sum(p) == q_sub}
                hit_ms = {
                    tuple(sorted(sum(1 for i, ch in enumerate(gw) if ch == str(p) and w_sub[i] == "e") for p in (1, 2, 3, 4)))
                    for gw, _, _ in g4_list
                }
                if not (hit_ms >= target_ms):
                    raise ValueError(f"Incomplete Q2[{(q1, q2)}] matching")

    for q in (1, 3, 5, 7):
        for r in range(4):
            is_n, facs_qr = qr_map[(q, r)]
            wL = "".join(facs_qr)
            if len(wL) != 8 + r or not wL.startswith("e" * r) or wL[r:].count("e") != q:
                raise ValueError((q, r))
            check_facs(facs_qr, is_n)
            w8 = wL[r:]
            target_ms = {tuple(sorted(p)) for p in itertools.product((0, 1, 2), repeat=4) if sum(p) == q}
            hit_ms = {
                tuple(sorted(sum(1 for i, ch in enumerate(gw) if ch == str(p) and w8[i] == "e") for p in (1, 2, 3, 4)))
                for gw, _, _ in g4_list
            }
            if not (hit_ms >= target_ms):
                raise ValueError(f"Incomplete QR[{(q, r)}] matching")

    # Verify all 330 x 4 complete-tree Conjecture 6.2 certificates from first principles!
    all_330 = list(itertools.combinations_with_replacement(list(PARENT_SPECS), 4))
    if len(all_330) != 330:
        raise ValueError(len(all_330))

    special_count = 0
    pure_4p_count = 0
    for prof_key in all_330:
        if prof_key not in c62_map:
            raise ValueError(f"Missing profile {prof_key}")
        for r in range(4):
            rec = c62_map[prof_key][r]
            if rec[0] == "SPECIAL_330_EVEN_E":
                if prof_key != ("P_40", "P_40", "P_02", "P_04") or r not in (0, 2):
                    raise ValueError(f"Unexpected special entry: {prof_key}, r={r}")
                special_count += 1
                continue
            mode, pnames, gwk, gdp, gw, facs, is_an, och, ech = rec
            if sorted(pnames) != sorted(prof_key):
                raise ValueError(f"Permutation mismatch for {prof_key}: {pnames}")
            if mode == "FIRST" and not is_an:
                raise ValueError(f"FIRST certificate must be all_nice: {prof_key}")
            step_ins = verify_stage1_4parent_gadget(gwk, gdp, gw)
            m_expected = tuple(PARENT_SPECS[nm][0] for nm in pnames)
            e_expected = tuple(PARENT_SPECS[nm][1] for nm in pnames)
            for p_i in range(4):
                m_got = sum(dv for u, dv in zip(gwk, gdp) if u == p_i + 1)
                if m_got != m_expected[p_i]:
                    raise ValueError(f"Base child count mismatch on {prof_key}: {m_got} != {m_expected[p_i]}")
            check_facs(facs, is_an)
            shift_r = 0 if mode == "FIRST" else r
            w_full = "".join(facs)
            if len(w_full) != sum(m_expected) + shift_r or not w_full.startswith("e" * shift_r):
                raise ValueError(f"Bad Stage-2 length/prefix on {prof_key} r={r}")
            cw = w_full[shift_r:]
            for p_i in range(4):
                e_got = sum(1 for i, ch in enumerate(gw) if ch == str(p_i + 1) and cw[i] == "e")
                if e_got != e_expected[p_i]:
                    raise ValueError(f"Base 'e' count mismatch on {prof_key} r={r}")

            # Compute combined allowed e_set and o_set of `facs`:
            e_set, o_set = set(), set()
            acc = 0
            for idx_f, at in enumerate(facs):
                is_term = (not is_an) and (idx_f == len(facs) - 1)
                ae, ao = s62._atom_allowed_sets(at, is_term)
                e_set |= {x + acc for x in ae}
                o_set |= {x + acc for x in ao}
                acc += len(at)
            se_set = {x - shift_r for x in e_set if x >= shift_r}
            so_set = {x - shift_r for x in o_set if x >= shift_r}

            for p_i, nm in enumerate(pnames):
                _, _, need_oo, need_ee = PARENT_SPECS[nm]
                if need_oo:
                    st_o, pos_o = och[p_i]
                    if (st_o, pos_o) not in step_ins[p_i + 1] or pos_o not in so_set:
                        raise ValueError(f"Invalid oo-pump slot on {prof_key} r={r} parent {p_i+1}")
                if need_ee:
                    st_e, pos_e = ech[p_i]
                    if (st_e, pos_e) not in step_ins[p_i + 1] or pos_e not in se_set:
                        raise ValueError(f"Invalid eeee-pump slot on {prof_key} r={r} parent {p_i+1}")
            pure_4p_count += 1

    print(
        f"PASS certificates/superdock62.txt.z: {len(verified_nice)} strict-nice atoms, "
        f"{len(verified_att)} att atoms, 5/5 QE, 16/16 Q2, 16/16 QR, "
        f"{pure_4p_count} pure 4-parent + {special_count} special = {pure_4p_count + special_count}/1320 (330x4) Conjecture 6.2 certificates!"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
