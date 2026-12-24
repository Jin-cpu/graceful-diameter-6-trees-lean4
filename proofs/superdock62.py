"""Theorem Q (Complete-Tree Case of Superdock Conjecture 6.2 and T_6^{(4t, 2)}).

Deterministic zero-search constructors for 0-centered graceful labelings of:
1. Complete-Tree Case of Superdock Conjecture 6.2 (Superdock 2013, p. 80; arXiv:1403.1564):
   Every complete diameter-6 tree (plus r >= 0 center leaves) with odd center degree
   D = 4 + (2u + 1) of height-3 branches, where 4 branches have arbitrary positive even
   child counts 2k_1, 2k_2, 2k_3, 2k_4 >= 2, 2u + 1 branches have arbitrary positive odd
   child counts, and all L3-star sizes s(w) >= 1 are arbitrary positive integers.
   (Literal Conjecture 6.2 omits the complete-tree hypothesis and does not exclude
   counting 0-child depth-1 root leaves toward the 4 even-child vertices.)
2. Theorem T_6^{(4t, 2)}:
   Every complete diameter-6 tree (plus r >= 0 center leaves) with odd center degree
   D = 4t + (2u + 1) of height-3 branches (t >= 1, u >= 0), where 4t branches have child
   count 2, 2u + 1 branches have arbitrary positive odd child counts, and all L3-star
   sizes s(w) >= 1 are arbitrary positive integers.
"""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
from pathlib import Path
import zlib

if __package__:
    from . import construct_labeling as base
else:
    import construct_labeling as base

TABLE = Path(__file__).resolve().parents[1] / "certificates" / "superdock62.txt.z"

TYPE_ORDER = {
    "F_20": 0,
    "P_40": 1,
    "P_11": 2,
    "P_02": 3,
    "P_22": 4,
    "P_13": 5,
    "P_04": 6,
    "P_24": 7,
}


@lru_cache(maxsize=1)
def _load_certificates():
    text = zlib.decompress(TABLE.read_bytes()).decode("ascii")
    g4_list = []
    qe_map = {}
    q2_map = {}
    qr_map = {}
    c62_map = {}
    for line in text.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "G4":
            gw = parts[2]
            gwk = tuple(int(x) for x in parts[3].split(","))
            gdp = tuple(int(x) for x in parts[4].split(","))
            g4_list.append((gw, gwk, gdp))
        elif tag == "QE":
            q = int(parts[1])
            qe_map[q] = (parts[2], tuple(parts[3].split(",")))
        elif tag == "Q2":
            q1, q2 = int(parts[1]), int(parts[2])
            q2_map[(q1, q2)] = (parts[3], parts[4], tuple(parts[5].split(",")))
        elif tag == "QR":
            q, r = int(parts[1]), int(parts[2])
            qr_map[(q, r)] = (int(parts[3]) == 1, tuple(parts[4].split(",")))
        elif tag == "C62_SPECIAL":
            prof_key = tuple(parts[1].split(","))
            r = int(parts[2])
            c62_map.setdefault(prof_key, {})[r] = ("SPECIAL_330_EVEN_E",)
        elif tag == "C62":
            prof_key = tuple(parts[1].split(","))
            r_tok = parts[2]
            mode = parts[3]
            pnames = tuple(parts[4].split(","))
            gwk = tuple(int(x) for x in parts[5].split(","))
            gdp = tuple(int(x) for x in parts[6].split(","))
            gw = parts[7]
            is_an = int(parts[8]) == 1
            facs = tuple(parts[9].split(","))
            och = tuple(tuple(int(v) for v in tok.split(":")) for tok in parts[10].split(","))
            ech = tuple(tuple(int(v) for v in tok.split(":")) for tok in parts[11].split(","))
            rec = (mode, pnames, gwk, gdp, gw, facs, is_an, och, ech)
            if r_tok == "ALL":
                c62_map[prof_key] = {0: rec, 1: rec, 2: rec, 3: rec}
            else:
                c62_map.setdefault(prof_key, {})[int(r_tok)] = rec
    return tuple(g4_list), qe_map, q2_map, qr_map, c62_map


def classify_even_parent(stars: list[int]) -> tuple[str, int, int]:
    m = len(stars)
    a = sum(1 for s in stars if s % 2 == 1)
    b = m - a
    if b == 0:
        if a == 2:
            return ("F_20", 0, 0)
        return ("P_40", (a - 4) // 2, 0)
    if b % 4 == 0:
        if a == 0:
            return ("P_04", 0, (b - 4) // 4)
        return ("P_24", (a - 2) // 2, (b - 4) // 4)
    if b % 4 == 1:
        return ("P_11", (a - 1) // 2, (b - 1) // 4)
    if b % 4 == 2:
        if a == 0:
            return ("P_02", 0, (b - 2) // 4)
        return ("P_22", (a - 2) // 2, (b - 2) // 4)
    return ("P_13", (a - 1) // 2, (b - 3) // 4)


def closed_form_nice_walk(atom: str) -> tuple[int, ...]:
    L = len(atom)
    if atom == "o":
        return (1,)
    if atom == "eeee":
        return (1, 2, 1, 4, 3, 4)
    if atom == "eoooe":
        return (1, 4, 3, 2, 5)
    if atom == "eoeeoe":
        return (1, 4, 3, 2, 5, 4, 3, 6)
    if atom == "eeoeoeeooe":
        return (1, 2, 1, 4, 3, 6, 5, 4, 7, 6, 9, 8, 7, 10)
    if L >= 6 and L % 2 == 0 and atom.startswith("ee") and atom.endswith("ee") and set(atom[2:-2]) == {"o"}:
        k = (L - 4) // 2
        wk = [1, 2, 1]
        for j in range(1, k + 1):
            wk.extend([2 * j + 2, 2 * j + 1])
        wk.extend([L, L - 1, L])
        return tuple(wk)
    if L >= 6 and (L - 6) % 4 == 0 and atom.startswith("eo") and atom.endswith("oe") and set(atom[2:-2]) == {"e"}:
        d = (L - 6) // 4
        wk = [1, 2, 3, 4, 1, 6, 3, 4, 5, 6]
        cur = 6
        for _ in range(d):
            wk.extend([cur + 1, cur + 2, cur - 1, cur + 4, cur + 1, cur + 2, cur + 3, cur + 4])
            cur += 4
        return tuple(wk)
    if L >= 8 and atom.startswith("ee") and atom.endswith("oe"):
        mid = atom[2:-2]
        num_o = len(mid) - len(mid.lstrip("o"))
        rest_e = mid[num_o:]
        if num_o >= 1 and num_o % 2 == 1 and len(rest_e) >= 3 and (len(rest_e) - 3) % 4 == 0 and set(rest_e) == {"e"}:
            d = (num_o - 1) // 2
            ec = (len(rest_e) - 3) // 4
            wk = [1, 2, 1]
            for j in range(d + 1):
                wk.extend([4 + 2 * j, 3 + 2 * j])
            cur = 6 + 2 * d
            wk.extend([cur, cur - 1, cur - 2, cur + 1, cur, cur - 1, cur + 2])
            for _ in range(ec):
                wk.extend([cur + 1, cur + 4, cur + 3, cur + 2, cur + 5, cur + 4, cur + 3, cur + 6])
                cur += 4
            return tuple(wk)
    raise ValueError(f"Unknown strict nice atom: {atom!r}")


def closed_form_att_walk(atom: str) -> tuple[int, ...]:
    L = len(atom)
    if atom == "e":
        return (1,)
    if atom == "ee":
        return (1, 2, 1)
    if atom == "eee":
        return (1, 2, 3, 2, 1)
    if atom == "eeeo":
        return (1, 2, 3, 2, 1, 4)
    if atom == "oeooo":
        return (1, 2, 3, 4, 5, 2)
    if atom == "oeoooo":
        return (1, 2, 5, 4, 3, 6)
    if atom == "ooeooo":
        return (1, 2, 3, 4, 5, 6, 3)
    if atom == "eooeeooeee":
        return (1, 2, 3, 4, 5, 6, 7, 4, 9, 8, 5, 10, 1)
    if L >= 4 and L % 2 == 0 and atom.startswith("ee") and set(atom[2:]) == {"o"}:
        k = (L - 2) // 2
        wk = [1, 2, 1]
        for j in range(1, k + 1):
            wk.extend([2 * j + 2, 2 * j + 1])
        return tuple(wk)
    if L >= 10 and L % 2 == 0 and atom.startswith("ee") and atom.endswith("eooooo") and set(atom[2:-6]) == {"o"}:
        d = (L - 10) // 2
        wk = [1, 2, 1]
        for j in range(d + 2):
            wk.extend([4 + 2 * j, 3 + 2 * j])
        s = 6 + 2 * d
        wk.extend([s + 4, s + 1, s + 2, s + 3])
        return tuple(wk)
    if L >= 10 and L % 2 == 0 and atom.startswith("ee") and atom.endswith("eoo") and set(atom[2:-3]) == {"o"}:
        d = (L - 10) // 2
        wk = [1, 2, 1]
        for j in range(d + 4):
            wk.extend([4 + 2 * j, 3 + 2 * j])
        wk.append(8 + 2 * d)
        return tuple(wk)
    if L >= 10 and L % 2 == 0 and atom.startswith("ee") and atom.endswith("eo") and set(atom[2:-2]) == {"o"}:
        d = (L - 10) // 2
        wk = [1, 2, 1]
        for j in range(d + 4):
            wk.extend([4 + 2 * j, 3 + 2 * j])
        return tuple(wk)
    if L >= 12 and L % 2 == 0 and atom.startswith("ee") and atom.endswith("eooee") and set(atom[2:-5]) == {"o"}:
        d = (L - 12) // 2
        wk = [1, 2, 1]
        for j in range(d + 4):
            wk.extend([4 + 2 * j, 3 + 2 * j])
        wk.extend([8 + 2 * d, 11 + 2 * d, 12 + 2 * d])
        return tuple(wk)
    return closed_form_nice_walk(atom)


def _atom_allowed_sets(atom: str, is_terminal_att: bool) -> tuple[set[int], set[int]]:
    L = len(atom)
    if not is_terminal_att:
        if atom == "o":
            return ({0, 1}, {0, 1})
        if atom == "eeee":
            return ({0, 1, 2, 3, 4}, {0, 2, 4})
        if atom == "eoooe":
            return ({0, 1, 4, 5}, {0, 5})
        if atom == "eoeeoe":
            return ({0, 1, 3, 5, 6}, {0, 6})
        if atom.startswith("ee") and atom.endswith("eeeoe") and set(atom[2:-5]) == {"o"}:
            k_o = L - 7
            return ({0, 1, 2, L - 4, L - 3, L - 1, L}, {0, L} | set(range(2, 2 + k_o + 1)))
        if atom.startswith("ee") and atom.endswith("ee") and set(atom[2:-2]) == {"o"}:
            k_o = L - 4
            return ({0, 1, 2, L - 2, L - 1, L}, {0, L} | set(range(2, 2 + k_o + 1)))
        raise ValueError(f"Unknown nice spec atom: {atom!r}")
    if atom == "e":
        return ({0, 1}, {0})
    if atom == "ee":
        return ({0, 1, 2}, {0})
    if atom in ("eee", "eeeo"):
        return ({0, 1, 2, 3}, {0})
    if atom in ("oeooo", "oeoooo", "ooeooo"):
        return ({0}, {0})
    if atom == "eooeeooeee":
        return ({0, 1}, {0})
    for sfx in ("eooooo", "eooee", "eoo", "eo", ""):
        if atom.startswith("ee") and atom.endswith(sfx):
            mid = atom[2 : L - len(sfx)]
            if len(mid) >= 2 and set(mid) == {"o"}:
                return ({0, 1, 2}, {0} | set(range(2, 2 + len(mid) + 1)))
    raise ValueError(f"Unknown att spec atom: {atom!r}")


def _factor_ee_balanced_chain(core: str) -> list[str]:
    if not core:
        return []
    if set(core) == {"e"}:
        return ["eeee"] * (len(core) // 4)
    runs = []
    idx = 0
    while idx < len(core):
        j = idx
        while j < len(core) and core[j] == core[idx]:
            j += 1
        runs.append((core[idx], j - idx))
        idx = j
    out = ["eeee"] * ((runs[0][1] - 2) // 4)
    num_o_runs = len(runs) // 2
    for r_i in range(num_o_runs):
        _, o_len = runs[2 * r_i + 1]
        _, e_len = runs[2 * r_i + 2]
        out.append("ee" + "o" * o_len + "ee")
        if r_i < num_o_runs - 1:
            out.extend(["eeee"] * ((e_len - 4) // 4))
        else:
            out.extend(["eeee"] * ((e_len - 2) // 4))
    return out


def _decompose_pumped_atom(base_atom: str, insertions: list[tuple[int, str]], is_terminal_att: bool) -> list[str]:
    L = len(base_atom)
    buckets: list[list[str]] = [[] for _ in range(L + 1)]
    for pos, blk in insertions:
        buckets[pos].append(blk)
    lead_atoms: list[str] = []
    for blk in buckets[0]:
        if blk == "oo":
            lead_atoms.extend(["o", "o"])
        else:
            lead_atoms.append("eeee")
    trail_atoms: list[str] = []
    if not is_terminal_att:
        for blk in buckets[L]:
            if blk == "oo":
                trail_atoms.extend(["o", "o"])
            else:
                trail_atoms.append("eeee")
        buckets[L] = []
    parts = []
    for i in range(L):
        if i > 0:
            parts.extend(buckets[i])
        parts.append(base_atom[i])
    if is_terminal_att:
        parts.extend(buckets[L])
    core = "".join(parts)

    if base_atom == "o":
        mid = ["o"]
    elif base_atom in ("e", "ee", "eee"):
        q, r = divmod(len(core), 4)
        mid = ["eeee"] * q + (["e" * r] if r else [])
    elif base_atom == "eeeo":
        mid = ["eeee"] * ((len(core) - 4) // 4) + ["eeeo"]
    elif base_atom == "eoooe":
        i1 = core.index("o")
        i2 = core.rindex("o")
        mid = ["eeee"] * ((i1 - 1) // 4) + ["eoooe"] + ["eeee"] * ((len(core) - 2 - i2) // 4)
    elif base_atom == "eoeeoe":
        i1 = core.index("o")
        i2 = core.rindex("o")
        mid_e = core[i1 + 1 : i2]
        mid = ["eeee"] * ((i1 - 1) // 4) + ["eo" + mid_e + "oe"] + ["eeee"] * ((len(core) - 2 - i2) // 4)
    elif base_atom == "eooeeooeee":
        lead_e = len(core) - len("ooeeooeee")
        mid = ["eeee"] * ((lead_e - 1) // 4) + ["eooeeooeee"]
    elif base_atom in ("oeooo", "oeoooo", "ooeooo"):
        mid = [core]
    elif base_atom == "eeee" or (base_atom.startswith("ee") and base_atom.endswith("ee") and set(base_atom[2:-2]) == {"o"}):
        mid = _factor_ee_balanced_chain(core)
    elif base_atom.startswith("ee") and base_atom.endswith("eeeoe") and set(base_atom[2:-5]) == {"o"}:
        idx_last_o = core.rindex("o")
        q_end = (len(core) - 2 - idx_last_o) // 4
        j = idx_last_o - 1
        while j >= 0 and core[j] == "e":
            j -= 1
        mid_e_len = (idx_last_o - 1) - j
        prefix_part = core[: j + 1]
        k = len(prefix_part) - 1
        while k >= 0 and prefix_part[k] == "o":
            k -= 1
        odd_o_len = (len(prefix_part) - 1) - k
        before_A = prefix_part[: k - 1]
        mid = _factor_ee_balanced_chain(before_A) + ["ee" + ("o" * odd_o_len) + ("e" * mid_e_len) + "oe"] + ["eeee"] * q_end
    else:
        mid = None
        for sfx in ("eooooo", "eooee", "eoo", "eo", ""):
            if base_atom.startswith("ee") and base_atom.endswith(sfx):
                mid_base = base_atom[2 : len(base_atom) - len(sfx)]
                if len(mid_base) >= 2 and set(mid_base) == {"o"}:
                    prefix_part = core[: len(core) - len(sfx)] if sfx else core
                    k = len(prefix_part) - 1
                    while k >= 0 and prefix_part[k] == "o":
                        k -= 1
                    last_o_len = (len(prefix_part) - 1) - k
                    before_tail = prefix_part[: k - 1]
                    mid = _factor_ee_balanced_chain(before_tail) + ["ee" + ("o" * last_o_len) + sfx]
                    break
        if mid is None:
            raise ValueError(f"Unhandled pumped core: {base_atom!r}")
    return lead_atoms + mid + trail_atoms


def _arrange_branch(stars: list[int], pattern: str) -> list[int]:
    odds = [s for s in stars if s % 2 == 1]
    evens = [s for s in stars if s % 2 == 0]
    oi, ei = 0, 0
    out = []
    for ch in pattern:
        if ch == "o":
            out.append(odds[oi])
            oi += 1
        else:
            out.append(evens[ei])
            ei += 1
    return out


def reduce_odd_branches_lemma21(odd_branches: list[tuple[int, list[int]]]):
    b_ord0, b_ord12, b_ord21, b_ord23, b_pure = [], [], [], [], []
    for idx, st in odd_branches:
        a = sum(1 for s in st if s % 2 == 1)
        b = len(st) - a
        if a % 2 == 1:
            if b % 4 == 0 or a >= 3:
                b_ord0.append((idx, st, a, b))
            else:
                b_ord12.append((idx, st, a, b))
        else:
            if a == 0:
                b_pure.append((idx, st, a, b))
            elif b % 4 == 1:
                b_ord21.append((idx, st, a, b))
            else:
                b_ord23.append((idx, st, a, b))

    ordered: list[tuple[int, list[int]]] = []
    factors: list[str] = []

    for idx, st, a, b in b_ord0:
        if b % 4 == 0:
            q = b // 4
            ordered.append((idx, _arrange_branch(st, "o" * a + "eeee" * q)))
            factors.extend(["o"] * a + ["eeee"] * q)
        else:
            q = (b - 2) // 4
            ordered.append((idx, _arrange_branch(st, "o" * (a - 3) + "eoooe" + "eeee" * q)))
            factors.extend(["o"] * (a - 3) + ["eoooe"] + ["eeee"] * q)

    while len(b_ord12) >= 2:
        i1, s1, _, b1 = b_ord12.pop()
        i2, s2, _, b2 = b_ord12.pop()
        q1, q2 = (b1 - 2) // 4, (b2 - 2) // 4
        ordered.append((i1, _arrange_branch(s1, "eeee" * q1 + "eoe")))
        ordered.append((i2, _arrange_branch(s2, "eoe" + "eeee" * q2)))
        factors.extend(["eeee"] * q1 + ["eoeeoe"] + ["eeee"] * q2)

    while b_ord21 and b_ord23:
        i1, s1, a1, b1 = b_ord21.pop()
        i2, s2, a2, b2 = b_ord23.pop()
        q1, q2 = (b1 - 1) // 4, (b2 - 3) // 4
        ordered.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * a1 + "e")))
        ordered.append((i2, _arrange_branch(s2, "e" + "o" * a2 + "ee" + "eeee" * q2)))
        factors.extend(["eeee"] * q1 + ["o"] * a1 + ["ee" + "o" * a2 + "ee"] + ["eeee"] * q2)

    while len(b_ord21) >= 2:
        i1, s1, a1, b1 = b_ord21.pop()
        i2, s2, a2, b2 = b_ord21.pop()
        q1, q2 = (b1 - 1) // 4, (b2 - 1) // 4
        ordered.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * (a1 - 2) + "oeo")))
        ordered.append((i2, _arrange_branch(s2, "ooe" + "o" * (a2 - 2) + "eeee" * q2)))
        factors.extend(["eeee"] * q1 + ["o"] * (a1 - 1) + ["eoooe"] + ["o"] * (a2 - 2) + ["eeee"] * q2)

    while len(b_ord23) >= 2:
        i1, s1, a1, b1 = b_ord23.pop()
        i2, s2, a2, b2 = b_ord23.pop()
        q1, q2 = (b1 - 3) // 4, (b2 - 3) // 4
        ordered.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * (a1 - 2) + "eeoeo")))
        ordered.append((i2, _arrange_branch(s2, "eeooe" + "o" * (a2 - 2) + "eeee" * q2)))
        factors.extend(["eeee"] * q1 + ["o"] * (a1 - 2) + ["eeoeoeeooe"] + ["o"] * (a2 - 2) + ["eeee"] * q2)

    rem_2g = b_ord21 + b_ord23
    e_tail = 0
    if not rem_2g:
        if b_ord12:
            i1, s1, _, b1 = b_ord12[0]
            q1 = (b1 - 2) // 4
            ordered.append((i1, _arrange_branch(s1, "eeee" * q1 + "oee")))
            factors.extend(["eeee"] * q1 + ["o"])
            e_tail += 2
        for ip, sp, _, bp in b_pure:
            ordered.append((ip, list(sp)))
            e_tail += bp
    elif not b_ord12:
        i2, s2, a2, b2 = rem_2g[0]
        ordered.append((i2, _arrange_branch(s2, "o" * a2 + "e" * b2)))
        factors.extend(["o"] * a2)
        e_tail += b2
        for ip, sp, _, bp in b_pure:
            ordered.append((ip, list(sp)))
            e_tail += bp
    else:
        i1, s1, _, b1 = b_ord12[0]
        q1 = (b1 - 2) // 4
        i2, s2, a2, b2 = rem_2g[0]
        if b2 >= 3:
            ordered.append((i1, _arrange_branch(s1, "eeee" * q1 + "oee")))
            ordered.append((i2, _arrange_branch(s2, "o" * a2 + "ee" + "e" * (b2 - 2))))
            factors.extend(["eeee"] * q1 + ["o", "ee" + "o" * a2 + "ee"])
            e_tail += b2 - 2
            for ip, sp, _, bp in b_pure:
                ordered.append((ip, list(sp)))
                e_tail += bp
        elif b_pure:
            ordered.append((i1, _arrange_branch(s1, "eeee" * q1 + "oee")))
            ordered.append((i2, _arrange_branch(s2, "o" * a2 + "e")))
            ip0, sp0, _, bp0 = b_pure[0]
            ordered.append((ip0, list(sp0)))
            factors.extend(["eeee"] * q1 + ["o", "ee" + "o" * a2 + "ee"])
            e_tail += bp0 - 1
            for ip, sp, _, bp in b_pure[1:]:
                ordered.append((ip, list(sp)))
                e_tail += bp
        else:
            ordered.append((i2, _arrange_branch(s2, "o" * (a2 - 2) + "eoo")))
            ordered.append((i1, _arrange_branch(s1, "oee" + "eeee" * q1)))
            factors.extend(["o"] * (a2 - 2) + ["eoooe"] + ["eeee"] * q1)
            e_tail += 1

    factors.extend(["eeee"] * (e_tail // 4))
    return ordered, factors, e_tail % 4


def _reduce_odd_branches_330_even_E(odd_branches: list[tuple[int, list[int]]]):
    b_ord0, b_ord12, b_ord21, b_ord23, b_pure1, b_pure3 = [], [], [], [], [], []
    for idx, st in odd_branches:
        a = sum(1 for s in st if s % 2 == 1)
        b = len(st) - a
        if a % 2 == 1:
            if b % 4 == 0 or a >= 3:
                b_ord0.append((idx, st, a, b))
            else:
                b_ord12.append((idx, st, a, b))
        else:
            if a == 0:
                (b_pure1 if b % 4 == 1 else b_pure3).append((idx, st, a, b))
            elif b % 4 == 1:
                b_ord21.append((idx, st, a, b))
            else:
                b_ord23.append((idx, st, a, b))

    pre_branches: list[tuple[int, list[int]]] = []
    pre_factors: list[str] = []

    while len(b_ord0) >= 2:
        for _ in range(2):
            idx, st, a, b = b_ord0.pop()
            if b % 4 == 0:
                q = b // 4
                pre_branches.append((idx, _arrange_branch(st, "o" * a + "eeee" * q)))
                pre_factors.extend(["o"] * a + ["eeee"] * q)
            else:
                q = (b - 2) // 4
                pre_branches.append((idx, _arrange_branch(st, "o" * (a - 3) + "eoooe" + "eeee" * q)))
                pre_factors.extend(["o"] * (a - 3) + ["eoooe"] + ["eeee"] * q)

    while len(b_ord12) >= 2:
        i1, s1, _, b1 = b_ord12.pop()
        i2, s2, _, b2 = b_ord12.pop()
        q1, q2 = (b1 - 2) // 4, (b2 - 2) // 4
        pre_branches.append((i1, _arrange_branch(s1, "eeee" * q1 + "eoe")))
        pre_branches.append((i2, _arrange_branch(s2, "eoe" + "eeee" * q2)))
        pre_factors.extend(["eeee"] * q1 + ["eoeeoe"] + ["eeee"] * q2)

    while b_ord21 and b_ord23:
        i1, s1, a1, b1 = b_ord21.pop()
        i2, s2, a2, b2 = b_ord23.pop()
        q1, q2 = (b1 - 1) // 4, (b2 - 3) // 4
        pre_branches.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * a1 + "e")))
        pre_branches.append((i2, _arrange_branch(s2, "e" + "o" * a2 + "ee" + "eeee" * q2)))
        pre_factors.extend(["eeee"] * q1 + ["o"] * a1 + ["ee" + "o" * a2 + "ee"] + ["eeee"] * q2)

    while len(b_ord21) >= 2:
        i1, s1, a1, b1 = b_ord21.pop()
        i2, s2, a2, b2 = b_ord21.pop()
        q1, q2 = (b1 - 1) // 4, (b2 - 1) // 4
        pre_branches.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * (a1 - 2) + "oeo")))
        pre_branches.append((i2, _arrange_branch(s2, "ooe" + "o" * (a2 - 2) + "eeee" * q2)))
        pre_factors.extend(["eeee"] * q1 + ["o"] * (a1 - 1) + ["eoooe"] + ["o"] * (a2 - 2) + ["eeee"] * q2)

    while len(b_ord23) >= 2:
        i1, s1, a1, b1 = b_ord23.pop()
        i2, s2, a2, b2 = b_ord23.pop()
        q1, q2 = (b1 - 3) // 4, (b2 - 3) // 4
        pre_branches.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * (a1 - 2) + "eeoeo")))
        pre_branches.append((i2, _arrange_branch(s2, "eeooe" + "o" * (a2 - 2) + "eeee" * q2)))
        pre_factors.extend(["eeee"] * q1 + ["o"] * (a1 - 2) + ["eeoeoeeooe"] + ["o"] * (a2 - 2) + ["eeee"] * q2)

    while b_pure1 and b_pure3:
        i1, s1, _, b1 = b_pure1.pop()
        i2, s2, _, b2 = b_pure3.pop()
        pre_branches.append((i1, list(s1)))
        pre_branches.append((i2, list(s2)))
        pre_factors.extend(["eeee"] * ((b1 + b2) // 4))

    while b_ord21 and b_pure3:
        i1, s1, a1, b1 = b_ord21.pop()
        i2, s2, _, b2 = b_pure3.pop()
        q1, q2 = (b1 - 1) // 4, (b2 - 3) // 4
        pre_branches.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * a1 + "e")))
        pre_branches.append((i2, list(s2)))
        pre_factors.extend(["eeee"] * q1 + ["o"] * a1 + ["eeee"] * (q2 + 1))

    while b_ord23 and b_pure1:
        i1, s1, a1, b1 = b_ord23.pop()
        i2, s2, _, b2 = b_pure1.pop()
        q1, q2 = (b1 - 3) // 4, (b2 - 1) // 4
        pre_branches.append((i1, _arrange_branch(s1, "eeee" * q1 + "o" * a1 + "eee")))
        pre_branches.append((i2, list(s2)))
        pre_factors.extend(["eeee"] * q1 + ["o"] * a1 + ["eeee"] * (q2 + 1))

    while len(b_pure1) >= 4:
        chunk = [b_pure1.pop() for _ in range(4)]
        for ix, sx, _, _ in chunk:
            pre_branches.append((ix, list(sx)))
        pre_factors.extend(["eeee"] * (sum(x[3] for x in chunk) // 4))

    while len(b_pure3) >= 4:
        chunk = [b_pure3.pop() for _ in range(4)]
        for ix, sx, _, _ in chunk:
            pre_branches.append((ix, list(sx)))
        pre_factors.extend(["eeee"] * (sum(x[3] for x in chunk) // 4))

    rem_2g = b_ord21 + b_ord23
    rem_pure = b_pure1 + b_pure3
    post_branches: list[tuple[int, list[int]]] = []
    post_nice: list[str] = []

    if b_ord12:
        istar, sstar, _, bstar = b_ord12[0]
        q = (bstar - 2) // 4
        post_branches.append((istar, _arrange_branch(sstar, "oee" + "eeee" * q)))
        post_nice.append("eeooooee")
        post_nice.extend(["eeee"] * q)
        open_e = 0
        closed_even_tail = True
        tail_o_now = 0
    else:
        istar, sstar, astar, bstar = b_ord0[0]
        if bstar >= 2:
            post_branches.append((istar, _arrange_branch(sstar, "o" * astar + "e" * bstar)))
            post_nice.append("ee" + "o" * (3 + astar) + "ee")
            rem_e_star = bstar - 2
            post_nice.extend(["eeee"] * (rem_e_star // 4))
            open_e = rem_e_star % 4
            closed_even_tail = True
            tail_o_now = 0
        else:
            post_branches.append((istar, list(sstar)))
            tail_o_now = 3 + astar
            closed_even_tail = False
            open_e = 0

    if not closed_even_tail:
        if not rem_2g and not rem_pure:
            return pre_branches, pre_factors, post_branches, post_nice, "ee" + "o" * tail_o_now
        if not rem_2g and len(rem_pure) == 2:
            for ip, sp, _, _ in rem_pure:
                post_branches.append((ip, list(sp)))
            tot_e = rem_pure[0][3] + rem_pure[1][3]
            post_nice.append("ee" + "o" * tail_o_now + "ee")
            rem_e = tot_e - 2
            post_nice.extend(["eeee"] * (rem_e // 4))
            r_end = rem_e % 4
            return pre_branches, pre_factors, post_branches, post_nice, ("e" * r_end if r_end else None)
        i2, s2, a2, b2 = rem_2g[0]
        ip0, sp0, _, bp0 = rem_pure[0]
        post_branches.append((ip0, list(sp0)))
        if bp0 >= 2:
            post_nice.append("ee" + "o" * tail_o_now + "ee")
            tot_mid_e = (bp0 - 2) + b2
            post_branches.append((i2, _arrange_branch(s2, "e" * b2 + "o" * a2)))
            post_nice.extend(["eeee"] * (tot_mid_e // 4) + ["o"] * a2)
        else:
            q2 = (b2 - 1) // 4
            post_branches.append((i2, _arrange_branch(s2, "e" + "eeee" * q2 + "o" * a2)))
            post_nice.append("ee" + "o" * tail_o_now + "ee")
            post_nice.extend(["eeee"] * q2 + ["o"] * a2)
        rem_e_end = 0
        for ip, sp, _, bp in rem_pure[1:]:
            post_branches.append((ip, list(sp)))
            rem_e_end += bp
        post_nice.extend(["eeee"] * (rem_e_end // 4))
        r_end = rem_e_end % 4
        return pre_branches, pre_factors, post_branches, post_nice, ("e" * r_end if r_end else None)

    if not rem_2g:
        for ip, sp, _, bp in rem_pure:
            post_branches.append((ip, list(sp)))
            open_e += bp
        post_nice.extend(["eeee"] * (open_e // 4))
        r_end = open_e % 4
        return pre_branches, pre_factors, post_branches, post_nice, ("e" * r_end if r_end else None)

    i2, s2, a2, b2 = rem_2g[0]
    ip0, sp0, _, bp0 = rem_pure[0]
    if open_e == 0:
        post_branches.append((i2, _arrange_branch(s2, "o" * a2 + "e" * b2)))
        post_nice.extend(["o"] * a2)
        tot_e = b2
        for ip, sp, _, bp in rem_pure:
            post_branches.append((ip, list(sp)))
            tot_e += bp
        post_nice.extend(["eeee"] * (tot_e // 4))
        r_end = tot_e % 4
        return pre_branches, pre_factors, post_branches, post_nice, ("e" * r_end if r_end else None)

    tot_mid_e = 2 + bp0 + b2
    post_branches.append((ip0, list(sp0)))
    post_branches.append((i2, _arrange_branch(s2, "e" * b2 + "o" * a2)))
    post_nice.extend(["eeee"] * (tot_mid_e // 4) + ["o"] * a2)
    rem_e_end = 0
    for ip, sp, _, bp in rem_pure[1:]:
        post_branches.append((ip, list(sp)))
        rem_e_end += bp
    post_nice.extend(["eeee"] * (rem_e_end // 4))
    r_end = rem_e_end % 4
    return pre_branches, pre_factors, post_branches, post_nice, ("e" * r_end if r_end else None)


def _execute_adj_labeling(
    l1_branches_stars: list[list[int]],
    stage1_steps: list[tuple[int, int]],
    stage2_atoms: list[str],
    center_leaves: int,
) -> tuple[dict[int, set[int]], int]:
    D = len(l1_branches_stars)
    m_half = (D - 1) // 2
    M = sum(len(st) for st in l1_branches_stars)
    S = sum(s for st in l1_branches_stars for s in st)
    N = D + M + S
    N_tot = N + center_leaves

    adj: dict[int, set[int]] = {x: set() for x in range(N_tot + 1)}

    def add_edge(u: int, v: int):
        adj[u].add(v)
        adj[v].add(u)

    for cl_i in range(center_leaves):
        add_edge(0, N + 1 + cl_i)

    l1_lbls = []
    for i in range(D):
        lbl = (N - (i // 2)) if (i % 2 == 0) else (1 + (i // 2))
        l1_lbls.append(lbl)
        add_edge(0, lbl)

    lo, hi = m_half + 1, N - m_half - 1
    lo_s1_start, hi_s1_start = lo, hi
    w1_first_lbl = m_half + 1
    owner_of_l2_lbl: dict[int, int] = {}

    for step_idx, (u_slot, dep) in enumerate(stage1_steps):
        u_lbl = l1_lbls[u_slot]
        nxt_lbl = l1_lbls[stage1_steps[step_idx + 1][0]] if step_idx + 1 < len(stage1_steps) else w1_first_lbl
        dlt = (u_lbl + nxt_lbl) - (lo + hi)
        take_lo = (dep + dlt) // 2
        take_hi = (dep - dlt) // 2
        for x in range(lo, lo + take_lo):
            owner_of_l2_lbl[x] = u_slot
            add_edge(u_lbl, x)
        for x in range(hi - take_hi + 1, hi + 1):
            owner_of_l2_lbl[x] = u_slot
            add_edge(u_lbl, x)
        lo += take_lo
        hi -= take_hi

    Q1 = (M - 1) // 2
    stage2_lbls = []
    for k_off in range(Q1):
        stage2_lbls.append(lo_s1_start + k_off)
        stage2_lbls.append(hi_s1_start - k_off)
    stage2_lbls.append(lo_s1_start + Q1)

    branch_ptr = [0] * D
    stage2_star_sizes = []
    for lbl in stage2_lbls:
        b_id = owner_of_l2_lbl[lbl]
        s_idx = branch_ptr[b_id]
        branch_ptr[b_id] += 1
        stage2_star_sizes.append(l1_branches_stars[b_id][s_idx])

    offset = 0
    for a_idx, atom in enumerate(stage2_atoms):
        la = len(atom)
        is_final = a_idx == len(stage2_atoms) - 1
        wk = closed_form_nice_walk(atom) if not is_final else closed_form_att_walk(atom)
        rem_loc = list(stage2_star_sizes[offset : offset + la])
        tot_vis = Counter(wk)
        seen_vis = Counter()
        ext_w = (0,) + wk + ((la + 1,) if not is_final else ())
        limit = len(wk) if not is_final else len(wk) - 1
        for s_i in range(limit):
            u_loc = wk[s_i]
            v_loc = ext_w[s_i + 2]
            seen_vis[u_loc] += 1
            lb = abs(v_loc - ext_w[s_i]) // 2
            if seen_vis[u_loc] < tot_vis[u_loc]:
                dep = lb if lb > 0 else 2
                rem_loc[u_loc - 1] -= dep
            else:
                dep = rem_loc[u_loc - 1]
                rem_loc[u_loc - 1] = 0
            u_lbl = stage2_lbls[offset + u_loc - 1]
            nxt_lbl = stage2_lbls[offset + v_loc - 1]
            dlt = (u_lbl + nxt_lbl) - (lo + hi)
            take_lo = (dep + dlt) // 2
            take_hi = (dep - dlt) // 2
            for x in range(lo, lo + take_lo):
                add_edge(u_lbl, x)
            for x in range(hi - take_hi + 1, hi + 1):
                add_edge(u_lbl, x)
            lo += take_lo
            hi -= take_hi
        if is_final:
            u_last = wk[-1]
            u_lbl = stage2_lbls[offset + u_last - 1]
            for x in range(lo, hi + 1):
                add_edge(u_lbl, x)
            lo = hi + 1
        offset += la

    return adj, 0


def _match_g4_block(blk: list[list[int]], w8: str, g4_list) -> tuple[list[list[int]], tuple[int, ...], tuple[int, ...]]:
    e_counts = [sum(1 for s in br if s % 2 == 0) for br in blk]
    target_sorted = sorted(e_counts)
    for gw, g_walk, g_deps in g4_list:
        slot_es = [sum(1 for i, ch in enumerate(gw) if ch == str(p) and w8[i] == "e") for p in (1, 2, 3, 4)]
        if sorted(slot_es) == target_sorted:
            used = [False] * 4
            arranged_4 = []
            for p_idx in range(4):
                need_e = slot_es[p_idx]
                chosen_b = -1
                for b_i in range(4):
                    if not used[b_i] and e_counts[b_i] == need_e:
                        chosen_b = b_i
                        used[b_i] = True
                        break
                pat_p = "".join(w8[i] for i, ch in enumerate(gw) if ch == str(p_idx + 1))
                arranged_4.append(_arrange_branch(blk[chosen_b], pat_p))
            return arranged_4, g_walk, g_deps
    raise ValueError(f"No G4 match for w8={w8!r} e_counts={e_counts}")


def _build_4t2(even_branches: list[list[int]], odd_branches: list[list[int]], center_leaves: int):
    g4_list, qe_map, q2_map, qr_map, _ = _load_certificates()
    t = len(even_branches) // 4
    even_q_blocks = []
    odd_q_blocks = []
    for j in range(t):
        blk = even_branches[4 * j : 4 * (j + 1)]
        q = sum(1 for br in blk for s in br if s % 2 == 0)
        if q % 2 == 0:
            even_q_blocks.append((q, blk))
        else:
            odd_q_blocks.append((q, blk))

    l1_branches_stars: list[list[int]] = []
    stage1_steps: list[tuple[int, int]] = []
    stage2_atoms: list[str] = []

    def append_block(blk, w8):
        arr4, g_walk, g_deps = _match_g4_block(blk, w8, g4_list)
        base_idx = len(l1_branches_stars)
        l1_branches_stars.extend(arr4)
        for u_loc, dep in zip(g_walk, g_deps):
            stage1_steps.append((base_idx + u_loc - 1, dep))

    for q, blk in even_q_blocks:
        w8, facs = qe_map[q]
        append_block(blk, w8)
        stage2_atoms.extend(facs)

    idx_odd = 0
    while idx_odd + 1 < len(odd_q_blocks):
        q1, blk1 = odd_q_blocks[idx_odd]
        q2, blk2 = odd_q_blocks[idx_odd + 1]
        idx_odd += 2
        w8_1, w8_2, facs16 = q2_map[(q1, q2)]
        append_block(blk1, w8_1)
        append_block(blk2, w8_2)
        stage2_atoms.extend(facs16)

    odd_indexed = [(i, list(st)) for i, st in enumerate(odd_branches)]
    ord_odd, odd_nice_facs, r = reduce_odd_branches_lemma21(odd_indexed)
    for _, st_odd in ord_odd:
        slot_id = len(l1_branches_stars)
        l1_branches_stars.append(st_odd)
        stage1_steps.append((slot_id, len(st_odd)))
    stage2_atoms.extend(odd_nice_facs)

    if idx_odd == len(odd_q_blocks):
        if r > 0:
            stage2_atoms.append("e" * r)
    else:
        q_last, blk_last = odd_q_blocks[idx_odd]
        _, facs_qr = qr_map[(q_last, r)]
        wL = "".join(facs_qr)
        w8_last = wL[r:]
        append_block(blk_last, w8_last)
        stage2_atoms.extend(facs_qr)

    return _execute_adj_labeling(l1_branches_stars, stage1_steps, stage2_atoms, center_leaves)


def _build_conj62(even_branches: list[list[int]], odd_branches: list[list[int]], center_leaves: int):
    _, _, _, _, c62_map = _load_certificates()
    ev_info = []
    for idx_e, st in enumerate(even_branches):
        tname, a_oo, b_ee = classify_even_parent(st)
        ev_info.append((tname, a_oo, b_ee, idx_e, list(st)))
    prof_key = tuple(sorted((x[0] for x in ev_info), key=lambda nm: TYPE_ORDER[nm]))

    odd_indexed = [(i, list(st)) for i, st in enumerate(odd_branches)]
    ord_odd, odd_nice_facs, r = reduce_odd_branches_lemma21(odd_indexed)
    cert = c62_map[prof_key][r]

    if cert[0] == "SPECIAL_330_EVEN_E":
        pool_by_t: dict[str, list] = {}
        for item in ev_info:
            pool_by_t.setdefault(item[0], []).append(item)
        p1 = pool_by_t["P_40"].pop(0)
        p2 = pool_by_t["P_04"].pop(0)
        p3 = pool_by_t["P_02"].pop(0)
        p4 = pool_by_t["P_40"].pop(0)
        ev_four = [p1, p2, p3, p4]
        a1, b2, b3, a4 = p1[1], p2[2], p3[2], p4[1]

        pre_b, pre_f, post_b, post_nice, post_tail = _reduce_odd_branches_330_even_E(odd_indexed)
        l1_branches_stars: list[list[int]] = []
        stage1_steps: list[tuple[int, int]] = []
        for _, st_arr in pre_b:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_arr)
            stage1_steps.append((slot_id, len(st_arr)))
        base_ev = len(l1_branches_stars)
        for _, _, _, _, st_ev in ev_four:
            l1_branches_stars.append(list(st_ev))
        g_walk_330 = (1, 2, 1, 2, 1, 4, 3, 4)
        g_deps_330 = (1 + 2 * a1, 2 + 4 * b2, 2, 2, 1, 1 + 2 * a4, 2 + 4 * b3, 3)
        for u_loc, dep in zip(g_walk_330, g_deps_330):
            stage1_steps.append((base_ev + u_loc - 1, dep))
        for _, st_arr in post_b:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_arr)
            stage1_steps.append((slot_id, len(st_arr)))

        even_prefix_atoms = (
            ["o"] * (1 + 2 * a1)
            + ["eeee"] * b2
            + ["eeooee"]
            + ["o"] * (2 + 2 * a4)
            + ["eeee"] * b3
        )
        stage2_atoms = pre_f + even_prefix_atoms + post_nice + ([post_tail] if post_tail else [])
        return _execute_adj_labeling(l1_branches_stars, stage1_steps, stage2_atoms, center_leaves)

    mode, perm_names, g_walk, g_deps, _, base_facs, is_all_nice, o_choices, e_choices = cert
    pool_by_t = {}
    for item in ev_info:
        pool_by_t.setdefault(item[0], []).append(item)
    ev_four = [pool_by_t[nm].pop(0) for nm in perm_names]

    deps_pumped = list(g_deps)
    shift_r = 0 if mode == "FIRST" else r
    pumped_ops = []
    for p_i in range(4):
        _, a_oo, b_ee, _, _ = ev_four[p_i]
        if a_oo > 0:
            st_o, pos_o = o_choices[p_i]
            deps_pumped[st_o] += 2 * a_oo
            pumped_ops.append((st_o, "oo", a_oo, pos_o + shift_r))
        if b_ee > 0:
            st_e, pos_e = e_choices[p_i]
            deps_pumped[st_e] += 4 * b_ee
            pumped_ops.append((st_e, "eeee", b_ee, pos_e + shift_r))

    pumped_ops.sort(key=lambda x: (x[0], 0 if x[1] == "eeee" else 1))

    fac_starts = []
    acc_len = 0
    for at in base_facs:
        fac_starts.append((acc_len, acc_len + len(at), at))
        acc_len += len(at)

    per_fac_ins: list[list[tuple[int, str]]] = [[] for _ in base_facs]
    for _, blk_kind, cnt_blk, w_pos in pumped_ops:
        chosen_f = None
        for f_idx, (fa, fb, at) in enumerate(fac_starts):
            if fa <= w_pos <= fb:
                rel = w_pos - fa
                is_term_f = (not is_all_nice) and (f_idx == len(base_facs) - 1)
                spec_e, spec_o = _atom_allowed_sets(at, is_term_f)
                allowed = spec_e if blk_kind == "eeee" else spec_o
                if rel in allowed:
                    chosen_f = (f_idx, rel)
                    break
        f_idx, rel = chosen_f
        for _ in range(cnt_blk):
            per_fac_ins[f_idx].append((rel, blk_kind))

    pumped_even_region_atoms: list[str] = []
    for f_idx, at in enumerate(base_facs):
        is_term_f = (not is_all_nice) and (f_idx == len(base_facs) - 1)
        pumped_even_region_atoms.extend(_decompose_pumped_atom(at, per_fac_ins[f_idx], is_term_f))

    cw_pumped = "".join(pumped_even_region_atoms)[shift_r:]

    f_c = {0: 0, 1: 0, 2: -1, 3: 1, 4: -2, 5: 2}
    ext_g = (0,) + g_walk + (5,)
    pbs = []
    co = 0
    for idx_s, u_s in enumerate(g_walk):
        no = f_c[u_s] + f_c[ext_g[idx_s + 2]]
        pbs.append((u_s, no - co))
        co = no

    Mn = sum(deps_pumped)
    Lp, Rp = 0, Mn - 1
    own = {}
    for (uu, dlt), dv in zip(pbs, deps_pumped):
        pl = (dv + dlt) // 2
        qr = (dv - dlt) // 2
        for x in range(Lp, Lp + pl):
            own[x] = uu
        for x in range(Rp - qr + 1, Rp + 1):
            own[x] = uu
        Lp += pl
        Rp -= qr
    ctx = []
    for k_off in range(Mn // 2):
        ctx.append(Mn - 1 - k_off)
        ctx.append(k_off)
    gw_pumped = "".join(str(own[x]) for x in ctx)

    par_demands: dict[int, list[str]] = {1: [], 2: [], 3: [], 4: []}
    for ch_p, ch_par in zip(gw_pumped, cw_pumped):
        par_demands[int(ch_p)].append(ch_par)
    ev_arranged = [_arrange_branch(ev_four[p_i][4], "".join(par_demands[p_i + 1])) for p_i in range(4)]

    l1_branches_stars = []
    stage1_steps = []
    if mode == "FIRST":
        l1_branches_stars.extend(ev_arranged)
        for u_loc, dep in zip(g_walk, deps_pumped):
            stage1_steps.append((u_loc - 1, dep))
        for _, st_odd in ord_odd:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_odd)
            stage1_steps.append((slot_id, len(st_odd)))
        stage2_atoms = pumped_even_region_atoms + odd_nice_facs + (["e" * r] if r else [])
    else:
        for _, st_odd in ord_odd:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_odd)
            stage1_steps.append((slot_id, len(st_odd)))
        base_ev = len(l1_branches_stars)
        l1_branches_stars.extend(ev_arranged)
        for u_loc, dep in zip(g_walk, deps_pumped):
            stage1_steps.append((base_ev + u_loc - 1, dep))
        stage2_atoms = odd_nice_facs + pumped_even_region_atoms

    return _execute_adj_labeling(l1_branches_stars, stage1_steps, stage2_atoms, center_leaves)


def select(bs: tuple[tuple[int, ...], ...], r: int, prefer_mode: str | None = None):
    if len(bs) < 5 or len(bs) % 2 == 0:
        return None
    if not all(len(b) >= 1 and all(s >= 1 for s in b) for b in bs):
        return None
    even_bs = [list(b) for b in bs if len(b) % 2 == 0]
    odd_bs = [list(b) for b in bs if len(b) % 2 == 1]
    if not odd_bs:
        return None
    if prefer_mode == "4t2":
        if len(even_bs) >= 4 and len(even_bs) % 4 == 0 and all(len(b) == 2 for b in even_bs):
            return ("4t2", even_bs, odd_bs, r)
        return None
    if len(even_bs) == 4:
        return ("conj62", even_bs, odd_bs, r)
    if len(even_bs) >= 8 and len(even_bs) % 4 == 0 and all(len(b) == 2 for b in even_bs):
        return ("4t2", even_bs, odd_bs, r)
    return None


def build(plan) -> tuple[dict[int, set[int]], int]:
    tag, even_bs, odd_bs, r = plan
    if tag == "4t2":
        return _build_4t2(even_bs, odd_bs, r)
    if tag == "conj62":
        return _build_conj62(even_bs, odd_bs, r)
    raise ValueError(f"Unknown superdock62 plan tag: {tag!r}")


def construct_graceful_labeling(edges, prefer_mode: str | None = None):
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    orig, bs = ext._parse(list(edges))
    r = len(orig[-1])
    plan = select(tuple(bs), r, prefer_mode=prefer_mode)
    if plan is None:
        raise ValueError(f"Outside Superdock Conjecture 6.2 / 4t2 scope: {bs!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))
