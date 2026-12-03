"""Independent, zero-trust referee & adversarial stress-tester for proofs/construct_labeling.py.

Owned exclusively by @verifier.
Performs:
  1. Full AST & static integrity audit of all .py files in proofs/.
  2. Independent re-implementation of EVERY theorem hypothesis from proofs/main_proof.md
     (verifying exact equivalence with is_in_theorem_scope — catching any silent scope narrowing!).
  3. Exhaustive verification across ALL 11,404 non-isomorphic diameter-6 trees (n=6..16)
     and optionally n=17 (10,263 more trees).
  4. Full verification across the 1,179 adversarial extremal trees + 1,500+ newly synthesized
     theorem-targeted corner-case & high-scale adversarial trees (up to n ~ 1000).
  5. Vertex-ID permutation invariance (0..n shuffled, shifted integers, string IDs),
     determinism, runtime scaling, and per-theorem K1-K10 novelty breakdown.
"""

from __future__ import annotations

from collections import Counter
import hashlib
import importlib.util
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Hashable

from adversarial_generator import (
    Depth3BranchSpec,
    TestCase,
    build_diameter6_edges,
    enumerate_diameter6_trees,
    generate_adversarial_suite,
    permute_vertex_ids,
)
from novelty_classifier import classify_diameter6_novelty
from verify_graceful import (
    analyze_diameter6_tree,
    audit_script_integrity,
    verify_graceful_labeling,
)


PROOFS_DIR = Path(__file__).resolve().parent.parent / "proofs"
SCRIPT_PATH = PROOFS_DIR / "construct_labeling.py"
PROOF_MD_PATH = PROOFS_DIR / "main_proof.md"


def load_prover_module():
    spec = importlib.util.spec_from_file_location("prover_construct_labeling", SCRIPT_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# =============================================================================
# INDEPENDENT PAPER-SPEC HYPOTHESIS CHECKER (derived directly from main_proof.md)
# =============================================================================
def _paper_lemma6(p1: int, stars: tuple[int, ...]) -> bool:
    """Lemma 6 (main_proof.md lines 288-291)."""
    m_plus = len(stars)
    m1 = p1 + m_plus
    if m_plus == 1:
        return True
    if m1 % 2 == 1:
        return True
    if m1 >= 4 and all(s >= 2 and s % 2 == 0 for s in stars):
        for bal in (0, 1, 2):
            if (m_plus - bal) % 2 == 0:
                k_R = (m_plus - bal) // 2
                k_L = k_R + bal
                if 1 <= k_R <= m1 // 2 - 1 and 2 <= k_L <= m1 // 2 + 1:
                    if (k_L, k_R) == (3, 1) and max(stars) < 4:
                        continue
                    return True
    return False


def _paper_thm1A(A_specs: list[Depth3BranchSpec], B_stars: tuple[int, ...]) -> bool:
    """Theorem 1A (main_proof.md line 359)."""
    m = len(A_specs)
    if len(B_stars) != 0 or m < 3 or m % 2 != 1:
        return False
    return all(p == 0 and all(s >= 2 and s % 2 == 0 for s in st) for p, st in A_specs)


def _paper_thm1B(A_specs: list[Depth3BranchSpec], B_stars: tuple[int, ...]) -> bool:
    """Theorem 1B (main_proof.md lines 376-380)."""
    m, k = len(A_specs), len(B_stars)
    if m < 1 or k < 1 or (m + k) % 2 != 1:
        return False
    if not all(p == 0 and all(s >= 2 and s % 2 == 0 for s in st) for p, st in A_specs):
        return False
    O_A = sum(1 for _, st in A_specs if len(st) % 2 == 1)
    E_A = m - O_A
    E_B = sum(1 for t in B_stars if t % 2 == 0)
    M_A = sum(len(st) for _, st in A_specs)
    if E_A % 2 != 0:
        return False
    # B1
    if E_A % 4 == 0 and O_A % 2 == 0:
        return not (E_B % 2 == 1 and M_A < 4)
    # B2
    if E_A % 4 == 2 and O_A % 2 == 0 and O_A >= 2:
        return True
    # B3
    if E_A % 4 == 0 and O_A % 2 == 1:
        return (E_B % 4 == 0) or (E_B % 4 == 1 and M_A >= 3)
    # B4
    if E_A % 4 == 2 and O_A % 2 == 1:
        return (E_B % 4 == 0) or (E_B % 4 == 1 and M_A >= 3)
    return False


def _paper_thm1C(A_specs: list[Depth3BranchSpec], B_stars: tuple[int, ...]) -> bool:
    """Theorem 1C (main_proof.md lines 410-413)."""
    m = len(A_specs)
    if len(B_stars) != 0 or m < 4 or m % 2 != 0:
        return False
    if not all(p == 0 and len(st) >= 2 and all(s >= 2 and s % 2 == 0 for s in st) for p, st in A_specs):
        return False
    odd_ms = [len(st) for _, st in A_specs if len(st) % 2 == 1]
    even_ms = [len(st) for _, st in A_specs if len(st) % 2 == 0]
    O, E = len(odd_ms), len(even_ms)
    # Case 1: E >= 5, and if O == 0 and m % 4 == 0 then at least one m_i % 4 == 0
    if E >= 5:
        if not (O == 0 and m % 4 == 0 and not any(mi % 4 == 0 for mi in even_ms)):
            return True
    # Case 2: O >= 2 and 1 <= E <= 4, and if (m, O, E) == (6, 2, 4) then ...
    if O >= 2 and 1 <= E <= 4:
        if (m, O, E) == (6, 2, 4):
            rhs = ((odd_ms[0] + odd_ms[1]) // 2 + sum(mi // 2 for mi in even_ms)) % 2
            if any((mi // 2) % 2 == rhs for mi in even_ms):
                return True
        else:
            return True
    # Case 3: m == 4, O == 0, E == 4, at least one m_i % 4 == 0
    if m == 4 and O == 0 and E == 4 and any(mi % 4 == 0 for mi in even_ms):
        return True
    return False


def _paper_thm2A(A_specs: list[Depth3BranchSpec], B_stars: tuple[int, ...]) -> bool:
    """Theorem 2A (main_proof.md lines 447-450)."""
    m, k = len(A_specs), len(B_stars)
    if m < 1 or (m + k) < 3 or (m + k) % 2 != 1:
        return False
    if not all(p == 0 and all(s >= 1 and s % 2 == 1 for s in st) for p, st in A_specs):
        return False
    O_A = sum(1 for _, st in A_specs if len(st) % 2 == 1)
    E_A = m - O_A
    E_B = sum(1 for t in B_stars if t % 2 == 0)
    if E_A % 2 != 0:
        return False
    if k == 0:
        return True
    if k % 2 == 1:
        return (E_B % 2 == 0) and (E_A % 4 == 0 or O_A >= 2)
    return E_B % 4 == 0


def _paper_thm2B(A_specs: list[Depth3BranchSpec], B_stars: tuple[int, ...]) -> bool:
    """Theorem 2B (main_proof.md lines 501-514)."""
    m, k = len(A_specs), len(B_stars)
    if m < 1 or (m + k) < 3 or (m + k) % 2 != 1:
        return False
    G_odd, G_mix, G_even, G_l2 = [], [], [], []
    for p, st in A_specs:
        if p >= 1:
            G_l2.append(p + len(st))
            G_l2_stars = st
        elif all(s % 2 == 1 for s in st):
            G_odd.append(len(st))
        elif all(s % 2 == 0 for s in st):
            G_even.append(len(st))
        else:
            G_mix.append(len(st))
    if len(G_mix) > 1 or len(G_l2) > 1:
        return False
    if G_l2 and (G_mix or G_even):
        if not all(s % 2 == 0 and s >= 2 for s in G_l2_stars):
            return False
    groups: list[tuple[str, list[int]]] = []
    if G_odd:
        groups.append(("A", G_odd))
    if G_mix:
        groups.append(("A", G_mix))
    if G_even:
        groups.append(("A", G_even))
    if G_l2:
        groups.append(("A", G_l2))
    if B_stars:
        groups.append(("B", list(B_stars)))

    bal_map = {"R0": 0, "L1": 1, "Rm1": -1, "L0": 0}

    def tau(s: str, Og: int, Eg: int) -> str | None:
        if Eg % 2 != 0:
            return None
        if Eg % 4 == 0:
            if Og % 2 == 0:
                return s
            return {"R0": "L1", "L1": "R0", "Rm1": "L0", "L0": "Rm1"}[s]
        if s == "L1":
            return "Rm1" if Og % 2 == 0 else "L0"
        if s == "Rm1":
            return "L1" if Og % 2 == 0 else "R0"
        if Og == 0:
            return None
        if s == "R0":
            return "Rm1" if Og % 2 == 1 else "L0"
        return "L1" if Og % 2 == 1 else "R0"

    state = "R0"
    a_bounds = [state]
    for kind, degs in groups:
        Og = sum(1 for d in degs if d % 2 == 1)
        Eg = len(degs) - Og
        nxt = tau(state, Og, Eg)
        if nxt is None:
            return False
        state = nxt
        if kind == "A":
            a_bounds.append(state)
    if state == "L1" and all(bal_map[s] in (0, 1) for s in a_bounds):
        return True
    if state == "Rm1" and all(bal_map[s] in (-1, 0) for s in a_bounds):
        return True
    return False


def _paper_thm2C(A_specs: list[Depth3BranchSpec], B_stars: tuple[int, ...]) -> bool:
    """Theorem 2C (main_proof.md lines 529-536)."""
    if len(A_specs) != 2 or len(B_stars) != 0:
        return False
    for i1, i2 in ((0, 1), (1, 0)):
        p1, st1 = A_specs[i1]
        p2, st2 = A_specs[i2]
        if p2 != 0 or p1 not in (0, 1):
            continue
        m1 = p1 + len(st1)
        m2 = len(st2)
        if m2 > m1 or (m1 + m2) % 2 != 0:
            continue
        M = m1 + m2
        a = M // 2 + 1
        if (m2 % 2 == 1) and (a % 2 == 1):
            continue
        o1 = sum(1 for s in st1 if s % 2 == 1)
        o2 = sum(1 for s in st2 if s % 2 == 1)
        O_tot = o1 + o2
        L_pre = math.ceil(O_tot / 2)
        n2 = n1 = n0 = 0
        for x in range(1, a):
            y = a - x
            if x >= y:
                continue
            if y <= L_pre:
                n2 += 1
            elif x <= L_pre:
                n1 += 1
            else:
                n0 += 1
        rem = m2 // 2
        ind = 1 if (m2 % 2 == 1 and (a // 2) <= L_pre) else 0
        need = o2 - ind
        if need < 0:
            continue
        lhs = max(0, math.ceil((need - n1) / 2), need - rem)
        rhs = min(n2, need // 2, n0 + need - rem)
        if lhs <= rhs:
            return True
    return False


def paper_core_0_centered(A_specs: list[Depth3BranchSpec], B_stars: tuple[int, ...]) -> list[str]:
    """Return all paper core theorems matching (A_specs, B_stars)."""
    hits: list[str] = []
    if len(A_specs) == 1 and len(B_stars) == 0:
        if _paper_lemma6(*A_specs[0]):
            hits.append("Lemma6")
        return hits
    if _paper_thm1A(A_specs, B_stars):
        hits.append("Thm1A")
    if _paper_thm1B(A_specs, B_stars):
        hits.append("Thm1B")
    if _paper_thm1C(A_specs, B_stars):
        hits.append("Thm1C")
    if _paper_thm2A(A_specs, B_stars):
        hits.append("Thm2A")
    if _paper_thm2B(A_specs, B_stars):
        hits.append("Thm2B")
    if _paper_thm2C(A_specs, B_stars):
        hits.append("Thm2C")
    return hits


def paper_in_scope(edges: tuple[tuple[int, int], ...]) -> tuple[bool, list[str]]:
    """Independent paper-spec check for Theorems 1A-1C & 2A-2D."""
    prof = analyze_diameter6_tree(edges)
    A_specs = list(prof.depth3_branches)
    B_stars = prof.depth2_stars
    direct = paper_core_0_centered(A_specs, B_stars)
    if direct:
        return True, direct
    # Theorem 2D: wrap 1 caterpillar A_i or 1 star B_j
    for i, (_, st) in enumerate(A_specs):
        if len(st) == 1:
            rem_A = A_specs[:i] + A_specs[i + 1 :]
            c_hits = paper_core_0_centered(rem_A, B_stars)
            if c_hits:
                return True, [f"Thm2D_wrapA({h})" for h in c_hits]
    for j in range(len(B_stars)):
        rem_B = B_stars[:j] + B_stars[j + 1 :]
        c_hits = paper_core_0_centered(A_specs, rem_B)
        if c_hits:
            return True, [f"Thm2D_wrapB({h})" for h in c_hits]
    return False, []


# =============================================================================
# TARGETED ADVERSARIAL GENERATOR FOR EVERY THEOREM & CORNER CASE IN main_proof.md
# =============================================================================
def generate_targeted_theorem_stress_cases() -> list[TestCase]:
    cases: list[TestCase] = []
    cid = 0

    def add(fam: str, d1: int, d2: list[int] | tuple[int, ...], d3: list[Depth3BranchSpec], desc: str) -> None:
        nonlocal cid
        edges = build_diameter6_edges(d1, d2, d3)
        cid += 1
        cases.append(TestCase(f"tgt_{fam}_{cid:04d}", fam, len(edges), edges, desc))

    # --- Theorem 1A targeted corners ---
    # Lemma 5d exact corner + neighbors: D=3, m=(2,1,1)
    for a2 in (2, 4, 6, 8, 20, 40):
        for b2 in (2, 4, 6, 12, 30):
            for s2, s3 in ((2, 2), (2, 4), (4, 2), (4, 6)):
                for r in (0, 1, 5):
                    if a2 > 8 and (b2 > 6 or r > 1):
                        continue
                    add("T1A_D3_corner", r, (), [(0, (a2, b2)), (0, (s2,)), (0, (s3,))],
                        f"D=3 m=(2,1,1) a2={a2},b2={b2},s2={s2},s3={s3},r={r}")
    # All 4 residues of E mod 4 across m=3,5,7,9,11,15 with O=0 and O>0
    for m in (3, 5, 7, 9, 11, 15):
        for E in range(0, m + 1):
            O = m - E
            # Mix m_i = 2 vs 4 vs 6 and odd m_i = 1 vs 3 vs 5
            d3: list[Depth3BranchSpec] = []
            for i in range(E):
                mi = 2 if (i % 3 == 0) else (4 if i % 3 == 1 else 6)
                d3.append((0, tuple(2 * ((i + j) % 3 + 1) for j in range(mi))))
            for i in range(O):
                mi = 1 if (i % 2 == 0) else 3
                d3.append((0, tuple(2 * ((i + j) % 4 + 1) for j in range(mi))))
            add("T1A_all_E_mod4", 0, (), d3, f"T1A m={m}, O={O}, E={E}")
            add("T1A_all_E_mod4", 3, (), d3, f"T1A m={m}, O={O}, E={E}, r=3")
    # O=0, E = 3 mod 4: ALL m_i == 2 vs ALL m_i == 4 vs 1 diff
    for E in (3, 7, 11, 15):
        add("T1A_O0_E3mod4", 0, (), [(0, (2, 2))] * E, f"E={E} all m_i=2")
        add("T1A_O0_E3mod4", 1, (), [(0, (4, 4, 4, 4))] * E, f"E={E} all m_i=4, r=1")
        add("T1A_O0_E3mod4", 2, (), [(0, (2, 2))] * (E - 1) + [(0, (2, 4, 6, 8))], f"E={E} (E-1)x2 + 1x4")
        add("T1A_O0_E3mod4", 0, (), [(0, (2, 4, 6, 8))] * (E - 1) + [(0, (2, 2))], f"E={E} (E-1)x4 + 1x2")

    # --- Theorem 1B targeted corners (B1, B2, B3, B4 x all E_B mod 4 + O_B=0) ---
    # B1: E_A % 4 == 0, O_A even, k odd
    for (O_A, E_A) in ((2, 0), (4, 0), (0, 4), (2, 4)):
        for m_val_odd in (1, 3):
            for (O_B, E_B) in ((1, 0), (3, 0), (0, 1), (2, 1), (1, 2), (3, 2), (0, 3), (2, 3), (0, 7), (1, 4), (0, 5)):
                d3 = [(0, tuple([2] * m_val_odd))] * O_A + [(0, (2, 4))] * E_A
                B = [1 + 2 * (i % 3) for i in range(O_B)] + [2 + 2 * (i % 3) for i in range(E_B)]
                if len(d3) >= 2 and (len(d3) + len(B)) % 2 == 1:
                    add("T1B_B1", 0, B, d3, f"B1 OA={O_A},EA={E_A},mo={m_val_odd},OB={O_B},EB={E_B}")
                    if O_B == 0:
                        add("T1B_B1", 2, B, d3, f"B1 OB=0 r=2 OA={O_A},EA={E_A},EB={E_B}")
    # B2: E_A % 4 == 2, O_A >= 2 even, k odd
    for (O_A, E_A) in ((2, 2), (4, 2), (2, 6)):
        for (O_B, E_B) in ((1, 0), (0, 1), (2, 1), (1, 2), (0, 3), (2, 3), (0, 7), (1, 4), (0, 5)):
            d3 = [(0, (2,))] * O_A + [(0, (2, 2))] * E_A
            B = [3] * O_B + [4] * E_B
            add("T1B_B2", 1, B, d3, f"B2 OA={O_A},EA={E_A},OB={O_B},EB={E_B}")
    # B3: E_A % 4 == 0, O_A odd, k even (E_B % 4 in {0, 1})
    for (O_A, E_A) in ((3, 0), (1, 4), (3, 4)):
        for (O_B, E_B) in ((2, 0), (4, 0), (1, 1), (3, 1), (2, 4), (1, 5), (0, 4)):
            d3 = [(0, (2,))] * O_A + [(0, (2, 4))] * E_A
            B = [1] * O_B + [2] * E_B
            add("T1B_B3", 0, B, d3, f"B3 OA={O_A},EA={E_A},OB={O_B},EB={E_B}")
    # B4: E_A % 4 == 2, O_A odd, k even (E_B % 4 in {0, 1})
    for (O_A, E_A) in ((1, 2), (3, 2), (1, 6)):
        for (O_B, E_B) in ((2, 0), (4, 0), (1, 1), (3, 1), (2, 4), (1, 5), (0, 4)):
            d3 = [(0, (2,))] * O_A + [(0, (2, 2))] * E_A
            B = [3] * O_B + [2] * E_B
            add("T1B_B4", 3, B, d3, f"B4 OA={O_A},EA={E_A},OB={O_B},EB={E_B}")

    # --- Theorem 1C targeted corners ---
    # Case 1: 5-even opening (m = 6, 8, 10, 12, 16)
    for m in (6, 8, 10, 12, 16):
        # O=0 with at least one m_i == 4 (both all-4, one-4-rest-2, one-2-rest-4, mixed)
        add("T1C_case1", 0, (), [(0, (2, 2))] * (m - 1) + [(0, (2, 2, 2, 2))], f"1C1 O=0 m={m} one-4")
        add("T1C_case1", 1, (), [(0, (2, 4, 6, 8))] * (m - 1) + [(0, (2, 4))], f"1C1 O=0 m={m} one-2")
        add("T1C_case1", 2, (), [(0, (2, 2, 4, 4))] * m, f"1C1 O=0 m={m} all-4")
        if m == 6 or m == 10:
            # m == 2 mod 4: ALL m_i == 2 works too!
            add("T1C_case1", 0, (), [(0, (2, 2))] * m, f"1C1 O=0 m={m} all-2")
        # O >= 1, E >= 5 (specifically including (10, 2, 8) with m_odd=(3,5) and all even=2!)
        if m >= 6:
            for O in range(1, m - 4):
                E = m - O
                d3 = [(0, (2, 2))] * E + [(0, (2, 4, 6))] * (O - 1) + [(0, (2, 2, 2, 2, 2))]
                add("T1C_case1", 0, (), d3, f"1C1 m={m} O={O} E={E}")
    # Case 2: 3-vertex {O,E,O} (m = 4, 6, 8, 10)
    for m in (4, 6, 8):
        for O in range(2, m):
            E = m - O
            if E >= 1:
                for mo1, mo2 in ((3, 3), (3, 5), (5, 5)):
                    for ev_pat in ("all2", "one4", "all4"):
                        evs = (
                            [(0, (2, 2))] * E if ev_pat == "all2"
                            else [(0, (2, 2))] * (E - 1) + [(0, (2, 4, 2, 4))] if ev_pat == "one4"
                            else [(0, (2, 2, 2, 2))] * E
                        )
                        odds = [(0, tuple([2] * mo1)), (0, tuple([2] * mo2))] + [(0, (2, 4, 6))] * (O - 2)
                        add("T1C_case2", 0, (), odds + evs, f"1C2 m={m} O={O} E={E} mo=({mo1},{mo2}) {ev_pat}")
    # Case 3: m=4, O=0, E=4
    for pat in (
        (4, 2, 2, 2), (4, 4, 2, 2), (4, 4, 4, 2), (4, 4, 4, 4),
        (8, 2, 2, 2), (4, 6, 6, 6), (6, 4, 2, 2), (12, 6, 2, 2),
    ):
        d3 = [(0, tuple(2 * ((j % 3) + 1) for j in range(mi))) for mi in pat]
        add("T1C_case3", 0, (), d3, f"1C3 D=4 E=4 pat={pat}")
        add("T1C_case3", 1, (), d3, f"1C3 D=4 E=4 pat={pat} r=1")

    # --- Theorem 2A targeted corners (all odd s >= 1) ---
    for m in (3, 5, 7, 9):
        for E_A in range(0, m, 2):
            O_A = m - E_A
            d3 = [(0, (1, 3))] * E_A + [(0, (1, 3, 5))] * O_A
            add("T2A_k0", 0, (), d3, f"2A k=0 m={m} EA={E_A}")
            add("T2A_k0", 2, (), d3, f"2A k=0 m={m} EA={E_A} r=2")
    for (O_A, E_A) in ((2, 0), (0, 4), (2, 2), (2, 4), (3, 0), (1, 2), (1, 4)):
        for (O_B, E_B) in ((1, 0), (1, 2), (1, 4), (2, 0), (2, 4), (0, 4), (3, 2)):
            if (O_A + E_A + O_B + E_B) % 2 == 1 and (O_A + E_A) >= 2:
                d3 = [(0, (1,))] * O_A + [(0, (1, 5))] * E_A
                B = [1] * O_B + [2] * E_B
                add("T2A_kB", 1, B, d3, f"2A+B OA={O_A},EA={E_A},OB={O_B},EB={E_B}")

    # --- Theorem 2B targeted corners (4-state automaton, mixed parity, sibling L2 leaves, B stars) ---
    # 1. Pure odd + mix + pure even + L2 + B (all 5 groups active!)
    add("T2B_all5", 0, [1, 3, 2, 2], [(0, (1, 3, 5)), (0, (1, 2, 3)), (0, (2, 4, 6)), (3, (2, 4))],
        "All 5 groups active, L1/Rm1 check")
    add("T2B_all5", 2, [1, 2, 2, 2, 2], [(0, (1,)), (0, (3,)), (0, (1, 2, 4)), (0, (2, 4)), (0, (4, 6)), (4, (2, 4, 6))],
        "All 5 groups active with E_even=2, E_B=4, p_L2=4")
    # 2. G_L2 with MIXED odd/even stars (allowed when G_mix=G_even=empty!)
    for p_l2 in (1, 2, 3, 4, 10):
        # Need p_l2 + len(stars) odd!
        stars_l2 = (1, 2, 3, 4) if p_l2 % 2 == 1 else (1, 2, 3)
        add("T2B_L2_mixed", 0, (), [(0, (1, 3, 5)), (0, (1, 1, 1)), (p_l2, stars_l2)], f"2B G_odd + mixed G_L2 p={p_l2}")
        add("T2B_L2_mixed", 1, [2, 2, 1, 3], [(0, (1, 3)), (0, (3, 5)), (0, (1,)), (p_l2, stars_l2)], f"2B G_odd(E=2)+mixed G_L2+B p={p_l2}")
    # 3. Sweep rich combinations of (G_odd, G_mix, G_even, G_L2, G_B)
    for g_odd in ((), ((0, (1,)),), ((0, (1,)), (0, (3,))), ((0, (1,)), (0, (1, 3)), (0, (3, 5)))):
        for g_mix in ((), ((0, (1, 2, 3)),)):
            for g_even in ((), ((0, (2, 4, 6)),), ((0, (2,)), (0, (4,)))):
                for g_l2 in ((), ((2, (2, 4, 6)),), ((5, (2, 4)),)):
                    for B in ((), (1,), (1, 3), (2, 2), (1, 2, 2)):
                        d3 = list(g_odd) + list(g_mix) + list(g_even) + list(g_l2)
                        if len(d3) >= 2 and (len(d3) + len(B)) % 2 == 1:
                            add("T2B_sweep", 0, B, d3, f"2B sweep odd={len(g_odd)},mix={len(g_mix)},ev={len(g_even)},l2={len(g_l2)},B={B}")

    # --- Theorem 2C targeted corners (Mirror-Split + Prop 1 non-alpha) ---
    for M in (2, 4, 6, 8, 10, 12, 20, 40):
        for m2 in range(1, M // 2 + 1):
            m1 = M - m2
            if M > 12 and m2 not in (1, 2, M // 2 - 1, M // 2):
                continue
            for p1 in (0, 1):
                if m1 - p1 < 1:
                    continue
                for frac_o2 in (0.0, 0.5, 1.0):
                    o2 = int(round(m2 * frac_o2))
                    for frac_o1 in (0.0, 0.5, 1.0):
                        o1 = int(round((m1 - p1) * frac_o1))
                        st1 = tuple([1] * o1 + [2] * (m1 - p1 - o1))
                        st2 = tuple([3] * o2 + [4] * (m2 - o2))
                        add("T2C_grid", 0, (), [(p1, st1), (0, st2)],
                            f"2C M={M},m1={m1},m2={m2},p1={p1},o1={o1},o2={o2}")
    # Large Prop-1 non-alpha deg(c)=2 up to n > 500!
    for m1, m2 in ((2, 4), (4, 6), (6, 8), (10, 12), (20, 42), (30, 52)):
        st1 = tuple(1 + 2 * (i % 5) for i in range(m1))
        st2 = tuple(1 + 2 * (i % 5) for i in range(m2))
        add("T2C_Prop1_large", 0, (), [(0, st1), (0, st2)], f"Prop1 m1={m1},m2={m2}")

    # --- Theorem 2D & Lemma 6 targeted corners ---
    # Wrapping caterpillar A0 (odd/even s0, p0=0,1,2,10) onto Lemma 6(1),(2),(3) -> Lobsters!
    for p0, s0 in ((0, 1), (0, 2), (1, 3), (2, 4), (7, 5), (10, 8)):
        for r in (0, 1, 2, 5):
            # Lemma 6(2): odd m1, mixed odd/even s, arbitrary p1
            add("T2D_lobster_L6_2", r, (), [(p0, (s0,)), (2, (1, 2, 3, 4, 5))], f"2D cat({p0},{s0}) onto L6(2) odd m1=7 r={r}")
            add("T2D_lobster_L6_2", r, (), [(p0, (s0,)), (5, (1, 2, 4, 6))], f"2D cat({p0},{s0}) onto L6(2) odd m1=9 r={r}")
            # Lemma 6(3): even m1 >= 4, all even s >= 2, various p1 & (k_L, k_R)
            add("T2D_lobster_L6_3", r, (), [(p0, (s0,)), (0, (2, 2, 2, 4))], f"2D cat({p0},{s0}) onto L6(3) (3,1) max=4 r={r}")
            add("T2D_lobster_L6_3", r, (), [(p0, (s0,)), (1, (2, 2, 2))], f"2D cat({p0},{s0}) onto L6(3) (2,1) p1=1 r={r}")
            add("T2D_lobster_L6_3", r, (), [(p0, (s0,)), (2, (2, 4, 6, 8))], f"2D cat({p0},{s0}) onto L6(3) m1=6 p1=2 r={r}")
            add("T2D_lobster_L6_3", r, (), [(p0, (s0,)), (0, (2, 2, 4, 4, 6, 6))], f"2D cat({p0},{s0}) onto L6(3) m1=6 p1=0 r={r}")
    # Wrapping caterpillar A0 onto Thm1A (even m>=4 with one m_i=1!), Thm1B, Thm1C, Thm2A, Thm2B, Thm2C
    add("T2D_onto_1A", 3, (), [(4, (5,)), (0, (2, 4)), (0, (2, 4, 6, 8)), (0, (2, 6))], "2D cat onto Thm1A (even m=4)")
    add("T2D_onto_1A_m1", 0, (), [(0, (2,)), (0, (2, 2)), (0, (2, 2)), (0, (2, 2))], "2D m_i=1 cat onto Thm1A (even m=4 all-2s!)")
    add("T2D_onto_1B", 2, [2, 2, 2], [(3, (3,)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4))], "2D cat onto Thm1B(B1 OB=0)")
    add("T2D_onto_1C", 1, (), [(5, (7,)), (0, (2, 2, 2, 2)), (0, (2, 2)), (0, (2, 2)), (0, (2, 2))], "2D cat onto Thm1C(D4 E4)")
    add("T2D_onto_2A", 2, (), [(2, (4,)), (0, (1, 3)), (0, (1, 5)), (0, (1, 3, 5))], "2D cat onto Thm2A")
    add("T2D_onto_2B", 4, [2, 2], [(6, (1,)), (0, (1, 3, 5)), (0, (1, 2, 3)), (2, (2, 4, 6))], "2D cat onto Thm2B")
    add("T2D_onto_2C", 1, (), [(3, (2,)), (0, (1, 1)), (0, (1, 1, 1, 1))], "2D cat onto Thm2C(Prop1 non-alpha)")
    # Wrapping B0 onto Thm1A, Thm1B, Thm1C, Thm2A, Thm2B, Thm2C
    add("T2D_wrapB_1A", 2, [10], [(0, (2, 4)), (0, (2, 4, 6, 8)), (0, (2, 6))], "2D wrap B0 onto Thm1A")
    add("T2D_wrapB_1C", 0, [7], [(0, (2, 2, 2, 2)), (0, (2, 2)), (0, (2, 2)), (0, (2, 2))], "2D wrap B0 onto Thm1C")
    add("T2D_wrapB_2C", 3, [5], [(0, (1, 3)), (0, (1, 3, 5, 7))], "2D wrap B0 onto Thm2C(Prop1)")

    # --- Huge scale stress tests (n = 500..1100) across each theorem ---
    add("HUGE_T1A", 50, (), [(0, (2, 4, 6, 8, 10, 12))] * 15, "Huge T1A m=15, O=0, E=15")
    add("HUGE_T1B", 20, [2, 4, 6, 8, 10, 12, 14], [(0, (2, 4, 6, 8))] * 16 + [(0, (2, 4, 6))] * 4, "Huge T1B B1 OB=0 E_B=7")
    add("HUGE_T1C", 15, (), [(0, (2, 4, 6, 8))] * 20, "Huge T1C m=20 O=0 E=20")
    add("HUGE_T2A", 10, (), [(0, (1, 3, 5, 7, 9, 11))] * 14 + [(0, (1, 3, 5, 7, 9))] * 7, "Huge T2A m=21 EA=14")
    add("HUGE_T2B", 25, [1, 3, 2, 4, 6, 8], [(0, (1, 3, 5, 7))] * 8 + [(0, (1, 2, 3, 4, 5))] + [(0, (2, 4, 6, 8))] * 8 + [(15, (2, 4, 6, 8))],
        "Huge T2B all 5 groups")
    add("HUGE_T2C", 30, (), [(0, tuple(1 + 2 * (i % 7) for i in range(40))), (0, tuple(1 + 2 * (i % 7) for i in range(42)))], "Huge T2C Prop1 non-alpha")
    add("HUGE_T2D", 40, (), [(50, (100,)), (30, tuple([1, 2, 3, 4, 5] * 20 + [7]))], "Huge T2D lobster n~600")

    return cases


def main() -> int:
    print("=" * 78)
    print("ADVERSARIAL ZERO-TRUST AUDIT OF PROVER SUBMISSION")
    print("=" * 78)
    print(f"main_proof.md       SHA256: {hashlib.sha256(PROOF_MD_PATH.read_bytes()).hexdigest()[:16]}")
    print(f"construct_labeling  SHA256: {hashlib.sha256(SCRIPT_PATH.read_bytes()).hexdigest()[:16]}")

    # 1. AST Integrity Audit on ALL .py files in proofs/
    print("\n[1/6] Static AST Integrity Audit:")
    ast_errors = 0
    for pf in sorted(PROOFS_DIR.glob("*.py")):
        rep = audit_script_integrity(pf)
        print(f"  {pf.name}: {'CLEAN' if rep.clean else 'FAILED'} ({len(rep.findings)} findings)")
        for f in rep.findings:
            print(f"    [{f.severity}] line {f.line} ({f.category}): {f.detail}")
            if f.severity == "ERROR":
                ast_errors += 1

    mod = load_prover_module()
    construct_fn = mod.construct_graceful_labeling
    in_scope_fn = mod.is_in_theorem_scope
    classify_fn = mod.classify_theorem_case

    scope_mismatches: list[tuple[str, bool, bool, Any, Any, str]] = []
    verify_failures: list[tuple[str, str, tuple[str, ...], str]] = []
    case_counts = Counter()
    case_strict_open = Counter()
    case_struct_open = Counter()
    max_dt = 0.0
    max_dt_case = ""

    def test_one(tc: TestCase, check_paper_equiv: bool = True, check_novelty: bool = False) -> tuple[bool, bool]:
        nonlocal max_dt, max_dt_case
        prover_in = bool(in_scope_fn(list(tc.edges)))
        prover_tag = classify_fn(list(tc.edges))
        if check_paper_equiv:
            paper_in, paper_tags = paper_in_scope(tc.edges)
            if prover_in != paper_in:
                if len(scope_mismatches) < 30:
                    scope_mismatches.append((tc.case_id, paper_in, prover_in, paper_tags, prover_tag, tc.description))
        if not prover_in:
            return False, True
        case_counts[str(prover_tag)] += 1
        t0 = time.perf_counter()
        try:
            lbl = construct_fn(list(tc.edges))
        except Exception as exc:
            verify_failures.append((tc.case_id, str(prover_tag), (f"Exception {type(exc).__name__}: {exc}",), tc.description))
            return True, False
        dt = time.perf_counter() - t0
        if dt > max_dt:
            max_dt = dt
            max_dt_case = f"{tc.case_id} (n={tc.n_edges}, {prover_tag})"
        vres = verify_graceful_labeling(tc.edges, lbl, expected_diameter=6)
        if not vres.valid:
            verify_failures.append((tc.case_id, str(prover_tag), vres.errors, tc.description))
            return True, False
        # Also verify 0-centeredness whenever theorem claims f(c) = 0 (all direct routes!)
        if prover_tag and not str(prover_tag).startswith("Thm2D_"):
            if vres.center_label != 0:
                verify_failures.append((
                    tc.case_id, str(prover_tag),
                    (f"Direct theorem claims 0-centeredness f(c)=0, got f(c)={vres.center_label}",),
                    tc.description,
                ))
                return True, False
        if check_novelty:
            nov = classify_diameter6_novelty(tc.edges)
            if nov.is_structurally_open:
                case_struct_open[str(prover_tag)] += 1
            if nov.is_strictly_open:
                case_strict_open[str(prover_tag)] += 1
        return True, True

    # 2. Exhaustive n = 6..16 (11,404 trees) + n = 17 (10,263 trees)
    print("\n[2/6] Exhaustive Non-Isomorphic Diameter-6 Audit (n=6..17, 21,667 trees):")
    t0_exh = time.perf_counter()
    exh_total = exh_in = exh_fail = exh_struct_open = 0
    for n in range(6, 18):
        nt = ni = nf = n_so = 0
        tn0 = time.perf_counter()
        for tc in enumerate_diameter6_trees(n):
            nt += 1
            is_in, ok = test_one(tc, check_paper_equiv=True, check_novelty=(n <= 16))
            if is_in:
                ni += 1
                if not ok:
                    nf += 1
                if n <= 16 and classify_diameter6_novelty(tc.edges).is_structurally_open:
                    n_so += 1
        exh_total += nt
        exh_in += ni
        exh_fail += nf
        exh_struct_open += n_so
        print(f"  n={n:2d}: in_scope={ni:5d}/{nt:5d} | failed={nf} | struct_open(n<=16)={n_so:4d} [{time.perf_counter()-tn0:.2f}s]")
    print(f"  Total exhaustive (n=6..17): in_scope={exh_in}/{exh_total}, failed={exh_fail}, elapsed={time.perf_counter()-t0_exh:.2f}s")

    # 3. Standard Adversarial Extremal Suite (1,179 trees)
    print("\n[3/6] Standard Adversarial Extremal Suite (1,179 trees):")
    adv_cases = generate_adversarial_suite()
    adv_in = adv_fail = adv_strict_open = adv_struct_open = 0
    gap_hits = Counter()
    for tc in adv_cases:
        is_in, ok = test_one(tc, check_paper_equiv=True, check_novelty=True)
        if is_in:
            adv_in += 1
            if not ok:
                adv_fail += 1
            nov = classify_diameter6_novelty(tc.edges)
            if nov.is_structurally_open:
                adv_struct_open += 1
            if nov.is_strictly_open:
                adv_strict_open += 1
            for g in nov.open_gap_tags:
                gap_hits[g] += 1
    print(f"  Standard adversarial: in_scope={adv_in}/{len(adv_cases)}, failed={adv_fail}")
    print(f"  Structurally open (outside K2..K10): {adv_struct_open} | Strictly open (|V|>=40 outside K1..K10): {adv_strict_open}")
    print(f"  Open-gap coverage: {dict(sorted(gap_hits.items()))}")

    # 4. Targeted Theorem Stress Suite (corner cases of EVERY theorem & lemma!)
    print("\n[4/6] Targeted Theorem-Specific Adversarial Stress Suite:")
    tgt_cases = generate_targeted_theorem_stress_cases()
    tgt_in = tgt_fail = tgt_strict_open = 0
    tgt_fam_in = Counter()
    tgt_fam_tot = Counter()
    tgt_fam_fail = Counter()
    for tc in tgt_cases:
        tgt_fam_tot[tc.family] += 1
        is_in, ok = test_one(tc, check_paper_equiv=True, check_novelty=True)
        if is_in:
            tgt_in += 1
            tgt_fam_in[tc.family] += 1
            if not ok:
                tgt_fail += 1
                tgt_fam_fail[tc.family] += 1
            if classify_diameter6_novelty(tc.edges).is_strictly_open:
                tgt_strict_open += 1
    for fam in sorted(tgt_fam_tot):
        print(f"  {fam:20s}: in_scope={tgt_fam_in[fam]:4d}/{tgt_fam_tot[fam]:4d}, failed={tgt_fam_fail[fam]}")
    print(f"  Targeted total: in_scope={tgt_in}/{len(tgt_cases)}, failed={tgt_fail}, strictly_open(|V|>=40)={tgt_strict_open}")

    # 5. Vertex-ID Permutation & Non-Integer ID Invariance + Determinism
    print("\n[5/6] Vertex-ID Permutation Invariance & Determinism:")
    perm_sample = [tc for tc in tgt_cases if in_scope_fn(list(tc.edges))][::5]
    perm_fail = 0
    str_fail = 0
    det_fail = 0
    for idx, tc in enumerate(perm_sample):
        # 5a: Shuffled 0..n IDs
        pe = permute_vertex_ids(tc.edges, seed=77700 + idx, shift=0)
        lbl1 = construct_fn(list(pe))
        lbl2 = construct_fn(list(pe))
        if lbl1 != lbl2:
            det_fail += 1
        v1 = verify_graceful_labeling(pe, lbl1, expected_diameter=6)
        if not v1.valid:
            perm_fail += 1
            verify_failures.append((f"perm_{tc.case_id}", "perm", v1.errors, tc.description))
        # 5b: Arbitrary non-contiguous string IDs (e.g. "v_1007")
        if idx % 3 == 0:
            se = tuple((f"node_{u + 1000}", f"node_{v + 1000}") for u, v in pe)
            try:
                lbl_s = construct_fn(list(se))
                vs = verify_graceful_labeling(se, lbl_s, expected_diameter=6)
                if not vs.valid:
                    str_fail += 1
                    verify_failures.append((f"str_{tc.case_id}", "str_id", vs.errors, tc.description))
            except Exception as exc:
                str_fail += 1
                verify_failures.append((f"str_{tc.case_id}", "str_id", (f"Raised {type(exc).__name__}: {exc}",), tc.description))
    print(f"  Tested {len(perm_sample)} permuted trees: perm_fail={perm_fail}, det_fail={det_fail}, string_id_fail={str_fail}")

    # 6. Summary, Scope Mismatches, Per-Theorem Novelty Table
    print("\n[6/6] Per-Theorem Branch Coverage & Strict Novelty Breakdown:")
    for tag, cnt in sorted(case_counts.items()):
        print(f"  {tag:36s}: hits={cnt:6d} | struct_open={case_struct_open[tag]:5d} | strictly_open(|V|>=40)={case_strict_open[tag]:4d}")

    print("\n" + "=" * 78)
    print("FINAL COMPUTATIONAL AUDIT SUMMARY")
    print("=" * 78)
    print(f"  AST errors                 : {ast_errors}")
    print(f"  Paper-vs-Code scope diffs  : {len(scope_mismatches)}")
    print(f"  Verification failures      : {len(verify_failures)}")
    print(f"  Perm / Det / String fails  : {perm_fail} / {det_fail} / {str_fail}")
    print(f"  Max single-tree runtime    : {max_dt*1000:.2f} ms ({max_dt_case})")

    if scope_mismatches:
        print(f"\nFIRST {len(scope_mismatches)} PAPER-VS-CODE SCOPE MISMATCHES:")
        for cid, pin, cin, ptags, ctag, desc in scope_mismatches[:20]:
            print(f"  - {cid} ({desc}): paper={pin} {ptags} vs code={cin} {ctag}")

    if verify_failures:
        print(f"\nFIRST {min(20, len(verify_failures))} VERIFICATION FAILURES:")
        for cid, tag, errs, desc in verify_failures[:20]:
            print(f"  - {cid} [{tag}] ({desc}): {errs[:2]}")

    return 0 if (ast_errors == 0 and not scope_mismatches and not verify_failures and perm_fail == 0 and det_fail == 0 and str_fail == 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
