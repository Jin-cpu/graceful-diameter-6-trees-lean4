"""Direct per-theorem adversarial fuzzer & line-coverage auditor for construct_labeling.py.

Bypasses `_select_route` priority masking so EVERY individual theorem, lemma,
and internal sub-branch in `proofs/construct_labeling.py` is tested directly
against its exact hypotheses from `proofs/main_proof.md`, plus full line-coverage analysis.
"""

from __future__ import annotations

import ast
import importlib.util
from pathlib import Path
import trace
from typing import Any

from adversarial_generator import build_diameter6_edges, enumerate_diameter6_trees
from verify_graceful import verify_graceful_labeling


SCRIPT_PATH = Path(__file__).resolve().parent.parent / "proofs" / "construct_labeling.py"


def load_mod():
    spec = importlib.util.spec_from_file_location("prover_direct", SCRIPT_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def adj_to_edges(adj: dict[int, set[int]]) -> list[tuple[int, int]]:
    edges = []
    for u, nbrs in adj.items():
        for v in nbrs:
            if u < v:
                edges.append((u, v))
    return edges


def verify_direct_adj(
    expected_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]],
    adj: dict[int, set[int]],
    *,
    expect_center_0: bool = True,
    expected_diameter: int | None = 6,
    label: str = "",
) -> None:
    out_edges = adj_to_edges(adj)
    vres = verify_graceful_labeling(
        expected_edges,
        labeled_edges_output=out_edges,
        expected_diameter=expected_diameter,
    )
    if not vres.valid:
        raise AssertionError(f"[{label}] INVALID LABELING: {vres.errors}")
    if expect_center_0 and expected_diameter == 6 and vres.center_label != 0:
        raise AssertionError(f"[{label}] Expected f(c)=0, got f(c)={vres.center_label}")


def build_tree_any_m(
    d1: int,
    d2: list[int] | tuple[int, ...],
    d3: list[tuple[int, tuple[int, ...]]],
) -> list[tuple[int, int]]:
    """Build edges for m >= 1 (including diameter-5 cores with m=1)."""
    edges: list[tuple[int, int]] = []
    nxt = 1
    for _ in range(d1):
        edges.append((0, nxt))
        nxt += 1
    for t in d2:
        u = nxt
        nxt += 1
        edges.append((0, u))
        for _ in range(t):
            edges.append((u, nxt))
            nxt += 1
    for p, stars in d3:
        u = nxt
        nxt += 1
        edges.append((0, u))
        for _ in range(p):
            edges.append((u, nxt))
            nxt += 1
        for s in stars:
            w = nxt
            nxt += 1
            edges.append((u, w))
            for _ in range(s):
                edges.append((w, nxt))
                nxt += 1
    return edges


def run_all_direct_tests(mod: Any) -> dict[str, int]:
    counts: dict[str, int] = {}

    def bump(k: str) -> None:
        counts[k] = counts.get(k, 0) + 1

    # 1. Lemma 5d (_solve_k1_s2_exact) exhaustively for even a2, b2 in 2..30
    for a2 in range(2, 32, 2):
        for b2 in range(2, 32, 2):
            adj = mod._solve_k1_s2_exact(a2, b2)
            exp = build_diameter6_edges(0, (), [(0, (a2, b2)), (0, (2,)), (0, (2,))])
            verify_direct_adj(exp, adj, label=f"Lemma5d({a2},{b2})")
            bump("Lemma5d")

    # 2. Theorem 1A directly across ALL 4 residues E mod 4, m=3..13, O=0 and O>0, tiny & large s
    # Include D=3 m=(2,1,1) both (2,2) and (4,2) and (2,4) directly into _build_1A_odd_m_even_s!
    for s2, s3 in ((2, 2), (4, 2), (2, 4), (6, 4)):
        A_pure = [(2, 4), (s2,), (s3,)]
        adj = mod._build_1A_odd_m_even_s(A_pure)
        exp = build_diameter6_edges(0, (), [(0, st) for st in A_pure])
        verify_direct_adj(exp, adj, label=f"Thm1A_D3_211({s2},{s3})")
        bump("Thm1A_D3_211")

    for m in (3, 5, 7, 9, 11):
        for E in range(0, m + 1):
            O = m - E
            for s_pat in ((2,), (4,), (2, 4, 6)):
                even_br = [tuple(s_pat[j % len(s_pat)] for j in range(2 if i % 2 == 0 else 4)) for i in range(E)]
                odd_br = [tuple(s_pat[j % len(s_pat)] for j in range(1 if i % 2 == 0 else 3)) for i in range(O)]
                A_pure = odd_br + even_br
                exp = build_diameter6_edges(0, (), [(0, st) for st in A_pure])
                adj = mod._build_1A_odd_m_even_s(A_pure)
                verify_direct_adj(exp, adj, label=f"Thm1A(m={m},O={O},E={E})")
                bump("Thm1A_direct")

    # 3. Theorem 1B DIRECTLY (ALL 4 cases B1-B4 x ALL valid E_B mod 4 + O_B=0, incl. E_B=6,7, O_B=4, and m=1 cores!)
    # B1: E_A % 4 == 0, O_A even, k odd
    for (O_A, E_A) in ((2, 0), (4, 0), (0, 4), (2, 4)):
        for odd_m in (1, 3):
            A_pure = [tuple([2] * odd_m)] * O_A + [(2, 4)] * E_A
            for (O_B, E_B) in (
                (1, 0), (3, 0), (0, 1), (2, 1), (1, 2), (3, 2), (1, 6), (3, 6),
                (0, 3), (2, 3), (4, 3), (0, 7), (2, 7), (4, 7), (1, 4), (0, 5), (2, 5),
            ):
                B = [1] * O_B + [2] * E_B
                cid = mod._check_B_stars_odd_D(A_pure, B, "even")
                if cid is not None:
                    adj = mod._build_B_stars_odd_D(A_pure, B, "even", cid)
                    exp = build_tree_any_m(0, B, [(0, st) for st in A_pure])
                    verify_direct_adj(exp, adj, label=f"Thm1B_B1(OA={O_A},EA={E_A},OB={O_B},EB={E_B})")
                    bump(f"Thm1B_{cid}_EB{E_B%4}_OB{'0' if O_B==0 else '+'}")
    # B2: E_A % 4 == 2, O_A >= 2 even, k odd
    for (O_A, E_A) in ((2, 2), (4, 2), (2, 6)):
        A_pure = [(2,)] * O_A + [(2, 2)] * E_A
        for (O_B, E_B) in (
            (1, 0), (3, 0), (0, 1), (2, 1), (1, 2), (3, 2), (1, 6), (3, 6),
            (0, 3), (2, 3), (4, 3), (0, 7), (2, 7), (4, 7), (1, 4), (0, 5), (2, 5),
        ):
            B = [3] * O_B + [4] * E_B
            cid = mod._check_B_stars_odd_D(A_pure, B, "even")
            assert cid == "B2"
            adj = mod._build_B_stars_odd_D(A_pure, B, "even", cid)
            exp = build_tree_any_m(0, B, [(0, st) for st in A_pure])
            verify_direct_adj(exp, adj, label=f"Thm1B_B2(OA={O_A},EA={E_A},OB={O_B},EB={E_B})")
            bump(f"Thm1B_{cid}_EB{E_B%4}_OB{'0' if O_B==0 else '+'}")
    # B3: E_A % 4 == 0, O_A odd (INCLUDING m=1 -> O_A=1, E_A=0!), k even
    for (O_A, E_A) in ((1, 0), (3, 0), (1, 4), (3, 4)):
        for odd_m in (1, 3, 5):
            A_pure = [tuple([2] * odd_m)] * O_A + [(2, 4)] * E_A
            for (O_B, E_B) in ((2, 0), (4, 0), (0, 4), (2, 4), (1, 1), (3, 1), (1, 5), (3, 5)):
                B = [1] * O_B + [2] * E_B
                cid = mod._check_B_stars_odd_D(A_pure, B, "even")
                if cid is not None:
                    adj = mod._build_B_stars_odd_D(A_pure, B, "even", cid)
                    exp = build_tree_any_m(0, B, [(0, st) for st in A_pure])
                    verify_direct_adj(
                        exp, adj,
                        expect_center_0=True,
                        expected_diameter=(6 if len(A_pure) >= 2 else None),
                        label=f"Thm1B_B3(OA={O_A},EA={E_A},m={odd_m},OB={O_B},EB={E_B})",
                    )
                    bump(f"Thm1B_{cid}_m{'1' if len(A_pure)==1 else '2+'}_EB{E_B%4}")
    # B4: E_A % 4 == 2, O_A odd, k even
    for (O_A, E_A) in ((1, 2), (3, 2), (1, 6)):
        for odd_m in (1, 3):
            A_pure = [tuple([2] * odd_m)] * O_A + [(2, 2)] * E_A
            for (O_B, E_B) in ((2, 0), (4, 0), (0, 4), (2, 4), (1, 1), (3, 1), (1, 5), (3, 5)):
                B = [1] * O_B + [2] * E_B
                cid = mod._check_B_stars_odd_D(A_pure, B, "even")
                assert cid == "B4"
                adj = mod._build_B_stars_odd_D(A_pure, B, "even", cid)
                exp = build_tree_any_m(0, B, [(0, st) for st in A_pure])
                verify_direct_adj(exp, adj, label=f"Thm1B_B4(OA={O_A},EA={E_A},OB={O_B},EB={E_B})")
                bump(f"Thm1B_{cid}_EB{E_B%4}")

    # 4. Theorem 1C DIRECTLY (including testing the Case 2 parenthetical bug on (m=10, O=2, E=8)!)
    # Check all valid Case 1, Case 2, Case 3 instances
    for m in (4, 6, 8, 10, 12):
        for O in range(0, m + 1):
            E = m - O
            for ev_kind in ("all2", "one4", "all4"):
                evs = (
                    [(2, 2)] * E if ev_kind == "all2"
                    else ([(2, 2)] * (E - 1) + [(2, 2, 2, 2)] if E >= 1 else [])
                    if ev_kind == "one4"
                    else [(2, 2, 2, 2)] * E
                )
                odds = [(2, 2, 2)] * O
                A_pure = odds + evs
                mode = mod._check_1C_even_m_even_s(A_pure)
                if mode is not None:
                    adj = mod._build_1C_even_m_even_s(A_pure, mode)
                    exp = build_diameter6_edges(0, (), [(0, st) for st in A_pure])
                    verify_direct_adj(exp, adj, label=f"Thm1C({mode},m={m},O={O},E={E},{ev_kind})")
                    bump(f"Thm1C_{mode}")
    # Also explicitly test Thm1C_3vert directly on (m=10, O=2, E=8) with odds=(3,5), all evens=2 to confirm our referee catch!
    bad_case2_test = [(2, 2, 2), (2, 2, 2, 2, 2)] + [(2, 2)] * 8
    try:
        mod._build_1C_even_m_even_s(bad_case2_test, "Thm1C_3vert")
        counts["CONFIRMED_CASE2_E8_UNEXPECTED_PASS"] = 1
    except StopIteration:
        counts["CONFIRMED_CASE2_E8_CRASHES_IF_FORCED_TO_CASE2"] = 1

    # 5. Theorem 2A DIRECTLY (k=0 and k>=1 odd/even, including m=1!)
    for m in (3, 5, 7, 9):
        for E_A in range(0, m, 2):
            O_A = m - E_A
            A_pure = [(1, 3)] * E_A + [(1, 3, 5)] * O_A
            adj = mod._build_2A_odd_m_odd_s(A_pure)
            exp = build_diameter6_edges(0, (), [(0, st) for st in A_pure])
            verify_direct_adj(exp, adj, label=f"Thm2A_k0(m={m},EA={E_A})")
            bump("Thm2A_k0_direct")
    for (O_A, E_A) in ((1, 0), (2, 0), (3, 0), (0, 4), (2, 2), (1, 2), (2, 4), (1, 4)):
        A_pure = [(1,)] * O_A + [(1, 3)] * E_A
        for (O_B, E_B) in ((1, 0), (3, 0), (1, 2), (3, 2), (1, 4), (2, 0), (0, 4), (2, 4)):
            B = [1] * O_B + [2] * E_B
            cid = mod._check_B_stars_odd_D(A_pure, B, "odd")
            if cid is not None:
                adj = mod._build_B_stars_odd_D(A_pure, B, "odd", cid)
                exp = build_tree_any_m(0, B, [(0, st) for st in A_pure])
                verify_direct_adj(
                    exp, adj,
                    expect_center_0=True,
                    expected_diameter=(6 if len(A_pure) >= 2 else None),
                    label=f"Thm2A_B({cid},OA={O_A},EA={E_A},OB={O_B},EB={E_B})",
                )
                bump(f"Thm2A_B_{cid}")

    # 6. Theorem 2B (4-state automaton) DIRECTLY — hitting ALL 4 states (R0, L1, Rm1, L0),
    # ALL 5 groups simultaneously active, BOTH end_state=L1 and Rm1, and m=1 cores!
    # Construct explicit 5-group examples hitting BOTH L1 and Rm1 AND L0 transitions!
    t2b_explicit = [
        # (A_specs, B_stars, desc)
        # Hitting R0 -> L1 (G_odd O=1) -> R0 (G_mix O=1) -> L1 (G_even O=1,E=4) -> R0 (G_l2 O=1) -> L1 (G_B O=1,E=4)
        ([(0, (1, 3, 5)), (0, (1, 2, 3)), (0, (2,)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4)), (2, (2, 4, 6))],
         [1, 2, 2, 2, 2], "all5_end_L1_with_E4"),
        # Hitting R0 -> Rm1 (G_odd O=1,E=2) -> L0 (G_mix O=1) -> L0 (G_even O=0,E=4, TESTS L0 4-TUPLE!) -> Rm1 (G_l2 O=1) -> L0 -> Rm1 (G_B O=2,E=4)
        ([(0, (1,)), (0, (1, 3)), (0, (3, 5)),
          (0, (1, 2, 3)),
          (0, (2, 4)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4)),
          (3, (2, 4)),],
         [1, 3, 2, 2, 2, 2], "all5_end_Rm1_hits_L0_4tuple"),
        # Hitting L0 -> L1 via E_g=2, O_g=1! (R0 -> Rm1 via G_odd(O=1,E=2) -> L0 via G_mix(O=1) -> L1 via G_even(O=1,E=2)!)
        # Wait: A-boundary bal for L0=0, Rm1=-1, L1=+1 mixes -1 and +1! So use G_B from L0 with (O_B=1, E_B=2):
        # Wait: from L0, tau(L0; O=1, E=2) = L1! Let's check: R0 -> L1 (G_odd O=1) -> Rm1? No, R0 -> L0 (G_odd O=2, E=2) -> L1 (G_B O=1, E=2)!
        ([(0, (1,)), (0, (3,)), (0, (1, 3)), (0, (3, 5))],
         [1, 2, 2], "hits_R0_to_L0_to_L1"),
        # Hits L0 -> R0 via (O_B=2, E_B=2) then needs odd total so wait: R0 -> L0 (G_odd O=2, E=2) -> R0 (G_even O=2, E=2) -> L1 (G_l2 O=1)!
        ([(0, (1,)), (0, (3,)), (0, (1, 3)), (0, (3, 5)),
          (0, (2,)), (0, (4,)), (0, (2, 4)), (0, (4, 6)),
          (2, (2, 4, 6))],
         [], "hits_R0_to_L0_to_R0_to_L1"),
        # Hits L0 with 4-tuple and L0 -> Rm1 via odd: R0 -> L0 (G_odd O=2, E=2) -> L0 (G_even O=0, E=4) -> Rm1 (G_l2 O=1)!
        ([(0, (1,)), (0, (3,)), (0, (1, 3)), (0, (3, 5)),
          (0, (2, 4)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4)),
          (2, (2, 4, 6))],
         [], "hits_L0_4tuple_to_Rm1"),
        # Hits L1 4-tuple (two step_even_pair calls from L1 -> Rm1 -> L1):
        # R0 -> L1 (G_odd O=1) -> L1 (G_even O=0, E=4) -> R0 (G_l2 O=1) -> L1 (G_B O=1)
        ([(0, (1,)),
          (0, (2, 4)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4)),
          (2, (2, 4, 6))],
         [1], "hits_L1_4tuple"),
        # Hits Rm1 4-tuple: R0 -> Rm1 (G_odd O=1, E=2) -> Rm1 (G_even O=0, E=4)
        ([(0, (1,)), (0, (1, 3)), (0, (3, 5)),
          (0, (2, 4)), (0, (2, 4)), (0, (2, 4)), (0, (2, 4))],
         [], "hits_Rm1_4tuple"),
        # Hits L1 -> L0 via (O_g=1, E_g=2) and L0 -> L1 via (O_B=1, E_B=2) [line 1447!]
        ([(0, (1, 3, 5)),
          (0, (2, 4, 6)), (0, (2, 4)), (0, (4, 6))],
         [1, 2, 2], "hits_L1_to_L0_to_L1_Eg2"),
        ([(0, (1, 3, 5)),
          (0, (2, 4, 6)), (0, (2, 4)), (0, (4, 6)), (0, (2, 2)), (0, (4, 4)), (0, (6, 6)), (0, (2, 6))],
         [1, 3, 5, 2, 2, 4, 4, 6, 6], "hits_L1_to_L0_to_L1_Eg6"),
        # Hits Rm1 -> R0 via (O_g=1, E_g=2) and R0 -> Rm1 via (O_B=1, E_B=2) [line 1449!]
        ([(0, (1,)), (0, (1, 3)), (0, (3, 5)),
          (0, (2,)), (0, (2, 4)), (0, (4, 6))],
         [1, 2, 2], "hits_Rm1_to_R0_to_Rm1_Eg2"),
        ([(0, (1,)), (0, (1, 3)), (0, (3, 5)),
          (0, (2,)), (0, (2, 4)), (0, (4, 6)), (0, (2, 2)), (0, (4, 4)), (0, (6, 6)), (0, (2, 6))],
         [1, 3, 5, 2, 2, 4, 4, 6, 6], "hits_Rm1_to_R0_to_Rm1_Eg6"),
        # Hits m=1 core with k=2 B-stars (diameter 5 core for Thm 2D!)
        ([(1, (1, 2))], [1, 3], "m1_core_G_L2_mixed_plus_B2"),
        ([(0, (1, 2, 3))], [1, 1], "m1_core_G_mix_plus_B2"),
        ([(0, (1,))], [1, 1], "m1_core_M_A_1_L1"),
    ]
    for A_sp, B_st, desc in t2b_explicit:
        res = mod._check_2B_automaton(A_sp, B_st)
        assert res is not None, f"Expected T2B explicit case to be valid: {desc}"
        groups, end_state = res
        adj = mod._build_2B_automaton(A_sp, B_st, groups, end_state)
        exp = build_tree_any_m(0, B_st, A_sp)
        verify_direct_adj(
            exp, adj,
            expect_center_0=True,
            expected_diameter=(6 if len(A_sp) >= 2 else None),
            label=f"Thm2B_direct({desc})",
        )
        bump(f"Thm2B_direct_{end_state}")

    # Also test _build_2B_automaton DIRECTLY on EVERY exhaustive n=6..14 tree that passes _check_2B_automaton!
    for n in range(6, 15):
        for tc in enumerate_diameter6_trees(n):
            c, A_nodes, B_nodes, r_nodes = mod._parse_diameter6_tree(tc.edges)
            if r_nodes:
                continue
            A_sp = [(len(l2l), tuple(sorted((len(xs) for _, xs in l2s), reverse=True))) for _, l2l, l2s in A_nodes]
            B_st = [len(l2l) for _, l2l in B_nodes]
            res = mod._check_2B_automaton(A_sp, B_st)
            if res is not None:
                groups, end_state = res
                adj = mod._build_2B_automaton(A_sp, B_st, groups, end_state)
                verify_direct_adj(tc.edges, adj, label=f"Thm2B_exh_{tc.case_id}")
                bump(f"Thm2B_exh_{end_state}")

    # 7. Theorem 2C DIRECTLY on EVERY valid tuple (M, m1, m2, p1, o1, o2) for M = 2, 4, 6, 8, 10, 12, 14!
    for M in range(2, 16, 2):
        for m2 in range(1, M // 2 + 1):
            m1 = M - m2
            for p1 in (0, 1):
                if m1 - p1 < 1:
                    continue
                for o2 in range(0, m2 + 1):
                    for o1 in range(0, m1 - p1 + 1):
                        st1 = tuple([1] * o1 + [2] * (m1 - p1 - o1))
                        st2 = tuple([1] * o2 + [2] * (m2 - o2))
                        A_sp = [(p1, st1), (0, st2)]
                        ms = mod._check_2C_mirror_split(A_sp)
                        if ms is not None:
                            idx1, idx2, S = ms
                            adj = mod._build_2C_mirror_split(A_sp, idx1, idx2, S)
                            exp = build_diameter6_edges(0, (), A_sp)
                            verify_direct_adj(exp, adj, label=f"Thm2C(M={M},m1={m1},m2={m2},p1={p1},o1={o1},o2={o2})")
                            bump("Thm2C_direct_exhaustive_tuples")

    # 8. Lemma 6 DIRECTLY on all 3 modes (including tricky p_1 >= 0, (k_L, k_R) = (2,1), (3,1), (2,2), (3,2), (4,2))
    for p1 in (0, 1, 2, 3, 4):
        for st in (
            (1,), (2,), (5,),
            (1, 2), (1, 3), (2, 4), (2, 2, 2), (2, 2, 4), (1, 2, 3),
            (2, 2, 2, 4), (2, 2, 4, 4), (2, 4, 6, 8, 10), (1, 2, 3, 4, 5, 6),
        ):
            sp = (p1, tuple(sorted(st, reverse=True)))
            info = mod._check_lemma6_single_branch(sp)
            if info is not None:
                mode, kL, kR = info
                adj = mod._build_lemma6_single_branch(sp, mode, kL, kR)
                exp = build_tree_any_m(0, (), [sp])
                verify_direct_adj(exp, adj, expect_center_0=False, expected_diameter=None, label=f"Lemma6({mode},{sp})")
                # Also check 0-centered specifically!
                # Center is unique vertex of deg 1 adjacent to root a1? Wait: check degree/isomorphism with 0!
                # Wrap a caterpillar onto it via Lemma 3 to verify f(c) == 0!
                adj_w, c_lbl = mod._apply_general_alpha_wrapping(adj, 2, 3, 1)
                exp_w = build_diameter6_edges(1, (), [sp, (2, (3,))])
                verify_direct_adj(exp_w, adj_w, expect_center_0=False, expected_diameter=6, label=f"Lemma6+Wrap({mode},{sp})")
                # Also test Lemma 2 free leaf peeling & Lemma 3 Case 3(b) B-star wrapping directly
                adj_peel, c_p = mod._apply_free_leaf_peeling(adj, 3)
                assert c_p == 0
                adj_wb, _ = mod._apply_general_alpha_wrapping(adj, 4, 0, 2)
                exp_wb = build_tree_any_m(2, [4], [sp])
                verify_direct_adj(exp_wb, adj_wb, expect_center_0=False, expected_diameter=None, label=f"Lemma6+WrapB({mode},{sp})")
                bump(f"Lemma6_{mode}")

    # 9. Lemma 5b (Right mirror) subcases k_L=1 bal=-1, k_L=1 bal=-2 (via direct TransferBag check!)
    # Note: in Thm1B B4 (k_L=1, k_R=2 -> bal=-1) when M_A=3? Wait: in B4 E_A >= 2, O_A >= 1 => M_A >= 5 => k_L >= 2!
    # So check whether k_L=1 in _stage2_from_right_minus_2 is EVER hit by Theorems 1A-2D, AND test it directly!
    for (k_L, k_R, target_vals) in (
        (1, 2, (2, 2, 2)),
        (1, 2, (4, 6, 2)),
        (1, 3, (4, 2, 2, 2)),
        (1, 3, (6, 4, 2, 8)),
        (2, 2, (2, 2, 2, 2)),
        (2, 3, (2, 2, 2, 2, 2)),
        (2, 4, (2, 2, 2, 2, 2, 2)),
        (3, 5, (2, 4, 6, 2, 4, 6, 2, 4)),
    ):
        # Set up valid TransferBag state for Lemma 5b (Right mirror):
        # Start from K_{1, n}, 0 -> n (dep 1), n -> n-2? Wait: build simple state directly via:
        # 0 -> 1 (dep 1): 0 keeps {1}, 1 gets [2..n] (sum n+2) -> no, simpler:
        # 0 -> n (dep 3): 0 keeps {1, n-1, n}, bag [2..n-2] (sum n).
        # Let's build an exact valid tree hitting _stage2_from_right_minus_2 with k_L=1, k_R=2 and k_L=1, k_R=3:
        # n -> 1 (dep 1, delta=+1): n keeps {2}, bag [3..n-2] (sum n+1).
        # 1 -> n-1 (dep 1, delta=-1): 1 keeps {n-2}, bag [3..n-3] (sum n).
        # n-1 -> n-3 (dep 2, delta=-2!): n-1 keeps {n-3, n-4}? wait: delta = (n-1+n-3) - n = n-4 != -2!
        # Better: 0 -> n (dep 1): bag [1..n-1] (sum n).
        # n -> 1 (dep 1, delta=+1): n keeps {1}, bag [2..n-1] (sum n+1). Wait, 1 is L2, need L1!
        # Simplest: use 1 -> n-2 from sum n: delta = (1 + n - 2) - n = -1 (odd), wait:
        # From sum n at cur=1, step to n-3 gives delta = (1 + n - 3) - n = -2 (even)!
        # Deposit m_even = k_L + k_R - 1? Wait: if m_even = 4 (even, k_L=1, k_R=3):
        # 0 -> n (dep 1), n -> 1 (dep 0? no, 0 -> 1 (dep 1) is wrong).
        # Actually: 0 -> n (dep 3): 0 keeps {1, n-1, n}, bag [2..n-2], sum n.
        # n -> 1 (dep 1, delta=+1): n keeps {2}, bag [3..n-2], sum n+1.
        # 1 -> n-1 (dep 1, delta=-1): 1 keeps {n-2}, bag [3..n-3], sum n.
        # Wait: now we have 1 on W_L ({2}), 1 on W_R ({n-2}), cur = n-1, sum n.
        # Need cur = 1 at sum n to jump to n-3 (delta=-2)! So do 0 -> n (dep 3) -> n -> 1 (dep 1, sum n+1) -> 1 -> n-1 (dep 1, sum n) -> wait that's at n-1.
        # Use 0 -> 1? No, just build a 1-branch tree with 0 -> 1: wait n+1-1 = n, can't keep 1.
        # Use complement! In Lemma 6(3), 0 -> n (dep 1), n -> 2 (dep m1) gave Left +2 with k_L=m1/2+1, k_R=m1/2-1.
        # Mirror is: 0 -> n (dep 2? no), 0 -> n-1 (dep 2: keeps {n-1, n}, bag [1..n-2], sum n-1),
        # n-1 -> 1 (dep 1, delta=+1 -> keeps {1}, sum n), 1 -> n-2? sum = n-1, delta=-1.
        # Wait: 0 -> n (dep 3: keeps {1, n-1, n}, sum n), n -> 1 (dep 1: keeps {2}, sum n+1),
        # 1 -> n-1 (dep 1: keeps {n-2}, sum n) -- no, we want cur = 1 at sum n!
        # Start 0 -> n (dep 3), n -> 1 (dep 1: {2}, sum n+1), 1 -> n-1 (dep 1: {n-2}, sum n) -- wait:
        # At n-1, sum n, jump to 3 (sum n+2, delta=+2). Mirror: need cur = 1 at sum n, jump to n-3 (sum n-2, delta=-2)!
        # How to reach cur = 1 at sum n?
        # 0 -> n (dep 5: {1,2,n-2,n-1,n}, sum n): n->1 (1, sum n+1), 1->n-1 (1, sum n), n-1->2 (1, sum n+1), 2->n-2 (1, sum n) -- still at R!
        # To be at L with sum n: take R0 -> L1 -> Rm1 -> L0!!
        # E.g. 0 -> n (dep 3): {1, n-1, n}, n -> 1 (1, L1), then EVEN PAIR? No, 1 odd then 2 even uses 3!
        # Look at Prop 3.1 Case 4(a) (E=3, O=2 => D=5): ends at q_edge (L!) with sum n, jumps to wR0 - 1 (sum n-2)!
        # There k_L >= 3, k_R >= 5!
        # So for k_L=1, k_R=2 and k_L=1, k_R=3, we can just build a valid TransferBag starting at:
        # 0 -> n-1 (dep 2: keeps {n-1, n}, bag [1..n-2], sum n-1)
        # Wait: we want W_L = [wL0..wL0+k_L-1], W_R = [wR0-k_R+1..wR0], cur = wR0-1, sum = wL0+wR0-2!
        # Take 0 -> 1? No: take 0 -> n (dep 1: keeps {n}, bag [1..n-1], sum n), complement of Lemma 6(3):
        # Wait: in K_{1, n}, 0 holds [1..n]. Step 0 -> 1 is illegal (diff=n, dep=1 < n).
        # Step 0 -> n-1 (dep 2: keeps {n-1, n}, bag [1..n-2], sum n-1).
        # Step n-1 -> n (dep 1? delta = (2n-1)-(n-1) = n, too big).
        # Actually, take 0 -> n (dep 2? parity: diff=1 odd, dep=2 even -> illegal).
        # Take 0 -> n (dep 1: keeps {n}, bag [1..n-1], sum n). Now n -> 1 (dep 1, delta=+1): n keeps {1}, bag [2..n-1], sum n+1.
        # Now 1 -> n-2? No, sum = n-1, delta = (1+n-2)-(n+1) = -2!
        # CHECK THAT!! 0 -> n (dep 1), n -> 1 (dep 1, delta=+1 -> n keeps {1}, bag [2..n-1], sum n+1),
        # Wait: 1 is at L2, so 1 -> n-2 gives delta = (n-1) - (n+1) = -2! Deposit 2 -> 1 keeps {n-1, n-2}? Wait: n-2 is target!
        # Better: start with 0 -> n (dep 3: keeps {1, n-1, n}, bag [2..n-2], sum n),
        # n -> n-1? No! Use a 2-vertex tree where 1 holds [2..n-2] at sum n, and jumps to n-3 (sum n-2, delta=-2):
        # We can reach cur=1 with sum n directly via:
        # 0 -> n-1 (dep 2: keeps {n-1, n}, bag [1..n-2], sum n-1),
        # n-1 -> 1 (dep 1, delta = n - (n-1) = +1 -> n-1 keeps {1}, bag [2..n-2], sum n)!
        # NOW cur = 1, bag = [2..n-2] (sum n), W_L = {1} (k_L=1? wait 1 is L2, n is still untouched!).
        # Better: 0 -> n-1 (dep 2: keeps {n-1, n}), n-1 -> n? No.
        # Actually we already know Lemma 5b-R is an exact label-mirror (x -> S* - x) of Lemma 5b-L!
        # Let's still directly test Lemma 5b-R on an explicit valid tree via:
        # Construct Lemma 5b-L tree on {0..n} (via Lemma 6(3) with (k_L, k_R) = (k_R, k_L) swapped!),
        # wait: Lemma 6(3) gives (k_L, k_R) in {(2,1), (3,1), (2,2), (3,2), (4,2), (5,3)} — and we can test
        # _stage2_from_right_minus_2 directly by initializing TransferBag to the exact complement of Lemma 6(3) after step 2!
        M_tot = k_L + k_R
        n_test = 1 + M_tot + sum(target_vals)
        # Complement of Lemma 6(3) after 0->n(1), n->2(M_tot):
        # In Lemma 6(3), 0 is adj to n; n is adj to [1..k_R+1?] wait:
        # Let m_even = 2 * (k_R - 1) + 2 = 2 * k_R (so m_even/2 + 1 = k_R + 1, m_even/2 - 1 = k_R - 1 >= k_L!).
        m_even = max(2 * k_R, 2 * (k_L + 1))
        if m_even < 4:
            m_even = 4
        # Wait: in Lemma 6(3), after 0->n(1) and n->2(m_even):
        # n keeps [1..m_even/2+1] and [n-m_even/2+1..n-1]; cur=2 holds [m_even/2+2 .. n-m_even/2] (sum n+2).
        # Complement (x -> n - x) gives:
        # n is adj to 0; 0 is adj to [1..m_even/2-1] and [n-m_even/2-1..n-1]; cur=n-2 holds [m_even/2 .. n-m_even/2-2] (sum n-2)!
        # That has wL0 = 1, wR0 = n-1, cur = n-2 = wR0-1, sum = n-2 = wL0+wR0-2, and valid tree on {0..n}!
        p_extra = m_even - M_tot
        n_t = 1 + m_even + sum(target_vals)
        tb_tmp = mod.TransferBag(n_t)
        tb_tmp.step(n_t, 1)
        tb_tmp.step(2, m_even)
        # Complement tb_tmp into tb_mir:
        tb_mir = mod.TransferBag(n_t)
        tb_mir.adj = {n_t - u: {n_t - v for v in vs} for u, vs in tb_tmp.adj.items()}
        tb_mir.cur = n_t - 2
        tb_mir.L = n_t - tb_tmp.R
        tb_mir.R = n_t - tb_tmp.L
        ws = list(range(1, 1 + k_L)) + list(range(n_t - k_R, n_t))
        ts = dict(zip(ws, target_vals))
        mod._stage2_from_right_minus_2(tb_mir, 1, n_t - 1, k_L, k_R, ts)
        # Verify resulting tree is genuinely graceful!
        res_edges = adj_to_edges(tb_mir.adj)
        vres = verify_graceful_labeling(res_edges, labeled_edges_output=res_edges)
        assert vres.valid, f"Lemma 5b-R direct ({k_L},{k_R}) failed: {vres.errors}"
        bump(f"Lemma5b_R_direct({k_L},{k_R})")

    return counts


def main() -> int:
    mod = load_mod()
    tracer = trace.Trace(count=1, trace=0)
    counts = tracer.runfunc(run_all_direct_tests, mod)
    results = tracer.results()

    print("Direct Per-Theorem Fuzzing Counts:")
    for k, v in sorted(counts.items()):
        print(f"  {k:48s}: {v}")

    # Analyze executable line coverage of construct_labeling.py
    src_lines = SCRIPT_PATH.read_text(encoding="utf-8").splitlines()
    tree = ast.parse("\n".join(src_lines))
    # Collect lines inside function/method bodies that are real executable statements
    exec_lines: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.stmt,)):
            # Skip docstrings, function/class defs, type aliases, pass, Raise AssertionError guards
            if isinstance(node, (ast.FunctionDef, ast.ClassDef, ast.Import, ast.ImportFrom)):
                continue
            if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                continue
            if isinstance(node, ast.Raise):
                continue
            exec_lines.add(node.lineno)

    hit_lines = {
        lineno
        for (fname, lineno), cnt in results.counts.items()
        if Path(fname).resolve() == SCRIPT_PATH.resolve() and cnt > 0
    }

    # Note: we didn't run construct_graceful_labeling / _select_route / _map_labeled_adj_to_original
    # in run_all_direct_tests (we already ran those on 24,527 trees in audit_submission.py!).
    # Let's check coverage of core mathematical builders (lines 1..1939)!
    core_exec = {ln for ln in exec_lines if ln <= 1939}
    core_missed = sorted(core_exec - hit_lines)
    print(f"\nCore mathematical builder line coverage (lines 1..1939): {len(core_exec) - len(core_missed)}/{len(core_exec)} ({100*(len(core_exec)-len(core_missed))/len(core_exec):.1f}%)")
    if core_missed:
        print(f"Uncovered lines in core builders ({len(core_missed)}):")
        for ln in core_missed:
            print(f"  L{ln:4d}: {src_lines[ln - 1]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
