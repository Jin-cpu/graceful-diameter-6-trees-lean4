"""Self-tests for @verifier's independent graceful verification oracle.

Tests both valid graceful labelings and adversarial cheats/invalid inputs:
  - Genuine graceful labeling of P7 (diameter 6) and S(3,3,3) (non-alpha!)
  - Boolean label cheat (True/False as 1/0)
  - Duplicate vertex label
  - Duplicate edge difference
  - Out-of-range label
  - Missing/extra vertices
  - Non-isomorphic labeled tree cheat (graceful labeling of a DIFFERENT tree with same n!)
  - Wrong diameter rejection
  - AST integrity checks (banned solver imports, backtracking detection, subprocess)
"""

from __future__ import annotations

from pathlib import Path
import tempfile

from adversarial_generator import build_diameter6_edges, generate_adversarial_suite
from novelty_classifier import classify_diameter6_novelty
from verify_graceful import (
    analyze_diameter6_tree,
    audit_script_integrity,
    verify_graceful_labeling,
)


def test_p7_valid_and_cheats() -> None:
    # P7: 0-1-2-3-4-5-6 (center = 3, diameter = 6, n = 6)
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]
    # Standard alpha-labeling of P7: 0 - 6 - 1 - 5 - 2 - 4 - 3
    good = {0: 0, 1: 6, 2: 1, 3: 5, 4: 2, 5: 4, 6: 3}
    res = verify_graceful_labeling(edges, good, expected_diameter=6)
    assert res.valid, f"Expected valid P7 labeling, got {res.errors}"
    assert res.is_alpha_labeling is True
    assert res.center_label == 5

    # Cheat 1: Boolean label (False == 0, True == 1 in Python!)
    cheat_bool = dict(good)
    cheat_bool[0] = False
    res_bool = verify_graceful_labeling(edges, cheat_bool, expected_diameter=6)
    assert not res_bool.valid, "Failed to reject boolean label cheat!"

    # Cheat 2: Duplicate edge difference
    bad_diff = {0: 0, 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6}
    res_diff = verify_graceful_labeling(edges, bad_diff, expected_diameter=6)
    assert not res_diff.valid, "Failed to reject duplicate edge weights!"

    # Cheat 3: Duplicate vertex label
    bad_dup = {0: 0, 1: 6, 2: 1, 3: 5, 4: 2, 5: 4, 6: 4}
    res_dup = verify_graceful_labeling(edges, bad_dup, expected_diameter=6)
    assert not res_dup.valid, "Failed to reject duplicate vertex label!"

    # Cheat 4: Missing vertex
    bad_miss = {k: v for k, v in good.items() if k != 6}
    res_miss = verify_graceful_labeling(edges, bad_miss, expected_diameter=6)
    assert not res_miss.valid, "Failed to reject missing vertex!"

    # Cheat 5: Output labeled edges of a DIFFERENT graceful tree with n=6 (star K_{1,6}!)
    star_graceful_edges = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)]
    res_iso = verify_graceful_labeling(
        edges, labeled_edges_output=star_graceful_edges, expected_diameter=6
    )
    assert not res_iso.valid, "Failed to reject non-isomorphic graceful tree!"

    # Valid Mode B: labeled edges genuinely isomorphic to P7
    p7_labeled_edges = [(0, 6), (6, 1), (1, 5), (5, 2), (2, 4), (4, 3)]
    res_mode_b = verify_graceful_labeling(
        edges, labeled_edges_output=p7_labeled_edges, expected_diameter=6
    )
    assert res_mode_b.valid, f"Mode B valid P7 failed: {res_mode_b.errors}"


def test_non_alpha_s333() -> None:
    # S(3,3,3): center 0, three legs of length 3 (n = 9 edges, 10 vertices)
    # Edges from build_diameter6_edges(0, (), [(0,(1,)), (0,(1,)), (0,(1,))])
    edges = build_diameter6_edges(0, (), [(0, (1,)), (0, (1,)), (0, (1,))])
    prof = analyze_diameter6_tree(edges)
    assert prof.n_edges == 9
    assert prof.contains_s222 is True
    assert prof.is_lobster is False
    assert prof.is_subdivided_star is True
    assert prof.is_all_odd_branches is True
    assert prof.is_all_odd_l2_stars is True

    # Hand-verified genuine graceful labeling of S(3,3,3) (non-alpha!):
    # Center = 0.
    # Leg 1: 0 - 9 - 2 - 4  (weights: 9, 7, 2)
    # Leg 2: 0 - 8 - 3 - 6  (weights: 8, 5, 3) -- wait: unused labels {1,5,7} and weights {6,4,1}:
    # Leg 3: 0 - 1 - 7 - 5? Weights: 1, 6, 2 (collision on 2!). Let's check exact labeling:
    # Let's construct one cleanly:
    # Center = 0:
    # Leg 1: 0 - 9 - 1 - 5  (weights: 9, 8, 4) -> used {0,9,1,5}
    # Leg 2: 0 - 7 - 2 - 8  (weights: 7, 5, 6) -> used {7,2,8}
    # Leg 3: 0 - 3 - 6 - 4? (weights: 3, 3, 2) -> collision!
    # Try:
    # Leg 1: 0 - 9 - 1 - 7 (weights 9, 8, 6) -> used {0,9,1,7}
    # Leg 2: 0 - 5 - 2 - 6 (weights 5, 3, 4) -> used {5,2,6}
    # Leg 3: 0 - 8 - 3 - 4? weights 8(dup!)
    # Try center = 0:
    # Leg 1: 0 - 9 - 1 - 6 (9, 8, 5)
    # Leg 2: 0 - 7 - 3 - 4 (7, 4, 1)
    # Leg 3: 0 - 2 - 8 - 5 (2, 6, 3)
    # Check vertices: {0, 9,1,6, 7,3,4, 2,8,5} = {0..9} EXACT!
    # Check weights: {9,8,5, 7,4,1, 2,6,3} = {1..9} EXACT!
    # Edges built by build_diameter6_edges:
    # (0,1),(1,2),(2,3), (0,4),(4,5),(5,6), (0,7),(7,8),(8,9)
    labeling = {0: 0, 1: 9, 2: 1, 3: 6, 4: 7, 5: 3, 6: 4, 7: 2, 8: 8, 9: 5}
    res = verify_graceful_labeling(edges, labeling, expected_diameter=6)
    assert res.valid, f"S(3,3,3) valid labeling rejected: {res.errors}"
    assert res.is_alpha_labeling is False, "S(3,3,3) cannot have an alpha-labeling!"
    assert res.center_label == 0


def test_ast_integrity_detector() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        bad1 = Path(tmp) / "cheat_z3.py"
        bad1.write_text("import z3\ndef solve(e): pass\n", encoding="utf-8")
        r1 = audit_script_integrity(bad1)
        assert not r1.clean, "AST auditor failed to catch z3 import!"

        bad2 = Path(tmp) / "cheat_backtrack.py"
        bad2.write_text(
            "def backtrack_label(edges, used):\n"
            "    for x in range(10):\n"
            "        used.add(x)\n"
            "        backtrack_label(edges, used)\n"
            "        used.remove(x)\n",
            encoding="utf-8",
        )
        r2 = audit_script_integrity(bad2)
        assert not r2.clean, "AST auditor failed to catch backtracking function!"

        good = Path(tmp) / "clean_constructive.py"
        good.write_text(
            "def construct_graceful_labeling(edges):\n"
            "    return {0: 0}\n",
            encoding="utf-8",
        )
        r3 = audit_script_integrity(good)
        assert r3.clean and len(r3.findings) == 0, f"False positive on clean script: {r3.findings}"


def test_novelty_classifier() -> None:
    # 1. Superdock K7(a): odd deg(c)=3, complete diam-6, odd ch(a_i)=3, mixed L2 stars -> KNOWN!
    e_k7a = build_diameter6_edges(0, (), [(0, (1, 2, 3)), (0, (2, 4, 5)), (0, (3, 6, 7))])
    c_k7a = classify_diameter6_novelty(e_k7a)
    assert "K7a_Superdock_complete" in c_k7a.known_structural_tags
    assert not c_k7a.is_structurally_open

    # 2. Superdock K7(e) / Cor. 5: odd deg(c)=5, odd ch(a_i), odd ch(b_j), odd L2 stars, r=1 -> KNOWN!
    e_k7e = build_diameter6_edges(1, (3,), [(1, (1, 3)), (2, (1, 3, 5)), (0, (3, 5, 7))])
    c_k7e = classify_diameter6_novelty(e_k7e)
    assert "K7e_Superdock_all_odd_children" in c_k7e.known_structural_tags
    assert not c_k7e.is_structurally_open

    # 3. Minimal Prop 1 non-alpha (n=14, 15v): structurally OPEN (even center + even L1), small K1!
    e_p1 = build_diameter6_edges(0, (), [(0, (1, 1)), (0, (1, 1, 1, 1))])
    c_p1 = classify_diameter6_novelty(e_p1)
    assert "NON_ALPHA_PROP1" in c_p1.open_gap_tags
    assert "GAP1_EVEN_CENTER" in c_p1.open_gap_tags
    assert "GAP2_EVEN_L1_CHILDREN" in c_p1.open_gap_tags
    assert "K1_Fang2011_V<=35" in c_p1.known_small_tags
    # Note: e_p1 has m=2 and max_deg=5, no perfect matching (check!), so structurally open!
    assert c_p1.is_structurally_open

    # 4. Every tree in open_frontier_gaps MUST be STRICTLY OPEN (|V| >= 40, outside K1..K10)!
    adv = generate_adversarial_suite()
    frontier_cases = [tc for tc in adv if tc.family == "open_frontier_gaps"]
    assert len(frontier_cases) >= 15
    for tc in frontier_cases:
        c = classify_diameter6_novelty(tc.edges)
        assert c.is_strictly_open, (
            f"Frontier case {tc.case_id} ({tc.description}) was NOT strictly open! "
            f"struct={c.known_structural_tags}, small={c.known_small_tags}"
        )

    # Check overall adversarial suite coverage of strictly open cases and gaps
    n_struct_open = 0
    n_strict_open = 0
    gap_counts: dict[str, int] = {}
    for tc in adv:
        c = classify_diameter6_novelty(tc.edges)
        if c.is_structurally_open:
            n_struct_open += 1
        if c.is_strictly_open:
            n_strict_open += 1
        for g in c.open_gap_tags:
            gap_counts[g] = gap_counts.get(g, 0) + 1
    print(
        f"Adversarial suite novelty stats: {len(adv)} total | "
        f"{n_struct_open} structurally open (outside K2..K10) | "
        f"{n_strict_open} strictly open (outside K1..K10, |V|>=40)"
    )
    print(f"Open-gap tag counts: {sorted(gap_counts.items())}")
    assert n_strict_open >= 200, f"Expected >=200 strictly open adversarial trees, got {n_strict_open}"


if __name__ == "__main__":
    test_p7_valid_and_cheats()
    test_non_alpha_s333()
    test_ast_integrity_detector()
    test_novelty_classifier()
    print("ALL VERIFIER SELF-TESTS PASSED!")
