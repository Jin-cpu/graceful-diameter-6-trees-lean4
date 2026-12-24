"""Exhaustive and randomized stress tests for Theorem Q (Complete-Tree Case of Superdock Conjecture 6.2 & T_6^{(4t, 2)}).

Verifies:
1. AST anti-cheat gate (`audit_script_integrity`) on `proofs/superdock62.py` (0 findings).
2. First-principles certificate gate (`audit/check_superdock62.py`).
3. All 900 / 900 parity configurations of Ziyang Li's T_6^{(4, 2)} grid (D in {5, 7}),
   via BOTH `prefer_mode='4t2'` and `prefer_mode='conj62'`, plus `extended_labeling`.
4. 400 T_6^{(4t, 2)} trees across t in {1, 2, 3, 4} (D = 5, 9, 13, 17, 19) with center leaves r >= 0.
5. 3,960 complete-tree Superdock Conjecture 6.2 trees covering all 330 irreducible 8-type profiles x all r in 0..3
   x simultaneous 4-parent (oo, eeee) pumping, verified in both vertex-map and labeled-edge modes
   with center label == 0.
"""
from __future__ import annotations

import itertools
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "audit"))

from adversarial_generator import build_diameter6_edges, permute_vertex_ids
import check_superdock62
from proofs import extended_labeling as ext
from proofs import superdock62 as s62
from verify_graceful import audit_script_integrity, verify_graceful_labeling

PARENT_SPECS = check_superdock62.PARENT_SPECS


def _verify_zero_centered_tree(edges, labeling, tag: str) -> None:
    rep = verify_graceful_labeling(edges, labeling, expected_diameter=6)
    if not rep.valid:
        raise ValueError((tag, rep))
    mapped = [(labeling[u], labeling[v]) for u, v in edges]
    rep2 = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not rep2.valid:
        raise ValueError((tag, rep2))
    # Verify the unique center vertex has label 0:
    c, _, _, _ = s62.base._parse_diameter6_tree(edges)
    if labeling[c] != 0:
        raise ValueError(f"{tag}: expected 0-centered labeling, got center label {labeling[c]}")


def main() -> int:
    t0 = time.time()
    ast_rep = audit_script_integrity(ROOT / "proofs" / "superdock62.py")
    if ast_rep.findings:
        raise ValueError(ast_rep.findings)
    print("1. AST integrity check on proofs/superdock62.py: CLEAN (0 findings)")

    check_superdock62.main()

    # 3. All 1,020 / 1,020 parity configurations of Ziyang Li's T_6^{(4, 2)} benchmark grid:
    #    - 4 two-child branches: 3 multiset types per branch ((1,1), (1,2), (2,2)) -> C(3+4-1, 4) = 15 configs
    #    - D = 5 (1 odd branch of length m in {1, 3, 5}: 2 + 4 + 6 = 12 parity multisets) -> 15 * 12 = 180
    #    - D = 7 (3 odd branches of lengths in {1, 3}: 6 parity types -> C(6+3-1, 3) = 56) -> 15 * 56 = 840
    #    - Total: 15 * (12 + 56) = 1,020 configurations across r in 0..2
    two_child_types = [(1, 1), (1, 2), (2, 2)]
    even_4_multisets = list(itertools.combinations_with_replacement(two_child_types, 4))
    odd_1_types = [(1,), (2,), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2),
                   (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 2, 2), (1, 1, 2, 2, 2), (1, 2, 2, 2, 2), (2, 2, 2, 2, 2)]
    odd_3_types = list(itertools.combinations_with_replacement([(1,), (2,), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)], 3))

    li_count = 0
    for ev4 in even_4_multisets:
        for odd_group in [[o1] for o1 in odd_1_types] + [list(o3) for o3 in odd_3_types]:
            r_c = (li_count % 3)
            bs = list(ev4) + odd_group
            edges = build_diameter6_edges(r_c, [], [(0, b) for b in bs])
            lbl_4t = s62.construct_graceful_labeling(edges, prefer_mode="4t2")
            _verify_zero_centered_tree(edges, lbl_4t, f"Li_4t2_{li_count}")
            lbl_62 = s62.construct_graceful_labeling(edges, prefer_mode="conj62")
            _verify_zero_centered_tree(edges, lbl_62, f"Li_conj62_{li_count}")
            # Also verify integrated extended_labeling covers 100% of them!
            lbl_ext = ext.construct_graceful_labeling(edges)
            rep_ext = verify_graceful_labeling(edges, lbl_ext, expected_diameter=6)
            if not rep_ext.valid:
                raise ValueError(f"ext failed on Li_{li_count}")
            li_count += 1
    print(f"3. Exhaustive Li T_6^(4,2) grid (D=5 & D=7, r in 0..2): PASS {li_count} / {li_count} (100% in 4t2, conj62, and extended_labeling)!")

    # 4. 400 T_6^{(4t, 2)} trees across t = 1, 2, 3, 4 (4, 8, 12, 16 two-child even branches):
    rng = random.Random(20261217)
    t4_count = 0
    for t_val in (1, 2, 3, 4):
        for trial in range(100):
            ev_bs = [(rng.choice([1, 2, 3, 4]), rng.choice([1, 2, 3, 4])) for _ in range(4 * t_val)]
            u_val = rng.choice([0, 1, 2])
            odd_bs = [tuple(rng.choice([1, 2, 3, 4]) for _ in range(rng.choice([1, 3, 5]))) for _ in range(2 * u_val + 1)]
            r_c = rng.choice([0, 2, 5])
            edges = build_diameter6_edges(r_c, [], [(0, b) for b in (ev_bs + odd_bs)])
            permuted = permute_vertex_ids(edges, 50000 + t4_count, shift=313)
            lbl = s62.construct_graceful_labeling(permuted, prefer_mode="4t2")
            _verify_zero_centered_tree(permuted, lbl, f"T6_4t2_t{t_val}_{trial}")
            lbl_ext = ext.construct_graceful_labeling(permuted)
            if not verify_graceful_labeling(permuted, lbl_ext, expected_diameter=6).valid:
                raise ValueError(f"ext failed on T6_4t2_t{t_val}_{trial}")
            t4_count += 1
    print(f"4. Multi-block T_6^(4t,2) stress (t=1..4, up to D=21): PASS {t4_count} / {t4_count}!")

    # 5. All 330 x 4 x 3 = 3,960 complete-tree Superdock Conjecture 6.2 trees with simultaneous 4-parent (oo, eeee) pumping!
    odd_templates_by_r = {
        0: [[(1,)], [(1, 1, 1), (1, 2, 2), (2, 1, 2)], [(1,), (1, 1, 2), (1, 1, 2)]],
        1: [[(2,)], [(1, 1, 2), (1, 1, 1), (1, 2, 2, 2, 2)], [(1, 1, 2), (1,), (1,)]],
        2: [[(1, 2, 2)], [(2,), (2,), (1,)], [(1,), (2, 2, 2), (2, 2, 2)]],
        3: [[(2, 2, 2)], [(2,), (2,), (2,)], [(1, 2, 2), (2,), (1,)]],
    }

    def make_branch(tname: str, a_oo: int, b_ee: int) -> tuple[int, ...]:
        bm, be, noo, nee = PARENT_SPECS[tname]
        num_o = (bm - be) + (2 * a_oo if noo else 0)
        num_e = be + (4 * b_ee if nee else 0)
        st = [rng.choice([1, 3, 5]) for _ in range(num_o)] + [rng.choice([2, 4, 6]) for _ in range(num_e)]
        rng.shuffle(st)
        return tuple(st)

    all_330 = list(itertools.combinations_with_replacement(list(PARENT_SPECS), 4))
    c62_count = 0
    max_n = 0
    for prof_key in all_330:
        for r_target in range(4):
            for pump_trial in range(3):
                ev_bs = []
                for tname in prof_key:
                    if pump_trial == 0:
                        a_oo, b_ee = 0, 0
                    elif pump_trial == 1:
                        a_oo, b_ee = 1, 1
                    else:
                        a_oo, b_ee = rng.choice([0, 1, 2, 3]), rng.choice([0, 1, 2])
                    ev_bs.append(make_branch(tname, a_oo, b_ee))
                tpl = odd_templates_by_r[r_target][pump_trial % 3]
                odd_bs = [tuple(s + 2 * rng.choice([0, 1]) for s in br) for br in tpl]
                r_c = rng.choice([0, 1, 4])
                edges = build_diameter6_edges(r_c, [], [(0, b) for b in (ev_bs + odd_bs)])
                max_n = max(max_n, len(edges))
                lbl = s62.construct_graceful_labeling(edges, prefer_mode="conj62")
                _verify_zero_centered_tree(edges, lbl, f"Conj62_{prof_key}_r{r_target}_{pump_trial}")
                if pump_trial == 1:
                    permuted = permute_vertex_ids(edges, 90000 + c62_count, shift=717)
                    lbl_ext = ext.construct_graceful_labeling(permuted)
                    if not verify_graceful_labeling(permuted, lbl_ext, expected_diameter=6).valid:
                        raise ValueError(f"ext failed on Conj62_{prof_key}_r{r_target}")
                c62_count += 1

    print(
        f"5. Complete-tree Superdock Conjecture 6.2 stress (all 330 profiles x r=0..3 x simultaneous 4-parent pumping, max n={max_n}): "
        f"PASS {c62_count} / {c62_count} in {time.time() - t0:.2f}s!"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
