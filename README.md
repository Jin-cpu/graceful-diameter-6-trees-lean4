# Graceful Diameter-6 Trees in Lean 4 (`graceful-diameter-6-trees-lean4`)

[![Verify Lean 4 & Python Audit](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/github/1481948375.svg)](https://doi.org/10.5281/zenodo.24780101)
![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(zero%20Mathlib)-blue)
![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen)
![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)

## Release v8.3.0 · 2027-01-02

**Jing Wang**, North China Electric Power University · [220261020419@ncepu.edu.cn](mailto:220261020419@ncepu.edu.cn)

[35-page manuscript (v8.2.0)](docs/papers/superdock62_positive_and_gap.pdf) · [v8.3.0 Addendum](docs/RELEASE_v8.3.0_ADDENDUM.md) · [LaTeX source](docs/papers/superdock62_positive_and_gap.tex) · [Citation](CITATION.cff) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.24780101)

Superdock’s Conjecture 6.2 asks for a graceful labeling with the center labeled zero when the center has odd degree and exactly four neighbors have an even number of children. **The result holds for every such diameter-six tree without level-two leaves.** Direct center leaves count as neighbors with zero children, so they contribute to the four. The general case with level-two leaves (`HasZero`) and the unrestricted diameter-six Graceful Tree Conjecture remain open. The manuscript has not undergone external peer review.

A row lists the child counts of the level-two vertices below one neighbor of the center. An empty row `[]` represents a direct center leaf. A zero **in** a row represents a level-two leaf. A deep branch has at least one positive entry; a shallow branch has a nonempty row of zeros. With `D` deep branches, `k` shallow branches and `r` direct leaves, `deg(c) = D + k + r`. In the all-positive case `k = 0` and `deg(c) = D + r`.

This release adds three new `r = 4` `HasZero` Lean 4.36.0 modules (`Superdock62TerminalCaps`, `Superdock62DoubleGapExt`, `Superdock62Stage1D`), wires them into `Superdock62Unified` and `GracefulDiam6`, and provides a one-command release verifier (`audit/verify_release_v8_3_0.py`). The 191 pre-existing Lean modules from `v8.2.0` are unchanged. The 35-page PDF manuscript (`docs/papers/superdock62_positive_and_gap.pdf`) remains the `v8.2.0` manuscript and is accompanied by [`docs/RELEASE_v8.3.0_ADDENDUM.md`](docs/RELEASE_v8.3.0_ADDENDUM.md) for all `v8.3.0` Lean additions. The kernel checks the results for the canonical `Diam6Tree` representation. Proposition 2.1 supplies the converse construction from arbitrary finite diameter-six trees on paper. Table 4 maps the `v8.2.0` results to formal declarations.

## Odd numbers of deep branches

After removing any direct center leaves, suppose every leaf is at depth three.
For **odd D ≥ 5** deep branches and an **even number of even-length rows**,
there is a graceful labeling with the center labeled zero. This includes the
case of 4t+2 even rows with arbitrary positive star sizes.

See [the Lean statement](lean/GracefulDiam6/OddDegreeEven.lean),
[the 4t+2 proof](lean/GracefulDiam6/OddDegreeFull.lean),
[the proof guide](proofs/odd_degree_zh.md) and
[the constructor](proofs/odd_degree.py) (`SD62.TwoLane.OddDegree.even_rows` in Lean).
Run `python -B audit/check_odd_degree_tails.py` to replay the finite rules
and test the resulting labeled trees.

## Superdock 6.2

The [Lean entry point](lean/GracefulDiam6/Superdock62Unified.lean) proves **all cases
without level-two leaves** (theorem `SD62.positive`, plus `SD62.positive_extra_leaves`
for restoring arbitrary extra direct leaves above a base count `0 ≤ r ≤ 4` satisfying the hypothesis).
The theorem `SD62.target_iff_zero` reduces the full conjecture to trees with at least
one level-two leaf, including trees with shallow branches. A
[center-zero constructor](proofs/superdock62_center.py) implements the positive
theorem and tries additional rules on inputs containing zeros.
Run `python -B audit/check_sd62_center.py` to check all five direct-leaf counts.

For trees with level-two leaves, [SD62Gap](lean/GracefulDiam6/SD62Gap.lean)
provides two conditional transfer lemmas, `Gap.share` and `Gap.mirror`.
They preserve the remaining labeling problem when a construction can reserve
two suitable intervals. [SD62GapLift](lean/GracefulDiam6/SD62GapLift.lean)
uses `Gap.share` for three table-free families that allow `HasZero` (see Theorem 1.6 for the exact profiles and reserve bounds),
wired into `Covered.gapLift`: `arch_zeros` (`r = 0` with even shallow branch
`starsB = [2s]` or `r = 1`, plus even level-2 leaves on two deep rows), `duoEO_zeros`
(`r = 3` with even level-2 leaves on both deep rows), and `relayEO_zeros_r3`
(`D = 2q + 4` deep branches, `r = 3`, `deg(c) = D + r = 2q + 7`, absorbing arbitrary even level-2 leaves across
`q + 3` branches simultaneously). Finding such layouts for all `HasZero` trees remains
open. Both Superdock 6.2 and the general diameter-six conjecture remain open.

In `v8.3.0`, three additional `r = 4` `HasZero` modules extend the formal frontier:
- [`Superdock62TerminalCaps`](lean/GracefulDiam6/Superdock62TerminalCaps.lean) (48 exported theorems): all 13 terminal cap families plus `solveTK1Hole_complete_bijective` / `solveSymOdd_bijective` bridged to `SD62.Filled`.
- [`Superdock62DoubleGapExt`](lean/GracefulDiam6/Superdock62DoubleGapExt.lean) (7 exported theorems): `rem = 1` (`UDUR`) and `rem = 3` (`UDUL`) branches unified in `DoubleGapExt.PlanAll` (`four_double_gap_ext_all`), wired into `Covered.doubleGapExt`, `Covered.doubleGapExtRem3`, and `Covered.doubleGapExtAll`.
- [`Superdock62Stage1D`](lean/GracefulDiam6/Superdock62Stage1D.lean) (6 exported theorems): unbounded odd $D = 2h + 1 \ge 5$ dual-phase `E*` families (`Stage1D.Plan`, `four_stage1d`, wired into `Covered.stage1D`), requiring even terminal counts $\ge 2$ and, for $h \ge 4$, $\ge 4$ terminal leaves on the designated retreat row `pref[2*k+2]`.

The full Lean 4.36.0 audit (`python -X utf8 -B audit/audit_lean.py`) passes
across **194 modules, 129,474 lines, and 6,362 exported theorems** (0 `sorry`, 0
`native_decide`, standard axioms `[Classical.choice, Quot.sound, propext]` only).

See the [scope, proofs and verification commands](proofs/superdock62_lean.md)
and [five exact subgoals and their remaining cases](proofs/superdock62_status_zh.md).
For one direct center leaf, [one_leaf](lean/GracefulDiam6/Superdock62Four.lean)
covers all positive nonempty rows. Run `python -B audit/check_sd62_four.py` and
`python -B audit/check_sd62_one.py` to check the [constructor](proofs/superdock62_four.py),
including the four-branch case and the general paired reduction.
For two direct center leaves, [two_leaves](lean/GracefulDiam6/Superdock62Two.lean)
covers all positive nonempty rows, including the case of just three branches.
Two explicit cuts handle the exceptional families. Run
`python -B audit/check_sd62_two.py` to check the [constructor](proofs/superdock62_two.py).
For three direct center leaves, [three_leaves](lean/GracefulDiam6/Superdock62Three.lean)
covers all positive nonempty rows. Run `python -B audit/check_sd62_duo.py` and
`python -B audit/check_sd62_recall.py` to check the [two-row case](proofs/superdock62_duo.py)
and the [general construction](proofs/superdock62_recall.py).

## Remaining Superdock cases

Section 6.2 of the paper identifies two obstacles: small anchor stars or odd counts of level-two leaves, and mixed star parities at `r = 4` with odd `q` (the row count defined there). The four small examples at 17, 15, 13 and 12 edges in [the boundary check](audit/check_sd62_boundaries.py) have verified center-zero labelings even though the general construction misses them. Finite coverage alone cannot settle the conjecture.

## Other results and evidence

The following catalog separates the earlier formal results, paper proofs, and computer-assisted classifications. The reported coverage figures refer to the named test sets. The [proofs](proofs/) and [Chinese monographs](docs/papers/) provide further details.

1. **Selected Lean modules in addition to the Superdock results above:**
   - `IntervalCover` & `EndpointLift` & `ThreePairs` & `OpenCut`: interval-coverage criterion, extreme-label star attachment, 7-parameter three-pair family, and conditional open-cut soundness.
   - `AlphaRows` & `PairedFamily` (**Theorem K₁**): proves `HasDiameter6 ∧ HasGracefulLabeling` for any $D \ge 2$ repeated branches `(1,1,2k)` ($k \ge 1$), two shallow stars `[1, b]` ($b \ge 1$), and arbitrary center leaves $r \ge 0$ (non-extremal center).
   - `ParityWalk` & `BatchWalk`: formal structural parity obstruction (`no_even_high_exception`) and kernel-checked soundness (`graceful_of_deposits`) linking certified deposit walks directly to `HasGracefulLabeling`.
   - `SkipTape` (**Theorem P₁**): proves zero-deposit reflection coverage (`zero_turn_covers`), exact half-span deposit cost across arbitrary skipped zero-slots (`tape_revisit_half_span`), universal charges and unvisited zero-slots of the infinite pure-odd bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)` (`pureOddBridge_endpoints`, `pureOddBridge_skipped_zeros`), and universal `BatchWalk` invariants for the 5-even Stage-1 opening (`five_even_opening_state`) and 4-hub even-$M$ handover (`even_M_K4_handover_state`).
   - `AttainableCalculus` & `Stage2Atoms` & `OddBranchCalculus` & `Stage1Bridge` & `Superdock62Certs` & `Superdock62` (**Theorem Q — $\mathcal{T}_6^{(4t,2)}$ & Complete-Tree Case of Superdock Conjecture 6.2**, +6 modules, +253 theorems): proves `HasDiameter6 ∧ HasZeroCenteredGraceful` end-to-end in Lean 4 for any odd-branch-count **complete** height-3 tree (`starsB = []`, $p_i = 0$, + arbitrary $r \ge 0$ center leaves) having either $4t$ ($t \ge 1$) two-child even branches (`theorem_T6_4t_2_zeroCentered`) or **four arbitrary positive even-child branches** $2k_1, 2k_2, 2k_3, 2k_4 \ge 2$ (`superdock_conjecture_6_2_zeroCentered`), settling the complete-tree case of Superdock's Conjecture 6.2 (`arXiv:1403.1564`, p. 80) and lifting Ziyang Li's 2026 $2k_i = 2$ complete-tree restriction (*Ars Combinatoria* 169, pp. 183–194).
   - `KCutClosure` (**Theorem R**, +27 theorems, [`proofs/kcut_closure.md`](proofs/kcut_closure.md)): proves unified $(g, k)$-cut batch-leaf insertion (`LeafBatchExt.kCut_graceful`, `kCut_preserves_ends`), universal 7-site endpoint batch-leaf / star-lift / $\alpha$-wrapping closures (`LeafBatchExt.endpoint_graceful`, `lift_star_bRoot_end`, `lift_star_l1Leaf_end`, `alphaWrap_caterpillar_at_endpoint`, `alphaWrap_starB_at_endpoint`), and two-anchor compositions (`kCut_then_endpoint_graceful`, `kCut_then_endpointLift_graceful`, `atZero_then_kCut_graceful`, `atMax_then_kCut_graceful`).
   - `DoubledForest` (**Theorem S**, +26 theorems, [`proofs/doubled_forest.md`](proofs/doubled_forest.md)): proves the **Universal Diameter-$\le 4$ Zero/Max-at-Any-Star Theorem** (`diam4_zero_bRoot`, `diam4_max_bRoot`) and Zhao's theorem (`diam4_graceful`), master multi-arm doubled-forest superposition (`doubled_forest_graceful` via `ArmEdgeEmbed`), Broersma–Hoede & generalized Burzio–Ferrarese contree theorems (`bh_odd_contree_graceful`, `bh_even_contree_graceful`), inductive two-end peeling + shifted corona (`peel_corona_graceful`), and three unconditional infinite sparse diameter-6 families (`coronaDiam4_graceful`, `nearCoronaCenter_graceful`, `nearCoronaBRoot_graceful`).
   - `ShiftReflectCore` & `ShiftReflect` (**Theorem T**, +2 modules, +45 theorems incl. `ca34245` Corollary **E2d** `sr_e2_max_arm_lift_even/odd` & `sr_mix_evenD_graceful`, [`proofs/shift_reflect.md`](proofs/shift_reflect.md)): proves the zero-table Mod-2 Shift-Reflect transition calculus (`sr_even_shift_graceful`, `sr_odd_shift_graceful`, `sr_odd_shallow_graceful`), universal `[[1, 1]] * D` (`uniform11_graceful`), `pure_s1` families (`pure_s1_even_graceful`, `pure_s1_Ege1_b1..b4_graceful`, `pure_s1_D4t_graceful`), and boundary/rewrite Corollaries **E1–E5** (`sr_e1_b0_kcut_graceful`, `sr_e2_wrap_starB`, `sr_e2_wrap_caterpillar`, `sr_mix_evenD_graceful`, `sr_e3_family_graceful`, `sr_e4_family_graceful`, `sr_e5_uniform_kcut_graceful`), clearing all 10 remaining trees of $n \le 24$.
   - `TwoCursorCerts` & `TwoCursorWalk` & `TwoCursorStage2` & `TwoCursor` (**Theorem U**, +4 modules, +118 theorems, [`proofs/two_cursor.md`](proofs/two_cursor.md)): proves the 14-state (7 canonical states + `(-1, 1)` entry) Zero-Gap `c = 0` $k$-Cut Two-Cursor Automaton (`1,173` kernel-verified rules for $q_{\min} = 3$ and `1,205` rules for $q_{\min} = 2$), the Stage-2 Zero-Gap Skeleton (`stage2_zero_gap_sound` across all odd $D \ge 3$ and all 6 even-$D$ families `G1, G2, G3, G5, G6, G7`), the Adjacent-Sibling Parity-Flip Lemma (`twocursor_adj_swap_exists`), and `Diam6Tree` theorems **T1–T5** (`twocursor_T1_syntactic`, `twocursor_T1b_graceful`, `twocursor_T2_graceful`, `twocursor_T2_syntactic`, `twocursor_T3_shallow`, `twocursor_T3_syntactic`, `twocursor_T4_shallow`, `twocursor_T4_syntactic`, `twocursor_T5_prefix`).
   - `Superdock62Ext` (**Theorems Q3, B1/B2**, +1 module, +5 theorems, [`proofs/superdock62_ext.md`](proofs/superdock62_ext.md)): complete-tree (odd $D$, arbitrary $r \ge 0$ center leaves) $E_A = 4t$ ($t \ge 1$, arbitrary even lengths $2k_i \ge 2$) generalization of Theorem Q (`theorem_Q3_superdock_4t_zeroCentered`, zero new certificates — reusing the 191 strictly nice `FIRST` certs in `Superdock62Certs`), plus both 8-parameter complete $D = 4, m = (2, 2, 2, 3)$ 1-step $L_2$-bridge families (`theorem_B1_d4_2223_zeroCentered`, `theorem_B2_d4_2223_zeroCentered`, and `BranchEquiv`-lifted variants).
   - `ShiftReflectExt` (**Theorem S3, S5.1, Lemma S2.1**, +1 module, +7 theorems + `sr_all_odd_delta1_part`, [`proofs/shift_reflect_ext.md`](proofs/shift_reflect_ext.md)): all-odd $E = 0, D = 4t + 2, r \ge 2$ (`sr_S3_all_odd_D4t2_graceful`, `sr_S3_all_odd_D4t2_p0_graceful`, plus star-$B$ / caterpillar wraps), the mod-2 parity wall (`sr_S5_parity_wall`), and the simultaneous adjacent-cut lemma (`sr_S2_adjacent_cut_graceful`).
   - `AlphaGlue` (+1 module, +29 theorems, [`proofs/alpha_glue.md`](proofs/alpha_glue.md)): Rosa $\alpha$-inversion involution (`rosaInvert_isThresholdAlpha`, `rosaInvert_isZeroAlpha`), center-gluing (`alphaGlue_center_graceful`, `alphaGlue_shiftReflect_cap_graceful`), max-hub $+q$ $L_2$-leaf inflation (`inflateHead_isThresholdAlpha`), 4 kernel-checked constant-size threshold $\alpha$-caps (`u2Cap`, `u2_3Cap`, `vCap`, `vCapEq4`), and unconditional closure of **all** $V_m$ ($m \ge 4$, $r \ge 0$, `alphaGlue_Vm_graceful`) and **all even and odd** $U_{2,m}$ ($m \ge 4$, $q, r \ge 0$, `alphaGlue_U2m_graceful`). *(Note: the 4 parametric caps `Cap22`, `NearTwin`, `CapLK`, and `Split1v2` in `proofs/alpha_glue.py` are paper-proved and deterministic in Python, not yet formalized in Lean 4.)*
   - `TwoCursorStretchCerts` & `TwoCursorStretch` & `TwoCursorStretchWm` (**Theorems T6, T6b, T7, T8**, +3 modules, +50 theorems = 22 + 25 + 3, [`proofs/two_cursor_stretch.md`](proofs/two_cursor_stretch.md)): 4-symbol 2,438-rule (`2,235` `T` + `203` `E`) kernel-checked soundness and $L_2$-bridge (`T7`, `stretchTransAll_valid`, `stretchEndsAll_valid`, `twocursor_stretch_L2_bridge`), alternating-sequence closure (`T6`, `t6_eq_sound`, `t6_diff1_cleanR_sound`), unconditional closure of **all even** $W_m$ ($m \ge 4$, `T6b`, `twocursor_stretch_Wm_graceful`), and `G8`/`G9`/`G10` (`T8`, `g8_all_odd_r1_graceful`, `g9_D4_2223_graceful`, `g10_D4_2222_graceful`).
   - Witnesses & Windows-safe auditor: [`audit/extension_witnesses.lean`](audit/extension_witnesses.lean) and [`audit/check_extension_lean.py`](audit/check_extension_lean.py) (auto-uses `lean/safe_lean.py` 4 GB cap on Windows).

2. **New Direct-Formula Infinite Families (Paper Proofs + Zero-Search Python; not yet formalized end-to-end in Lean 4):**
   - **Theorem A–C, F** ([`proofs/extensions.md`](proofs/extensions.md)): all all-even-$s(w)$ complete trees (zero exceptions), odd-$D$ & $D=2$ all-odd-$s(w)$ complete trees, all odd-$D$ two-star complete trees with arbitrary independent star sizes, bilateral mixed-parity constructions, and exact root-zero divisor iff criterion.
   - **Theorem H** ([`proofs/odd_span.md`](proofs/odd_span.md), [`docs/papers/diameter6-GH-zh.md`](docs/papers/diameter6-GH-zh.md)): all complete diameter-6 trees where every $L_2$-star has **odd leaf count $\ge 3$** (unrestricted branch count $D$ and star counts $m_i$).
   - **Theorem K & N** ([`proofs/alpha_rows.md`](proofs/alpha_rows.md), [`proofs/pendant_loops.md`](proofs/pendant_loops.md)): paired-branch gluing and closed-excursion pendant/shallow-star loops for odd-arm constructions.
   - **`AlphaGlue` parametric caps** ([`proofs/alpha_glue.md`](proofs/alpha_glue.md) §3): `Cap22`, `NearTwin`, `CapLK`, and `Split1v2` (paper-proved deterministic zero-search Python; not yet formalized in Lean 4).

3. **Independently Verified Computer-Assisted Classifications (11 earlier certificate suites; finite tables for D/E/G/I/J/L/M/O/P not yet formalized in Lean 4, while Q's 330 certificates, U's 2,378 rules, and TwoCursorStretch's 2,438 rules ARE formalized in `Superdock62Certs.lean`, `TwoCursorCerts.lean`, and `TwoCursorStretchCerts.lean`):**
   - **Theorem G — All Diameter-6 Lobsters** ([`proofs/lobster.md`](proofs/lobster.md), [`audit/check_lobster.py`](audit/check_lobster.py)): every finite diameter-6 tree with exactly 2 long branches (unrestricted degrees, leaf counts, shallow stars, and center leaves) — **1,441,584 primary classes** verified by independent integer arithmetic.
   - **Theorem D & E** ([`audit/check_pendant.py`](audit/check_pendant.py)): all cores with $h \le 11$ non-leaf vertices (75,109 rules) + $M \le 8$ complete shapes (479 rules).
   - **Theorem I & J** ([`audit/check_odd_arms.py`](audit/check_odd_arms.py), [`audit/check_mixed_arms.py`](audit/check_mixed_arms.py)): all complete trees with odd star counts per arm (1,806 rules / 66,928 prefixes) and all odd-arm complete trees where every arm has both odd & even stars (3,079 rules).
   - **Theorem L** ([`proofs/compact.md`](proofs/compact.md), [`audit/check_compact.py`](audit/check_compact.py)): parity-reduction to $\le 22$ edges (97 shapes / 4,432 classes / 4,435 rules), covering all **413,676 / 413,676** non-isomorphic diameter-6 trees on $n = 6..22$ edges plus arbitrary even leaf additions above them.
   - **Theorem M** ([`proofs/three_arms.md`](proofs/three_arms.md), [`audit/check_three_arms.py`](audit/check_three_arms.py)): **all complete diameter-6 trees with 3 long branches** (18,424 primary types / 9,611 rules).
   - **Theorem O** ([`proofs/four_hubs.md`](proofs/four_hubs.md), [`audit/check_four_hubs.py`](audit/check_four_hubs.py)): all 3-long-arm trees where each arm contains $\ge 1$ odd and $\ge 1$ even star, with unrestricted pendant leaves, shallow stars, and center leaves (374,400 primary types / 386,932 rules).
   - **Theorem P — Zero-Skip Stage-2 Automaton & Center-As-Tape-Owner** ([`proofs/skip_tape.md`](proofs/skip_tape.md), [`proofs/skip_tape.py`](proofs/skip_tape.py), [`audit/check_skip_tiles.py`](audit/check_skip_tiles.py)): 661 irreducible composable zero-skip Stage-2 tiles + 2,842 terminal tiles + infinite pure-odd zero-skip bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)` + 4-quadrant Stage-1 handovers (`even_K_1odd`, `even_M_K4`, embedded center-leaf `rskip1`, MX-sandwiched scheduling) + closed Layer-1 excursion + zero-table Center-As-Tape-Owner prefix construction.
   - **Theorem Q Certificate Checker** ([`proofs/superdock62.md`](proofs/superdock62.md), [`audit/check_superdock62.py`](audit/check_superdock62.py)): independently replays all 330 four-parent pumped Stage-1 certificates and 16 double-odd-$q$ bridges in `certificates/superdock62.txt.z` (also kernel-verified in Lean 4).
   - **Theorem U Certificate Checker** ([`proofs/two_cursor.md`](proofs/two_cursor.md), [`audit/check_two_cursor.py`](audit/check_two_cursor.py)): independently replays all 2,378 Two-Cursor Stage-3 rules (`1,173` for $q_{\min} = 3$, `1,205` for $q_{\min} = 2$) and 8,123 Layer-2 representative endgames in `certificates/two_cursor.txt.z` (also kernel-verified in Lean 4).
   - **TwoCursorStretch Certificate Checker** ([`proofs/two_cursor_stretch.md`](proofs/two_cursor_stretch.md), [`audit/check_two_cursor_stretch.py`](audit/check_two_cursor_stretch.py)): independently replays all 2,438 canonical 4-symbol rules (`2,235` `T` = `1,531 + 704`, `203` `E` = `101 + 102`) in `certificates/two_cursor_stretch.txt.z`, `T6` 34/56 closure + 96/96 $\Delta = 1$ `CleanR` table, 10 `T6b` stage-3 gadgets, 144 even-pair parity checks, and `G9`/`G10` (also kernel-verified in Lean 4).

4. **Independently Verified Coverage on finite benchmarks:**
   - Exhaustive non-isomorphic diameter-6 trees:
     - $n = 6..17$: **21,667 / 21,667 (100.00%, 0 failures)** — verified locally & on every CI run.
     - $n = 6..22$: **413,676 / 413,676 (100.00%)** (logged via `audit/audit_orders.py`).
     - $n = 23$: **304,458 / 304,458 (100.00%, 0 uncovered)** — down from 168 in `v4.0.0` and 5 in `v5.0.0`.
     - $n = 24$: **516,939 / 516,939 (100.00%, 0 uncovered)** — down from 369 in `v4.0.0` and 5 in `v5.0.0`.
     - Cumulative $n = 6..24$: **1,235,073 / 1,235,073 (100.00%, 0 uncovered, down from 537 in `v4.0.0` and 10 in `v5.0.0`)**.
   - Adversarial suite (up to $n = 1053$): **1,179 / 1,179 (100.00%, 0 remaining uncovered residuals)** — [`audit/four_hub_residuals.jsonl`](audit/four_hub_residuals.jsonl) is empty with 0 instance lookup tables.
   - `v5_unsolved_67` benchmark: **67 / 67 cleared** (`10` `n23/n24` trees already solved in `v6.0.0` + `57 / 57` remaining now verified via `extended_labeling`: `48` `twocursorstretch`, `8` `alphaglue`, `1` `superdock62ext`).
   - `torture` stress benchmark (`429` trees up to $n = 211$): `14 / 14` previously uncovered trees now verified via `extended_labeling` (`11` `twocursorstretch`, `2` `alphaglue`, `1` `superdock62ext`), clearing all **429 / 429** combined with unchanged `415 / 429` prior routes (the 415 already-covered trees were not re-run in this pass).
   - Unbounded witness families ($T_m, W_m, V_m, U_{2,m}$): all 4 families closed — **20 / 20** verified on $m = 4..12$ via `extended_labeling`, plus direct scaling checks on $W_{100}$ ($n = 24{,}854$, `0.080s`), $V_{100}$ ($n = 19{,}912$, `0.076s`), $U_{2,100}$ ($n = 19{,}918$, `0.055s`), and odd $U_{2,101}$ ($n = 20{,}319$, `0.077s`). *(For $n \sim 20\text{k}$ instances, call `proofs.two_cursor_stretch` or `proofs.alpha_glue` directly to avoid `kcut_closure.select` overhead in `extended_labeling`.)*

## 1. Mathematical Overview & Canonical Notation

A tree $T = (V, E)$ with $n = |E|$ edges ($n + 1$ vertices) is **graceful** (Rosa 1967; Ringel–Kotzig Conjecture) if there exists a bijection $f : V(T) \to \{0, 1, \dots, n\}$ such that $\{|f(u) - f(v)| : uv \in E(T)\} = \{1, 2, \dots, n\}$. Trees of diameter $\le 4$ (Zhao 1989) and diameter $5$ (Hrnčiar & Haviar 2001) are completely settled; **diameter 6 (equivalently, radius 3) remains open in general**.

Every finite tree $T$ of diameter $6$ has a unique center $c \in L_0$ and decomposes canonically as:
$$T = (c;\; A_1, \dots, A_m;\; B_1, \dots, B_k;\; \ell_1, \dots, \ell_r),$$
where $m=D$ in the notation above:
- $A_1, \dots, A_m$ ($m \ge 2$) are **height-3 branches** rooted at $a_i \in L_1$, each having $p_i \ge 0$ depth-2 leaf children ($L_2$-leaves) and $m_i^+ \ge 1$ non-leaf children $w_{i,j} \in L_2$ with $s(w_{i,j}) \ge 1$ depth-3 leaves in $L_3$; total child count $m_i = p_i + m_i^+$.
- $B_1, \dots, B_k$ ($k \ge 0$) are **height-2 stars** rooted at $b_j \in L_1$ with $t_j \ge 1$ leaves in $L_2$.
- $\ell_1, \dots, \ell_r$ ($r \ge 0$) are **depth-1 leaves** attached directly to $c$.
- $O_A, E_A$ count odd/even $m_i$; $O_B, E_B$ count odd/even $t_j$; $O = O_A + O_B$, $E = E_A + E_B$.

---

## 2. Baseline Theorems & Exact Lean 4 Symbols

All theorems in this table are formally proved in pure **Lean 4.36.0** (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and mirrored 1-to-1 by a zero-backtracking constructive Python algorithm in [`proofs/construct_labeling.py`](proofs/construct_labeling.py). Full paper-style proof: [`proofs/main_proof.md`](proofs/main_proof.md).

| Result | Exact Lean 4 Symbol | Module | Mathematical Statement (Summary) |
|---|---|---|---|
| **Theorem 1A** | `GracefulDiam6.theorem1A_diam6` / `theorem1A_odd_m_all_even_s` | `Theorems1.lean` | Complete odd-$m$ ($m \ge 3, k=0, p_i=0$) diameter-6 trees with **arbitrary** $m_i \ge 1$ (**all 4 residues of $E \bmod 4$, zero exceptions**), all-even $s(w) \ge 2$, and arbitrary center leaves $r \ge 0$ admit $0$-centered graceful labelings. |
| **Theorem 1B** | `GracefulDiam6.theorem1B_B_stars_all_even_s` | `Theorems1B.lean` | Extends Theorem 1A to arbitrary height-2 stars $B_1, \dots, B_k$ ($k \ge 1, m+k$ odd, even $E_A$, cases B1–B4 including $O_B = 0$ via Shell-Bounce) + arbitrary $r \ge 0$. |
| **Theorem 1C** | `GracefulDiam6.theorem1C_even_m_all_even_s` | `Theorems1.lean` | Complete **even-$m$** ($m \ge 4, m_i \ge 2$) all-even-$s(w)$ trees + arbitrary $r \ge 0$ via zero-imbalance 5-even, 3-vertex $\{O,E,O\}$ ($1 \le E \le 4$), and $m=4$ Shell-Bounce reductions. |
| **Theorem 2A** | `GracefulDiam6.theorem2A_odd_s_even_pair` | `Theorems2A.lean` | Odd $m+k \ge 3$, even $E_A$, pure ($p_i=0$) all-odd $s(w) \ge 1$ + $B$-stars + arbitrary $r \ge 0$ (generalizing Superdock Cor. 5 from $E_A = 0$ to all even $E_A$). |
| **Theorem 2B** | `GracefulDiam6.theorem2B_mixed_parity_automaton` | `Theorems2.lean` (`Automaton.lean`) | **4-State Reflection-Transfer Automaton** $\{\mathcal{R}_0, \mathcal{L}_1, \mathcal{R}_{-1}, \mathcal{L}_0\}$ for odd $m+k \ge 3$ simultaneously mixing pure odd-$s$ branches, $\le 1$ intra-branch mixed-$s$ branch, pure even-$s$ branches, $\le 1$ trailing branch with arbitrary sibling $L_2$-leaves ($p_i \ge 1$), $B$-stars, and $r \ge 0$. |
| **Theorem 2C & Cor. 2C-1, 2C-2** | `GracefulDiam6.theorem2C_mirror_split`, `corollary2C1_uniform_mirror_split`, `corollary2C2_non_alpha_deg2` | `Theorems2CD.lean` | **Mixed-Parity Mirror-Split** for $m=2$ diameter-6 lobsters (even $m_1+m_2$, $p_2=0, p_1 \le 1$, arbitrary $r \ge 0$). **Corollary 2C-2** settles **100%** of all $\deg(c)=2$ trees in the provably non-$\alpha$ infinite family of Proposition 1. |
| **Theorem 2D & Cor. 2D** | `GracefulDiam6.theorem2D_alpha_wrap_caterpillar`, `theorem2D_alpha_wrap_starB`, `corollary2D_mixed_lobster` | `Theorems2CD.lean` | **General $\alpha$-Wrapping** attaching one arbitrary caterpillar branch ($m_0^+=1$, arbitrary odd/even $s_0 \ge 1$, arbitrary $p_0 \ge 0$) or one height-2 star $B_0$ plus $r \ge 0$ leaves onto any $0$-centered core (Lemma 6 or Thms 1A–2C). |
| **Proposition 1** | `GracefulDiam6.proposition1_no_alpha_labeling` | `Obstructions.lean` | **Rosa Parity Obstruction:** Every complete diam-6 tree with even $m$, all $m_i$ even, all $s(w)$ odd, and $|L_2| \equiv 2 \pmod 4$ admits **no** $\alpha$-labeling (minimal $n=14$ witness `prop1MinimalTree`). |
| **Proposition 2** | `GracefulDiam6.proposition2_depth2_alpha_iff`, `proposition2_single_branch_alpha_iff` | `Obstructions.lean` | **Exact Boundary $\alpha$-Gluing Obstruction:** Depth-2 collection has a $0$-centered $\alpha$-labeling iff $k=1$; single height-3 branch $\{c\} \cup A_0$ has a $0$-centered $\alpha$-labeling iff $m_0^+ = 1$. |
| **Proposition 3** | `GracefulDiam6.proposition3_contiguous_stage1_balance` | `Obstructions.lean` | **Zero-Centered Contiguous Stage-1 Balance Obstruction:** Any zero-hole contiguous Stage-1 walk from $c=0$ ending before $L_3$ leaves $|W_L| - |W_R| = u_{\text{last}} + w_1 - x_1 \neq 0$ (hence $||W_L| - |W_R|| \ge 2$ for even $|L_2|$). |

---

## 3. Literature Boundary, Overlap Disclosure & Strict Novelty

We map published diameter-6 graceful tree theorems into classes **K1–K10** in [`docs/literature.md`](docs/literature.md) (Fang 2011 $|V|\le 35/39$; Ali Uyar 2026 $\le 5$ leaves; Rosa 1967 caterpillars; Bermond–Sotteau / Poljak–Sůra symmetric; Sethuraman–Jeba Jesintha generalized bananas; Superdock 2014/2015 `arXiv:1402.6570` Thm. 4 & Cor. 5; Mishra–Panda–Dash / Rout–Mishra–Nayak 2014–2017; Morgan 2008 & Younso 2026 subcubic $\Delta \le 3$ lobsters; Younso 2026 $N \ge 3{,}955{,}201\,h^7$ leaf extensions; Gallian `#DS6`).

### Explicit Overlaps with Prior Literature (Transparent Disclosure)
- **Superdock (2014/2015, `arXiv:1402.6570`):** Degenerate subcases `Theorem 1A` with $r=0, E=0$ and `Theorem 2A` with $E_A = 0$ (and $k=0$ or $E_B=0$) recover Superdock Thm. 4(a) and Cor. 5.
- **Mishra–Panda–Dash (2014–2017):** Independent post-audit verification confirmed that Mishra & Panda's component-moving theorems (e.g., Thm. 2.1 / Thm. 2.3) also cover certain uniform-parity subcases with $E_A \equiv 0, 1 \pmod 4$ (denoted $m_e$ in their degree-parity convention). Readers citing `1A`/`1B`/`2A` at $E_A \equiv 0, 1 \pmod 4$ should cross-check exact mod-4 conditions against Mishra–Panda–Dash (see [`docs/literature.md`](docs/literature.md#6-post-audit-literature-refinement-note-mishrapandadash-clarification)).

### Strictly Novel Contributions Beyond Published Literature
Across all 7 theorem families, explicit arbitrarily large ($|V| \to \infty$, $|V| \ge 40$, $\Delta \ge 4$, no perfect matching, non-isomorphic branches, $N = O(h) \ll 3{,}955{,}201\,h^7$) infinite sequences lie strictly outside $\bigcup_{i=1}^{10} \mathbf{K}_i$ (details in [`audit/blind_audit_summary.md`](audit/blind_audit_summary.md)):
1. **Unconditional $E \equiv 2, 3 \pmod 4$ closure** in Theorem 1A (all-even $s(w)$, arbitrary $m_i$ and $r \ge 0$, zero exceptions) and **even-$m$ ($m \ge 4$) all-even-$s(w)$ reductions** in Theorem 1C.
2. **4-State Reflection-Transfer Automaton (Theorem 2B)** simultaneously combining pure odd-$s$, intra-branch mixed-$s$, pure even-$s$, trailing sibling-$L_2$-leaf ($p \ge 2$) even-$s$ branches, $B$-stars, and even $\deg(c)$.
3. **100% resolution of all $\deg(c)=2$ provably non-$\alpha$ diameter-6 trees (Corollary 2C-2)** plus mixed-parity Mirror-Split lobsters (Theorem 2C) and mixed-parity, bilateral sibling-$L_2$-leaf lobsters (Corollary 2D).
4. **First zero-dependency Lean 4 formalization library** for diameter-6 transfer automata, Mirror-Split labelings, and formal non-$\alpha$ / boundary-gluing / Stage-1 balance obstructions.


## 4. Verification

Use Python 3.10+ and [elan](https://github.com/leanprover/elan) with the toolchain in `lean/lean-toolchain`. Run from the repository root:

```sh
python -X utf8 -B audit/verify_release_v8_3_0.py
python -X utf8 -B audit/audit_lean.py --max-mb 4096 --timeout 180
python -B audit/check_superdock62.py
python -B audit/check_odd_degree_tails.py
python -B audit/check_sd62_center.py
python -B audit/check_sd62_columns.py
python -B audit/check_sd62_columns_z3.py
python -B audit/check_sd62_boundaries.py
python -B audit/check_sd62_one.py
python -B audit/check_sd62_two.py
python -B audit/check_sd62_four.py
python -B audit/check_sd62_duo.py
python -B audit/check_sd62_recall.py
```

The standalone auxiliary family proof and pointwise interface checks compile from `lean/`:

```sh
lake env lean ../audit/superdock62_residual_30edge.lean
lake env lean ../audit/superdock62_review_checks.lean
lake env leanchecker GracefulDiam6.Superdock62TerminalCaps
lake env leanchecker GracefulDiam6.Superdock62DoubleGapExt
lake env leanchecker GracefulDiam6.Superdock62Stage1D
lake env leanchecker GracefulDiam6.Superdock62Unified
```

The audit discovers and builds **194 modules** in dependency order, checks all **6,362 exported theorems** with `#print axioms` via stdin and compiles all three witness suites. The only observed axioms are `Classical.choice`, `Quot.sound` and `propext`. The baseline module `Theorems1B.lean:1115` has an unused-variable linter warning. On Windows, `lean/safe_lean.py` applies a 4,096 MiB JobObject limit and locates `lake`/`lean` portably via `PATH`, `ELAN_HOME`, or `%USERPROFILE%\.elan\bin` (checking legacy fallback paths only if none of those exist). On Linux and macOS the audit uses Lean and Lake on `PATH`; `--timeout` applies per invocation. CI allows 600 seconds per invocation for cold builds.

### Earlier constructor, certificate and coverage checks
```bash
# Baseline v1.0.1 verification (24,527 trees + fuzzing)
python audit/audit_submission.py
python audit/deep_fuzz_and_coverage.py

# Independent algebraic certificate verifiers (11 earlier suites)
python audit/check_pendant.py
python audit/check_lobster.py
python audit/check_odd_arms.py
python audit/check_mixed_arms.py
python audit/check_compact.py
python audit/check_three_arms.py
python audit/check_four_hubs.py
python audit/check_skip_tiles.py
python audit/check_superdock62.py
python audit/check_two_cursor.py
python audit/check_two_cursor_stretch.py

# Combined coverage & stress suites (21,667/21,667 exhaustive + 1,179/1,179 adversarial, exits 0)
python audit/audit_extensions.py
python audit/stress_three_arms.py
python audit/stress_pendant_loops.py
python audit/stress_odd_span.py
python audit/stress_layers.py
python audit/stress_superdock62.py
python audit/stress_kcut_closure.py
python audit/stress_doubled_forest.py
python audit/stress_shift_reflect.py
python audit/stress_two_cursor.py
python audit/stress_superdock62_ext.py
python audit/stress_shift_reflect_ext.py
python audit/stress_alpha_glue.py
python audit/stress_two_cursor_stretch.py
```

## 5. Repository structure

| Path | Contents |
| --- | --- |
| `lean/GracefulDiam6.lean`, `lean/GracefulDiam6/` | Root and 193 transitively imported submodules; 129,474 lines. Start with `Basic`, `Superdock62Unified`, `OddDegreeEven`, `SD62GapLift`, `Superdock62TerminalCaps`, `Superdock62DoubleGapExt` and `Superdock62Stage1D`. |
| `proofs/` | Paper proofs and deterministic constructors, including `construct_labeling.py`, `extended_labeling.py`, `superdock62_center.py` and `odd_degree.py`. |
| `certificates/` | 17 certificate suites (11 earlier suites plus `odd_degree.txt` and `sd62_{one,two,four,duo,recall}.txt`); 21 top-level data files including `sd62_recall.plan`. Offline generation code is in `discovery/`. |
| `docs/papers/superdock62_positive_and_gap.tex`, `docs/papers/superdock62_positive_and_gap.pdf`, `docs/papers/figures/` | Source, 35-page paper, and three monochrome TikZ figures (`fig1_grid_walk`, `fig2_arch_skeleton`, `fig3_gap_transfer`). |
| `docs/literature.md`, `docs/papers/*.md` | Literature notes and three Chinese monographs. |
| `audit/audit_lean.py`, `audit/check_*.py`, `audit/stress_*.py` | Library audit, Python checkers (including `check_sd62_columns_z3.py`), and stress tests. |
| `audit/_lean_nonvacuity_test.lean`, `audit/extension_witnesses.lean`, `audit/superdock62_mixed_witnesses.lean`, `audit/superdock62_residual_30edge.lean`, `audit/superdock62_review_checks.lean` | Standalone witness suites (50- and 79-edge examples), auxiliary 30-edge mixed-parity family proof, and pointwise interface checks. |
| `src/explorer/` | Exploratory solvers and transfer experiments. |
| `.github/workflows/verify.yml` | Linux CI for Lean and Python. |
| `CITATION.cff`, `llms.txt`, `LICENSE` | Citation metadata, research index and MIT license. |

## 中文概要

**v8.3.0（2027-01-02）** 在 `v8.2.0` 的 [35 页论文](docs/papers/superdock62_positive_and_gap.pdf)（含 [LaTeX 源文件](docs/papers/superdock62_positive_and_gap.tex)与 3 幅 TikZ 图源）基础上新增 3 个 `r = 4` `HasZero` Lean 4.36.0 模块（`Superdock62TerminalCaps`、`Superdock62DoubleGapExt`、`Superdock62Stage1D`），并附 [`docs/RELEASE_v8.3.0_ADDENDUM.md`](docs/RELEASE_v8.3.0_ADDENDUM.md) 增量说明与一键复核脚本 `audit/verify_release_v8_3_0.py`。作者：Jing Wang，华北电力大学。论文尚未经外部同行评审。

- **Superdock 猜想 6.2**：在中心度数为奇数且恰有四个邻点的子女数为偶数的前提下，`SD62.positive` 证明了所有没有第二层叶子的直径 6 树均存在中心标号为 0 的优雅标号。直接连接中心的叶子有 0 个子女，计入上述四个邻点；其数量 `r = 0, 1, 2, 3, 4` 的情形均已覆盖。
- **奇数个深分支**：没有第二层叶子、深分支数 `D ≥ 5` 为奇数且偶长度深分支行数为偶数时，`SD62.TwoLane.OddDegree.even_rows` 覆盖包括 `4t+2` 在内的全部情形，星大小可为任意正整数，中心可另接任意多个叶子。
- **尚未解决的范围**：`SD62.target_iff_zero` 将原猜想归约到含第二层叶子的 `HasZero` 情形。共享叶区间转移证明了其中三个无穷族，包括 `D = 2q + 4`、`r = 3`、无浅分支、中心度数 `deg(c) = D + r = 2q + 7` 的 Relay 族。一般 `HasZero` 情形和直径 6 树的优雅树猜想仍未解决。
- **验证范围**：Lean 4.36.0 库含 194 个模块、129,474 行、6,362 条导出定理，无 Mathlib 依赖、无 `sorry`，仅使用标准公理；新增模块均通过 `leanchecker` 独立内核复核。Lean 证明基于 `Diam6Tree`；任意有限直径 6 树到该表示的同构构造见论文命题 2.1。仓库还包含早期定理 A–U 的证明、构造算法与独立证书检查程序。
