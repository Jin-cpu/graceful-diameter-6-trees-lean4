# Graceful Diameter-6 Trees in Lean 4 (`graceful-diameter-6-trees-lean4`)

[![Verify Lean 4 & Python Audit](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/github/1481948375.svg)](https://doi.org/10.5281/zenodo.24780101)
![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(zero%20Mathlib)-blue)
![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen)
![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)

## Odd numbers of deep branches

After removing any direct center leaves, suppose every leaf is at depth three.
For **odd D ≥ 5** deep branches and an **even number of even-length rows**,
there is a graceful labeling with the center labeled zero. A row lists the
leaf counts at the second-level vertices of one branch. This includes the
case of 4t+2 even rows with arbitrary positive star sizes.

See [the Lean statement](lean/GracefulDiam6/OddDegreeEven.lean),
[the 4t+2 proof](lean/GracefulDiam6/OddDegreeFull.lean),
[the proof guide](proofs/odd_degree_zh.md) and
[the constructor](proofs/odd_degree.py) (`even_rows`).
Run `python -B audit/check_odd_degree_tails.py` to replay the finite rules
and test the resulting labeled trees.

## Superdock 6.2

The [Lean entry point](lean/GracefulDiam6/Superdock62Unified.lean) proves **all cases
without level-two leaves** (theorem `SD62.positive`, plus `SD62.positive_extra_leaves`
for restoring arbitrary extra direct leaves above any base count `0 ≤ r ≤ 4`). A leaf
at the center is allowed.
The theorem `SD62.target_iff_zero` reduces the full conjecture to trees with at least
one level-two leaf, including trees with shallow branches. A
[center-zero constructor](proofs/superdock62_center.py) implements the positive
theorem and tries additional rules on inputs containing zeros.
Run `python -B audit/check_sd62_center.py` to check all five direct-leaf counts.

For trees with level-two leaves, [SD62Gap](lean/GracefulDiam6/SD62Gap.lean)
provides two conditional transfer lemmas, `Gap.share` and `Gap.mirror`.
They preserve the remaining labeling problem when a construction can reserve
two suitable intervals. [SD62GapLift](lean/GracefulDiam6/SD62GapLift.lean)
instantiates `Gap.share` into three unconditional, table-free `HasZero` families
wired into `Covered.gapLift`: `arch_zeros` (`r = 0` with even shallow branch
`starsB = [2s]` or `r = 1`, plus even level-2 leaves on two deep rows), `duoEO_zeros`
(`r = 3` with even level-2 leaves on both deep rows), and `relayEO_zeros_r3`
(unbounded center degree `D = 2q + 7`, absorbing arbitrary even level-2 leaves across
`q + 3` branches simultaneously). Finding such layouts for all `HasZero` trees remains
open. Both Superdock 6.2 and the general diameter-six conjecture remain open.

A publication-ready LaTeX manuscript draft covering the all-positive Superdock 6.2
closure, odd-degree even-row theorem, and `SD62Gap`/`SD62GapLift` transfer algebra is
in [docs/papers/superdock62_positive_and_gap.tex](docs/papers/superdock62_positive_and_gap.tex).
Full zero-trust Lean 4.36.0 audit (`python -B audit/audit_lean.py`) currently passes
across **191 modules, 126,273 lines, and 6,301 exported theorems** (0 `sorry`, 0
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
The full conjecture remains open. The release figures below describe the published version.

## Release `v7.0.1` — Theorems A–U & Option A Extensions

Building on release **`v6.0.0`** (Theorems A–U: **Theorem Q** `Superdock62` proving $\mathcal{T}_6^{(4t, 2)}$ and **the complete-tree case of Superdock Conjecture 6.2** plus arbitrary center leaves $r \ge 0$, **Theorem R** `KCutClosure`, **Theorem S** `DoubledForest`, **Theorem T** `ShiftReflectCore` & `ShiftReflect` including Corollary **E2d** `sr_mix_evenD_graceful` from `ca34245`, and **Theorem U** `TwoCursor*` 14-state Zero-Gap `c = 0` $k$-Cut Two-Cursor Automaton **T1–T5**), `v7.0.1` includes four Option A extensions (+6 Lean modules, +4 Python modules, +91 exported theorems): **`Superdock62Ext`** (Theorems **Q3**, **B1/B2**), **`ShiftReflectExt`** (Theorem **S3**, **S5.1** parity wall, Lemma **S2.1**), **`AlphaGlue`** (Rosa $\alpha$-inversion center-gluing closing all $V_m$ and all even/odd $U_{2,m}$ for $m \ge 4$), and **`TwoCursorStretch*`** (4-symbol `2,438`-rule kernel-checked automaton **T6**, **T6b** closing all even $W_m$ for $m \ge 4$, **T7**, **T8**). Collaboratively developed by Jing Wang / `Jin-cpu` with Gemini and GPT-6.3 Astra Max, independently verified locally and via GitHub Actions CI. **The unrestricted Graceful Tree Conjecture for all diameter-6 trees remains OPEN, and these results have not yet undergone external peer review.** All `v1.0.1` (`ff1a0e8`) Lean modules, baseline constructors, and verifiers remain untouched; full Chinese research monographs and proof writeups live in [`docs/papers/`](docs/papers/) and [`proofs/`](proofs/).

### Evidence Stratification (Strict Transparency)

1. **Lean 4.36.0 Machine-Checked Extensions (+29 modules, +611 exported theorems → 42 `.lean` files in `lean/` [root + 41 submodules], 71,027 lines, 871 exported theorems [260 baseline + 611 extensions], 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only):**
   - `IntervalCover` & `EndpointLift` & `ThreePairs` & `OpenCut`: interval-coverage criterion, extreme-label star attachment, 7-parameter three-pair family, and conditional open-cut soundness.
   - `AlphaRows` & `PairedFamily` (**Theorem K₁**): proves `HasDiameter6 ∧ HasGracefulLabeling` for any $D \ge 2$ repeated branches `(1,1,2k)` ($k \ge 1$), two shallow stars `[1, b]` ($b \ge 1$), and arbitrary center leaves $r \ge 0$ (non-extremal center).
   - `ParityWalk` & `BatchWalk`: formal structural parity obstruction (`no_even_high_exception`) and kernel-checked soundness (`graceful_of_deposits`) linking certified deposit walks directly to `HasGracefulLabeling`.
   - `SkipTape` (**Theorem P₁**): proves zero-deposit reflection coverage (`zero_turn_covers`), exact half-span deposit cost across arbitrary skipped zero-slots (`tape_revisit_half_span`), universal charges and unvisited zero-slots of the infinite pure-odd bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)` (`pureOddBridge_endpoints`, `pureOddBridge_skipped_zeros`), and universal `BatchWalk` invariants for the 5-even Stage-1 opening (`five_even_opening_state`) and 4-hub even-$M$ handover (`even_M_K4_handover_state`).
   - `AttainableCalculus` & `Stage2Atoms` & `OddBranchCalculus` & `Stage1Bridge` & `Superdock62Certs` & `Superdock62` (**Theorem Q — $\mathcal{T}_6^{(4t,2)}$ & Complete-Tree Case of Superdock Conjecture 6.2**, +6 modules, +253 theorems): proves `HasDiameter6 ∧ HasZeroCenteredGraceful` end-to-end in Lean 4 for any odd-branch-count **complete** height-3 tree (`starsB = []`, $p_i = 0$, + arbitrary $r \ge 0$ center leaves) having either $4t$ ($t \ge 1$) two-child even branches (`theorem_T6_4t_2_zeroCentered`) or **four arbitrary positive even-child branches** $2k_1, 2k_2, 2k_3, 2k_4 \ge 2$ (`superdock_conjecture_6_2_zeroCentered`), settling the complete-tree case of Superdock's Conjecture 6.2 (`arXiv:1403.1564`, p. 80) and lifting Ziyang Li's 2026 $2k_i = 2$ complete-tree restriction (*Ars Combinatoria* 169, pp. 183–194); general incomplete trees of Conjecture 6.2 (`starsB ≠ []`, $p_i > 0$, or $0$-child $L_1$-leaves counting toward the 4 even-child vertices) remain open.
   - `KCutClosure` (**Theorem R**, +27 theorems, [`proofs/kcut_closure.md`](proofs/kcut_closure.md)): proves unified $(g, k)$-cut batch-leaf insertion (`LeafBatchExt.kCut_graceful`, `kCut_preserves_ends`), universal 7-site endpoint batch-leaf / star-lift / $\alpha$-wrapping closures (`LeafBatchExt.endpoint_graceful`, `lift_star_bRoot_end`, `lift_star_l1Leaf_end`, `alphaWrap_caterpillar_at_endpoint`, `alphaWrap_starB_at_endpoint`), and two-anchor compositions (`kCut_then_endpoint_graceful`, `kCut_then_endpointLift_graceful`, `atZero_then_kCut_graceful`, `atMax_then_kCut_graceful`).
   - `DoubledForest` (**Theorem S**, +26 theorems, [`proofs/doubled_forest.md`](proofs/doubled_forest.md)): proves the **Universal Diameter-$\le 4$ Zero/Max-at-Any-Star Theorem** (`diam4_zero_bRoot`, `diam4_max_bRoot`) and Zhao's theorem (`diam4_graceful`), master multi-arm doubled-forest superposition (`doubled_forest_graceful` via `ArmEdgeEmbed`), Broersma–Hoede & generalized Burzio–Ferrarese contree theorems (`bh_odd_contree_graceful`, `bh_even_contree_graceful`), inductive two-end peeling + shifted corona (`peel_corona_graceful`), and three unconditional infinite sparse diameter-6 families (`coronaDiam4_graceful`, `nearCoronaCenter_graceful`, `nearCoronaBRoot_graceful`).
   - `ShiftReflectCore` & `ShiftReflect` (**Theorem T**, +2 modules, +45 theorems incl. `ca34245` Corollary **E2d** `sr_e2_max_arm_lift_even/odd` & `sr_mix_evenD_graceful`, [`proofs/shift_reflect.md`](proofs/shift_reflect.md)): proves the zero-table Mod-2 Shift-Reflect transition calculus (`sr_even_shift_graceful`, `sr_odd_shift_graceful`, `sr_odd_shallow_graceful`), universal `[[1, 1]] * D` (`uniform11_graceful`), `pure_s1` families (`pure_s1_even_graceful`, `pure_s1_Ege1_b1..b4_graceful`, `pure_s1_D4t_graceful`), and boundary/rewrite Corollaries **E1–E5** (`sr_e1_b0_kcut_graceful`, `sr_e2_wrap_starB`, `sr_e2_wrap_caterpillar`, `sr_mix_evenD_graceful`, `sr_e3_family_graceful`, `sr_e4_family_graceful`, `sr_e5_uniform_kcut_graceful`), clearing all 10 remaining trees of $n \le 24$.
   - `TwoCursorCerts` & `TwoCursorWalk` & `TwoCursorStage2` & `TwoCursor` (**Theorem U**, +4 modules, +118 theorems, [`proofs/two_cursor.md`](proofs/two_cursor.md)): proves the 14-state (7 canonical states + `(-1, 1)` entry) Zero-Gap `c = 0` $k$-Cut Two-Cursor Automaton (`1,173` kernel-verified rules for $q_{\min} = 3$ and `1,205` rules for $q_{\min} = 2$), the Stage-2 Zero-Gap Skeleton (`stage2_zero_gap_sound` across all odd $D \ge 3$ and all 6 even-$D$ families `G1, G2, G3, G5, G6, G7`), the Adjacent-Sibling Parity-Flip Lemma (`twocursor_adj_swap_exists`), and `Diam6Tree` theorems **T1–T5** (`twocursor_T1_syntactic`, `twocursor_T1b_graceful`, `twocursor_T2_graceful`, `twocursor_T2_syntactic`, `twocursor_T3_shallow`, `twocursor_T3_syntactic`, `twocursor_T4_shallow`, `twocursor_T4_syntactic`, `twocursor_T5_prefix`).
   - `Superdock62Ext` (**Theorems Q3, B1/B2**, +1 module, +5 theorems, [`proofs/superdock62_ext.md`](proofs/superdock62_ext.md)): complete-tree (+ arbitrary $r \ge 0$ center leaves) $E_A = 4t$ ($t \ge 1$, arbitrary even lengths $2k_i \ge 2$) generalization of Theorem Q (`theorem_Q3_superdock_4t_zeroCentered`, zero new certificates — reusing the 191 strictly nice `FIRST` certs in `Superdock62Certs`), plus both 8-parameter complete $D = 4, m = (2, 2, 2, 3)$ 1-step $L_2$-bridge families (`theorem_B1_d4_2223_zeroCentered`, `theorem_B2_d4_2223_zeroCentered`, and `BranchEquiv`-lifted variants).
   - `ShiftReflectExt` (**Theorem S3, S5.1, Lemma S2.1**, +1 module, +7 theorems + `sr_all_odd_delta1_part`, [`proofs/shift_reflect_ext.md`](proofs/shift_reflect_ext.md)): all-odd $E = 0, D = 4t + 2, r \ge 2$ (`sr_S3_all_odd_D4t2_graceful`, `sr_S3_all_odd_D4t2_p0_graceful`, plus star-$B$ / caterpillar wraps), the mod-2 parity wall (`sr_S5_parity_wall`), and the simultaneous adjacent-cut lemma (`sr_S2_adjacent_cut_graceful`).
   - `AlphaGlue` (+1 module, +29 theorems, [`proofs/alpha_glue.md`](proofs/alpha_glue.md)): Rosa $\alpha$-inversion involution (`rosaInvert_isThresholdAlpha`, `rosaInvert_isZeroAlpha`), center-gluing (`alphaGlue_center_graceful`, `alphaGlue_shiftReflect_cap_graceful`), max-hub $+q$ $L_2$-leaf inflation (`inflateHead_isThresholdAlpha`), 4 kernel-checked constant-size threshold $\alpha$-caps (`u2Cap`, `u2_3Cap`, `vCap`, `vCapEq4`), and unconditional closure of **all** $V_m$ ($m \ge 4$, $r \ge 0$, `alphaGlue_Vm_graceful`) and **all even and odd** $U_{2,m}$ ($m \ge 4$, $q, r \ge 0$, `alphaGlue_U2m_graceful`). *(Note: the 4 parametric caps `Cap22`, `NearTwin`, `CapLK`, and `Split1v2` in `proofs/alpha_glue.py` are paper-proved and deterministic in Python, not yet formalized in Lean 4.)*
   - `TwoCursorStretchCerts` & `TwoCursorStretch` & `TwoCursorStretchWm` (**Theorems T6, T6b, T7, T8**, +3 modules, +50 theorems = 22 + 25 + 3, [`proofs/two_cursor_stretch.md`](proofs/two_cursor_stretch.md)): 4-symbol 2,438-rule (`2,235` `T` + `203` `E`) kernel-checked soundness and $L_2$-bridge (`T7`, `stretchTransAll_valid`, `stretchEndsAll_valid`, `twocursor_stretch_L2_bridge`), alternating-sequence closure (`T6`, `t6_eq_sound`, `t6_diff1_cleanR_sound`), unconditional closure of **all even** $W_m$ ($m \ge 4$, `T6b`, `twocursor_stretch_Wm_graceful`), and `G8`/`G9`/`G10` (`T8`, `g8_all_odd_r1_graceful`, `g9_D4_2223_graceful`, `g10_D4_2222_graceful`).
   - Witnesses & Windows-safe auditor: [`audit/extension_witnesses.lean`](audit/extension_witnesses.lean) and [`audit/check_extension_lean.py`](audit/check_extension_lean.py) (auto-uses `lean/safe_lean.py` 2.5 GB cap on Windows).

2. **New Direct-Formula Infinite Families (Paper Proofs + Zero-Search Python; not yet formalized end-to-end in Lean 4):**
   - **Theorem A–C, F** ([`proofs/extensions.md`](proofs/extensions.md)): all all-even-$s(w)$ complete trees (zero exceptions), odd-$D$ & $D=2$ all-odd-$s(w)$ complete trees, all odd-$D$ two-star complete trees with arbitrary independent star sizes, bilateral mixed-parity constructions, and exact root-zero divisor iff criterion.
   - **Theorem H** ([`proofs/odd_span.md`](proofs/odd_span.md), [`docs/papers/diameter6-GH-zh.md`](docs/papers/diameter6-GH-zh.md)): all complete diameter-6 trees where every $L_2$-star has **odd leaf count $\ge 3$** (unrestricted branch count $D$ and star counts $m_i$).
   - **Theorem K & N** ([`proofs/alpha_rows.md`](proofs/alpha_rows.md), [`proofs/pendant_loops.md`](proofs/pendant_loops.md)): paired-branch gluing and closed-excursion pendant/shallow-star loops for odd-arm constructions.
   - **`AlphaGlue` parametric caps** ([`proofs/alpha_glue.md`](proofs/alpha_glue.md) §3): `Cap22`, `NearTwin`, `CapLK`, and `Split1v2` (paper-proved deterministic zero-search Python; not yet formalized in Lean 4).

3. **Independently Verified Computer-Assisted Classifications (11 Algebraic Arithmetic Checkers; finite tables for D/E/G/I/J/L/M/O/P not yet formalized in Lean 4, while Q's 330 certificates, U's 2,378 rules, and TwoCursorStretch's 2,438 rules ARE formalized in `Superdock62Certs.lean`, `TwoCursorCerts.lean`, and `TwoCursorStretchCerts.lean`):**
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

4. **Independently Verified Coverage & Explicit Remaining Frontier:**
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
   - **Remaining open frontier (strict honesty):** Unrestricted diameter-6 GTC remains **OPEN** — e.g., general incomplete trees of Superdock Conjecture 6.2 (`starsB ≠ []`, $p_i > 0$, or $0$-child $L_1$-leaves), general $s = 1$ density $> 50\%$ mixed with $s \ge 2$ and multi-arm $p_i > 0$ (no universal completeness theorem), odd-$D$ $E_A = 4t + 2$ (no Q-style completeness theorem), and pure $s = 1$ all-odd $E = 0, D = 4t + 2$ at $r \in \{0, 1\}$.

---

## Baseline Release (`v1.0.1`, commit `ff1a0e8`, untouched)

> **Machine-checked Lean 4 formalization (19,620 lines, 13 modules, 260 exported theorems, zero `sorry`, zero external dependencies) and deterministic zero-search constructive algorithms for seven infinite families of graceful trees of diameter 6 (Ringel–Kotzig / Graceful Tree Conjecture), together with three formal structural obstruction theorems.**

> **Honest Scope Notice:** This repository **does NOT solve the full Graceful Tree Conjecture for all trees of diameter 6**. It proves **7 new infinite families** (covering 9,287 / 21,667 = 42.9% of all non-isomorphic diameter-6 trees up to $n = 17$ edges, with arbitrarily large strictly-open witnesses $|V| \to \infty$) and proves **3 exact structural obstruction theorems** explaining why standard $\alpha$-labeling, boundary $\alpha$-gluing, and $0$-centered contiguous Stage-1 transfer frameworks leave specific residual cases open. Concrete uncovered trees are explicitly listed in [Section 4](#4-explicit-uncovered-residual-frontier).

---

## 1. Mathematical Overview & Canonical Notation

A tree $T = (V, E)$ with $n = |E|$ edges ($n + 1$ vertices) is **graceful** (Rosa 1967; Ringel–Kotzig Conjecture) if there exists a bijection $f : V(T) \to \{0, 1, \dots, n\}$ such that $\{|f(u) - f(v)| : uv \in E(T)\} = \{1, 2, \dots, n\}$. Trees of diameter $\le 4$ (Zhao 1989) and diameter $5$ (Hrnčiar & Haviar 2001) are completely settled; **diameter 6 (equivalently, radius 3) remains open in general**.

Every finite tree $T$ of diameter $6$ has a unique center $c \in L_0$ and decomposes canonically as:
$$T = (c;\; A_1, \dots, A_m;\; B_1, \dots, B_k;\; \ell_1, \dots, \ell_r),$$
where:
- $A_1, \dots, A_m$ ($m \ge 2$) are **height-3 branches** rooted at $a_i \in L_1$, each having $p_i \ge 0$ depth-2 leaf children ($L_2$-leaves) and $m_i^+ \ge 1$ non-leaf children $w_{i,j} \in L_2$ with $s(w_{i,j}) \ge 1$ depth-3 leaves in $L_3$; total child count $m_i = p_i + m_i^+$.
- $B_1, \dots, B_k$ ($k \ge 0$) are **height-2 stars** rooted at $b_j \in L_1$ with $t_j \ge 1$ leaves in $L_2$.
- $\ell_1, \dots, \ell_r$ ($r \ge 0$) are **depth-1 leaves** attached directly to $c$.
- $O_A, E_A$ count odd/even $m_i$; $O_B, E_B$ count odd/even $t_j$; $O = O_A + O_B$, $E = E_A + E_B$.

---

## 2. Main Proved Theorems & Exact Lean 4 Symbols

All theorems are formally proved in pure **Lean 4.36.0** (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and mirrored 1-to-1 by a zero-backtracking constructive Python algorithm in [`proofs/construct_labeling.py`](proofs/construct_labeling.py). Full paper-style proof: [`proofs/main_proof.md`](proofs/main_proof.md).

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

---

## 4. Baseline (`v1.0.1`) Uncovered Frontier & Current (`main`) Open Frontier

In the untouched `v1.0.1` baseline (`proofs/construct_labeling.py`), concrete trees outside the 7 baseline families included:
- Odd $m = 3$, all-odd $s(w)$, odd $E_A$ (smallest example: $n = 12$ edges, $A_1 = A_2 = A_3 = [1, 1]$).
- Even $m = 4$, all-even $s(w)$, $O = 0, E = 4$, all $m_i = 2 \equiv 2 \pmod 4$ (e.g., $|V| = 49$, `([2,4],[2,6],[2,8],[2,10])`).
- Even $m = 4$, all-even $s(w)$, $E = 0$, all $m_i \ge 3$ odd (e.g., $|V| = 77$).
- Diameter-6 lobsters ($m = 2, k = 0$) where $m_1 + m_2$ is odd with both $m_i^+ \ge 2$, or $4 \mid (m_1 + m_2)$ with both $m_i$ odd, or bilateral sibling $L_2$-leaves ($p_1, p_2 \ge 2$) with $m_i^+ \ge 2$.
- Multi-branch trees ($m \ge 3$) with $\ge 2$ intra-branch mixed-$s$ branches or $\ge 2$ branches carrying $L_2$-leaves.

On current `main` (`v7.0.1`), `v5_unsolved_67` (`67 / 67`), `torture` (`429 / 429`, via `14 / 14` newly verified + unchanged `415 / 429`), and all 4 witness families ($T_m, W_m, V_m, U_{2,m}$) are cleared, while unrestricted diameter-6 GTC remains open — notably general incomplete trees of Superdock Conjecture 6.2 (`starsB ≠ []`, $p_i > 0$, or $0$-child $L_1$-leaves), general $s = 1$ density $> 50\%$ mixed with $s \ge 2$ and multi-arm $p_i > 0$ (no universal completeness theorem), odd-$D$ $E_A = 4t + 2$ (no Q-style completeness theorem), and pure $s = 1$ all-odd $E = 0, D = 4t + 2$ at $r \in \{0, 1\}$.

---

## 5. Verification & Independent Audit Summary

| Audit Layer | Scope | Result | Report |
|---|---|---|---|
| **Lean 4.36.0 Build & Axioms** | 13 modules, 19,620 lines, 260 exported theorems, zero Mathlib | **PASS** (0 errors, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only; 1 benign unused-var linter hint at `Theorems1B.lean:1115`) | [`audit/lean_verification_report.md`](audit/lean_verification_report.md) |
| **Lean Non-Vacuity Witnesses** | 9 concrete strictly-open diameter-6 instantiations incl. simultaneous `IsTree ∧ HasDiameter6 ∧ ¬IsAlpha ∧ HasZeroCenteredGraceful` on `prop1MinimalTree` | **PASS** (0 errors, 0 warnings) | [`audit/_lean_nonvacuity_test.lean`](audit/_lean_nonvacuity_test.lean) |
| **Clean-Slate Blind Audit** | Independent read-only audit of `Basic.lean` definitions, Nat subtraction safety, escape-hatch scan, scope honesty, and literature novelty | **PASS** (0 definition bugs, 0 Nat underflows, 0 escape hatches) | [`audit/blind_audit_summary.md`](audit/blind_audit_summary.md) |
| **Python Constructive Audit** | AST zero-search check + paper-spec equivalence across **24,527 trees** (21,667 exhaustive $n=6..17$ + 1,179 adversarial + 1,681 corner/large up to $n=1053$) + 1,600+ per-theorem direct fuzz tests | **PASS** (0 failures, 0 scope mismatches, 714 verified strictly-open $|V|\ge 40$ witnesses) | [`audit/verification_report.md`](audit/verification_report.md) |

---

## 6. Reproducing All Verifications

### Lean 4 (Linux / macOS)
Requires [`elan`](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.36.0` from `lean/lean-toolchain`; **no Mathlib download required**):

```bash
cd lean
# Sequential single-module build keeps peak memory low (< 2 GB)
for mod in Basic TransferAlgebra Obstructions Stage2 Theorems1 Theorems1B Automaton Theorems2A Theorems2BHelpers Theorems2BFinish Theorems2 Theorems2CD IntervalCover EndpointLift ThreePairs OpenCut AlphaRows PairedFamily ParityWalk BatchWalk SkipTape AttainableCalculus Stage2Atoms OddBranchCalculus Stage1Bridge Superdock62Certs Superdock62 KCutClosure DoubledForest ShiftReflectCore ShiftReflect TwoCursorCerts TwoCursorWalk TwoCursorStage2 TwoCursor ShiftReflectExt Superdock62Ext AlphaGlue TwoCursorStretchCerts TwoCursorStretch TwoCursorStretchWm; do
  lake build "GracefulDiam6.$mod"
done
lake build GracefulDiam6

# Verify axioms on main theorems & compile standalone non-vacuity witness suite
lake env lean -M 2048 -j 1 ../audit/_lean_nonvacuity_test.lean
```

### Lean 4 (Windows with Hard 2.5 GB Kernel JobObject Cap)
Because Lean's `-M` flag does not enforce a hard OS memory limit on Windows, use the included zero-dependency Windows `JobObject` guard [`lean/safe_lean.py`](lean/safe_lean.py):

```powershell
cd lean
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6
python ..\audit\audit_lean.py
```

### Python Deterministic Constructive Proof & Extension Audits (Pure Python 3 Stdlib)
```bash
# Baseline v1.0.1 verification (24,527 trees + fuzzing)
python audit/audit_submission.py
python audit/deep_fuzz_and_coverage.py

# Independent algebraic certificate verifiers (all 11 suites)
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

# Lean 4 extension modules (29 modules) & 611-theorem axiom check (auto-uses safe_lean.py on Windows)
python audit/check_extension_lean.py
```

---

## 7. Repository Structure

```text
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # Zero external dependencies
│   ├── safe_lean.py                    # Windows kernel JobObject hard memory cap wrapper
│   ├── GracefulDiam6.lean              # Root import module (all 41 submodules)
│   └── GracefulDiam6/                  # 41 Lean 4 submodules (42 files in lean/, 71,027 lines, 871 theorems)
├── proofs/
│   ├── main_proof.md                   # v1.0.1 human-readable proof (0 handwaves)
│   ├── construct_labeling.py           # v1.0.1 zero-search deterministic constructor
│   ├── extended_labeling.py            # Combined deterministic constructor (20 proofs/*.py modules total)
│   ├── two_cursor_stretch.py / alpha_glue.py / shift_reflect_ext.py / superdock62_ext.py / two_cursor.py / shift_reflect.py / doubled_forest.py / kcut_closure.py / superdock62.py / skip_tape.py / lobster.py / three_arms.py / four_hubs.py / odd_arms.py / mixed_arms.py / alpha_rows.py / pendant_loops.py / pendant.py
│   └── *.md                            # Mathematical proof writeups for Theorems A–U & post-v6.0.0 extensions
├── certificates/                       # 11 certified symbolic tables + offline discovery/
├── docs/
│   ├── literature.md                   # Complete K1–K10 diameter-6 frontier & references
│   └── papers/                         # Chinese research monographs (GH, IL, MNO)
├── audit/                              # Baseline + Theorems A–U Lean/Python verifiers & stress tests
├── src/explorer/                       # Exploratory solvers & transfer-obstruction probes
├── .github/workflows/verify.yml        # Automated CI: Lean 4 build/axioms + Python audit
├── CITATION.cff                        # BibTeX / academic citation metadata
├── llms.txt                            # Structured machine-readable index for AI crawlers/agents
└── LICENSE                             # MIT License
```

---

## 中文概要

本仓库围绕开放数学猜想 **「优雅树猜想（Ringel–Kotzig 猜想）在直径为 6 的树上的情形」**，由 Jing Wang（`Jin-cpu`）与 Gemini 及 GPT-6.3 Astra Max 协作完成并经本地独立审计与 CI 验证。当前 `main` 分支在保持 `v1.0.1` 基线完全不变的前提下，收入了定理 A–U 及 `v6.0.0` 之后新增的 4 项 Option A 扩展（共 20 个 `proofs/*.py` 模块、11 套证书）及中文证明总论（见 `docs/papers/` 与 `proofs/`）：

- **明确边界**：一般直径 6 树的全局优雅性**仍未证完**，且成果未经外部同行评审；当前主线在不引入单实例查表的前提下保持对抗测试集 **1,179 / 1,179**（0 残余）、$n = 6..24$ 全部 **1,235,073 / 1,235,073（100.00%，0 棵未覆盖）**，`v5_unsolved_67` **67 / 67** 清零（`v6.0.0` 已解 `10` 棵 + 剩余 `57 / 57` 经 `extended_labeling` 验证通过：`48` `twocursorstretch`、`8` `alphaglue`、`1` `superdock62ext`），`torture` 压测集（429 棵，至 $n = 211$）此前未覆盖的 `14 / 14` 全部验证通过（结合未改动的既有路径 `415 / 429` 清零 **429 / 429**），4 个无界见证族（$T_m, W_m, V_m, U_{2,m}$）全部闭合（$m = 4..12$ 为 **20 / 20**，并直接验证了 $W_{100}$、$V_{100}$、$U_{2,100}$、$U_{2,101}$；$n \sim 20\text{k}$ 建议直接调用 `two_cursor_stretch` / `alpha_glue` 以避开 `kcut_closure.select` 开销）。仍开放的问题包括：Superdock 猜想 6.2 的一般非完全树情形（`starsB ≠ []`、$p_i > 0$ 或 $0$ 子根叶占用偶子数名额）、$s = 1$ 占比 $> 50\%$ 且与 $s \ge 2$ 及多臂 $p_i > 0$ 混合的一般情形（尚无统一完备性定理）、奇 $D$ 的 $E_A = 4t + 2$（尚无 Q 类完备性定理），以及 $r \in \{0, 1\}$ 时的纯 $s = 1$ 全奇 $E = 0, D = 4t + 2$。
- **Lean 4.36.0 机器形式化（`lean/` 共 42 个 `.lean` 文件 [根文件 + 41 个子模块]，71,027 行，导出 871 条定理 [基线 260 + 29 个扩展模块 611]，零 `sorry`，零 Mathlib，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）**：除基线 7 组无穷族与 3 条障碍命题及此前 23 个扩展模块 520 条定理（含提交 `ca34245` 在 `ShiftReflect` 中新增的推论 E2d 3 条定理 `sr_e2_max_arm_lift_even/odd` 与 `sr_mix_evenD_graceful`，以及定理 Q/R/S/T/U 与 `IntervalCover`、`EndpointLift`、`ThreePairs`、`OpenCut`、`AlphaRows`、`PairedFamily` 定理 K₁、`ParityWalk`、`BatchWalk`、`SkipTape` 定理 P₁）外，新增 6 个扩展模块 91 条定理：`Superdock62Ext`（5 条：零新证书的完全树 [含任意 $r \ge 0$ 根叶] $E_A = 4t$ **定理 Q3** 与 $D = 4, m = (2,2,2,3)$ 一步 $L_2$-桥**定理 B1/B2**）、`ShiftReflectExt`（7 条 + `sr_all_odd_delta1_part`：全奇 $E = 0, D = 4t + 2, r \ge 2$ **定理 S3**、模 2 奇偶壁 **S5.1**、同步邻切**引理 S2.1**）、`AlphaGlue`（29 条：Rosa $\alpha$-反演、`+q` 膨胀、4 个内核校验常数规模 cap，无条件覆盖全部 $V_m$ [$m \ge 4$] 与全部奇偶 $U_{2,m}$ [$m \ge 4, q, r \ge 0$]；`Cap22`/`NearTwin`/`CapLK`/`Split1v2` 为纸面证明 + Python 确定性实现，尚未形式化至 Lean）与 `TwoCursorStretchCerts` / `TwoCursorStretch` / `TwoCursorStretchWm`（50 条：`T6` 交替序列闭包、`T6b` 无条件覆盖全部偶 $W_m$ [$m \ge 4$]、`T7` 4 符号 2,438 条内核校验证书正确性、`T8` `G8`/`G9`/`G10`）。
- **纸面证明 + 无回溯 Python 构造与 11 套独立算术证书核验**：涵盖**全部直径 6 龙虾树**（定理 G，1,441,584 类主分类）、全部全偶完整树（定理 A）、全部星叶 ≥ 3 的全奇完整树（定理 H）、奇星心完整树（定理 I）、奇数支混星完整树（定理 J）、缩减至 ≤ 22 边核心（定理 L，覆盖 $n = 6..22$ 全部 413,676 棵树）、**全部三分支完整树**（定理 M，18,424 类）、奇支闭合往返挂叶（定理 N）、三混奇偶臂任意挂叶与浅星（定理 O，374,400 类）、跳零二阶纸带自动机与中心执带构造（定理 P，661 个可拼接块 + 2,842 个终止块）、`AlphaGlue` 参数化 cap（`Cap22`/`NearTwin`/`CapLK`/`Split1v2`）、Superdock 6.2 完全树情形的 330 类四偶支一阶泵引理证书（定理 Q，已在 Lean 4 内核中验证）、双游标自动机 2,378 条证书（定理 U，已在 Lean 4 内核中验证）以及第 11 套 `TwoCursorStretch` 4 符号 2,438 条证书（`certificates/two_cursor_stretch.txt.z`，已在 Lean 4 内核中验证）。
- **验证数据**：$n = 6..17$ 穷举 **21,667 / 21,667（100%）**，$n = 6..22$ 穷举 **413,676 / 413,676（100%）**，$n = 6..24$ 累计 **1,235,073 / 1,235,073（100.00%，0 棵未覆盖）**，对抗集（跨度至 $n = 1053$）达到 **1,179 / 1,179（100.00%，0 残余）**，`v5_unsolved_67` **67 / 67**，`torture` **429 / 429**（新增验证 14 / 14 + 未改动既有 415 / 429），11 套独立代数核验器与 13 套专项压测套件全部通过。
