# Graceful Diameter-6 Trees in Lean 4 (`graceful-diameter-6-trees-lean4`)

[![Verify Lean 4 & Python Audit](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/github/1481948375.svg)](https://doi.org/10.5281/zenodo.24780101)
![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(zero%20Mathlib)-blue)
![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen)
![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)

## v4.0.0 Research Continuation — Theorems A–P (Merged on `main`)

Release **`v4.0.0`** extends the Theorems A–O continuation with **Theorem P** (Zero-Skip Stage-2 Automaton, Closed Layer-1 Excursion, and Center-As-Tape-Owner construction; collaboratively developed by Jing Wang / `Jin-cpu` with Gemini and GPT-6.3 Astra Max, independently verified locally and via GitHub Actions CI). **The unrestricted Graceful Tree Conjecture for all diameter-6 trees remains OPEN, and these results have not yet undergone external peer review.** All `v1.0.1` (`ff1a0e8`) Lean modules, baseline constructors, and verifiers remain untouched; full Chinese research monographs and proof writeups live in [`docs/papers/`](docs/papers/) and [`proofs/skip_tape.md`](proofs/skip_tape.md).

### Evidence Stratification (Strict Transparency)

1. **Lean 4.36.0 Machine-Checked Extensions (+9 modules, +51 exported theorems → 22 files, 21,097 lines, 311 exported theorems, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only):**
   - `IntervalCover` & `EndpointLift` & `ThreePairs` & `OpenCut`: interval-coverage criterion, extreme-label star attachment, 7-parameter three-pair family, and conditional open-cut soundness.
   - `AlphaRows` & `PairedFamily` (**Theorem K₁**): proves `HasDiameter6 ∧ HasGracefulLabeling` for any $D \ge 2$ repeated branches `(1,1,2k)` ($k \ge 1$), two shallow stars `[1, b]` ($b \ge 1$), and arbitrary center leaves $r \ge 0$ (non-extremal center).
   - `ParityWalk`: formal structural parity obstruction (`no_even_high_exception`) proving why centered star cuts with even arms and all-even star counts fail under single-star detachment at the max label.
   - `BatchWalk`: kernel-checked soundness (`graceful_of_deposits`) linking certified deposit walks directly to `HasGracefulLabeling`.
   - `SkipTape` (**Theorem P₁**): proves zero-deposit reflection coverage (`zero_turn_covers`), exact half-span deposit cost across arbitrary skipped zero-slots (`tape_revisit_half_span`), universal charges and unvisited zero-slots of the infinite pure-odd bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)` (`pureOddBridge_endpoints`, `pureOddBridge_skipped_zeros`), and universal `BatchWalk` invariants for the 5-even Stage-1 opening (`five_even_opening_state`) and 4-hub even-$M$ handover (`even_M_K4_handover_state`).
   - Witnesses & Windows-safe auditor: [`audit/extension_witnesses.lean`](audit/extension_witnesses.lean) and [`audit/check_extension_lean.py`](audit/check_extension_lean.py) (auto-uses `lean/safe_lean.py` 2.5 GB cap on Windows).

2. **New Direct-Formula Infinite Families (Paper Proofs + Zero-Search Python; not yet formalized end-to-end in Lean 4):**
   - **Theorem A–C, F** ([`proofs/extensions.md`](proofs/extensions.md)): all all-even-$s(w)$ complete trees (zero exceptions), odd-$D$ & $D=2$ all-odd-$s(w)$ complete trees, all odd-$D$ two-star complete trees with arbitrary independent star sizes, bilateral mixed-parity constructions, and exact root-zero divisor iff criterion.
   - **Theorem H** ([`proofs/odd_span.md`](proofs/odd_span.md), [`docs/papers/diameter6-GH-zh.md`](docs/papers/diameter6-GH-zh.md)): all complete diameter-6 trees where every $L_2$-star has **odd leaf count $\ge 3$** (unrestricted branch count $D$ and star counts $m_i$).
   - **Theorem K & N** ([`proofs/alpha_rows.md`](proofs/alpha_rows.md), [`proofs/pendant_loops.md`](proofs/pendant_loops.md)): paired-branch gluing and closed-excursion pendant/shallow-star loops for odd-arm constructions.

3. **Independently Verified Computer-Assisted Classifications (8 Algebraic Arithmetic Checkers; full finite case tables not yet formalized in Lean 4):**
   - **Theorem G — All Diameter-6 Lobsters** ([`proofs/lobster.md`](proofs/lobster.md), [`audit/check_lobster.py`](audit/check_lobster.py)): every finite diameter-6 tree with exactly 2 long branches (unrestricted degrees, leaf counts, shallow stars, and center leaves) — **1,441,584 primary classes** verified by independent integer arithmetic.
   - **Theorem D & E** ([`audit/check_pendant.py`](audit/check_pendant.py)): all cores with $h \le 11$ non-leaf vertices (75,109 rules) + $M \le 8$ complete shapes (479 rules).
   - **Theorem I & J** ([`audit/check_odd_arms.py`](audit/check_odd_arms.py), [`audit/check_mixed_arms.py`](audit/check_mixed_arms.py)): all complete trees with odd star counts per arm (1,806 rules / 66,928 prefixes) and all odd-arm complete trees where every arm has both odd & even stars (3,079 rules).
   - **Theorem L** ([`proofs/compact.md`](proofs/compact.md), [`audit/check_compact.py`](audit/check_compact.py)): parity-reduction to $\le 22$ edges (97 shapes / 4,432 classes / 4,435 rules), covering all **413,676 / 413,676** non-isomorphic diameter-6 trees on $n = 6..22$ edges plus arbitrary even leaf additions above them.
   - **Theorem M** ([`proofs/three_arms.md`](proofs/three_arms.md), [`audit/check_three_arms.py`](audit/check_three_arms.py)): **all complete diameter-6 trees with 3 long branches** (18,424 primary types / 9,611 rules).
   - **Theorem O** ([`proofs/four_hubs.md`](proofs/four_hubs.md), [`audit/check_four_hubs.py`](audit/check_four_hubs.py)): all 3-long-arm trees where each arm contains $\ge 1$ odd and $\ge 1$ even star, with unrestricted pendant leaves, shallow stars, and center leaves (374,400 primary types / 386,932 rules).
   - **Theorem P — Zero-Skip Stage-2 Automaton & Center-As-Tape-Owner** ([`proofs/skip_tape.md`](proofs/skip_tape.md), [`proofs/skip_tape.py`](proofs/skip_tape.py), [`audit/check_skip_tiles.py`](audit/check_skip_tiles.py)): 661 irreducible composable zero-skip Stage-2 tiles + 2,842 terminal tiles + infinite pure-odd zero-skip bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)` + 4-quadrant Stage-1 handovers (`even_K_1odd`, `even_M_K4`, embedded center-leaf `rskip1`, MX-sandwiched scheduling) + closed Layer-1 excursion + zero-table Center-As-Tape-Owner prefix construction.

4. **Independently Verified Coverage & Explicit Remaining Frontier:**
   - Exhaustive non-isomorphic diameter-6 trees:
     - $n = 6..17$: **21,667 / 21,667 (100.00%, 0 failures)** — 17,109 direct + 4,558 symbolic (verified locally & on every CI run).
     - $n = 6..22$: **413,676 / 413,676 (100.00%)** (logged via `audit/audit_orders.py`).
     - $n = 23$: **304,290 / 304,458 (99.9448%)** — **168 uncovered** small multi-arm trees (smallest witness: $n = 23, r = 1$, branches `[(1,1), (1,1), (1,1), (0,), (0,), (0,0)]`).
     - $n = 24$: **516,570 / 516,939 (99.9286%)** — **369 uncovered** small multi-arm trees (e.g. $n = 24, r = 0$, branches `[(1,), (1,), (1,1,1,0), (0,), (0,), (0,), (0,), (0,)]`).
     - Cumulative $n = 6..24$: **1,234,536 / 1,235,073 (99.9565%, 537 uncovered)**.
   - Adversarial suite (up to $n = 1053$): **1,179 / 1,179 (100.00%, 0 remaining uncovered residuals!)** — 958 direct + 221 symbolic (up from 544 in `v1.0.1`, 1,030 in `v2.0.0`, and 1,082 in `v3.0.0`; [`audit/four_hub_residuals.jsonl`](audit/four_hub_residuals.jsonl) is now empty with 0 instance lookup tables).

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

## 4. Baseline (`v1.0.1`) Uncovered Frontier & Current (`v4.0.0`) Open Frontier

In the untouched `v1.0.1` baseline (`proofs/construct_labeling.py`), concrete trees outside the 7 baseline families included:
- Odd $m = 3$, all-odd $s(w)$, odd $E_A$ (smallest example: $n = 12$ edges, $A_1 = A_2 = A_3 = [1, 1]$).
- Even $m = 4$, all-even $s(w)$, $O = 0, E = 4$, all $m_i = 2 \equiv 2 \pmod 4$ (e.g., $|V| = 49$, `([2,4],[2,6],[2,8],[2,10])`).
- Even $m = 4$, all-even $s(w)$, $E = 0$, all $m_i \ge 3$ odd (e.g., $|V| = 77$).
- Diameter-6 lobsters ($m = 2, k = 0$) where $m_1 + m_2$ is odd with both $m_i^+ \ge 2$, or $4 \mid (m_1 + m_2)$ with both $m_i$ odd, or bilateral sibling $L_2$-leaves ($p_1, p_2 \ge 2$) with $m_i^+ \ge 2$.
- Multi-branch trees ($m \ge 3$) with $\ge 2$ intra-branch mixed-$s$ branches or $\ge 2$ branches carrying $L_2$-leaves.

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
for mod in Basic TransferAlgebra Obstructions Stage2 Theorems1 Theorems1B Automaton Theorems2A Theorems2BHelpers Theorems2BFinish Theorems2 Theorems2CD IntervalCover EndpointLift ThreePairs OpenCut AlphaRows PairedFamily ParityWalk BatchWalk SkipTape; do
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

### Python Deterministic Constructive Proof & v4.0.0 Extension Audits (Pure Python 3 Stdlib)
```bash
# Baseline v1.0.1 verification (24,527 trees + fuzzing)
python audit/audit_submission.py
python audit/deep_fuzz_and_coverage.py

# v4.0.0 independent algebraic certificate verifiers (all 8 suites)
python audit/check_pendant.py
python audit/check_lobster.py
python audit/check_odd_arms.py
python audit/check_mixed_arms.py
python audit/check_compact.py
python audit/check_three_arms.py
python audit/check_four_hubs.py
python audit/check_skip_tiles.py

# v4.0.0 combined coverage & stress suites (21,667/21,667 exhaustive + 1,179/1,179 adversarial, exits 0)
python audit/audit_extensions.py
python audit/stress_three_arms.py
python audit/stress_pendant_loops.py
python audit/stress_odd_span.py
python audit/stress_layers.py

# v4.0.0 Lean 4 extension modules & 51-theorem axiom check (auto-uses safe_lean.py on Windows)
python audit/check_extension_lean.py
```

---

## 7. Repository Structure

```text
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # Zero external dependencies
│   ├── safe_lean.py                    # Windows kernel JobObject hard memory cap wrapper
│   ├── GracefulDiam6.lean              # Root import module (all 21 submodules)
│   └── GracefulDiam6/                  # 21 Lean 4 submodules (21,097 lines, 311 theorems)
├── proofs/
│   ├── main_proof.md                   # v1.0.1 human-readable proof (0 handwaves)
│   ├── construct_labeling.py           # v1.0.1 zero-search deterministic constructor
│   ├── extended_labeling.py            # v4.0.0 combined deterministic constructor
│   ├── skip_tape.py / lobster.py / three_arms.py / four_hubs.py / odd_arms.py / mixed_arms.py / alpha_rows.py / pendant_loops.py / pendant.py
│   └── *.md                            # Mathematical proof writeups for Theorems A–P
├── certificates/                       # 8 certified symbolic tables (~7.4 MB total) + offline discovery/
├── docs/
│   ├── literature.md                   # Complete K1–K10 diameter-6 frontier & references
│   └── papers/                         # Chinese research monographs (GH, IL, MNO)
├── audit/                              # Baseline + v4.0.0 Lean/Python verifiers & stress tests
├── src/explorer/                       # Exploratory solvers & transfer-obstruction probes
├── .github/workflows/verify.yml        # Automated CI: Lean 4 build/axioms + Python audit
├── CITATION.cff                        # BibTeX / academic citation metadata
├── llms.txt                            # Structured machine-readable index for AI crawlers/agents
└── LICENSE                             # MIT License
```

---

## 中文概要

本仓库围绕开放数学猜想 **「优雅树猜想（Ringel–Kotzig 猜想）在直径为 6 的树上的情形」**，由 Jing Wang（`Jin-cpu`）与 Gemini 及 GPT-6.3 Astra Max 协作完成并经本地独立审计与 CI 验证。当前版本 **`v4.0.0`** 在保持 `v1.0.1` 基线完全不变的前提下，收入了定理 A–P 完整代码、证书及中文证明总论（见 `docs/papers/` 与 `proofs/skip_tape.md`）：

- **明确边界**：一般直径 6 树的全局优雅性**仍未证完**，且成果未经外部同行评审；`v4.0.0` 在不引入单实例查表的前提下攻克了 `v3.0.0` 遗留的全部 97 棵对抗树（对抗测试集达到 **1,179 / 1,179**，0 残余），并在 $n = 6..24$ 全部 1,235,073 棵非同构直径 6 树中覆盖 **1,234,536 棵（99.9565%）**，仅余 $n = 23$ 的 168 棵与 $n = 24$ 的 369 棵小型多分支树（如 $r=1$、分支 `[(1,1),(1,1),(1,1),(0,),(0,),(0,0)]`）尚在当前定理范围之外。
- **Lean 4.36.0 机器形式化（22 个文件共 21,097 行，导出 311 条定理，零 `sorry`，零 Mathlib，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）**：除基线 7 组无穷族与 3 条障碍命题外，包含 `IntervalCover`、`EndpointLift`、`ThreePairs`、`OpenCut`、`AlphaRows`、`PairedFamily`（定理 K₁）、`ParityWalk`（新奇偶障碍）、`BatchWalk`（批量转移正确性）与新增 `SkipTape`（定理 P₁：零消耗反射掉头、跳零纸带半跨度定律、无穷全奇跨零桥族及五偶/四中心一阶交接不变量）共 9 个扩展模块 51 条定理。
- **纸面证明 + 零搜索 Python 构造与 8 套独立算术证书核验（完整有限分类尚未全部入 Lean）**：涵盖**全部直径 6 龙虾树**（定理 G，1,441,584 类主分类）、全部全偶完整树（定理 A）、全部星叶 ≥ 3 的全奇完整树（定理 H）、奇星心完整树（定理 I）、奇数支混星完整树（定理 J）、缩减至 ≤ 22 边核心（定理 L，覆盖 $n = 6..22$ 全部 413,676 棵树）、**全部三分支完整树**（定理 M，18,424 类）、奇支闭合往返挂叶（定理 N）、三混奇偶臂任意挂叶与浅星（定理 O，374,400 类）以及跳零二阶纸带自动机、一阶闭环游走与中心执带构造（定理 P，661 个可拼接不可约块 + 2,842 个终止块）。
- **验证数据**：$n = 6..17$ 穷举 **21,667 / 21,667（100%）**，$n = 6..22$ 穷举 **413,676 / 413,676（100%）**，$n = 6..24$ 累计 **1,234,536 / 1,235,073（99.9565%）**，对抗集（跨度至 $n = 1053$）达到 **1,179 / 1,179（100.00%，0 残余）**，8 套独立代数核验器全部通过。
