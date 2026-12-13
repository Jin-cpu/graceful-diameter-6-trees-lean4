# Graceful Diameter-6 Trees in Lean 4 (`graceful-diameter-6-trees-lean4`)

[![Verify Lean 4 & Python Audit](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/Jin-cpu/graceful-diameter-6-trees-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/github/1481948375.svg)](https://doi.org/10.5281/zenodo.24780101)
![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(zero%20Mathlib)-blue)
![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen)
![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)

## v2.0.0 Research Continuation (Merged on `main`)

Release **`v2.0.0`** merges an additive research continuation (collaboratively developed by Jing Wang / `Jin-cpu` with Gemini and GPT-6.3 Astra Max, then independently re-verified locally and in CI). **The unrestricted Graceful Tree Conjecture for diameter-6 trees remains OPEN.** All `v1.0.1` (`ff1a0e8`) Lean modules, baseline constructors, and verifiers remain untouched; the extensions live in dedicated modules and entry points with explicit evidence stratification:

1. **Lean 4 Machine-Checked Extensions (+4 modules, +21 exported theorems → 17 modules, 20,243 lines, 281 exported theorems, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only):**
   - `GracefulDiam6.IntervalCover` (`IntervalCover.graceful`, `IntervalCover.shrink`): general vertex/weight interval-coverage criterion on canonical `RootedH3Tree` vertices.
   - `GracefulDiam6.EndpointLift` (`attach_star_at_endpoint`): attaches arbitrary pendant leaves plus one arbitrary star when the first branch hub sits at an extreme label `0` or `n`.
   - `GracefulDiam6.ThreePairs` (`Params.three_pairs_graceful`): 7-free-parameter infinite family of three two-star branches with unrestricted sibling leaves on the first branch.
   - `GracefulDiam6.OpenCut` (`graceful_of_open_cut`): conditional soundness theorem for the open-cut rank-widening mechanism underlying the symbolic rules.
   - Concrete witnesses & axiom checks: [`audit/extension_witnesses.lean`](audit/extension_witnesses.lean) and [`audit/check_extension_lean.py`](audit/check_extension_lean.py) (Windows `safe_lean.py`-guarded).
2. **New Direct-Formula Infinite Families (Paper Proofs in [`proofs/extensions.md`](proofs/extensions.md) + Deterministic Zero-Search Python in [`proofs/extended_labeling.py`](proofs/extended_labeling.py); not yet formalized in Lean 4):**
   - **All** all-even-$s(w)$ complete diameter-6 trees (arbitrary branch count $D \ge 2$ odd or even, arbitrary $m_i \ge 1$, zero exceptions).
   - All-odd-$s(w)$ complete diameter-6 trees for every odd $D$ (lifting even-$E$) and $D = 2$.
   - **All** complete diameter-6 trees with any odd number $D = 2q+1 \ge 3$ of two-star branches ($m_i = 2$) and independent arbitrary positive star sizes (via 15 explicit 4-branch words).
   - Two-branch mixed-parity and bilateral sibling-$L_2$-leaf constructions, plus an exact divisor iff characterization of root-zero graceful labelings for two-star branches.
3. **Independently Certified Symbolic Open-Cut Classifications (Algebraically Replayed by [`audit/check_pendant.py`](audit/check_pendant.py); not yet formalized in Lean 4):**
   - All diameter-6 trees with $h \le 11$ non-leaf vertices and arbitrary leaf counts (`certificates/pendant.rules`, 75,109 rules) plus all complete diameter-6 trees with total $L_2$-star centers $M \le 8$ (`certificates/complete.rules`, 479 extra rules). Offline discovery provenance lives in `certificates/discovery/`.
4. **Independently Verified Coverage & Explicit Remaining Frontier ([`audit/extensions.md`](audit/extensions.md)):**
   - Exhaustive non-isomorphic diameter-6 trees $n = 6..17$: **21,667 / 21,667 (100%, 0 failures)** — 15,490 direct + 6,177 symbolic (baseline `v1.0.1` was 9,287).
   - Exhaustive non-isomorphic diameter-6 trees $n = 6..19$: **73,753 / 73,753 (100%, 0 failures)** — 46,441 direct + 27,312 symbolic.
   - Adversarial suite (up to $n = 1053$): **1,030 / 1,179 (87.36%)** — 877 direct + 153 symbolic (baseline was 544). All **149 uncovered residual trees** (including 9 complete trees and 6 lobsters) are listed verbatim in [`audit/extension_residuals.jsonl`](audit/extension_residuals.jsonl). All 8 handoff litmus-test trees are solved by direct formulas.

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

## 4. Explicit Uncovered Residual Frontier

To prevent overclaiming, concrete diameter-6 trees **NOT covered** by any theorem in this repository include:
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
for mod in Basic TransferAlgebra Obstructions Stage2 Theorems1 Theorems1B Automaton Theorems2A Theorems2BHelpers Theorems2BFinish Theorems2 Theorems2CD; do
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

### Python Deterministic Constructive Proof & v2.0.0 Extension Audits (Pure Python 3 Stdlib)
```bash
# Baseline v1.0.1 verification (24,527 trees + fuzzing)
python audit/audit_submission.py
python audit/deep_fuzz_and_coverage.py

# v2.0.0 symbolic certificate algebraic replay (75,109 + 479 rules)
python audit/check_pendant.py

# v2.0.0 unbounded & certificate stress suite + exhaustive/adversarial audit
python audit/stress_extensions.py
python audit/audit_extensions.py --extra 19   # exits 1 while 149 documented residuals remain

# v2.0.0 Lean 4 extension modules & 21-theorem axiom check (auto-uses safe_lean.py on Windows)
python audit/check_extension_lean.py
```

---

## 7. Repository Structure

```text
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # Zero external dependencies
│   ├── safe_lean.py                    # Windows kernel JobObject hard memory cap wrapper
│   ├── GracefulDiam6.lean              # Root import module (all 16 submodules)
│   └── GracefulDiam6/                  # 16 Lean 4 submodules (20,243 lines, 281 theorems)
├── proofs/
│   ├── main_proof.md                   # v1.0.1 human-readable proof (0 handwaves)
│   ├── extensions.md                   # v2.0.0 extended proofs in Chinese (direct + symbolic)
│   ├── construct_labeling.py           # v1.0.1 zero-search deterministic constructor
│   ├── extended_labeling.py            # v2.0.0 extended deterministic constructor
│   ├── pendant.py                      # v2.0.0 symbolic open-cut rule executor
│   └── framework.md                    # Initial canonical decomposition & transfer notes
├── certificates/
│   ├── pendant.rules                   # 75,109 certified open-cut parity rules (h <= 11)
│   ├── complete.rules                  # 479 extra certified complete-tree rules (M <= 8)
│   └── discovery/                      # Offline C++17 provenance (derive.cpp, reproduce.py)
├── audit/
│   ├── audit_lean.py                   # Baseline Lean 4 anti-cheat, build & axiom auditor
│   ├── check_extension_lean.py         # v2.0.0 Lean 4 extension & 21-theorem axiom auditor
│   ├── _lean_nonvacuity_test.lean      # Baseline Lean 4 non-vacuity witness suite
│   ├── extension_witnesses.lean        # v2.0.0 Lean 4 witness instantiations
│   ├── audit_submission.py             # Baseline 24,527-tree adversarial verifier
│   ├── audit_extensions.py             # v2.0.0 exhaustive (n<=19) & adversarial verifier
│   ├── check_pendant.py                # Independent algebraic verifier for all 75,588 rules
│   ├── stress_extensions.py            # Unbounded family & certificate stress suite
│   ├── extension_residuals.jsonl       # All 149 remaining uncovered adversarial trees
│   ├── extensions.md                   # v2.0.0 verification & reproduction summary
│   └── ...                             # Baseline reports & staged_lean.py helper
├── docs/
│   └── literature.md                   # Complete K1–K10 diameter-6 frontier & references
├── src/explorer/                       # Exploratory solvers & transfer-obstruction probes
├── .github/workflows/verify.yml        # Automated CI: Lean 4 build/axioms + Python audit
├── CITATION.cff                        # BibTeX / academic citation metadata
├── llms.txt                            # Structured machine-readable index for AI crawlers/agents
└── LICENSE                             # MIT License
```

---

## 中文概要

本仓库围绕开放数学猜想 **「优雅树猜想（Ringel–Kotzig 猜想）在直径为 6 的树上的情形」**，由 Jing Wang（`Jin-cpu`）与 Gemini 及 GPT-6.3 Astra Max 协作完成并经本地独立审计与 CI 验证。当前版本 **`v2.0.0`** 在保持 `v1.0.1` 基线完全不变的前提下，提供清晰分层的机器证明与构造性结果：

- **明确边界**：本工作**并未解决**全部直径为 6 的优雅树猜想（一般直径 6 树、一般龙虾树与一般完整树仍然开放）；对抗集剩余 149 棵未覆盖实例完整公开在 `audit/extension_residuals.jsonl`。
- **Lean 4.36.0 机器形式化（17 个模块共 20,243 行，导出 281 条定理，零 `sorry`，零 Mathlib，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）**：除基线 7 组无穷族（Theorems 1A–1C、2A–2D 与推论）及 3 条结构障碍命题（Propositions 1–3）外，`v2.0.0` 新增 `IntervalCover`（区间覆盖判据）、`EndpointLift`（端点挂星升维）、`ThreePairs`（7 自由参数三双星无穷族）与 `OpenCut`（割口展开条件正确性）4 个 Lean 模块共 21 条新定理。
- **纸面证明 + 零搜索 Python 扩展构造（尚未入 Lean）**：完整覆盖全部全偶 $s(w)$ 完整直径 6 树（任意支数无例外）、全部奇数支与双支全奇 $s(w)$ 完整树、任意奇数支独立双星完整树（15 个四分支字拼接）、双支混合奇偶及双侧挂叶，以及双星分支根取零的精确整除充要判据（详见 `proofs/extensions.md` 与 `proofs/extended_labeling.py`）。
- **独立代数重放认证的符号规则（尚未入 Lean）**：`audit/check_pendant.py` 独立证明覆盖全部非叶顶点数 $h \le 11$ 的直径 6 树（75,109 类，叶数任意）及 $M \le 8$ 的完整树（479 条补表规则）。
- **全量验证数据**：穷举非同构直径 6 树 $n = 6..17$ 达到 **21,667 / 21,667（100%）**，$n = 6..19$ 达到 **73,753 / 73,753（100%，零失败）**；对抗集（至 $n = 1053$）达到 **1,030 / 1,179（87.36%）**。
