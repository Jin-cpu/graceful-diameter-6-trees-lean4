# Independent Lean 4 Formal Verification & Referee Audit Report

**Verdict:** **PASS — FULL LEAN 4 FORMAL SIGN-OFF**  
**Toolchain:** `Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` — pure zero-dependency Lean 4 core (NO Mathlib).  
**Safety Compliance:** 100% of `lean`/`lake` invocations executed strictly through the Windows Kernel 2.5 GB `JobObject` hard cap (`lean/safe_lean.py --max-mb 2560 --timeout 180`, `-M 2048 -j 1` for `lake env lean`, single-module sequential builds without wiping `.lake/build`). Maximum observed peak memory across the entire audit was **789.81 MB** (30.9% of the 2,560 MB kernel limit).

**Independent Audit Artifacts (exclusively in `audit/`):**
- `audit/audit_lean.py` — automated SHA-256 inventory, comment-aware banned-token scanner, single-module `lake build` verifier, and per-module `#print axioms` auditor across all exported theorems.
- `audit/_lean_nonvacuity_test.lean` — standalone Lean 4 end-to-end witness suite instantiating concrete strictly-open diameter-6 trees into every main theorem (0 errors, 0 warnings, 1.44s, 789.81 MB peak RAM).

---

## 1. Module Inventory, SHA-256 Digests, `.olean` Freshness & Build Status

| File / Module | Lines | Exported Thms | SHA-256 (16 hex) | `.olean` Fresh | `lake build` | Peak RAM |
|---|---:|---:|---|:---:|:---:|---:|
| `lean-toolchain` | 1 | — | `582a63f8f9c51280` | — | — | — |
| `lakefile.toml` | 6 | — | `40c3afdc41d9cd5f` | — | — | — |
| `safe_lean.py` | 455 | — | `23ccc6df3e2fa3e3` | — | — | — |
| `GracefulDiam6.Basic` | 1,199 | 41 | `e2f03fe81ce6b71a` | YES (4.84 MB) | OK (0 err, 0 warn) | 17.69 MB |
| `GracefulDiam6.TransferAlgebra` | 1,771 | 20 | `617b5d651c44293d` | YES (22.39 MB) | OK (0 err, 0 warn) | 21.28 MB |
| `GracefulDiam6.Obstructions` | 1,803 | 20 | `5410a6de50d84f36` | YES (10.82 MB) | OK (0 err, 0 warn) | 25.39 MB |
| `GracefulDiam6.Stage2` | 3,899 | 68 | `fdae8f9b50cc0c1d` | YES (92.44 MB) | OK (0 err, 0 warn) | 24.93 MB |
| `GracefulDiam6.Theorems1` | 4,439 | 42 | `2d3b1ace3873dda3` | YES (93.57 MB) | OK (0 err, 0 warn) | 29.42 MB |
| `GracefulDiam6.Theorems1B` | 2,687 | 22 | `647494851d3238d0` | YES (78.47 MB) | OK (0 err, 1 unused-var warn*) | 33.41 MB |
| `GracefulDiam6.Automaton` | 702 | 14 | `4606064de2a5794d` | YES (15.69 MB) | OK (0 err, 0 warn) | 31.68 MB |
| `GracefulDiam6.Theorems2A` | 262 | 1 | `8ac6aa76ed2b2ee8` | YES (4.70 MB) | OK (0 err, transit. warn*) | 34.64 MB |
| `GracefulDiam6.Theorems2BHelpers` | 742 | 17 | `476a858cfabcf800` | YES (2.91 MB) | OK (0 err, 0 warn) | 26.58 MB |
| `GracefulDiam6.Theorems2BFinish` | 589 | 4 | `22b54ce83f560244` | YES (4.27 MB) | OK (0 err, 0 warn) | 31.89 MB |
| `GracefulDiam6.Theorems2` | 366 | 1 | `dca1937b3a312b20` | YES (2.87 MB) | OK (0 err, 0 warn) | 27.76 MB |
| `GracefulDiam6.Theorems2CD` | 1,149 | 10 | `f7b5df0d23bc58fa` | YES (10.22 MB) | OK (0 err, 0 warn) | 31.27 MB |
| `GracefulDiam6` (root) | 12 | 0 | `8ca177c7b46f4f17` | YES | OK (0 err, transit. warn*) | 38.03 MB |
| **TOTAL (13 Lean files)** | **19,620** | **260** | — | **13/13 Fresh** | **0 errors** | — |

*\*Note:* `GracefulDiam6/Theorems1B.lean:1115:32` emits one harmless linter warning (`Variable name hRB2_le is not explicitly referenced`), intentionally left unedited per coordinator policy (#43) to avoid invalidating the 78.47 MB cached `.olean`. All other 12 files have 0 errors and 0 warnings.

---

## 2. Anti-Cheat, Escape-Hatch & Full `#print axioms` Audit

- **Comment-aware lexical scan across all 13 `.lean` files (19,620 lines):** **0 hits** for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `partial def`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `dbg_trace`, `set_option`, and `maxHeartbeats`.
- **Independent `#print axioms` audit (`audit/audit_lean.py`):** Executed per-module via `lake env lean -M 2048 -j 1` under `safe_lean.py` across **all 260 / 260 exported theorems** plus full root `import GracefulDiam6` (`PeakJobMemoryUsed = 772.05 MB`):
  - **Parsed axiom reports:** `260 / 260` (100%).
  - **Distinct axioms observed across the entire repository:** `['Classical.choice', 'Quot.sound', 'propext']` ONLY.
  - **Disallowed / custom / `sorryAx` / `ofReduceBool` axioms:** **0**.

---

## 3. Definition Faithfulness & 1-to-1 Paper Correspondence Audit

Manual line-by-line inspection confirms zero vacuous, weakened, or rigged definitions:
- **Graph & Tree Foundations (`Basic.lean`):**
  - `SimpleGraph`: irreflexive symmetric relation.
  - `IsTree G`: `IsConnected G ∧ IsAcyclic G` (no simple closed walk of length $\ge 3$ with `support.tail.Nodup`).
  - `HasDiameter6 G`: every pair joined by a walk of length $\le 6$ AND some pair at exact shortest-path distance $6$. Proved for every `Diam6Tree` (`Diam6Tree.hasDiameter6`).
  - `IsGraceful n G f`: strict `Bijective f` (`V → Fin (n + 1)`) AND every `d ∈ {1, ..., n}` realized by a **unique** undirected edge (`(f u).val < (f v).val ∧ (f v).val - (f u).val = d`).
  - `IsAlphaLabeling n G f`: `IsGraceful n G f` plus threshold `lam < n` separating every edge.
  - `HasZeroCenteredGraceful n G c`: `∃ f, IsGraceful n G f ∧ (f c).val = 0`.
- **Complete 1-to-1 Theorem Map vs. `proofs/main_proof.md` (`c11d238f8d27bd77`):**
  - **Lemmas 1–4 (`TransferAlgebra.lean`):** `type1Transfer`, `BagState.stepRaw`/`step`/`initStar`, `lemma2_free_leaf_peeling`, `lemma3_alpha_wrap_caterpillar`, `lemma3_alpha_wrap_starB`, `evenPairRL`/`evenPairLR`/`period2CancelRLLR`/`period2CancelLRRL` — exact match.
  - **Lemmas 5a–5d & Lemma 6 (`Stage2.lean`):** `stage2Left`, `stage2Right`, `stage2FromLeftPlus2`, `stage2FromRightMinus2`, `stage2H1OddHoleCross`, `lemma5d_k1_s2_exact`, `lemma6_caterpillar`, `lemma6_odd`, `lemma6_even`, `lemma6_single_branch` — exact match.
  - **Proposition 3.1 & Theorem 1A (`Theorems1.lean`):** `prop31_odd_block_all_even_s`, `theorem1A_odd_m_all_even_s`, `theorem1A_diam6` — handles unordered `branchesA`, arbitrary $m_i \ge 1$, all 4 residues of $E \bmod 4$, arbitrary $r \ge 0$, zero exceptions.
  - **Theorem 1B (`Theorems1B.lean`):** `theorem1B_B_stars_all_even_s` — all four cases `(B1)–(B4)` including $O_B = 0$ Shell-Bounce, unordered `branchesA`/`starsB`, $m \ge 1$, arbitrary $r \ge 0$.
  - **Theorem 1C (`Theorems1.lean`):** `theorem1C_even_m_all_even_s` — all three cases (5-Even Opening, 3-Vertex $\{O,E,O\}$ Opening with $1 \le E \le 4$ matching our Round-1 referee fix, and $m=4, O=0, E=4$ Shell-Bounce), unordered `branchesA`, arbitrary $r \ge 0$.
  - **Theorem 2A (`Theorems2A.lean`):** `theorem2A_odd_s_even_pair` — all three cases ($k = 0$, odd $k \ge 1$, even $k \ge 1$), unordered `branchesA`/`starsB`, $m \ge 1$, arbitrary $r \ge 0$.
  - **Lemma 7 & Theorem 2B (`Automaton.lean`, `Theorems2BHelpers.lean`, `Theorems2BFinish.lean`, `Theorems2.lean`):** `lemma7_runGroup` and `theorem2B_mixed_parity_automaton` — handles arbitrary unordered `T.branchesA`, automatically partitions into `(G_odd, G_mix, G_even, G_L2)` and sorts stars odd-before-even, exact 4-state transition check, arbitrary $B$-stars and $r \ge 0$.
  - **Theorem 2C & Corollaries 2C-1, 2C-2 (`Theorems2CD.lean`):** `theorem2C_mirror_split` (Nat-subtraction arithmetic verified 1-to-1 equivalent to integer inequalities in `main_proof.md`), `corollary2C1_uniform_mirror_split`, `corollary2C2_non_alpha_deg2` (proves both `¬ IsAlphaLabeling` AND `HasZeroCenteredGraceful` simultaneously on every unordered $\deg(c)=2$ Prop-1 tree).
  - **Theorem 2D & Corollary 2D (`Theorems2CD.lean`):** `theorem2D_alpha_wrap_caterpillar` (arbitrary index `idx`), `theorem2D_alpha_wrap_starB` (arbitrary index `idx`), `corollary2D_mixed_lobster` — exact match.
  - **Propositions 1–3 (`Obstructions.lean`):** `proposition1_no_alpha_labeling`, `prop1MinimalTree_no_alpha` ($n=14$), `proposition2_depth2_alpha_iff` (exact `↔`), `proposition2_single_branch_alpha_iff` (exact `↔`), `proposition3_contiguous_stage1_balance` (exact telescoping balance, sign dichotomy, non-vanishing, and parity amplification $\ge 2$).

---

## 4. End-to-End Non-Vacuity Instantiation Witnesses (`audit/_lean_nonvacuity_test.lean`)

All 9 concrete instantiations compiled cleanly with **0 errors, 0 warnings** (`1.44s`, `PeakJobMemoryUsed = 789.81 MB`, axioms strictly `[propext, Classical.choice, Quot.sound]`):
1. `witness_1A`: concrete even-$\deg(c)$, even-$L_1$, all-even-$s(w)$ `Diam6Tree` $\implies$ `IsTree ∧ HasDiameter6 ∧ HasZeroCenteredGraceful` via `theorem1A_diam6`.
2. `witness_1B`: concrete $O_B = 0, E_B = 3$ even-$B$-star tree (`B1`) $\implies$ `HasZeroCenteredGraceful` via `theorem1B_B_stars_all_even_s`.
3. `witness_1C`: concrete even-$m=4, O=0, E=4, m=(4,2,2,2)$ tree (`Case 3`) $\implies$ `HasZeroCenteredGraceful` via `theorem1C_even_m_all_even_s`.
4. `witness_2A`: concrete $m=3, E_A=2$, all-odd-$s(w)$, $r=1$ tree $\implies$ `HasZeroCenteredGraceful` via `theorem2A_odd_s_even_pair`.
5. `witness_2B`: concrete **all-5-groups-active** tree (`G_odd + G_mix + G_even + G_L2(p=2) + G_B`, $r=1$) $\implies$ `HasZeroCenteredGraceful` via `theorem2B_mixed_parity_automaton`.
6. `witness_prop1_and_2C2`: `prop1MinimalTree` ($n = 14$, `Diam6Tree`) simultaneously verified as `IsTree ∧ HasDiameter6 ∧ (∀ f, ¬ IsAlphaLabeling ...) ∧ HasZeroCenteredGraceful` via `corollary2C2_non_alpha_deg2`.
7. `witness_2C_mixed`: concrete mixed-parity Mirror-Split tree ($p_1 = 1, r = 2$) $\implies$ `HasZeroCenteredGraceful` via `theorem2C_mirror_split`.
8. `witness_2D_lobster`: concrete open mixed-parity, sibling-$L_2$-leaf diameter-6 lobster $\implies$ `HasGracefulLabeling` via `corollary2D_mixed_lobster`.
9. `witness_2D_wrapB`: concrete height-2 star wrapped onto a Theorem 1A core $\implies$ `HasGracefulLabeling` via `theorem2D_alpha_wrap_starB`.
