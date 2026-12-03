# Independent Clean-Slate Blind Audit Summary

**Audit Date:** 2026-12-03  
**Audit Mode:** Strictly read-only, clean-slate anti-Goodhart audit conducted independently of the proof-authoring swarm, supplemented by fresh web verification of Superdock (`arXiv:1402.6570`) and Mishra–Panda–Dash (2014–2017) theorem statements.

---

## Executive Verdicts

| Check | Verdict | Summary |
|---|---|---|
| **(A) Lean 4 Definition Faithfulness** | **PASS** | `SimpleGraph`, `Walk`, `IsConnected`, `IsCycle`, `IsAcyclic`, `IsTree`, `DistEq`, `HasDiameter6`, `IsGraceful`, `IsAlphaLabeling`, `HasZeroCenteredGraceful`, and `Diam6Tree` in `lean/GracefulDiam6/Basic.lean` match textbook graph theory with zero loopholes, zero undirected edge double-counting, and complete isomorphism-class coverage of all finite diameter-6 trees. |
| **(B) Theorem Honesty, Non-Vacuity & `Nat` Safety** | **PASS** | Every hypothesis matches its stated mathematical domain; all `Nat` subtractions/divisions are guarded or cast to `Int`; unordered inputs are reindexed via `GraphIso`; zero escape hatches (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial def`, `set_option`, `macro`, `elab`, `notation`) and zero shadowed definitions across all 19,620 lines. |
| **(C) Alignment with Full Diameter-6 Conjecture** | **PARTIAL (Honest Scope)** | Proves **7 substantial infinite families + 3 obstruction theorems** (covering 9,287 / 21,667 = 42.9% of non-isomorphic diameter-6 trees up to $n=17$), **not** the full diameter-6 conjecture. Six explicit uncovered residual families are recorded below. |
| **(D) Literature Novelty Beyond Published Results** | **PASS (with Overlap Caveats)** | Confirmed strict novelty across all 7 main theorem families via explicit infinite sequences ($|V| \to \infty$, $|V| \ge 40$, $\Delta \ge 4$, no perfect matching, $N = O(h) \ll 3{,}955{,}201\,h^7$). Explicit overlaps with Superdock (2014/2015) and Mishra–Panda–Dash (2014–2017, $E_A \equiv 0, 1 \pmod 4$) are transparently disclosed below. |

---

## 1. Key Technical Audit Findings

1. **Foundation Checks (`lean/GracefulDiam6/Basic.lean`):**
   - `IsTree G` = `IsConnected G ∧ IsAcyclic G` (rules out all simple cycles of length $\ge 3$ via `w.support.tail.Nodup`); `RootedH3Tree.allVertices_length` proves $|V| = n + 1$ for $n = T.\text{numEdges}$.
   - `HasDiameter6 G` enforces both upper bound ($\forall u, v, \operatorname{dist}(u, v) \le 6$) and exact lower bound ($\exists u, v, \operatorname{dist}(u, v) = 6$), excluding diameter $\le 5$ and $\ge 7$.
   - `IsGraceful n G f` requires `Bijective f` (`V → Fin (n + 1)`) and unique ordered realization `(f u).val < (f v).val ∧ (f v).val - (f u).val = d` for every $1 \le d \le n$, eliminating orientation double-counting and `Nat` truncation.
2. **`Nat` Subtraction & Paper Correspondence:**
   - Verified safe `Nat` guards in `complementLabel`, `proposition3_contiguous_stage1_balance` (casts to `Int`), `theorem1C_even_m_all_even_s` (exact even sum before `/ 2`), `theorem2C_mirror_split` (`max` / ceiling shift exact equivalence to `ℤ`), and `lemma6_even`.
   - Minor harmless discrepancy noted: `proofs/main_proof.md:382` states an extra redundant `M_A ≥ 3` in Theorem 1B Case `(B4)` omitted in `Theorems1B.lean:2673–2677` because `E_A % 4 = 2` and `O_A % 2 = 1` automatically force $M_A \ge 5 \ge 3$.
   - Minor test-coverage note: `audit/_lean_nonvacuity_test.lean` instantiates 9 genuine diameter-6 witnesses (`branchesA.length ≥ 2`), testing one branch per multi-case `Or` theorem (e.g., `1B (B1)`, `1C Case 3`, `2A Case 1`).

---

## 2. Explicit Uncovered Diameter-6 Residual Families

Concrete diameter-6 trees not covered by any theorem in this repository:
1. **Even $m = 4$, $O = 0, E = 4$, all $m_i = 2 \equiv 2 \pmod 4$, all-even $s(w)$:** e.g., `(c; [2,4], [2,6], [2,8], [2,10]; []; 0)` ($|V| = 49$).
2. **Even $m \ge 4$, $E = 0$, all $m_i \ge 3$ odd, all-even $s(w)$:** e.g., `(c; [2,4,6], [2,4,8], [2,6,8], [4,6,8]; []; 0)` ($|V| = 77$).
3. **Theorem 1C `(m, O, E) = (6, 2, 4)` half-parity exception:** e.g., `m_i = (3, 3, 4, 4, 4, 4)`, all $s(w) = 2$ ($|V| = 73$).
4. **Odd $m = 3$, all-odd $s(w)$, odd $E_A$:** minimal example `(c; [1,1], [1,1], [1,1]; []; 0)` ($n = 12$ edges, $E_A = 3$).
5. **Uncovered $m = 2$ diameter-6 lobsters:** (i) $4 \mid (m_1 + m_2)$ with $m_1, m_2 \ge 3$ both odd; (ii) $m_1 + m_2$ odd with both $m_i^+ \ge 2$; (iii) bilateral sibling $L_2$-leaves ($p_1, p_2 \ge 2$) with both $m_i^+ \ge 2$.
6. **Multi-branch ($m \ge 3$) mixed parity with $|G_{\text{mix}}| \ge 2$ or $|G_{L_2}| \ge 2$.**

---

## 3. Literature Overlap & Strict Novelty Verification

- **Overlaps explicitly flagged:**
  - `Theorem 1A` ($r = 0, E = 0$) and `Theorem 2A` ($E_A = 0$ with $k = 0$ or $E_B = 0$) fall within Superdock (2014/2015, `arXiv:1402.6570`, Thm. 4(a) & Cor. 5).
  - Independent web review of **Mishra, Panda & Dash (2014–2017)** confirmed that their Theorems 2.1 and 2.3 address diameter-6 trees with $m_e \equiv 0, 1 \pmod 4$ (where $m_e$ counts odd-degree $a_i$, i.e., **even** child count $m_i$) when $L_2$-branches at each $a_i$ are uniformly all-odd or all-even. Hence subcases of Theorems `1A`, `1B`, and `2A` with $E_A \equiv 0, 1 \pmod 4$ partially overlap Mishra–Panda–Dash.
- **Strictly novel infinite families ($|V| \to \infty$, outside K1–K10 and Mishra–Panda–Dash):**
  - `Theorem 1A` on $E \equiv 2, 3 \pmod 4$ (all-even $s(w)$, arbitrary $r \ge 0$, zero exceptions) and `Theorem 1C` (even $m \ge 4$, $k = 0$, all-even $s(w)$).
  - `Theorem 2B` (4-state automaton mixing pure odd-$s$, intra-branch mixed-$s$, pure even-$s$, trailing $p_i \ge 2$ sibling $L_2$-leaves with even $s(w)$, $B$-stars, and even $\deg(c)$).
  - `Theorem 2C` (mixed-parity Mirror-Split lobsters) and `Corollary 2C-2` (100% resolution of $\deg(c)=2$ Proposition-1 non-$\alpha$ trees with $\Delta \ge 4$ and no perfect matching).
  - `Theorem 2D` / `Corollary 2D` (mixed-parity lobsters with bilateral sibling $L_2$-leaves $p_1, p_2 \ge 2$ and arbitrary $r \ge 0$).
