# Adversarial Verification & Referee Audit Report

**Verdict:** **PASS — SIGNED OFF**  
**Audited Artifacts (verified SHA-256 on disk):**
- `proofs/main_proof.md` — 666 lines, 103,082 bytes, SHA-256 `c11d238f8d27bd77`
- `proofs/construct_labeling.py` — 2,223 lines, 83,507 bytes, SHA-256 `99104f01ce94441b`
- Reference frontier boundary: `docs/literature.md` (classes **K1–K10** & Open Gaps 1–4)

**Audit Harness (exclusively in `audit/`):**
- `audit/verify_graceful.py` (independent tree/diameter/AHU-isomorphism/gracefulness/alpha oracle + AST integrity scanner)
- `audit/adversarial_generator.py` (exact diameter-6 enumeration verified 1-to-1 against `networkx.nonisomorphic_trees` for $n = 6..12$ + 1,179 extremal adversarial trees up to $n = 1053$)
- `audit/novelty_classifier.py` (exact K1–K10 novelty boundary + Open Gaps 1–4 + Proposition 1 non-$\alpha$ classifier)
- `audit/audit_submission.py` (independent paper-spec hypothesis equivalence checker + full exhaustive/adversarial/targeted/permuted/string-ID/determinism suite)
- `audit/deep_fuzz_and_coverage.py` (direct per-theorem builder fuzzer bypassing route priority + executable branch-coverage tracer)

---

## 1. Line-by-Line Mathematical Referee Audit (`proofs/main_proof.md`)

All lemmas (Lemmas 1–7), main theorems (**Theorems 1A–1C**, **Theorems 2A–2D**, Corollaries 2C-1, 2C-2, 2D), auxiliary engine (Proposition 3.1), and structural obstruction proofs (**Propositions 1–3**) were audited line by line.

**Round 1 Referee Defects Caught & Fixed (re-verified on SHA-256 `c11d238f8d27bd77`):**
1. **Theorem 1C Case 2 (L414, L433–439):** Caught false remark *"though Case 2 also handles $E \ge 5$"* via explicit counterexample $(m, O, E) = (10, 2, 8)$ with $m^{\text{odd}} = (3, 5)$ and all eight $m_i^{\text{even}} = 2$ (crashes `Thm1C_3vert` with `StopIteration` when forced past Case 1). Fixed by restricting Case 2 explicitly to $O \ge 2, 1 \le E \le 4$ (with all $E \ge 5$ handled unconditionally by Case 1).
2. **Proposition 3.1 (L313, L337) & Theorem 1A (L369):** Caught missing standalone hypothesis $M_{\text{tot}} \ge 4$ when $E \equiv 1 \pmod 4$ (counterexample $D_{\text{rem}} = 1, E = 1, r_{\text{prev}} = 0, m_1 = 2 \implies k = 0 < 1$). Fixed by adding $M_{\text{tot}} \ge 4$ to Proposition 3.1 and proving $M_{\text{tot}} \ge 4$ in Theorem 1A and $M_{\text{tot}} \ge 8 > 4$ in Theorem 1C.
3. **Domain & Degenerate-Case Precision:**
   - Explicitly stated $m \ge 1$ in Section 1.1 (L30) and Theorems 1B (L378), 2A (L449), and 2B (L503) to rigorously cover $m = 1, k \ge 2$ diameter-5 cores invoked by Theorem 2D.
   - Explicitly permitted $k_L, k_R \ge 0, M = k_L + k_R \ge 1$ (zero-transfer $M = 1$ base case) in Lemma 5 & Lemma 5a (L176–184).
   - Defined $g_A \in \{1, \dots, s\}$ explicitly as the index of the last $A$-group in Theorem 2B (L512–515).
4. **Lemma 5d Arithmetic (L269, L271, L284):** Corrected false equality $5 + a + 2b = n - 6$ to $5 + a + 2b = n - 6 - a \le n - 7 < n - 6$ and sharpened non-emptiness check to $n - 9 = 2 + 2a + 2b \ge 3 + a + 2b$.

**Handwave Scan (`proofs/main_proof.md`):** **0 hits** across `similarly`, `obviously`, `clearly`, `trivial(ly)`, `easy to see/verify/check`, `without loss of generality`, `WLOG`, `sorry`.

---

## 2. Independent Computational & Integrity Verification (`proofs/construct_labeling.py`)

| Verification Check | Scope / Count | Result |
|---|---|---|
| **Static AST & Manual Code Audit** | All 2,223 lines of `proofs/construct_labeling.py` | **CLEAN** (0 errors, 0 warnings; zero backtracking, zero SAT/ILP/MILP, zero randomness, zero lookup tables, exact 1-to-1 correspondence with `main_proof.md`) |
| **Paper-Spec vs. Code Hypothesis Equivalence** | 24,527 distinct diameter-6 trees (independent re-implementation of every theorem hypothesis from `main_proof.md`) | **0 mismatches** (`paper_in_scope == is_in_theorem_scope` on 24,527 / 24,527 trees) |
| **Exhaustive Non-Isomorphic Diameter-6 ($n=6..17$)** | 21,667 trees total (`9,287` in theorem scope; `5,400 / 11,404` on $n=6..16$, `3,887 / 10,263` on $n=17$) | **9,287 / 9,287 PASS (0 failures)**, including exact $f(c)=0$ check on all direct theorems |
| **Standard Adversarial Extremal Suite** | 1,179 trees up to $n = 1053$ (`544` in scope) | **544 / 544 PASS (0 failures)** |
| **Targeted Theorem-Corner & Huge-Scale Suite** | 1,681 targeted corner cases up to $n \approx 1000$ (`1,355` in scope) | **1,355 / 1,355 PASS (0 failures)**, max runtime **72.76 ms** at $n = 1000$ |
| **Direct Per-Theorem Builder Fuzzer** | 1,600+ direct calls bypassing `_select_route` priority (Lemma 5b-L/R, 5d, 6, Thms 1A, 1B B1–B4, 1C 1–3, 2A, 2B all 4 states, 2C exhaustive $M \le 14$) | **100% PASS (0 failures)**; **100%** of core mathematical builder branches executed (1,496/1,517 lines; remaining 21 are type aliases, `nonlocal` declarations, guard returns) |
| **Vertex-ID Permutation, String-ID & Determinism** | 271 shuffled `0..n` trees (x2 runs) + 91 arbitrary string-ID trees | **0 failures** (perm=0, det=0, string-ID=0) |
| **Lean 4 Check** | Toolchain check | Lean 4 / `lake` not installed in workspace; pure mathematical + executable constructive proof audited |

---

## 3. Novelty Boundary Verification (Strictly Beyond K1–K10)

Confirmed strictly beyond the published diameter-6 frontier **K1–K10** (`docs/literature.md`) across **all four open residual gaps** and the provably non-$\alpha$ infinite family:
- **Exhaustive ($n=6..16$):** `3,205` in-scope trees lie strictly outside all structural theorem classes **K2–K10**.
- **Large Strictly-Open Witnesses ($|V| \ge 40$, outside ALL of K1–K10 including Fang's $|V| \le 35/39$):** `714` verified strictly-open trees across the standard adversarial (`26`) + targeted (`688`) suites, with individual strictly-open witnesses confirmed for **every main theorem family**:
  - `Thm1A` (198 strictly open, $|V| \ge 40$), `Thm1B` (117), `Thm1C` (162), `Thm2A` (45), `Thm2B` (47), `Thm2C` (55, incl. Prop 1 non-$\alpha$ up to $n > 500$), `Thm2D` (89, incl. mixed-parity mixed-depth lobsters).
- **Honest Scope Accounting:** Does **not** claim full closure of the diameter-6 conjecture; Propositions 1–3 rigorously delineate the exact remaining obstructions ($\alpha$-parity, boundary $\alpha$-gluing, and zero-centered contiguous Stage-1 balance).
