# Closed-Form Extensions of Complete-Tree Superdock 6.2 (`Q3`) and `D = 4, m = (2, 2, 2, 3)` Bridges (`B1`, `B2`)

Machine-checked in `lean/GracefulDiam6/Superdock62Ext.lean` (Lean 4.36.0, zero-Mathlib, zero escape hatches; standard axioms `[propext, Classical.choice, Quot.sound]` only) and implemented in `proofs/superdock62_ext.py`. Both theorems are unconditional, pure closed-form, zero-DP, zero-search 0-centered graceful labeling constructions using **zero new certificates**.

## 1. Theorem Q3 (`theorem_Q3_superdock_4t_zeroCentered`)

**Statement.** Let $T$ be a complete diameter-6 tree (`starsB = []`, every height-3 branch has $p_i = 0$ pendant $L_2$-leaves, arbitrary $r \ge 0$ center leaves) with odd height-3 center degree $D = 4t + (2u + 1)$ ($t \ge 1, u \ge 0$), where $E_A = 4t$ branches have arbitrary positive even child counts $2k_i \ge 2$, the remaining $O_A = 2u + 1$ branches have arbitrary positive odd child counts, and all $L_3$-star sizes satisfy $s(w) \ge 1$. Then $T$ has diameter 6 and admits a 0-centered graceful labeling ($f(c) = 0$).

This strictly unifies and generalizes `theorem_T6_4t_2_zeroCentered` ($4t$ even branches of length 2) and `superdock_conjecture_6_2_zeroCentered` ($4$ even branches of arbitrary positive even length).

**Proof structure.**
1. Over the 8 even-parent residue types `F_20 (0), P_40 (1), P_11 (2), P_02 (3), P_22 (4), P_13 (5), P_04 (6), P_24 (7)`, there are $\binom{11}{4} = 330$ sorted 4-profiles in `Superdock62Certs`, of which 194 have an even number of odd-$e$ parents (`P_11, P_13`). Exactly **191** of those 194 admit a verified strictly nice `FIRST` certificate (`row.isFirst = true`, `termAtom = none`, preserving `nL = nR`, zero exit offset, and `L_1` stride `+4` under simultaneous `(oo, eeee)` pumping); the 3 exceptions are `(1, 1, 3, 6)`, `(3, 3, 3, 6)`, and `(3, 6, 6, 6)`. Kernel `decide` checks (`c62_nice4_0_0`..`c62_nice4_7_1`) verify `getC62ProfWitness` contains a `FIRST` row for all 191 profiles without re-checking certificates.
2. **Pigeonhole peeling (`peelNice4_of_ge6`)**: Any list of $\ge 6$ even-length branches contains 4 branches forming one of the 191 profiles. Proved by pure arithmetic splitting on `O = {2, 5}` vs `E`: if $|O| \ge 4$ pick 4 from `O`; if $|O| \ge 2$ pick 2 from `O` and 2 from `E`; otherwise $|E| \ge 5$, so either an element outside `{1, 3, 6}` yields a valid 4-tuple, or $\ge 5$ elements lie in `{1, 3, 6}`, where every count split `(c_1, c_3, c_6)` with $c_1 + c_3 + c_6 \ge 5$ avoids all 3 forbidden triples.
3. **Induction & tail (`peelNice4Blocks`, `buildC62TailPlan`)**: Writing $4t = 4(t - 1) + 4$, peel $t - 1$ `FIRST` `Stage1Item.block4` items whose parity words are each `NiceChain`. The remaining 4 even branches and $2u + 1$ odd branches yield a `Stage1Item` tail plan with `Attainable` parity word via `Superdock62Certs` (`FIRST`, `LAST`, or the 330th-profile `SPECIAL_330_EVEN_E` split). Appending preserves `Attainable` (`NiceChain.append_att`), and `executeStage1Plan` + `lemma2_free_leaf_peeling` conclude.

*Scope boundary*: $E_A = 4t + 2$ and incomplete cases of Superdock Conjecture 6.2 (`starsB ≠ []`, $p_i > 0$ leaves at $L_2$, or $0$-child $L_1$-leaves counting toward the even-child quota; see `arXiv:1403.1564`, p. 80) are outside Q3.

## 2. Theorem B (`theorem_B1_d4_2223_zeroCentered`, `theorem_B2_d4_2223_zeroCentered`)

**Statement.** Two 8-parameter complete $D = 4$, branch-length multiset `(2, 2, 2, 3)` families (plus arbitrary $r \ge 0$ center leaves, with all $a_i \ge 1$ odd and all $b_i \ge 2$ even) have diameter 6 and admit 0-centered graceful labelings with zero lookup tables:

- **Subfamily B1 (`B1Params`)**: `([1, 2*vb1+2], [2*ua2+1, 2*vb2+2], [2*vb3+2, 2*vb4+2, ws9+2], [2*ua4+1, 2*ua5+1])`, $n_0 = 27 + 2(v_{b1} + u_{a2} + v_{b2} + v_{b3} + v_{b4} + u_{a4} + u_{a5}) + w_{s9}$. Star `2` bridges $n_0 - 1 \to 2 \to n_0 - 2$ leaving a single hole at $n_0 - 5$, discharged in 17 `TransferBag` steps (17 nested `IntervalCover.shrink` steps in Lean, with stars `n_0 - 4` and `n_0 - 6` each split as `1 + (size - 1)`).
- **Subfamily B2 (`B2Params`)**: `([2*vb1+2, ws9+1], [1, 2*ua2+1, 2*ua3+1], [2*ua4+1, 2*vb2+2], [2*vb3+2, 2*vb4+2])`, $n_0 = 26 + 2(v_{b1} + u_{a2} + u_{a3} + u_{a4} + v_{b2} + v_{b3} + v_{b4}) + w_{s9}$. Star `3` bridges $n_0 - 2 \to 3 \to n_0 - 1 \to 2$, discharged in 15 single-visit `TransferBag` steps (15 nested `IntervalCover.shrink` steps).

Both theorems include `BranchEquiv`-lifted corollaries (`theorem_B1_d4_2223_equiv_zeroCentered`, `theorem_B2_d4_2223_equiv_zeroCentered`) covering arbitrary branch and intra-branch star permutations, plus `lemma2_free_leaf_peeling` for $r \ge 0$.

## 3. Lean & Python Symbols

- **Lean (`GracefulDiam6`)**: `theorem_Q3_superdock_4t_zeroCentered`, `B1Params`, `B1Params.tree`, `theorem_B1_d4_2223_zeroCentered`, `theorem_B1_d4_2223_equiv_zeroCentered`, `B2Params`, `B2Params.tree`, `theorem_B2_d4_2223_zeroCentered`, `theorem_B2_d4_2223_equiv_zeroCentered`.
- **Python (`proofs/superdock62_ext.py`)**: `select(bs, r)`, `build(plan)`, `construct_graceful_labeling(edges)`, `solve_q3_edges(edges)`, `solve_d4_2223_edges(edges)`.
- **Audit (`audit/stress_superdock62_ext.py`)**: AST check, Lean banned-token scan, exhaustive `E_A = 8` (`1,320`) tail checks, `E_A = 12`/`16` & 191 pumped cert checks, B1/B2 corner sweeps (`384 + 384`), random unseen `n = 150..350`, `comp_008`/`c12_042` (plus generator-iterable branch check), permutation invariance, and order-independence.
