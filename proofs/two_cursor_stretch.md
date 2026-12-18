# Extended 4-Symbol Zero-Gap Two-Cursor Automaton (`T6`, `T6b`, `T7`, `T8`)

Formalized in [`lean/GracefulDiam6/TwoCursorStretchCerts.lean`](../lean/GracefulDiam6/TwoCursorStretchCerts.lean), [`lean/GracefulDiam6/TwoCursorStretch.lean`](../lean/GracefulDiam6/TwoCursorStretch.lean), and [`lean/GracefulDiam6/TwoCursorStretchWm.lean`](../lean/GracefulDiam6/TwoCursorStretchWm.lean) (Lean 4.36.0, zero Mathlib), implemented deterministically in [`proofs/two_cursor_stretch.py`](two_cursor_stretch.py) over [`certificates/two_cursor_stretch.txt.z`](../certificates/two_cursor_stretch.txt.z), and audited by [`audit/check_two_cursor_stretch.py`](../audit/check_two_cursor_stretch.py) and [`audit/stress_two_cursor_stretch.py`](../audit/stress_two_cursor_stretch.py).

## 1. 4-Symbol Alphabet & Certificate Format

Extending [`proofs/two_cursor.py`](two_cursor.py) (`T1`–`T5`), let $S_0$ be the 14 canonical frontier states (`cL, cR ∈ {0, 1}`, `cu, cv ∈ {-2, -1, 0}`, `max(cu, cv) = 0`, excluding `((1),(1),-1,0)` and its mirror), augmented by the mirror pair of entry states `((0),(0),-1,1)` (`sid = 14`) and `((0),(0),1,-1)` (`sid = 15`). Define the 4-symbol abstraction $\Sigma = \{0, 1, 2_e, 3_o\}$:

$$\text{sym}_4(x) = \begin{cases} x & x \in \{0, 1\}, \\ 2 & x \ge 2 \text{ even}, \\ 3 & x \ge 3 \text{ odd}. \end{cases}$$

A transition rule `(st, pL, pR) -> (nst, path)` with `(du, dv) = (|pL|, |pR|)` is valid if executing `path` on `(cL :: pL, cR :: pR)` from `(cu + 1, cv + 1)` zeroes `[0 .. du - 1]` and `[0 .. dv - 1]`, strictly decreases every consumed entry with symbol `≥ 2`, leaves `0` untouched, drains `1` completely, and reaches `nst ∈ S_0`.

`certificates/two_cursor_stretch.txt.z` (12,661 bytes zlib-compressed; 87,209 bytes plain ASCII) stores **2,438 canonical rules** modulo $L \leftrightarrow R$ symmetry:
- **1,531** exact minimal-width transitions `T` for `(du, dv) ∈ {0, 1, 2}² \ {(0, 0)}` (lossless compaction of all 5,561 canonical `2 × 2` rules).
- **704** irreducible transitions `T` for `(du, dv) ∈ {(1, 3), (3, 1), (2, 3), (3, 2)}` not reachable by chaining smaller rules (`247` containing `0`, `457` without `0`; `(0, 3)/(3, 0)` adds `0` irreducible rules). Total `T`: **2,235**.
- **203** irreducible endgames `E` on $\Sigma$ with no trailing zeros not 1-step reducible via `T` (`101` with `|pL| + |pR| ≤ 5`, plus `102` of shape `(3, 3)` on `{1, 2, 3}`).

Offline generation runs bounded BFS (`find_exact_minw` for `T`, `bfs_end` for `E`) over canonical states in $S_0 \cup \{((0),(0),-1,1)\}$, filters irreducible 3-wide transitions via BFS reachability over `T`, filters irreducible endgames in increasing `wL + wR` order, writes plain ASCII (`T sid pL pR nsid path` / `E sid pL pR path`), and compresses with `zlib.compress(..., level=9)`. Every rule is independently re-verified from first principles on load in `load_rules()` (and kernel-checked via `by decide` in `TwoCursorStretchCerts.lean`).

## 2. Main Theorems & Lean Symbols

- **Theorem `T7` (4-Symbol Soundness, Zero-Run Jump, & $L_2$-Leaf Integration):**
  - `stretchTransAll_valid` (2,235 rules), `stretchEndsAll_valid` (203 rules).
  - `step_of_checkStretchTrans`, `solvesState16_of_checkStretchEnd`, `twocursor_stretch_trans_cert_sound`, `twocursor_stretch_end_cert_sound`: lifts every verified 4-symbol rule via the Wiggle Lemma (`expandWiggles_sound`) to arbitrary `qL, qR : List Nat` matching `sym4`.
  - Zero-Run Jump macros: `zeroJumpL_sound` / `zeroJumpR_sound` (skipping $z$ zeros from `(0, 0, cu, 0)` with `q ≥ z - cu` via `(RL)^((q-(z-cu))/2) R^(z-cu)`), `zeroJumpCarry1L_sound` / `zeroJumpCarry1R_sound` (single-zero step at carry `1`), `zeroJumpBridgeL_sound` / `zeroJumpBridgeR_sound` (`DR`/`LU` carry-1 bridge), `trimTrailingZeros_sound`, and `skipLeadingZeroR_sound` / `skipLeadingZeroL_sound`.
  - `twocursor_stretch_L2_bridge`: interprets `0`-quota slots on deep arms as $L_2$-leaves (`BranchA.p`).

- **Theorem `T8` (Three New Zero-Gap $c = 0$ Stage-2 $k$-Cut Skeletons):**
  - `G8_all_odd_r1` (`g8_stage2_sound`, `g8_all_odd_r1_graceful`): even $D = 2p \ge 4$, all $d_i$ odd, at least four $d_i \ge 3$, $r \ge 1$ center leaf (reserved statically at $m - p$ outside $[a_2, b_2]$), finishing with wiggle-expanded `RUDRLURRLUUU` at entry `(-1, 1)`.
  - `G9_D4_2223` (`g9Stage2`, `g9_D4_2223_graceful`): $D = 4$, $d = [2, 2, 2, 3]$, $m = 13$, $L_1 = \{1, 11, 12, 13\}$, assignment `{2:11, 3:13, 4:11, 5:13, 6:1, 7:1, 8:12, 9:12, 10:12}`, $(g_0, k) = (6, 5)$, entry `(-1, 0)` (rotations `0..2` in Python).
  - `G10_D4_2222` (`g10Stage2`, `g10_D4_2222_graceful`): $D = 4$, $d = [2, 2, 2, 2]$, $m = 12$, $L_1 = \{1, 10, 11, 12\}$, assignment `{2:10, 3:12, 4:1, 5:10, 6:12, 7:11, 8:1, 9:11}`, $(g_0, k) = (7, 5)$, entry `(0, -2)` (rotations `0..3` in Python).

- **Theorem `T6` (Closed Strict-Alternating `{1, ≥ 2}` Automaton):**
  - `t6_eq_sound`: On $\mathcal{L}_{\text{alt}}$ (`IsAlt`), equal-advance moves `du = dv ∈ {1, 2}` close a **34 / 56** state set `t6AliveIds` using **82** distinct transition rules, containing 4/4 phases of `CleanR` (`sid = 1`), 4/4 phases of `CleanL` (`sid = 3`), and 2/4 phases of `Gap2R` (`sid = 0`, `qR[0] ≥ 2`), with **78/78** `(2, 2)` and **182/182** `(3, 3)` parity-valid endgames. Every parity-valid equal-length `(qL, qR) ∈ L_alt²` of length `≥ 2` starting in `t6AliveIds` terminates gracefully.
  - `t6_diff1_cleanR_sound`: For `|qR| = |qL| + 1`, `|qL| ≥ 6`, `CleanR` enters `t6AliveIds` at equal remaining length `≥ 2` for all 4/4 starting phases (`96/96` prefixes of length `(4, 5)`). (By symmetry, `CleanL` covers `|qL| = |qR| + 1, |qR| ≥ 6`.)

- **Theorem `T6b` (Closed-Form Proof of $W_m$ for All Even $m \ge 4$):**
  - `evenPair_R_parity` / `evenPair_L_parity`: For even $e_1, e_2 \ge 2$ with $e_1 \not\equiv e_2 \pmod 4$ and $i_L \equiv i_R \pmod 2$, `R + UD^(e2/2) + RL^((e1-2)/2) + R` (and its mirror) splits both arms' slot indices exactly `(e_1/2, e_1/2)` and `(e_2/2, e_2/2)` by parity and shifts `i_L - i_R` by `+2` (resp. `-2`).
  - `twocursor_stretch_Wm_graceful`: Using global-index parity `p_tgt = 0` (`2` on even index, `1` on odd index), `G2_RDRLURURLU` + alternating even-pair gadgets + terminal `RR` (Case A, $m = 4t + 2 \ge 10$, entry `(1, -1)`) or `RURLDR(4, 2, 2)` (Case B, $m = 4t \ge 8$, entry `(0, -2)`), and 10 kernel-verified prefix/loop/suffix words (plus DFA base cases $W_4, W_6$), every $W_{2k}$ ($k \ge 2$) is 0-centered graceful. In Python (`_try_wm_closed_form`), `expand_wiggles` further lifts every `2`-slot to arbitrary even $s \ge 2$ with arbitrary `2q` opposite-parity balanced-1 middle pairs, $r \ge 0$, and $k \in \{0, 1\}$ shallow star $B_{t_0}$.

## 3. Algorithmic Purity, Bounded Dispatch & Complexity

`proofs/two_cursor_stretch.py` has zero backtracking, zero recursion, zero `while` loops, zero randomness, and zero SAT/ILP imports:
- `solve_edges_dfa` / `select_dfa`: `T6b` closed form, then pure single-state greedy DFA with bounded 2-step survival lookahead.
- `solve_edges` / `select` / `select_core` / `construct_graceful_labeling`: DFA first, then bounded-skew 14-state layered forward transducer scan (`|i_R - i_L| ≤ 6`, `≤ 182` states/layer).
- `_zero_jump_moves` and `_zero_run_len(..., limit)` clamp every jump to `|ni_R - ni_L| ≤ max_skew` (Stage 3 is strictly $O(n)$).
- `_apply_entry_guard_and_parity` checks `≤ 8` bucket representatives `(side, idx & 1, q & 1)` per arm via an $O(1)$ mod-2 parity-delta formula ($O(M)$ swap search; $O(M \log M)$ with per-arm sorting), stopping at the first parity-valid swap without inspecting Stage 3.
- Bounded dispatch (deduplicated by `(tuple(qL), tuple(qR))` and reused across DFA/transducer): up to `2 × 26 = 52` raw assignments for complete trees (`2 × 4 × 26` on `G10`), and up to `4 × 62 = 248` raw assignments when $L_2$-leaves are present (`sum p_i > 0`).
- Complexity: `_assign_qbx_mode`, `_assign_global_alt`, and `_assign_global_1_align` are $O(M \log M)$ (complete trees and `T6b` run in $O(n + M \log M)$); `_assign_zero_align` (run only when `sum p_i > 0` or shallow stars are promoted) is $O(\sum d_i^2) \le O(n^2)$.

*(Note: `T6` and `T6b` are complete infinite-family theorems; `T7` is a soundness theorem over all $\Sigma^*$, not completeness over unbalanced tapes such as $1^k$ vs $2^k$.)*
