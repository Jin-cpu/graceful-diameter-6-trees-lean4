# Zero-Gap `c = 0` Two-Cursor Automaton Theorems (`T1`–`T5`)

Formalized in [`lean/GracefulDiam6/TwoCursorCerts.lean`](../lean/GracefulDiam6/TwoCursorCerts.lean),
[`lean/GracefulDiam6/TwoCursorWalk.lean`](../lean/GracefulDiam6/TwoCursorWalk.lean),
[`lean/GracefulDiam6/TwoCursorStage2.lean`](../lean/GracefulDiam6/TwoCursorStage2.lean), and
[`lean/GracefulDiam6/TwoCursor.lean`](../lean/GracefulDiam6/TwoCursor.lean), and implemented
deterministically in [`proofs/two_cursor.py`](two_cursor.py) (with independent certificate audit
in [`audit/check_two_cursor.py`](../audit/check_two_cursor.py)).

## Mathematical Overview

1. **Lemma 1 (Dual Two-Cursor Characterization)**: Filling a single contiguous vacant vertex
   interval $U = [A, B]$ and missing difference interval $M = [d_{\text{lo}}, d_{\text{hi}}]$
   while preserving contiguity of both is equivalent to a 4-move grid walk (`U`, `D`, `R`, `L`)
   with boundary cursors $h_L + d_{\text{lo}} = A$ and $A + \text{rem} + d_{\text{lo}} = h_R + 1$.
2. **Lemma 2 (Mod-2 Parity Invariant)**: Every move preserves
   $\sum_i q_L(i)(i - u_0) + \sum_j q_R(j)(j - v_0) - Q_L Q_R \pmod 2$.
3. **Lemma 3 (Wiggle Lemma)**: Splicing $(q - q_{\text{rep}})/2$ pairs of `UD` / `RL` on the
   first touch of each strictly-touched cell lifts every representative walk on
   $\{q_{\min}, q_{\min} + 1\}$ to arbitrary $q \ge q_{\min}$ of the same parity.
4. **Lemma 4 (Zero-Gap Stage-2 Skeleton & Automatic $k$-Cut)**: Starting from $K_{1,m}$ centered
   at $0$, Stage 2 (`odd_D` and even-$D$ gadgets `G1`, `G2`, `G3`, `G5`, `G6`, `G7`) finishes at
   an interior $k$-cut $(g_0, k)$ with 100% contiguous Stage-3 host intervals $[a_2, g_0 - 1]$
   and $[g_0, b_2]$ (including $2 s_{\text{sh}}$ core shallow stars).
5. **Theorems `T1`, `T1b`, `T2`, `T3`, `T4`, `T5`**: The 14-state ($S_0$, 7 canonical states up
   to $L \leftrightarrow R$ symmetry) + entry state $(-1, 1)$ automaton closes mixed-parity arms
   with $\min_w s(w) \ge 3$ (`T1`/`T1b`/`T3`) and $\min_w s(w) \ge 2$ (`T2`/`T4`), plus matched
   $(1, 1)^t$ outer prefixes (`T5`), arbitrary center leaves $r \ge 0$, and an optional odd
   reserved shallow star $B_{t_0}$ ($t_0 \ge 1$).
