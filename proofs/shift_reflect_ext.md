# Shift-Reflect Extensions: Theorems S3, S5.1, and Lemma S2.1 (`ShiftReflectExt`)

Machine-checked in `lean/GracefulDiam6/ShiftReflectExt.lean` (Lean 4.36.0, zero-Mathlib, zero lookup tables) on top of `GracefulDiam6.ShiftReflectCore`, `ShiftReflect`, `KCutClosure`, and `EndpointLift`, and implemented in `proofs/shift_reflect_ext.py`.

## 1. Theorem S3: All-Odd $E = 0$, $D = 4t + 2$, $r \ge 2$ (`δ = 1` Mod-2 Embedding)

Given equal-length all-odd arm vectors $a = [2k^A_0 + 1, \dots, 2k^A_{2t} + 1]$ and $b = [2k^B_0 + 1, \dots, 2k^B_{2t} + 1]$ ($D = 4t + 2 \ge 2$, $M = \sum a + \sum b$), iterating `macro_odd_odd_d1` (`iter_odd_odd_d1` from `ShiftReflectCore`) $2t + 1$ times from `srPart_all_zero [] [] 1` yields `sr_all_odd_delta1_part : SRPart a b 1` in **any** ordering, in strict $O(M)$ time.

### Embedding (`sr_delta1_shift_graceful`)

Place the center at $c = 0$, $b_r = 2(M + r) + 1$ ($0 \le r \le 2t$), and $a_p = 2(M + 2 + p)$ ($0 \le p \le 2t$), joined to $0$. For $u \in B_r$, attach $w_u = 2(M - u) + 1$ to $b_r$ and $z_u = 2u$ to $w_u$; for $u \in A_p$, attach $w_u = 2u$ to $a_p$ and $z_u = 2(M - u) + 1$ to $w_u$. Inside $\{2M + 1, \dots, 2M + D + 2\}$, the roots $\{b_r\}$ cover all odds up to $2M + D - 1$ and $\{a_p\}$ cover all evens from $2M + 4$ to $2M + D + 2$, leaving exactly two unoccupied top labels:

$$\{2M + 2,\; 2M + D + 1\}.$$

Attaching both to $c = 0$ as two gap center leaves fills all vertex labels $\{0, \dots, 2M + D + 2\}$ and all edge differences $\{1, \dots, 2M + D + 2\}$ bijectively. Because every child of $c = 0$ occupies $\{2M + 1, \dots, 2M + D + 2\}$, $(g = 1, k = 2M + 1)$ is an exact interior `IsKCut` anchored at $b_0 = 2M + 1$.

### Lean-4-Proved Symbols

| Symbol | Statement |
|---|---|
| `sr_all_odd_delta1_part` | Explicit `SRPart` at $\delta = 1$ for arbitrary equal-length all-odd lists. |
| `sr_delta1_shift_graceful` | 0-centered graceful labeling on `srDelta1CoreTree a b0 bs` (2 gap center leaves) with $f(b_0) = 2M + 1$ and `IsKCut T f 1 (2 * M + 1)`. |
| `sr_S3_all_odd_D4t2_p0_graceful` | All-odd $D = 4t + 2$ ($t \ge 0$), arbitrary $p_0 \ge 0$ $L_2$-leaves on $b_0$, arbitrary $r \ge 2$ center leaves $\implies$ `HasDiameter6 ∧ HasZeroCenteredGraceful`. |
| `sr_S3_all_odd_D4t2_graceful` | Specializes `p_0 = 0` directly onto canonical `srEvenDiam6 a b0 bs 0 r hD`. |
| `sr_S3_all_odd_D4t2_wrap_starB` | Wraps an arbitrary shallow star $B_{t_{\text{sh}}}$ ($t_{\text{sh}} \ge 1$) onto $c = 0$ (`r >= 2`). |
| `sr_S3_all_odd_D4t2_wrap_cat` | Wraps an arbitrary single-star caterpillar branch $(\ell, [s])$ ($s \ge 1$) onto $c = 0$ (`r >= 2`). |

### Python Routes (`proofs/shift_reflect_ext.py`)

Exposes `select(bs, r)`, `select_core(tk)`, `clear_cache()`, `build(plan)`, and `construct_graceful_labeling(edges)`:
- `s3_odd_d4t2`, `s3_odd_d4t2_p1`, `*_wrap_starB`, `*_wrap_cat`: direct counterparts of the Lean-proved Theorem S3 results above.
- `s3_odd_d4t2_p2`, `s3_odd_d4t2_lift`: Python-deterministic endpoint compositions at $r = 2, k = 0$ pinning a second arm at $a_{2t} = n$ (the unique maximum label, preserved by the $(1, 2M + 1)$-cut) and applying `attach_leaves_at_m` / `lift_at_max_edges` from `KCutClosure` / `EndpointLift`.

## 2. Theorem S5.1: Mod-2 Parity Wall at $\delta = 0$ (`sr_S5_parity_wall`)

Summing the defining bijection of `SRPart a b 0` over $\{1, \dots, M\}$ yields

$$2 \sum_{p, u \in A_p} u \;=\; (M + 1) \sum_p a_p + \sum_p p a_p + \sum_r r b_r.$$

When $|a| = |b| = 2t + 1$ is odd and all entries of $a, b$ are odd: $\sum_p p a_p \equiv \sum_r r b_r \pmod 2$, $\sum a$ and $\sum b$ are both odd, so $M$ is even and $(M + 1)\sum a \equiv 1 \pmod 2$, contradicting $2 \sum u \equiv 0 \pmod 2$. `sr_S5_parity_wall` proves `¬ Nonempty (SRPart a b 0)` directly, explaining why the $\delta = 1$ shift (and 2 gap center leaves) in Theorem S3 is forced.

## 3. Lemma S2.1: Simultaneous Adjacent-Cut Lemma (`sr_S2_adjacent_cut_graceful`)

Given a graceful `RootedH3Tree` $(T_0, f_0)$ admitting two adjacent interior $k$-cuts $(g, k)$ and $(g + 1, k + 1)$ ($1 \le g$, $2 \le k$) with anchors $f_0(\text{anc}_1) = g + k - 1$ and $f_0(\text{anc}_2) = g + k + 1$, define for any $q \in \mathbb{N}$:

$$\mathrm{shiftTwin}_{g, q}(x) = \begin{cases} x & x < g, \\ g + 2q & x = g, \\ x + 4q & x > g. \end{cases}$$

Attaching $\{g + 2j,\, g + 2q + 1 + 2j : 0 \le j < q\}$ to $\text{anc}_1$ and $\{g + 1 + 2j,\, g + 2q + 2 + 2j : 0 \le j < q\}$ to $\text{anc}_2$ yields a graceful labeling sending the unique difference-$k$ edge $(g - k, g)$ to difference $k + 2q$, preserving all differences $< k$, shifting all differences $\ge k + 1$ by $+4q$, and covering the remaining $4q$ differences $\{k, \dots, k + 4q\} \setminus \{k + 2q\}$, while preserving $0$ and mapping $m_0 \mapsto m_0 + 4q$. Exposed in Python as `apply_twin_adjacent_cut(edges, g, k, q)`.
