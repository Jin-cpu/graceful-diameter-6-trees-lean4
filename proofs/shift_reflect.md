# Closed-Form Shift-Reflect Mod-2 & Corollaries E1–E5 (`ShiftReflectCore` / `ShiftReflect`)

Machine-checked in `lean/GracefulDiam6/ShiftReflectCore.lean` and `lean/GracefulDiam6/ShiftReflect.lean` (Lean 4.36.0, zero-Mathlib, zero `sorry`) and implemented in `proofs/shift_reflect.py`.

## 1. Shift-Reflect Partition Calculus (`SRPart`)

Given arm-size vectors $a = [a_0, \dots, a_{D_0 - 1}]$, $b = [b_0, \dots, b_{D_1 - 1}]$ with $M = \sum a + \sum b$ and integer shift $\delta \in \mathbb{N}$, a **Shift-Reflect partition** $\mathrm{SR}(a, b; \delta)$ partitions $\{1, \dots, M\}$ into slots $u^A_{p, j}$ ($0 \le p < D_0, 0 \le j < a_p$) and $u^B_{r, j}$ ($0 \le r < D_1, 0 \le j < b_r$) such that

$$\{M + 1 + \delta + p - u^A_{p, j}\} \;\sqcup\; \{r + u^B_{r, j}\} \;=\; \{1, \dots, M\}.$$

### Seven Elementary $O(1)$ Transitions (Zero Lookup Tables)
1. `rule_B0_2`: $\mathrm{SR}(a, b_0 :: bs; \delta) \to \mathrm{SR}(a, (b_0 + 2) :: bs; \delta)$ via $+1$ shift and $\{1, M'\} \subset B_0$.
2. `rule_A0_2`: $\mathrm{SR}(a_0 :: as, b; 0) \to \mathrm{SR}((a_0 + 2) :: as, b; 0)$ via $+1$ shift and $\{1, M'\} \subset A_0$.
3. `rule_B0_M`: $\mathrm{SR}(a, b_0 :: bs; \delta + 1) \to \mathrm{SR}(a, (b_0 + 1) :: bs; \delta)$ appending $M'$ to $B_0$.
4. `rule_B0_1`: $\mathrm{SR}(a, b_0 :: bs; \delta) \to \mathrm{SR}(a, (b_0 + 1) :: bs; \delta + 1)$ via $+1$ shift and $1 \in B_0$.
5. `rule_drop_a0`: $\mathrm{SR}(as, b; \delta + 1) \to \mathrm{SR}(0 :: as, b; \delta)$.
6. `rule_drop_b0_d0`: $\mathrm{SR}(a_0 :: as, bs; 0) \to \mathrm{SR}((a_0 + 1) :: as, 0 :: bs; 0)$ appending $M'$ to $A_0$.
7. `rule_drop_b0_d1`: $\mathrm{SR}(a_0 :: as, bs; 0) \to \mathrm{SR}((a_0 + 1) :: as, 1 :: bs; 1)$ via $+1$ shift, $1 \in B_0$, and $M' \in A_0$.

Combining these with outer-shell peeling (`shell_01`, `shell_10_d0`, `shell_qq_d0`, `shell_qq_d1`, `shell_qq1_d0`, `shell_qq1_d1`, `shell_q1q_d0`, `peel_even_d0`, `peel_even_d1`) yields closed-form partitions for:
- `sr_uniform11_part`: $[[1, 1]]^D$ for all $D \ge 2$ (even and odd),
- `peel_even_d0` and `sr_Ege1_branch1..4`: all pure-$s=1$ vectors with $E \ge 1$ (`#even >= 1`),
- `sr_E0_4t_base_part` and `sr_all_odd_D4t_part`: all all-odd pure-$s=1$ vectors with $D = 4t$ ($t \ge 1$),
- `sr_delta1_evenO`, `sr_delta1_oddO_E0`, `sr_delta1_oddO_evenE`, `sr_delta1_oddO_oddE`: $\delta = +1$ cores for odd shallow-star embedding at $a_0 = 0$,
- `sr_pinned_2k_part` ($\{1, 4k\} \subseteq B_0$) and `sr_odd_center_A0_part` ($\{\text{mid}, \text{mid} + 1\} \subseteq A_0$).

## 2. Mod-2 Embeddings & Corollaries E1–E5

- **Theorem SR-Even (`sr_even_shift_graceful`)**: For $|b| - |a| \in \{0, 1\}$ and $2h$ $L_2$-leaves on $b_0$, labels $c = 0$, $b_r = 2(M + h + r) + 1$, $a_p = 2(M + h + 1 + p)$, and $(w, z) = (2(u + h), 2(M + h - u) + 1)$ on $A_p$ / reversed on $B_r$, producing a 0-centered graceful labeling with $f(b_0) = 2(M + h) + 1$ and $\max f = n$ on an $L_1$-root.
- **Theorems SR-OddDeep & SR-OddShallow (`sr_odd_shift_graceful`, `sr_odd_shallow_graceful`)**: Dual odd-shift embeddings placing $2h + 1$ $L_2$-leaves on $a_0 \ge 1$ (at $\delta = 0$) or an odd shallow star $B_{2h + 1}$ at $a_0 = 0$ (at $\delta = 1$) while preserving $f(c) = 0$.
- **Headline Theorems**: `uniform11_graceful`, `pure_s1_even_graceful`, `pure_s1_Ege1_b1_graceful`..`pure_s1_Ege1_b4_graceful`, `pure_s1_D4t_graceful`.
- **Corollary E1 (`sr_e1_b0_isKCut`, `sr_e1_b0_kcut_graceful`)**: $(g = 1, k = 2M + 1)$ is an exact interior $k$-cut anchored at $b_0 = 2M + 1$, attaching arbitrary $p_0 \ge 0$ $L_2$-leaves while preserving $f(c) = 0$ and $\max f$.
- **Corollary E2 (`sr_e2_wrap_starB`, `sr_e2_wrap_caterpillar`, `sr_e2_max_arm_leaves`, `sr_e2_max_arm_lift_even`, `sr_e2_max_arm_lift_odd`, `sr_mix_evenD_graceful`)**: Free center leaves $r \ge 0$, shallow/caterpillar $\alpha$-wrapping onto $c = 0$, arbitrary $L_2$-leaf attachment at the maximum-label arm, and `EndpointLift` attachment at $r = 0$ of $p$ $L_2$-leaves plus one arbitrary star $[s_{\text{extra}}]$ onto the maximum-label arm (covering `F_mix_evenD`: $T(0; [1, 1, s_{\text{extra}}], [1, 1]^{2t - 2}, [1]^k)$ for all $t \ge 2, k \ge 1, s_{\text{extra}} \ge 1$, via the closed-form partition `sr_evenD_part`).
- **Corollary E3 (`sr_e3_transfer_graceful`, `sr_e3_family_graceful`)**: $(1, 1) \to (2, 0)$ Type-1 leaf transfer whenever $u_1 + 3 u_2 = 2M + 3$ on $A_0$, proving the infinite closed-form family $[[2, 1^{c_0 - 1}, 0^{2h + 2}]] + [\text{even}]^{2k - 1}$.
- **Corollary E4 (`sr_e4_twin_pump_graceful`, `sr_e4_family_graceful`)**: Even-cut $t = 2(M + h)$ twin-star pumping $[1, 1] \to [1 + q, 1 + q]$ whenever $\{1, M\} \subseteq B_0$, proving $[[1 + q, 1 + q, 0^{2h}]] + [[1, 1]]^{2k - 1}$ ($k \ge 2$).
- **Corollary E5 (`sr_e5_uniform_isKCut`, `sr_e5_uniform_kcut_graceful`)**: Exact interior $(6q, 4q - 1)$-cut anchored at $L_2$-star $2q + 1$ on $[[1, 1]]^{2q}$ ($q \ge 2$), proving $[[1 + t, 1]] + [[1, 1]]^{2q - 1}$ with $f(c) = 0$.
