# AlphaGlue: Alpha-Inversion Center-Gluing for Diameter-6 Trees

This note summarizes the mathematical proofs, Lean 4 formalization, and deterministic Python implementation of `AlphaGlue` (`lean/GracefulDiam6/AlphaGlue.lean`, `proofs/alpha_glue.py`, `audit/stress_alpha_glue.py`).

## 1. Notation

A rooted height-$\le 3$ tree $T = (c; A_1, \dots, A_m; B_1, \dots, B_k; \ell_1, \dots, \ell_r)$ has center $c$ at depth $0$, deep branches $A_i = (p_i, (s_{i,1}, \dots, s_{i,d_i}))$ with $p_i \ge 0$ depth-2 leaves and $d_i \ge 1$ depth-2 stars of sizes $s_{i,j} \ge 1$, shallow stars $B_j$ of size $t_j \ge 1$, and $r \ge 0$ direct center leaves. In branch-tuple notation, $A_i$ is written as sorted $(s_{i,1} \ge \dots \ge s_{i,d_i}, 0^{p_i})$ and $B_j$ as $(0^{t_j})$. When $m \ge 2$, $T$ has exact diameter $6$.

A **threshold $\alpha$-labeling** (`IsThresholdAlpha T f lam`) of $T$ is a graceful labeling $f : V(T) \to \{0, \dots, n\}$ such that every even-depth vertex satisfies $f(v) \le \lambda$, every odd-depth vertex satisfies $f(v) > \lambda$, and $f(c) = \lambda$ (where $\lambda = |L_2|$ when $r = 0$). A **$0$-centered $\alpha$-labeling** (`IsZeroAlpha T f lam`) has the same partition with $f(c) = 0$.

---

## 2. Lean-4-Proved Theorems (`lean/GracefulDiam6/AlphaGlue.lean`)

Zero Mathlib, zero `sorry`/`admit`/`native_decide`/`unsafe`/`partial`/`axiom`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Lean symbol | Statement |
|---|---|
| `rosaInvert_isThresholdAlpha`, `rosaInvert_isZeroAlpha` | Rosa's involution $g(v) = \lambda - f(v)$ (even depth) and $g(v) = n + \lambda + 1 - f(v)$ (odd depth) preserves vertex coverage on $[0, n]$ and reverses every edge weight $d \mapsto n + 1 - d$, mapping $f(c) = 0 \leftrightarrow g(c) = \lambda$ (for $\lambda \le n$). |
| `alphaGlue_center_graceful` | Given `IsThresholdAlpha T1 f1 lam`, any `HasZeroCenteredGraceful` core $T_0$ (`f0 .center = 0`), and any $r \ge 0$, `glueAtCenter T1 (addCenterLeaves T0 r)` admits a graceful labeling with $F(c) = \lambda$. Setting $n_0' = |E(T_0)| + r$: even-depth $T_1$ stays $f_1(v) \in [0, \lambda]$; $T_0$ (plus $r$ center leaves) shifts by $+\lambda$ into $[\lambda, \lambda + n_0']$ covering diffs $[1, n_0']$; odd-depth $T_1$ shifts by $+n_0'$ into $[\lambda + n_0' + 1, n_1 + n_0']$, increasing every $T_1$ edge diff by $n_0'$ to cover $[n_0' + 1, n_1 + n_0']$. *(A dual high-side formulation also appears in `proofs/alpha_rows.md` §4.)* |
| `inflateHead_isThresholdAlpha` | If the head $L_1$ hub `.aRoot 0` of `prepend b T` carries the maximum label $n_1$ in a threshold $\alpha$-labeling $(f, \lambda)$, shifting all old labels by $+q$ and attaching $q \ge 0$ new $L_2$-leaves labeled $0, \dots, q-1$ to `.aRoot 0` yields a threshold $\alpha$-labeling of `prepend (inflateBranch b q) T` with threshold $\lambda + q$ (old diffs $[1, n_1]$ unchanged; new diffs $(n_1 + q) - j$ cover $[n_1 + 1, n_1 + q]$). |
| `capSpec_isThresholdAlpha` | Generic soundness of the decidable finite checker `CapSpec.check` (verifying bipartite bounds, edge count, and full coverage of $[0, n]$ for both labels and edge weights). |
| `u2Cap_isThresholdAlpha`, `u2_3Cap_isThresholdAlpha`, `vCap_isThresholdAlpha`, `vCapEq4_isThresholdAlpha` | Kernel `decide` verification (zero `native_decide`) of the 4 constant-size threshold $\alpha$-caps below. |
| `u2CapInfl_isThresholdAlpha`, `u2_3CapInfl_isThresholdAlpha`, `vCapEq4Infl_isThresholdAlpha` | Arbitrary $+q$ `L2`-leaf inflation on the max-hub arm `[1, 1, 0^2] -> [1, 1, 0^{2+q}]` for `u2Cap` ($a = 24$), `u2_3Cap` ($a = 13$), and `vCapEq4` ($a = 16$). |
| `alphaGlue_shiftReflect_cap_graceful` | Gluing any threshold $\alpha$-cap onto any `ShiftReflect` `SRPart a (b0 :: bs) 0` core (via `sr_even_shift_graceful`, arbitrary $h, r \ge 0$) produces a graceful diameter-6 tree with $F(c) = \lambda$. |
| `staircaseCore_zeroCentered`, `staircaseCore_arms_mem`, `staircaseCore_arms_count` | For every integer $m \ge 4$ (even and odd), `descEvenSplit (2*(m-1)) (m-2)` satisfies `InterleavedEven` over the exact $m - 2$ even lengths $\{4, 6, \dots, 2(m-1)\}$, so `peel_even_d0` yields a $0$-centered graceful labeling of $T_0(m) = ([1]^4, [1]^6, \dots, [1]^{2m-2})$. |
| `alphaGlue_Vm_graceful` | For **every** integer $m \ge 4$ (even and odd) and every $r \ge 0$, $V_m + r$ center leaves (`vmDiam6 m r`) has exact diameter $6$ and admits a graceful labeling ($F(c) = 10$). |
| `alphaGlue_U2m_graceful` | For **every** integer $m \ge 4$ (even and odd, including $U_{2,4}$ and all odd $U_{2,m}$ at $r = 0$) and all $q, r \ge 0$, $U_{2,m}(q) + r$ center leaves (`u2mDiam6 m q r`) has exact diameter $6$ and admits a graceful labeling ($F(c) = 14 + q$). |
| `alphaGlue_U2_3cap_graceful`, `alphaGlue_VcapEq4_graceful` | Generalized `+q` gluing of `u2_3CapInfl q` (for cores with $\ge 1$ deep arm) and `vCapEq4Infl q` onto any $0$-centered graceful core $T_0$ plus $r \ge 0$ center leaves. |

### The Four Constant-Size Threshold $\alpha$-Caps

| Name | Profiles | $n_1$ | $\lambda = |L_2|$ | Diam | Max hub ($+q$ inflatable) |
|---|---|---:|---:|---:|---|
| `u2Cap` (`U2_cap`) | `([1^2, 0^2], [1^4, 0^2]; [0^2], [0^2])` | 24 | 14 | 6 | `[1^2, 0^2]` at `24` |
| `u2_3Cap` (`U2_3cap`) | `([1^2, 0^2]; [0^2], [0^2])` | 13 | 8 | 5 | `[1^2, 0^2]` at `13` |
| `vCap` (`V_cap`) | `([1^4, 0^2], [1^2, 0^2])` | 18 | 10 | 6 | None (`L1 = {17, 11}`) |
| `vCapEq4` (`V_cap_eq4`) | `([1^2, 0^2], [1^4])` | 16 | 8 | 6 | `[1^2, 0^2]` at `16` |

All four entries in `proofs/alpha_glue.py` (`_FIXED_CAPS`, ordered by descending arm count) are also self-verified from first principles on module import via `_verify_fixed_caps()` (raising `ValueError`, active even under `python -O`).

---

## 3. Paper-Proved Parametric Caps in `proofs/alpha_glue.py` (Not Yet Formalized in Lean)

These four deterministic, zero-search families are built from exact closed-form $z = w + d$ additive bijections between contiguous difference and label intervals:
- **Odd window** ($L = 2q + 1$): $W = [K - q, K + q]$ maps $[u, u + 2q] \to [u + K, u + K + 2q]$.
- **Even punctured window** ($L = 2q$): $W = [K - q, K + q] \setminus \{K\}$ maps $[u, u + 2q - 1] \to [u + K, u + K + 2q - 1]$.
- **Reversed diagonal** (length $L$): $d_i = u + i, z_i = v - i$ uses $W = \{v - u - 2i\}$.
- **Balanced $(a, b)$-block** ($a, b \ge 1$): $b$ copies of $K - a$ plus $a$ copies of $K + b$ map $[u, u + a + b - 1] \to [u + K, u + K + a + b - 1]$.
- **Zero-shift atom tiler** (`_tile_zero_shift`): greedily strips odd/even-punctured windows, centered reversed diagonals ($L \ge 3$), balanced $(a, b)$-blocks, nested $\{K - a, K + a\}$ wrapping $(a - 1)$ copies of $K$, $\{K - 3, K - 1, K + 1, K + 3\}$, asymmetric 3-cycles wrapping $(a + b - 2)$ copies of $K$, and remaining $\{K\}$ copies. Sound (returns `True` iff all counts hit zero), zero backtracking.

The four parametric families are:
1. **`Cap22` (`cap_22`)**: Two length-2 arms across two closed-form threshold $\alpha$-skeletons ($f(c) = 4, a_1 = 5, a_2 = n - t$). Over all $1{,}035$ unordered pairs in $1 \le a, b, c, d \le 9$, solves $1{,}025/1{,}035$; the remaining $10$ admit no $f(c) = 4$ threshold $\alpha$-labeling (checked by separate exploratory probe).
2. **`NearTwin` / `MirrorPyramidCap` (`cap_near_twin`)**: Two length-$k$ arms ($k \ge 2$) sharing $k - 1$ star counts. Mode (a) is unconditional whenever all star counts are $\ge 1$ (two reversed diagonals + horizontal symmetric-pyramid slicing); Mode (b) allows outer `0` ($L_2$-leaf) entries under a monotonicity condition.
3. **`CapLK` (`cap_lk`)**: General 2-arm $(k, l)$ contiguous-split $0$-centered $\alpha$-cap inverted to threshold $f(c) = k + l$, using canonical deterministic orderings (`_canon_orders`: desc, asc, pyramid, valley, alternating hi/lo, reversals, cyclic shifts — zero `itertools.permutations`), 7 exact $D_{\mathrm{bot}}$ tiles, and `_tile_zero_shift`, plus optional trailing-zero stripping with `t = 0` (`prefer_t0`) followed by `+q` inflation. Sound, not complete.
4. **`Split1v2` (`cap_split_1_vs_2_gen`)**: General 3-arm $(l \text{ vs } k_1 + k_2, k_1 \ge 2)$ contiguous-split $\alpha$-cap with deterministic single-hole cancellation $w^* = t_2 + 2 - k_1$ pairing $d^* = t + k_1 + 1$ with $z^* = m + 2$, a fast near-mirror branch for $k_1 = 2, l = k \ge 3$, and bounded canonical orders for balanced triples ($l_{\max} - (l_{\min} + l_{\mathrm{mid}}) \le 4$). Sound, not complete.

---

## 4. Python Integration, Fast-Path Core Solver, and Scope

- **Entry points**: `select(bs, r)` (cached, returning `(route_tag, n, center_label, labeled_edges)`), `build(plan)` (returning `(adj, center_label)`), `construct_graceful_labeling(edges)` (raising `ValueError` outside scope), `construct_alpha_glue_labeling(edges, *, allow_fixed_caps=True, allow_v6_core=True)` (returning `None` outside scope), and `solve_tree(r, branches)` (center = vertex `0`, matching `audit.adversarial_generator.build_diameter6_edges` ordering).
- **Soundness**: Every returned plan is checked by `_verify_plan` (`{1, ..., n}` difference bijection and exact `kcut_closure.adj_to_canon_d6_center` canonical-key and center-label match).
- **Zero-recursion & fast-path core guard**: When peeling $2$–$4$ arms leaves a strictly smaller core $T_0$ ($r = 0$), `_solve_core_zero_centered` tries our own 2/3-arm $\alpha$-caps first (pure `Alpha U Alpha`), then queries `shift_reflect`, `construct_labeling`, `extended_labeling._select`, `superdock62`, `skip_tape`, `kcut_closure`, and `kcut_closure.select_over_shift_reflect` directly. It never calls `alpha_glue`, `extended_labeling._select_with_skiptape`, `doubled_forest`, or `two_cursor` (`0` calls across the full benchmark).
- **Out of scope**: $T_m$ (already in `shift_reflect`), $W_m$ for $m \ge 6$ (covered by `two_cursor_stretch`), and $U_{3,m}$ (`e2_wrap_starB` leaves $f(c) = n_0 - 2 \notin \{0, n_0\}$).
