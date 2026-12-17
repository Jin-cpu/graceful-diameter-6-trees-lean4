# Universal Endpoint, Interior $k$-Cut, and Two-Anchor Closures (`KCutClosure`)

This document specifies the deterministic closure operators formalized in
`lean/GracefulDiam6/KCutClosure.lean` and executed in `proofs/kcut_closure.py`.

## 1. Unified $(g, k)$-Cut Batch-Leaf Insertion

Let $T_0$ be a diameter-6 tree with $m_0 = |E(T_0)|$ and graceful labeling
$f_0 : V(T_0) \to \{0, \dots, m_0\}$. For $0 \le g \le m_0 + 1$ and $1 \le k \le m_0 + 1$,
we say $(g, k)$ is a **$k$-cut** (`IsKCut T₀ f₀ g k`) if for every edge $\{u, v\} \in E(T_0)$
with $f_0(u) < f_0(v)$,
$$
  f_0(u) < g \le f_0(v) \iff k \le f_0(v) - f_0(u).
$$
Equivalently, for $1 \le g \le m_0$, the crossing edge-difference set equals the contiguous
suffix $\{k, k + 1, \dots, m_0\}$.

**Master Theorem (`LeafBatchExt.kCut_graceful`).** Suppose $T_1$ is obtained from $T_0$
by attaching $t \ge 1$ pendant leaves to an anchor vertex $u^* \in V(T_0)$ satisfying either
$f_0(u^*) + k = g$ or $g \le f_0(u^*) = g + k - 1$. Define $f_1 : V(T_1) \to \{0, \dots, m_0 + t\}$
by shifting old labels $\ge g$ upward by $t$ (`shiftAt g t`) and assigning $\{g, \dots, g + t - 1\}$
to the $t$ new leaves. Then:
1. Non-crossing edges retain differences $\{1, \dots, k - 1\}$;
2. Crossing edges shift differences to $\{k + t, \dots, m_0 + t\}$;
3. The $t$ new leaves cover $\{k, \dots, k + t - 1\}$, so $f_1$ is graceful on $T_1$.

Specializations:
- **Interior $k$-cut (`1 <= g <= m_0`, `LeafBatchExt.kCut_preserves_ends`)**:
  preserves both extreme vertex labels $0 \mapsto 0$ and $m_0 \mapsto m_0 + t$.
- **Top cut $(m_0 + 1, m_0 + 1)$ (`isKCut_top`)** and **Bottom cut $(0, m_0 + 1)$ (`isKCut_bot`)**:
  hold unconditionally on every graceful labeling, proving universal endpoint batch-leaf
  attachment (`LeafBatchExt.endpoint_graceful`) at any vertex labeled $0$ or $m_0$
  across all 7 distance-$\le 2$ `RootedH3Tree` sites (`extAtCenter`, `extAtL1Leaf`,
  `extAtBRootHead`, `extAtBLeaf`, `extAtARootHead`, `extAtAL2Leaf`, `extAtAL2StarHead`).

## 2. Endpoint Star-Lift and Endpoint $\alpha$-Wrapping

By complementing $f_0 \mapsto m_0 - f_0$ when the anchor has label $0$ (or $m_0$):
- **Endpoint star-lift** attaches $p$ $L_2$-leaves and one star $S_{s+1}$ to an extremally
  labeled `.aRoot` (`EndpointLift.attach_star_at_endpoint`), `.bRoot`
  (`lift_star_bRoot_end`), or `.l1Leaf` (`lift_star_l1Leaf_end`).
- **Endpoint $\alpha$-wrapping** wraps a caterpillar height-3 branch $(\ell, [s])$ or shallow
  star $B_t$ plus $r$ center leaves onto any $0$- or $m_0$-labeled `.center`
  (`alphaWrap_caterpillar_at_endpoint`, `alphaWrap_starB_at_endpoint`).

## 3. Two-Anchor Composition Theorems

Because every interior $k$-cut ($1 \le g \le m_0$) leaves labels $0$ and $m_0 + t_1$ fixed on
their embedded vertices, an interior $k$-cut composes directly with any endpoint operator on a
second anchor:
- `kCut_then_endpoint_graceful` (`kcut_then_endpoint`),
- `kCut_then_endpointLift_graceful`, `kCut_then_liftBRoot_graceful`, and
  `kCut_then_liftL1Leaf_graceful` (`kcut_then_lift`),
- `kCut_then_alphaWrap_caterpillar` and `kCut_then_alphaWrap_starB` (`kcut_then_alphawrap`),
- `atZero_then_kCut_graceful` and `atMax_then_kCut_graceful`
  (`endpoint_then_kcut`).
