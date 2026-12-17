# Universal Diameter-$\le 4$ Zero-at-Any-Star and Multi-Arm Doubled-Forest Superposition (`DoubledForest`)

This document specifies the constructive theorems formalized in
`lean/GracefulDiam6/DoubledForest.lean` and executed in `proofs/doubled_forest.py`.

## 1. Universal Diameter-$\le 4$ Graceful & Zero-at-Any-Star Theorems

Represent any rooted tree of height $\le 2$ (diameter $\le 4$) as
$C = \mathrm{mkDiam4Tree}(r, [t_0, \dots, t_{k-1}])$ (`branchesA = []`, $r \ge 0$, $t_j \ge 1$,
$m_C = r + k + \sum_{j=0}^{k-1} t_j$).

1. **Odd-Degree Simultaneous Endpoint Lemma (`diam4_odd_sorted`).**
   When $k \ge 1$, $(r + k) \equiv 1 \pmod 2$, and `stars` is ordered odd-prefix before
   even-suffix, `BagState.initStar` followed by `Stage2.stage2Right` on
   `altChainR m_C 1 m_C (r + k)` yields a graceful labeling $g$ of $C$ satisfying
   **both** $g(\mathrm{center}) = 0$ and $g(\mathrm{bRoot}_0) = m_C$.
2. **Center at $0$ or $m_C$ (`diam4_zero_center`, `diam4_max_center`).**
   Whenever $(r + k) \equiv 1 \pmod 2$ or $r \ge 1$, $C$ admits a graceful labeling with
   $g(\mathrm{center}) = 0$ (and by complementation, $g(\mathrm{center}) = m_C$).
3. **Unconditional Zero/Max at Any Star (`diam4_zero_bRoot`, `diam4_max_bRoot`).**
   For **every** $r \ge 0$, **every** nonempty list $[t_0, \dots, t_{k-1}]$ ($t_j \ge 1$), and
   **every** star index $j \in \{0, \dots, k - 1\}$ (with zero parity hypotheses):
   - If $(r + k)$ is odd: replace $t_j$ by $1$ (odd), place star $j$ first in `diam4_odd_sorted`
     so it receives label $m'_C$, complement to $0$, and attach $t_j - 1$ leaves via
     `KCutClosure.extAtBRootHead`.
   - If $(r + k)$ is even: $(r + (k - 1))$ is odd, so deleting star $j$ leaves a base tree with
     $\mathrm{center}$ at $m''_C$; `extAtCenter` attaches a center leaf at $0$, and
     `extAtL1Leaf` promotes that leaf to $\mathrm{bRoot}_j$ at $0$.
4. **Zhao's Theorem (`diam4_graceful`).** Every tree of diameter $\le 4$ is graceful.

## 2. Master Multi-Arm Doubled-Forest Superposition (`doubled_forest_graceful`)

Let $T$ be a `RootedH3Tree` on $n$ edges, $e = \lfloor n / 2 \rfloor + 1$,
$o = \lceil n / 2 \rceil$, and let $(G_C, g)$ be a graceful contree on $e - 1 = \lfloor n / 2 \rfloor$
edges ($g : V_C \to \{0, \dots, e - 1\}$). Suppose $f : V(T) \to \{0, \dots, n\}$ satisfies:

1. **Vertex parity partition (`hit_of_parity_hits`):**
   $\{2x : 0 \le x < e\} \cup \{2k + 1 : 0 \le k < o\} \subseteq f(V(T))$.
2. **Same-parity contree realization (`ArmEdgeEmbed`):** every contree edge $\{u_c, v_c\} \in E(G_C)$
   with $x_u = g(u_c) < g(v_c) = x_v$ is realized by a parent edge $\{v, \mathrm{par}(v)\}$ of $T$
   via one of:
   - **Even doubled arm (`evenArm`):** $\{2x_u, 2x_v\}$, weight $2(x_v - x_u)$;
   - **Odd reflected arm (`reflArm`):** $\{c_s - 2x_u, c_s - 2x_v\}$ ($c_s$ odd), weight $2(x_v - x_u)$;
   - **Odd translated arm (`shiftArm`):** $\{2(x_u + t) + 1, 2(x_v + t) + 1\}$, weight $2(x_v - x_u)$.
3. **Cross-parity odd-difference completion (`weight_of_parity_hits`):**
   every odd difference $2w + 1$ ($0 \le w < o$) appears among $\{|f(v) - f(\mathrm{par}(v))|\}$.

Then $f$ is a graceful labeling of $T$.

## 3. Closed-Form Contree, Peel-Corona, and Sparse Diameter-6 Corollaries

- **Broersma-Hoede & Generalized Burzio-Ferrarese (`bh_odd_contree_graceful`, `bh_even_contree_graceful`):**
  The diagonal pairing $2x \leftrightarrow (2o - 1) - 2x$ ($0 \le x < o$) hits every odd weight
  $2w + 1$ (`bh_diag_odd_hit`). For $n = 2m_C + 1$ (`coronaDiam4_graceful`), every vertex of $C$
  carries one pendant leaf. For $n = 2m_C$, placing the single unmatched vertex $c_{\mathrm{top}}$
  at $g(c_{\mathrm{top}}) = m_C$ via `diam4_max_center` (`nearCoronaCenter_graceful`) or
  unconditionally via `diam4_max_bRoot` (`nearCoronaBRoot_graceful`) yields three infinite sparse
  diameter-6 families with zero odd-completion search.
- **Two-End Peeling + Shifted Corona (`PeelCorona`, `peel_corona_sound`, `peel_corona_graceful`):**
  Boundary peels $(2L, 2R + 1)$ and $(2(R + 1), 2L + 1)$ both realize top odd weight $2(R - L) + 1$
  and reduce $[L, R]$ to $[L, R - 1]$ or $[L + 1, R]$, terminating in an unconditional $[L, R]$
  (`corona_shift0_odd_hit`) or $[L + 1, R + 1]$ (`corona_shift1_odd_hit`) shifted corona.
