# New Infinite Graceful Families of Diameter-6 Trees via Reflection-Transfer Automata, Even-Pair Gadgets, Mirror-Split Labelings, and Boundary $\alpha$-Wrapping

## Abstract

The Graceful Tree Conjecture for trees of diameter $6$ remains open in general. Published structural theorems (Superdock 2014/2015, Mishra–Panda–Dash 2014–2017, Morgan 2008, Younso 2026) leave four explicit residual gaps: (1) even-degree centers, (2) even child counts at layer $L_1$, (3) mixed depths (height-$2$ stars, center leaves, and sibling $L_2$-leaves) coexisting with even-child $L_2$-stars, and (4) general diameter-$6$ lobsters ($m=2$), alongside infinite families provably admitting no $\alpha$-labeling.

In this paper we establish two main constructive theorem suites (**Theorems 1A–1C** and **Theorems 2A–2D**) that strictly advance the published diameter-$6$ frontier across all four open gaps and resolve an infinite family of provably non-$\alpha$ diameter-$6$ trees:

1. **Theorem 1A (Complete Odd-$m$ All-Even-$s(w)$ Theorem):** Every complete diameter-$6$ tree with odd $m \ge 3$ height-$3$ branches, *completely arbitrary* $L_1$ child counts $m_1, \dots, m_m \ge 1$ (odd or even, all four residue classes of the even-branch count $E \bmod 4$, zero exceptions), arbitrary even $L_3$-leaf counts $s(w) \ge 2$, and arbitrary $r \ge 0$ leaves attached to the center $c$ is graceful with $f(c)=0$.
2. **Theorem 1B & Theorem 1C (Height-$2$ Stars & Zero-Hole Even-$m$ Reductions):** Extends the all-even-$s(w)$ construction with $f(c)=0$ to arbitrary height-$2$ stars $B_1, \dots, B_k$ placed at the inner suffix of Stage 1 (Theorem 1B) and to even $m \ge 4$ via exact zero-imbalance $5$-even and $3$-vertex $\{O,E,O\}$ opening gadgets (Theorem 1C).
3. **Theorem 2A & Theorem 2B (4-State Reflection-Transfer Automaton for Odd-$s(w)$ and Mixed-Parity Trees):** Introduces an exact $4$-state transfer automaton $\{\mathcal{R}_0, \mathcal{L}_1, \mathcal{R}_{-1}, \mathcal{L}_0\}$ powered by a $3$-step Even-Pair Gadget, proving $0$-centered gracefulness for all odd-$m$ all-odd-$s(w)$ trees with even $E_A$ (generalizing Superdock's Corollary 5 from $E_A=0$ to all even $E_A$) as well as mixed-parity multi-branch diameter-$6$ trees combining pure odd-$s$ branches, a boundary mixed-$s$ branch, pure even-$s$ branches, a trailing branch with arbitrary sibling $L_2$-leaves, height-$2$ stars $B_1, \dots, B_k$, and $r \ge 0$ center leaves.
4. **Theorem 2C (Mixed-Parity Mirror-Split Theorem & Infinite Non-$\alpha$ Family):** Proves $0$-centered gracefulness for $\deg(c)=2$ diameter-$6$ lobsters with even $m_1+m_2$ via non-contiguous symmetric-subset transfers $0 \to a$, settling $100\%$ of all $\deg(c)=2$ trees in the provable non-$\alpha$ infinite family of Proposition 1.
5. **Theorem 2D (General $\alpha$-Wrapping Extension):** Proves that attaching one arbitrary caterpillar height-$3$ branch ($m_0^+ = 1$, arbitrary $s_0 \ge 1$ odd or even, arbitrary $p_0 \ge 0$ sibling $L_2$-leaves) or one height-$2$ star $B_0$ plus $r \ge 0$ center leaves preserves gracefulness on every $0$-centered core of Theorems 1A–2C and Lemma 6, flipping center-degree parity and yielding a broad infinite family of mixed-parity, mixed-depth diameter-$6$ lobsters.

Every construction is fully deterministic and mechanically implemented without search or backtracking in `proofs/construct_labeling.py`. Section 5 honestly documents three proved structural obstructions (**Propositions 1–3**) explaining why the full diameter-$6$ conjecture remains open beyond these frameworks.

---

## 1. Preliminaries, Canonical Decomposition, and Novelty Boundary

### 1.1 Definitions and Canonical Form

Let $T = (V, E)$ be a tree with $n = |E|$ edges and $|V| = n + 1$ vertices. A **graceful labeling** of $T$ is a bijection $f : V(T) \to \{0, 1, \dots, n\}$ such that the induced edge-label set satisfies
$$\{|f(u) - f(v)| : uv \in E(T)\} = \{1, 2, \dots, n\}.$$
Because $|E(T)| = n$, verifying that $|f(u)-f(v)|$ takes $n$ distinct values in $\{1,\dots,n\}$ is equivalent to establishing the bijection. A graceful labeling $f$ is an **$\alpha$-labeling** (Rosa 1967) if there exists a threshold $\lambda \in \{0, \dots, n-1\}$ such that for every edge $uv \in E(T)$, $\min(f(u), f(v)) \le \lambda < \max(f(u), f(v))$.

Every tree $T$ of diameter $6$ has a unique **center** $c \in V(T)$ satisfying $\max_{v \in V(T)} \operatorname{dist}_T(c, v) = 3$. Partition $V(T)$ into four distance layers $L_d = \{v \in V(T) : \operatorname{dist}_T(c, v) = d\}$ for $d \in \{0, 1, 2, 3\}$, so $L_0 = \{c\}$ and $T$ is bipartite with parts $V_{\text{even}} = L_0 \cup L_2$ and $V_{\text{odd}} = L_1 \cup L_3$. Removing $c$ decomposes $T$ canonically as
$$T = (c;\; A_1, \dots, A_m;\; B_1, \dots, B_k;\; \ell_1, \dots, \ell_r),$$
where:
- $A_1, \dots, A_m$ ($m \ge 2$ for a diameter-$6$ tree; core subtrees $T'$ invoked by Lemma 6 and Theorem 2D may also have $m = 1$, i.e., a rooted tree of height $3$ from $c$ with $m \ge 1$) are the **height-$3$ branches**, rooted at $a_i \in L_1$. Each $a_i$ has $p_i = p(a_i) \ge 0$ leaf children in $L_2$ (called **$L_2$-leaves**) and $m_i^+ \ge 1$ non-leaf children $w_{i,1}, \dots, w_{i,m_i^+} \in L_2$, where each $w_{i,j}$ has $s(w_{i,j}) \ge 1$ leaf children in $L_3$. We write $S_i = (s(w_{i,1}), \dots, s(w_{i,m_i^+}))$ and total child count $m_i = \operatorname{ch}(a_i) = p_i + m_i^+ \ge 1$. A branch $A_i$ is **pure** if $p_i = 0$ and a **caterpillar branch** if $m_i^+ = 1$ (with arbitrary $p_i \ge 0$ and $s(w_{i,1}) \ge 1$).
- $B_1, \dots, B_k$ ($k \ge 0$) are the **height-$2$ stars**, rooted at $b_j \in L_1$, each having $t_j = \operatorname{ch}(b_j) \ge 1$ leaf children in $L_2$ and no vertices in $L_3$.
- $\ell_1, \dots, \ell_r$ ($r \ge 0$) are the **depth-$1$ leaves** attached directly to $c$.

The center degree is $\deg_T(c) = m + k + r$, the count of non-leaf center neighbors is $D = m + k$, and the total edge count is
$$n = r + \sum_{j=1}^k (1 + t_j) + \sum_{i=1}^m \left(1 + p_i + m_i^+ + \sum_{j=1}^{m_i^+} s(w_{i,j})\right).$$
We denote $O_A = |\{i : m_i \text{ odd}\}|$, $E_A = |\{i : m_i \text{ even}\}|$, $O_B = |\{j : t_j \text{ odd}\}|$, $E_B = |\{j : t_j \text{ even}\}|$, $O = O_A + O_B$, and $E = E_A + E_B$. A labeling $f$ is **$0$-centered** if $f(c) = 0$. Note that if $f$ is graceful on $T$, then its **complement** $\bar{f}(v) = n - f(v)$ is also graceful on $T$ with $|\bar{f}(u) - \bar{f}(v)| = |f(u) - f(v)|$; hence $f(c) = n$ is equivalent to $0$-centeredness.

### 1.2 Strict Novelty Beyond Published Subclasses K1–K10

Comparing against the published diameter-$6$ frontier cataloged in `docs/literature.md` (**K1**: $|V| \le 35$/$39$; **K2**: $\le 5$ leaves; **K3**: caterpillars; **K4**: symmetric/level-regular; **K5**: generalized bananas; **K6**: restricted spiders; **K7**: Superdock Thm. 4 & Cor. 5 requiring odd $\deg(c)$ AND odd child count at *every* $v \in L_1$; **K8**: Mishra–Panda–Dash / Rout–Mishra–Nayak requiring odd child count at every $a_i$ and $r=0$; **K9**: perfect-matching or subcubic $\Delta \le 3$ lobsters; **K10**: identical-branch amalgamations and $N \ge 3{,}955{,}201\,h^7$ extensions):

- **Gap 1 (Even $\deg(c)$):** Resolved on infinite families with arbitrarily many vertices $|V| \ge 40$ by Theorems 1A–2B with odd $r \ge 1$, Theorem 1C ($m \ge 4$ even, $r$ even), Theorem 2C ($m = 2$, $r$ even), and Theorem 2D ($\alpha$-wrapping flipping $m+k$ from odd to even).
- **Gap 2 (Even $\operatorname{ch}(a_i)$ and $\operatorname{ch}(b_j)$ at $L_1$):** Resolved unconditionally for all $E \in \{0, 1, \dots, m\}$ in Theorem 1A, all even $E_A$ in Theorems 1B, 2A, 2B, and arbitrary even $m_1, m_2$ in Theorem 2C.
- **Gap 3 (Mixed depths $r \ge 1$, $k \ge 1$, or sibling $L_2$-leaves $p_i \ge 2$ alongside even $s(w)$):** Resolved by Theorems 1A (arbitrary $r \ge 1$), 1B (arbitrary $k \ge 1$ $B$-stars including even $t_j$ and $O_B = 0$), 2B (trailing $p_i \ge 2$ sibling $L_2$-leaves + $B$-stars + even $s(w)$), and 2D (arbitrary $p_0 \ge 2$ sibling $L_2$-leaves on the wrapped branch).
- **Gap 4 (Open diameter-$6$ lobsters $m = 2$, non-caterpillar, non-subcubic, no perfect matching):** Resolved for infinite families by Theorem 2C (even $m_1+m_2$, mixed parity $s(w)$) and Theorem 2D applied to Lemma 6 (arbitrary odd $m_1 = p_1 + m_1^+$ with arbitrary mixed odd/even $s(w)$ and arbitrary $p_1 \ge 0$, paired with arbitrary caterpillar $A_0$ and $r \ge 0$ center leaves).
- **Infinite Non-$\alpha$ Family (Proposition 1):** Theorem 2C (Corollary 2C-2) proves gracefulness of $100\%$ of all $\deg(c)=2$ trees with $m_1, m_2$ even, $m_1+m_2 \equiv 2 \pmod 4$, and all $s(w)$ odd—none of which admit an $\alpha$-labeling.

---

## 2. Fundamental Transfer Algebra, Gluing Lemmas, and Universal Stage-2 Solvers

Throughout Sections 2–4, we identify vertices with their distinct integer labels in $\{0, 1, \dots, n\}$ whenever constructing a tree $T$ via edge operations starting from the canonically gracefully labeled star $K_{1, n}$ (root $0$ adjacent to $\{1, 2, \dots, n\}$, having edge differences $\{1, 2, \dots, n\}$).

### Lemma 1 (Type-1 Reflection Transfer and Exact Step-$\delta$ Criterion)

Let $T$ be a gracefully labeled tree on vertex labels $\{0, 1, \dots, n\}$. Suppose $u, v \in \{0, \dots, n\}$ are distinct vertices and $S \subseteq N_T(u)$ is a nonempty subset of leaves of $T$ attached to $u$ such that $v \notin S$. Let $T'$ be the graph obtained from $T$ by replacing every edge $ux$ ($x \in S$) with the edge $vx$. Then:

1. **(Tree Preservation):** $T'$ is a tree on $\{0, 1, \dots, n\}$ in which every $x \in S$ remains a leaf (now attached to $v$).
2. **(Exact Reflection Criterion):** If $u + v - S = S$ (i.e., $x \in S \iff u + v - x \in S$), then $T'$ is gracefully labeled by the same vertex labels $\{0, 1, \dots, n\}$.
3. **(Contiguous Interval Step-$\delta$ Equation):** Suppose $u$ currently holds a contiguous interval of leaves $[L, R] = \{L, L+1, \dots, R\} \subseteq N_T(u)$ with $v \notin [L, R]$, and let $\delta = (u + v) - (L + R)$. Given an integer $d \ge 0$ (the **deposit** kept on $u$), define
   $$p = \frac{d + \delta}{2}, \qquad q = \frac{d - \delta}{2}, \qquad L' = L + p, \qquad R' = R - q.$$
   If $d \equiv \delta \pmod 2$, $d \ge |\delta|$, $L \le L' \le R' \le R$, and $v \notin [L', R']$, then transferring $S = [L', R']$ from $u$ to $v$ yields a gracefully labeled tree $T'$ in which:
   - $u$ retains exactly $p$ leaves $[L, L' - 1]$ on the left and $q$ leaves $[R' + 1, R]$ on the right, for a total of $p + q = d$ retained leaves and left-minus-right balance $p - q = \delta$;
   - $v$ acquires the contiguous leaf bag $[L', R']$ of size $(R - L + 1) - d$ with endpoint sum $L' + R' = u + v$.
4. **(Initial Star Step from $K_{1, n}$):** Starting from $K_{1, n}$ with $u = 0$ holding $[1, n]$ and choosing $v \in \{1, \dots, n\}$ and total degree $d \ge 1$ to remain on $0$ (including the vertex $v$ itself), set $\Delta_0 = n + 1 - v$. If $d \equiv \Delta_0 \pmod 2$, $d \ge |\Delta_0|$, and $p_0 = (d - \Delta_0)/2$, $q_0 = (d + \Delta_0)/2$ satisfy $1 \le 1 + p_0 \le n - q_0 \le n$ and $v \notin [1 + p_0, n - q_0]$, then transferring $[1 + p_0, n - q_0]$ from $0$ to $v$ yields a gracefully labeled tree in which $0$ retains exactly $d$ children $[1, p_0] \cup [n - q_0 + 1, n]$ (of which $v \in [n - q_0 + 1, n]$ when $v > n - q_0$) and $v$ receives the contiguous leaf bag $[1 + p_0, n - q_0]$ of size $n - d$ with endpoint sum $v$.

*Proof.*
(1) Removing the leaves $S$ from $T$ leaves a connected tree $T - S$ containing both $u$ and $v$ (since $v \notin S$ and $u$ is not a leaf unless $|S| = n$, in which case $v \in S$, impossible). Reattaching each $x \in S$ as a pendant edge $vx$ yields a connected acyclic graph on the same $n+1$ vertices with $n$ edges, i.e., a tree in which every $x \in S$ has degree $1$.

(2) The map $\phi(x) = u + v - x$ is an involution on $S$ by hypothesis ($u + v - S = S$), hence a bijection $S \to S$. For every $x \in S$,
$$|v - \phi(x)| = |v - (u + v - x)| = |x - u| = |u - x|.$$
Thus the multiset of replaced edge differences $\{|v - y| : y \in S\}$ equals $\{|v - \phi(x)| : x \in S\} = \{|u - x| : x \in S\}$. Since all edges in $E(T) \setminus \{ux : x \in S\}$ are unchanged, $T'$ has the exact same edge-difference set $\{1, 2, \dots, n\}$ as $T$.

(3) Since $d \equiv \delta \pmod 2$ and $d \ge |\delta|$, both $p = (d+\delta)/2$ and $q = (d-\delta)/2$ are non-negative integers with $p + q = d$ and $p - q = \delta$. Therefore $L \le L' = L + p$ and $R' = R - q \le R$. Moreover,
$$L' + R' = (L + R) + (p - q) = (L + R) + \delta = u + v.$$
Hence for every $x \in [L', R']$, $u + v - x = L' + R' - x \in [L', R']$, so $S = [L', R']$ satisfies $u + v - S = S$ and $v \notin S$. By (1) and (2), $T'$ is gracefully labeled. The retained vertices on $u$ from $[L, R]$ are $[L, L'-1]$ (size $p$) and $[R'+1, R]$ (size $q$), totaling $p + q = d$, and the transferred bag has size $R' - L' + 1 = (R - L + 1) - (p + q) = (R - L + 1) - d$.

(4) In $K_{1, n}$, $u = 0$ holds $[1, n]$ with $L = 1, R = n$. Setting $L_2 = 1 + p_0$ and $R_2 = n - q_0$, we have $p_0, q_0 \in \mathbb{Z}_{\ge 0}$, $p_0 + q_0 = d$, and
$$L_2 + R_2 = (n + 1) + (p_0 - q_0) = (n + 1) - \Delta_0 = v = 0 + v.$$
Since $L_2 \le R_2$ and $v \notin [L_2, R_2]$, transferring $[L_2, R_2]$ from $0$ to $v$ satisfies (1) and (2). The edges remaining on $0$ are $[1, p_0]$ (size $p_0$) and $[n - q_0 + 1, n]$ (size $q_0$), totaling $p_0 + q_0 = d$ children (including $v$). $\square$

---

### Lemma 2 (Free Leaf Peeling for $0$-Centered Trees)

Let $T_0$ be a tree with $n_0$ edges admitting a graceful labeling $f_0 : V(T_0) \to \{0, 1, \dots, n_0\}$ with $f_0(c) = 0$. For any integer $r \ge 0$, let $T$ be obtained by attaching $r$ new leaves $\ell_1, \dots, \ell_r$ directly to $c$. Define $f : V(T) \to \{0, 1, \dots, n_0 + r\}$ by $f(v) = f_0(v)$ for $v \in V(T_0)$ and $f(\ell_t) = n_0 + t$ for $t \in \{1, \dots, r\}$. Then $f$ is a graceful labeling of $T$ with $f(c) = 0$.

*Proof.* The labels on $V(T_0)$ biject onto $\{0, \dots, n_0\}$ and the labels on $\{\ell_1, \dots, \ell_r\}$ biject onto $\{n_0 + 1, \dots, n_0 + r\}$, so $f$ is a bijection $V(T) \to \{0, \dots, n_0 + r\}$. The edges of $T_0$ realize $\{1, \dots, n_0\}$, and each new edge $c \ell_t$ realizes $|f(\ell_t) - f(c)| = |(n_0 + t) - 0| = n_0 + t$, covering $\{n_0 + 1, \dots, n_0 + r\}$. Their disjoint union is $\{1, \dots, n_0 + r\}$. $\square$

---

### Lemma 3 (General $\alpha$-Wrapping Lemma)

Let $T'$ be any tree on $n'$ edges rooted at a vertex $c$ admitting a graceful labeling $f' : V(T') \to \{0, 1, \dots, n'\}$ with $f'(c) = 0$. Let $r \ge 0$, $\ell \ge 0$, and $s \ge 0$ be integers with $\ell + s \ge 1$. Let $T_{\text{wrap}}$ be the tree rooted at $c$ consisting of $r$ leaves $\ell_1, \dots, \ell_r$ attached to $c$ together with one branch $B$ rooted at a child $a_0$ of $c$ defined as:
- **Case 3(a) ($s \ge 1$, caterpillar height-$3$ branch):** $a_0$ has $\ell$ leaf children $u_1, \dots, u_\ell \in L_2$ and one non-leaf child $w_0 \in L_2$ which has $s$ leaf children $x_1, \dots, x_s \in L_3$ (total edges $n_w = \ell + s + r + 2$).
- **Case 3(b) ($s = 0, \ell \ge 1$, height-$2$ star $B_0$):** $a_0$ has $\ell$ leaf children $u_1, \dots, u_\ell \in L_2$ (total edges $n_w = \ell + r + 1$).

Then the union $T = T' \cup_c T_{\text{wrap}}$ (identifying the two copies of $c$) on $n = n' + n_w$ edges is graceful.

*Proof.* First construct an explicit $\alpha$-labeling $h : V(T_{\text{wrap}}) \to \{0, \dots, n_w\}$ with $h(c) = 0$ and bipartition $V(T_{\text{wrap}}) = X \sqcup Y$ where $h(X) = \{0, \dots, |X|-1\}$ and $h(Y) = \{|X|, \dots, n_w\}$:

- **In Case 3(a) ($s \ge 1$):** Set $|X| = \ell + 2$, $n_w = \ell + s + r + 2$, and assign:
  - $X$-part ($\{0, \dots, \ell + 1\}$): $h(c) = 0$, $h(u_j) = j$ for $1 \le j \le \ell$, and $h(w_0) = \ell + 1$.
  - $Y$-part ($\{\ell + 2, \dots, \ell + s + r + 2\}$): $h(x_j) = \ell + 1 + j$ for $1 \le j \le s$, $h(a_0) = \ell + s + 2$, and $h(\ell_t) = \ell + s + 2 + t$ for $1 \le t \le r$.

  Every vertex of $T_{\text{wrap}}$ receives a distinct label in $\{0, \dots, n_w\}$, and every edge joins $X$ to $Y$. Compute every edge difference explicitly:
  - $w_0 x_j$ ($1 \le j \le s$): $(\ell + 1 + j) - (\ell + 1) = j \in \{1, \dots, s\}$.
  - $a_0 w_0$: $(\ell + s + 2) - (\ell + 1) = s + 1$.
  - $a_0 u_j$ ($1 \le j \le \ell$): $(\ell + s + 2) - j \in \{s + 2, \dots, s + \ell + 1\}$.
  - $c a_0$: $(\ell + s + 2) - 0 = \ell + s + 2$.
  - $c \ell_t$ ($1 \le t \le r$): $(\ell + s + 2 + t) - 0 \in \{\ell + s + 3, \dots, \ell + s + r + 2\}$.

  These five intervals partition $\{1, 2, \dots, n_w\}$ disjointly.

- **In Case 3(b) ($s = 0, \ell \ge 1$):** Set $|X| = \ell + 1$, $n_w = \ell + r + 1$, and assign:
  - $X$-part ($\{0, \dots, \ell\}$): $h(c) = 0$ and $h(u_j) = j$ for $1 \le j \le \ell$.
  - $Y$-part ($\{\ell + 1, \dots, \ell + r + 1\}$): $h(a_0) = \ell + 1$ and $h(\ell_t) = \ell + 1 + t$ for $1 \le t \le r$.

  Every edge joins $X$ to $Y$, with differences:
  - $a_0 u_j$ ($1 \le j \le \ell$): $(\ell + 1) - j \in \{1, \dots, \ell\}$.
  - $c a_0$: $(\ell + 1) - 0 = \ell + 1$.
  - $c \ell_t$ ($1 \le t \le r$): $(\ell + 1 + t) - 0 \in \{\ell + 2, \dots, \ell + r + 1\}$.

  These partition $\{1, 2, \dots, n_w\}$ disjointly.

Now apply the **$\alpha$-complement** to $h$ in both cases: define $g : V(T_{\text{wrap}}) \to \{0, \dots, n_w\}$ by
$$g(x) = (|X| - 1) - h(x) \quad (x \in X), \qquad g(y) = |X| + n_w - h(y) \quad (y \in Y).$$
Then $g(X) = \{0, \dots, |X| - 1\}$, $g(Y) = \{|X|, \dots, n_w\}$, $g(c) = |X| - 1$, and for every edge $xy \in E(T_{\text{wrap}})$ ($x \in X, y \in Y$),
$$g(y) - g(x) = (|X| + n_w - h(y)) - (|X| - 1 - h(x)) = (n_w + 1) - (h(y) - h(x)),$$
so $\{g(y) - g(x) : xy \in E(T_{\text{wrap}})\} = \{1, \dots, n_w\}$.

Finally, define $f : V(T) \to \{0, 1, \dots, n' + n_w\}$ with shift $\sigma = |X| - 1$:
- For $v \in V(T')$: $f(v) = f'(v) + \sigma \in \{\sigma, \dots, \sigma + n'\}$. In particular, $f(c) = 0 + \sigma = \sigma = g(c)$.
- For $x \in X \setminus \{c\}$: $f(x) = g(x) \in \{0, \dots, \sigma - 1\}$.
- For $y \in Y$: $f(y) = g(y) + n' \in \{\sigma + n' + 1, \dots, n' + n_w\}$.

These three label ranges $\{0, \dots, \sigma - 1\}$, $\{\sigma, \dots, \sigma + n'\}$, and $\{\sigma + n' + 1, \dots, n' + n_w\}$ are pairwise disjoint and cover $\{0, \dots, n' + n_w\}$, so $f$ is a bijection. Every edge $uv \in E(T')$ has difference $|(f'(u)+\sigma) - (f'(v)+\sigma)| = |f'(u) - f'(v)|$, realizing $\{1, \dots, n'\}$. Every edge $xy \in E(T_{\text{wrap}})$ has $x \in X$ (where $f(x) = g(x)$, including when $x = c$ since $f(c) = \sigma = g(c)$) and $y \in Y$ (where $f(y) = g(y) + n'$), hence
$$|f(y) - f(x)| = (g(y) + n') - g(x) = (g(y) - g(x)) + n',$$
realizing $\{n' + 1, \dots, n' + n_w\}$. Thus $f$ is a graceful labeling of $T$. $\square$

---

### Lemma 4 (3-Step Even-Pair Gadget and Period-2 Balance Invariant)

Suppose a TransferBag state holds a contiguous leaf bag $[L, R]$ on active vertex $x$ with $L < R$, and we have two distinct vertices $u, v \notin [L, R]$ together with an exit target $z \notin [L, R]$ and even positive integers $d_1, d_2 \ge 2$ such that $R - L + 1 > d_1 + d_2$.

1. **(Right-to-Left Even Pair, $\delta = +1$):** Suppose $x = u$, $L + R = S_0$, $u + v = S_0 + 1$, and $u + z = S_0 + 2$ (with $z = v + 1$). Executing the three Lemma 1 transfers
   $$u \xrightarrow{\;1\;} v, \qquad v \xrightarrow{\;d_2\;} u, \qquad u \xrightarrow{\;d_1 - 1\;} z$$
   produces a valid gracefully labeled tree in which:
   - $u$ permanently retains $1 + (d_1 - 1) = d_1$ children: $1 + d_1/2$ on the left of the bag and $d_1/2 - 1$ on the right (net left-minus-right balance $+2$);
   - $v$ permanently retains $d_2$ children: $d_2/2$ on the left and $d_2/2$ on the right (net balance $0$);
   - The new bag on $z$ is $[L + (d_1 + d_2)/2 + 1,\; R - (d_1 + d_2)/2 + 1]$ with endpoint sum $S_0 + 2$, containing no holes inside the deposited left and right intervals.
2. **(Left-to-Right Mirror Even Pair, $\delta = -1$):** Suppose $x = v$, $L + R = S_0$, $v + u = S_0 - 1$, and $v + z = S_0 - 2$ (with $z = u - 1$). Executing the three Lemma 1 transfers
   $$v \xrightarrow{\;1\;} u, \qquad u \xrightarrow{\;d_2\;} v, \qquad v \xrightarrow{\;d_1 - 1\;} z$$
   produces a valid gracefully labeled tree in which:
   - $v$ permanently retains $1 + (d_1 - 1) = d_1$ children: $d_1/2 - 1$ on the left and $d_1/2 + 1$ on the right (net left-minus-right balance $-2$);
   - $u$ permanently retains $d_2$ children: $d_2/2$ on the left and $d_2/2$ on the right (net balance $0$);
   - The new bag on $z$ is $[L + (d_1 + d_2)/2 - 1,\; R - (d_1 + d_2)/2 - 1]$ with endpoint sum $S_0 - 2$, with zero holes.
3. **(4-Vertex Period-2 Cancellation):** Composing (1) with initial sum $S_0$ (exiting to $v_2 = v + 1$ at sum $S_0 + 2$) followed by (2) on $(v_2, u - 1)$ exiting to $u - 2$ (where $v_2 + (u - 1) = (v + 1) + (u - 1) = S_0 + 1$, so $\delta = (S_0 + 1) - (S_0 + 2) = -1$, and $v_2 + (u - 2) = S_0$) restores the exact bag sum $S_0$ and contributes total net left-minus-right balance $(+2) + (-2) = 0$. Composing (2) from sum $S_0$ followed by (1) on $(u - 1, v + 1)$ exiting to $v + 2$ likewise restores sum $S_0$ with net balance $(-2) + (+2) = 0$.

*Proof.*
(1) Step 1 ($u \to v$, deposit $1$): $\delta_1 = (u + v) - S_0 = +1$. Since $1 \equiv +1 \pmod 2$ and $1 \ge 1$, $p_1 = (1+1)/2 = 1$, $q_1 = (1-1)/2 = 0$; $u$ keeps $\{L\}$ and $v$ receives $[L+1, R]$ (sum $S_0 + 1$).
Step 2 ($v \to u$, deposit $d_2$ even $\ge 2$): $\delta_2 = (v + u) - (S_0 + 1) = 0$. Since $d_2 \equiv 0 \pmod 2$ and $d_2 \ge 0$, $p_2 = q_2 = d_2/2$; $v$ keeps $[L+1, L+d_2/2] \cup [R-d_2/2+1, R]$ and $u$ receives $[L+1+d_2/2, R-d_2/2]$ (sum $S_0 + 1$).
Step 3 ($u \to z$, deposit $d_1 - 1$ odd $\ge 1$): $\delta_3 = (u + z) - (S_0 + 1) = (S_0 + 2) - (S_0 + 1) = +1$. Since $d_1 - 1 \equiv +1 \pmod 2$ and $d_1 - 1 \ge 1$, $p_3 = d_1/2$ and $q_3 = d_1/2 - 1 \ge 0$. Thus $u$ keeps $1 + d_1/2$ vertices on the left and $d_1/2 - 1$ on the right, and $z$ receives $[L + (d_1+d_2)/2 + 1, R - (d_1+d_2)/2 + 1]$. Since the bag shrinks by $d_1 + d_2 < R - L + 1$, the final bag is nonempty, nested inside $[L, R]$, and disjoint from $\{u, v, z\}$.

(2) Step 1 ($v \to u$, deposit $1$): $\delta_1 = (v + u) - S_0 = -1$; $p_1 = 0, q_1 = 1$; $v$ keeps $\{R\}$ and $u$ receives $[L, R-1]$ (sum $S_0 - 1$).
Step 2 ($u \to v$, deposit $d_2$ even $\ge 2$): $\delta_2 = 0$; $p_2 = q_2 = d_2/2$; $u$ keeps $[L, L+d_2/2-1] \cup [R-d_2/2, R-1]$ and $v$ receives $[L+d_2/2, R-1-d_2/2]$ (sum $S_0 - 1$).
Step 3 ($v \to z$, deposit $d_1 - 1$ odd $\ge 1$): $\delta_3 = (S_0 - 2) - (S_0 - 1) = -1$; $p_3 = d_1/2 - 1 \ge 0$, $q_3 = d_1/2$. Thus $v$ keeps $d_1/2 - 1$ on the left and $1 + d_1/2$ on the right, and $z$ receives $[L + (d_1+d_2)/2 - 1, R - (d_1+d_2)/2 - 1]$ (sum $S_0 - 2$).

(3) Follows directly by substituting $S_0' = S_0 + 2$ into (2) for the $(R \to L, L \to R)$ composition (and $S_0' = S_0 - 2$ into (1) for the $(L \to R, R \to L)$ composition). $\square$

---

### Lemma 5 (Universal Stage-2 Solvers)

Let $k_L, k_R \ge 0$ with $M := k_L + k_R \ge 1$, and let $W_L = [w_{L,0}, w_{L,0} + k_L - 1]$ (empty if $k_L = 0$) and $W_R = [w_{R,0} - k_R + 1, w_{R,0}]$ (empty if $k_R = 0$) be two disjoint contiguous sets of $L_2$-vertices lying strictly outside the current leaf bag $[L_0, R_0]$ (i.e., $w_{L,0} + k_L - 1 < L_0 \le R_0 < w_{R,0} - k_R + 1$), and write $S_* = w_{L,0} + w_{R,0}$. Suppose each $w \in W_L \cup W_R$ has a target $L_3$-leaf count $s(w) \ge 0$ with $\sum_{w \in W_L \cup W_R} s(w) = R_0 - L_0 + 1$.

#### Lemma 5a (Unified Prefix-Odd / Suffix-Even Zero-Hole Stage-2)
Suppose either:
- **(Left start):** $k_L \ge 1$, $k_L - k_R \in \{0, 1\}$, `cur` $= w_{L,0}$, $L_0 + R_0 = S_* + 1$, and we order $W_L \cup W_R$ as the alternating chain $C = (w_0, w_1, \dots, w_{M-1})$ with $w_{2i} = w_{L,0} + i$ ($0 \le i < k_L$) and $w_{2i+1} = w_{R,0} - i$ ($0 \le i < k_R$); or
- **(Right start):** $k_R \ge 1$, $k_R - k_L \in \{0, 1\}$, `cur` $= w_{R,0}$, $L_0 + R_0 = S_* - 1$, and we order $W_L \cup W_R$ as $C = (w_0, w_1, \dots, w_{M-1})$ with $w_{2i} = w_{R,0} - i$ ($0 \le i < k_R$) and $w_{2i+1} = w_{L,0} + i$ ($0 \le i < k_L$).

*(Note: when $M = 1$, either $(k_L, k_R) = (1, 0)$ in Left start or $(k_L, k_R) = (0, 1)$ in Right start, so $C = (w_0)$, $a = 1$, and $w_0$ already holds $[L_0, R_0]$ of size $s(w_0)$, requiring zero transfers.)*

Assume there exist indices $0 \le o \le a \le M$ with $a \ge 1$ such that:
- $s(w_i) \ge 1$ is **odd** for $0 \le i < o$,
- $s(w_i) \ge 2$ is **even** for $o \le i < a$,
- $s(w_i) = 0$ for $a \le i < M$ (trailing $L_2$-leaves).

Then the deterministic two-phase transfer sequence:
1. **Phase 1 (Odd Prefix):** For $i = 0, 1, \dots, o - 1$ (if $o < a$; or $i = 0, \dots, a - 2$ if $o = a$), execute $w_i \xrightarrow{s(w_i)} w_{i+1}$.
2. **Phase 2 (Even Suffix, if $o < a$):** If $a - o = 1$, stop (leaving $[L, R]$ on $w_o$). Otherwise:
   - Forward: for $i = o, o + 1, \dots, a - 2$, execute $w_i \xrightarrow{1} w_{i+1}$;
   - Turnaround: execute $w_{a-1} \xrightarrow{s(w_{a-1})} w_{a-2}$;
   - Backward: for $i = a - 2, a - 3, \dots, o + 1$, execute $w_i \xrightarrow{s(w_i) - 1} w_{i-1}$;
   - Stop with the remaining bag on $w_o$.

produces a gracefully labeled tree in which every $w_i \in C$ receives exactly $s(w_i)$ leaves in $L_3$.

*Proof.* Define $\epsilon = +1$ for Left start and $\epsilon = -1$ for Right start. For every $0 \le i \le a - 2$:
- If $i = 2j$ is even, $w_{2j} + w_{2j+1} = (w_{L,0} + j) + (w_{R,0} - j) = S_*$.
- If $i = 2j + 1$ is odd, in Left start $w_{2j+1} + w_{2j+2} = (w_{R,0} - j) + (w_{L,0} + j + 1) = S_* + 1 = S_* + \epsilon$, and in Right start $w_{2j+1} + w_{2j+2} = (w_{L,0} + j) + (w_{R,0} - j - 1) = S_* - 1 = S_* + \epsilon$.

Thus the initial bag sum is $S_* + \epsilon$, and along the forward steps $w_i \to w_{i+1}$ the sums alternate between $S_*$ (even $i$, step shift $\delta = -\epsilon \in \{-1, +1\}$) and $S_* + \epsilon$ (odd $i$, step shift $\delta = +\epsilon \in \{-1, +1\}$).

In **Phase 1**, every deposit $s(w_i)$ is odd and $\ge 1 = |\delta|$, so every step $w_i \to w_{i+1}$ satisfies Lemma 1(3) and permanently leaves $s(w_i)$ leaves on $w_i$. If $o = a$, the remaining bag on $w_{a-1}$ has size $(R_0 - L_0 + 1) - \sum_{i=0}^{a-2} s(w_i) = s(w_{a-1})$, completing the proof.

If $o < a$, Phase 1 ends at $w_o$ with the exact sum $S_* + \epsilon$ (if $o$ even) or $S_*$ (if $o$ odd) and remaining bag size $\sum_{i=o}^{a-1} s(w_i)$. If $a - o = 1$, this size equals $s(w_o)$ and we stop. If $a - o \ge 2$:
- On the forward pass ($i = o, \dots, a - 2$), every step has $|\delta| = 1$ and deposit $1$, leaving $1$ leaf on each $w_i$ and entering $w_{a-1}$ with sum $w_{a-2} + w_{a-1}$.
- On the turnaround step $w_{a-1} \to w_{a-2}$, the new sum equals the current sum $w_{a-2} + w_{a-1}$, so $\delta = 0$. Since $s(w_{a-1}) \ge 2$ is even, Lemma 1(3) leaves exactly $s(w_{a-1})$ leaves on $w_{a-1}$.
- On the backward pass ($i = a - 2, \dots, o + 1$), the step $w_i \to w_{i-1}$ moves between $w_i + w_{i+1}$ and $w_i + w_{i-1}$, which differ by $\pm 1$, so $|\delta| = 1$. Since $s(w_i) - 1 \ge 1$ is odd, Lemma 1(3) leaves $s(w_i) - 1$ additional leaves on $w_i$ (total $1 + (s(w_i) - 1) = s(w_i)$).
- At termination on $w_o$, $w_o$ previously kept $1$ leaf and all other active vertices kept $s(w_i)$ leaves, so the remaining bag on $w_o$ has size $\sum_{i=o}^{a-1} s(w_i) - \sum_{i=o+1}^{a-1} s(w_i) - 1 = s(w_o) - 1 \ge 1$. Thus $w_o$ holds $1 + (s(w_o) - 1) = s(w_o)$ leaves. Every intermediate bag is strictly nested inside $[L_0, R_0]$, hence disjoint from $W_L \cup W_R$, and all vertices $w_a, \dots, w_{M-1}$ retain $0$ leaves. $\square$

---

#### Lemma 5b (5-Step Offset-$2$ Opening Gadget — Left and Right Mirror)
Suppose all $s(w) \ge 2$ are **even** for $w \in W_L \cup W_R$.

1. **(Left Offset-$2$ Start):** Suppose `cur` $= w_{L,0} + 1$, $L_0 + R_0 = S_* + 2$, $k_L \ge 2$, $k_R \ge 1$, and $\operatorname{bal} = k_L - k_R \in \{0, 1, 2\}$, with $s(w_{R,0}) \ge 4$ in the single boundary case $(k_L, k_R) = (3, 1)$. Then Stage 2 completes gracefully as follows:
   - **Subcase $k_R = 1, \operatorname{bal} = 1$ ($W_L = \{w_{L,0}, w_{L,0}+1\}, W_R = \{w_{R,0}\}$):**
     Execute $w_{L,0}+1 \xrightarrow{1} w_{R,0}$ (sum $S_*+1, \delta=-1$), $w_{R,0} \xrightarrow{1} w_{L,0}$ (sum $S_*, \delta=-1$), $w_{L,0} \xrightarrow{s(w_{L,0})} w_{R,0}$ (sum $S_*, \delta=0$), $w_{R,0} \xrightarrow{s(w_{R,0})-1} w_{L,0}+1$ (sum $S_*+1, \delta=+1$). The remaining bag on $w_{L,0}+1$ has size $s(w_{L,0}+1) - 1$.
   - **Subcase $k_R = 1, \operatorname{bal} = 2$ ($W_L = \{w_{L,0}, w_{L,0}+1, w_{L,0}+2\}, W_R = \{w_{R,0}\}, s(w_{R,0}) \ge 4$):**
     Execute $w_{L,0}+1 \xrightarrow{1} w_{R,0}$ (sum $S_*+1, \delta=-1$), $w_{R,0} \xrightarrow{1} w_{L,0}$ (sum $S_*, \delta=-1$), $w_{L,0} \xrightarrow{s(w_{L,0})} w_{R,0}$ (sum $S_*, \delta=0$), $w_{R,0} \xrightarrow{2} w_{L,0}+2$ (sum $S_*+2, \delta=+2$), $w_{L,0}+2 \xrightarrow{s(w_{L,0}+2)} w_{R,0}$ (sum $S_*+2, \delta=0$), $w_{R,0} \xrightarrow{s(w_{R,0})-3} w_{L,0}+1$ (sum $S_*+1, \delta=-1$, valid since $s(w_{R,0}) - 3 \ge 1$ is odd). Remaining bag on $w_{L,0}+1$ has size $s(w_{L,0}+1) - 1$.
   - **Subcase $k_R \ge 2$:** Execute the $5$-step opening
     $$w_{L,0}+1 \xrightarrow{\;1\;} w_{R,0} \xrightarrow{\;1\;} w_{L,0} \xrightarrow{\;s(w_{L,0})\;} w_{R,0} \xrightarrow{\;s(w_{R,0})-1\;} w_{L,0}+1 \xrightarrow{\;s(w_{L,0}+1)-1\;} w_{R,0}-1$$
     whose sums are $S_*+1$ ($\delta=-1$), $S_*$ ($\delta=-1$), $S_*$ ($\delta=0$), $S_*+1$ ($\delta=+1$), and $S_*$ ($\delta=-1$). Vertices $w_{L,0}, w_{R,0}, w_{L,0}+1$ are complete with exact leaf counts; the remaining vertices are $W_L' = [w_{L,0}+2, w_{L,0}+k_L-1]$ (size $k_L - 2$) and $W_R' = [w_{R,0}-k_R+1, w_{R,0}-1]$ (size $k_R - 1$), with `cur` $= w_{R,0}-1$ and sum $S_* = (w_{L,0}+2) + (w_{R,0}-1) - 1$:
     - If $\operatorname{bal} \in \{0, 1\}$, then $|W_R'| - |W_L'| = 1 - \operatorname{bal} \in \{0, 1\}$, so **Lemma 5a (Right start)** on $(W_L', W_R')$ completes Stage 2.
     - If $\operatorname{bal} = 2$, execute the $3$-step even-pair continuation $w_{R,0}-1 \xrightarrow{1} w_{L,0}+2$ (sum $S_*+1, \delta=+1$), $w_{L,0}+2 \xrightarrow{s(w_{L,0}+2)} w_{R,0}-1$ (sum $S_*+1, \delta=0$), $w_{R,0}-1 \xrightarrow{s(w_{R,0}-1)-1} w_{L,0}+3$ (sum $S_*+2, \delta=+1$). Now $W_L'' = [w_{L,0}+3, w_{L,0}+k_L-1]$ (size $k_R - 1$) and $W_R'' = [w_{R,0}-k_R+1, w_{R,0}-2]$ (size $k_R - 2$) satisfy $|W_L''| - |W_R''| = 1$, with `cur` $= w_{L,0}+3$ and sum $S_*+2 = (w_{L,0}+3) + (w_{R,0}-2) + 1$, so **Lemma 5a (Left start)** completes Stage 2.

2. **(Right Offset-$2$ Mirror):** Suppose `cur` $= w_{R,0} - 1$, $L_0 + R_0 = S_* - 2$, $k_R \ge 2$, $k_L \ge 1$, and $\operatorname{bal} = k_L - k_R \in \{-2, -1, 0\}$, with $s(w_{L,0}) \ge 4$ when $(k_L, k_R) = (1, 3)$. Then Stage 2 completes gracefully by the explicit reflection:
   - **Subcase $k_L = 1, \operatorname{bal} = -1$:** Execute $w_{R,0}-1 \xrightarrow{1} w_{L,0}$ (sum $S_*-1, \delta=+1$), $w_{L,0} \xrightarrow{1} w_{R,0}$ (sum $S_*, \delta=+1$), $w_{R,0} \xrightarrow{s(w_{R,0})} w_{L,0}$ (sum $S_*, \delta=0$), $w_{L,0} \xrightarrow{s(w_{L,0})-1} w_{R,0}-1$ (sum $S_*-1, \delta=-1$). Remaining bag on $w_{R,0}-1$ has size $s(w_{R,0}-1) - 1$.
   - **Subcase $k_L = 1, \operatorname{bal} = -2$ ($s(w_{L,0}) \ge 4$):** Execute $w_{R,0}-1 \xrightarrow{1} w_{L,0}$ (sum $S_*-1, \delta=+1$), $w_{L,0} \xrightarrow{1} w_{R,0}$ (sum $S_*, \delta=+1$), $w_{R,0} \xrightarrow{s(w_{R,0})} w_{L,0}$ (sum $S_*, \delta=0$), $w_{L,0} \xrightarrow{2} w_{R,0}-2$ (sum $S_*-2, \delta=-2$), $w_{R,0}-2 \xrightarrow{s(w_{R,0}-2)} w_{L,0}$ (sum $S_*-2, \delta=0$), $w_{L,0} \xrightarrow{s(w_{L,0})-3} w_{R,0}-1$ (sum $S_*-1, \delta=+1$). Remaining bag on $w_{R,0}-1$ has size $s(w_{R,0}-1) - 1$.
   - **Subcase $k_L \ge 2$:** Execute the $5$-step mirror opening
     $$w_{R,0}-1 \xrightarrow{\;1\;} w_{L,0} \xrightarrow{\;1\;} w_{R,0} \xrightarrow{\;s(w_{R,0})\;} w_{L,0} \xrightarrow{\;s(w_{L,0})-1\;} w_{R,0}-1 \xrightarrow{\;s(w_{R,0}-1)-1\;} w_{L,0}+1$$
     with sums $S_*-1$ ($\delta=+1$), $S_*$ ($\delta=+1$), $S_*$ ($\delta=0$), $S_*-1$ ($\delta=-1$), and $S_*$ ($\delta=+1$). Remaining sets are $W_L' = [w_{L,0}+1, w_{L,0}+k_L-1]$ (size $k_L - 1$) and $W_R' = [w_{R,0}-k_R+1, w_{R,0}-2]$ (size $k_R - 2$), with `cur` $= w_{L,0}+1$ and sum $S_* = (w_{L,0}+1) + (w_{R,0}-2) + 1$:
     - If $\operatorname{bal} \in \{-1, 0\}$, then $|W_L'| - |W_R'| = 1 + \operatorname{bal} \in \{0, 1\}$, so **Lemma 5a (Left start)** finishes Stage 2.
     - If $\operatorname{bal} = -2$, execute $w_{L,0}+1 \xrightarrow{1} w_{R,0}-2$ (sum $S_*-1, \delta=-1$), $w_{R,0}-2 \xrightarrow{s(w_{R,0}-2)} w_{L,0}+1$ (sum $S_*-1, \delta=0$), $w_{L,0}+1 \xrightarrow{s(w_{L,0}+1)-1} w_{R,0}-3$ (sum $S_*-2, \delta=-1$). Now $W_L'' = [w_{L,0}+2, w_{L,0}+k_L-1]$ (size $k_L - 2$) and $W_R'' = [w_{R,0}-k_R+1, w_{R,0}-3]$ (size $k_L - 1$) satisfy $|W_R''| - |W_L''| = 1$, with `cur` $= w_{R,0}-3$ and sum $S_*-2 = (w_{L,0}+2) + (w_{R,0}-3) - 1$, so **Lemma 5a (Right start)** finishes Stage 2.

*Proof.* Every step's parity, magnitude, sum, and non-empty nesting condition is explicitly verified in the step-by-step trace above, and total deposits sum to $\sum_{w \in W_L \cup W_R} s(w) = R_0 - L_0 + 1$. $\square$

---

#### Lemma 5c (1-Hole Crossing Lemma for Odd $h_1$)
Let $h_1 \ge 1$ be **odd** and $h_2 \ge 1$. Suppose the unfinished $L_2$-vertices strictly outside $[L_0, R_0]$ are:
- $W_L^{\text{rem}} = (\ell_0, \ell_1, \dots, \ell_{h_1 + h_2})$ with $\ell_i = \ell_0 + i$ (contiguous, size $h_1 + h_2 + 1$),
- $W_R^{\text{hi}} = (r_0, r_1, \dots, r_{h_1 - 1})$ with $r_i = r_0 - i$ (contiguous, size $h_1$),
- $W_R^{\text{lo}} = (r'_0, r'_1, \dots, r'_{h_2 - 1})$ with $r'_j = r_0 - h_1 - 1 - j$ (contiguous, size $h_2$, separated from $W_R^{\text{hi}}$ by a single hole at $r_0 - h_1$),

with `cur` $= r_0$, bag sum $L_0 + R_0 = S_0 := r_0 + \ell_0 - 1$, and all $s(w) \ge 2$ even. Then Stage 2 completes gracefully.

*Proof.* Notice that $r_i + \ell_i = S_0 + 1$ for every $0 \le i \le h_1 - 1$, $r_i + \ell_{i+1} = S_0 + 2$, and $r'_0 + \ell_{h_1} = (r_0 - h_1 - 1) + (\ell_0 + h_1) = r_0 + \ell_0 - 1 = S_0$.

1. **Consume $(W_R^{\text{hi}}[0..h_1-2], W_L^{\text{rem}}[0..h_1-2])$ in $(h_1 - 1)/2$ 4-vertex blocks:** For $i = 0, 2, \dots, h_1 - 3$, we start at `cur` $= r_i$ with sum $S_0$ and apply Lemma 4(3):
   - $r_i \xrightarrow{1} \ell_i$ (sum $S_0+1, \delta=+1$), $\ell_i \xrightarrow{s(\ell_i)} r_i$ (sum $S_0+1, \delta=0$), $r_i \xrightarrow{s(r_i)-1} \ell_{i+1}$ (sum $S_0+2, \delta=+1$);
   - $\ell_{i+1} \xrightarrow{1} r_{i+1}$ (sum $S_0+1, \delta=-1$), $r_{i+1} \xrightarrow{s(r_{i+1})} \ell_{i+1}$ (sum $S_0+1, \delta=0$), $\ell_{i+1} \xrightarrow{s(\ell_{i+1})-1} r_{i+2}$ (sum $S_0, \delta=-1$).
   Each block finishes $\{r_i, \ell_i, r_{i+1}, \ell_{i+1}\}$ and restores sum $S_0$ at $r_{i+2}$.
2. **Cross the single hole at $r_0 - h_1$:** Arriving at $r_{h_1 - 1}$ with sum $S_0$, execute:
   - $r_{h_1-1} \xrightarrow{1} \ell_{h_1-1}$ (sum $S_0+1, \delta=+1$), $\ell_{h_1-1} \xrightarrow{s(\ell_{h_1-1})} r_{h_1-1}$ (sum $S_0+1, \delta=0$), $r_{h_1-1} \xrightarrow{s(r_{h_1-1})-1} \ell_{h_1}$ (sum $S_0+2, \delta=+1$);
   - $\ell_{h_1} \xrightarrow{s(\ell_{h_1})} r'_0$: since $\ell_{h_1} + r'_0 = S_0$, we have $\delta = S_0 - (S_0 + 2) = -2$ (even), and $s(\ell_{h_1}) \ge 2 = |-2|$ is even! Thus $\ell_{h_1}$ is finished in one step and `cur` lands at $r'_0$ with sum $S_0$.
3. **Finish $(W_R^{\text{lo}}, W_L^{\text{rem}}[h_1+1 .. h_1+h_2])$:** The remaining sets are $W_R^{\text{lo}}$ (size $h_2$, starting at $r'_0$) and $W_L'' = [\ell_{h_1+1}, \ell_{h_1+h_2}]$ (size $h_2$, starting at $\ell_{h_1+1}$). Since $r'_0 + \ell_{h_1+1} = S_0 + 1$, the current sum $S_0 = (r'_0 + \ell_{h_1+1}) - 1$ matches **Lemma 5a (Right start)** with $|W_R^{\text{lo}}| = |W_L''| = h_2$, completing Stage 2. $\square$

---

#### Lemma 5d (Exact Closed-Form Formula for $D=3, m=(2,1,1), s=((2a,2b),(2),(2))$)
For any integers $a, b \ge 1$, the complete diameter-$6$ tree with $m=3$ branches $S_1 = (2a, 2b)$, $S_2 = (2)$, $S_3 = (2)$ ($n = 11 + 2a + 2b$ edges) admits a $0$-centered graceful labeling.

*Proof.* Note $n = 11 + 2a + 2b$ is odd, so $(n+1)/2 = 6 + a + b$ and $(n-1)/2 = 5 + a + b$. Define the interval
$$Y = \left[\frac{n+1}{2} - b,\; \frac{n-1}{2} + b\right] = [6 + a,\; 5 + a + 2b].$$
Since $a, b \ge 1$ and $n = 11 + 2a + 2b$, we have $n - 6 = 5 + 2a + 2b$, so $Y$ has cardinality $2b$ and satisfies $7 \le 6 + a \le 5 + a + 2b = n - 6 - a \le n - 7 < n - 6$, hence $Y \subseteq [7, n - 7] \subset [7, n - 6]$. Define
$$X = \{4\} \cup ([7, n - 6] \setminus Y) = \{4\} \cup [7, 5 + a] \cup [6 + a + 2b, n - 6].$$
Then $|X| = 1 + (a - 1) + ((n - 6) - (6 + a + 2b) + 1) = a + a = 2a$. Notice that $\{0, 1, 2, 3, 5, 6, n-5, n-4, n-3, n-2, n-1, n\} \sqcup X \sqcup Y = \{0, 1, \dots, n\}$ (since $n \ge 15$, all $12$ named labels are distinct and disjoint from $X \cup Y \subseteq \{4\} \cup [7, n-6]$).

Construct the tree $T$ on $\{0, 1, \dots, n\}$ with center $c = 0$ and edges:
- Center $0$ adjacent to $\{2, n - 1, n\}$: differences $\{2, n - 1, n\}$.
- Branch $S_2$: $n - 1$ adjacent to $1$, and $1$ adjacent to $\{n - 5, n - 4\}$: differences $\{n - 2, n - 6, n - 5\}$.
- Branch $S_3$: $2$ adjacent to $n - 2$, and $n - 2$ adjacent to $\{5, 6\}$: differences $\{n - 4, n - 7, n - 8\}$.
- Branch $S_1$: $n$ adjacent to $\{3, n - 3\}$ (differences $\{n - 3, 3\}$); $n - 3$ adjacent to $Y$ (differences $\{(n - 3) - y : y \in Y\} = [3 + a,\; 2 + a + 2b]$, since $(n - 3) - (5 + a + 2b) = 3 + a$ and $(n - 3) - (6 + a) = 2 + a + 2b$); and $3$ adjacent to $X$:
  - $3 - 4$: difference $1$;
  - $3$ to $[7, 5 + a]$: differences $[4,\; 2 + a]$ (empty if $a = 1$);
  - $3$ to $[6 + a + 2b,\; n - 6]$: differences $[3 + a + 2b,\; n - 9]$.

Check the union of all edge differences:
$$\{1\} \cup \{2\} \cup \{3\} \cup [4, 2 + a] \cup [3 + a, 2 + a + 2b] \cup [3 + a + 2b, n - 9] \cup \{n - 8, n - 7, n - 6, n - 5, n - 4, n - 3, n - 2, n - 1, n\} = \{1, 2, \dots, n\}.$$
All intervals are pairwise disjoint and $[3 + a + 2b, n - 9]$ is nonempty because $n - 9 = 2 + 2a + 2b = (3 + a + 2b) + (a - 1) \ge 3 + a + 2b$ for all $a \ge 1$. The resulting graph is a tree isomorphic to $((2a, 2b), (2), (2))$ with $f(c) = 0$. $\square$

---

### Lemma 6 (Single-Branch $0$-Centered Construction)

Let $T' = \{c\} \cup A_1$ be a tree rooted at $c$ with a single height-$3$ branch $A_1 = (a_1; p_1, S_1)$ where $p_1 \ge 0$, $m_1^+ = |S_1| \ge 1$, and $m_1 = p_1 + m_1^+$. Then $T'$ admits a $0$-centered graceful labeling in each of the following three cases:
1. **(Caterpillar branch, $m_1^+ = 1$):** Arbitrary $s_1 \ge 1$ and arbitrary $p_1 \ge 0$.
2. **(Odd $m_1$):** Arbitrary $p_1 \ge 0$ and *completely arbitrary* mixed odd and even $s(w) \ge 1$ in $S_1$.
3. **(Even $m_1 \ge 4$, all even $s(w) \ge 2$):** All $s(w) \ge 2$ in $S_1$ are even, and there exists $\operatorname{bal} \in \{0, 1, 2\}$ with $m_1^+ \equiv \operatorname{bal} \pmod 2$, $k_R = (m_1^+ - \operatorname{bal})/2 \in [1, m_1/2 - 1]$, $k_L = k_R + \operatorname{bal} \in [2, m_1/2 + 1]$, and $\max(S_1) \ge 4$ if $(k_L, k_R) = (3, 1)$.

*Proof.* Let $n' = 1 + m_1 + \sum_{s \in S_1} s$.
(1) Directly given by Case 3(a) of Lemma 3 with $r = 0$, $\ell = p_1$, $s = s_1$: $h(c) = 0$ is a $0$-centered $\alpha$-labeling of $T'$.

(2) Start from $K_{1, n'}$ rooted at $c = 0$. Execute Lemma 1(4) step $0 \xrightarrow{1} n'$ ($\Delta_0 = 1$, $p_0 = 0, q_0 = 1$): $c = 0$ keeps only $a_1 = n'$ and $n'$ receives $[1, n' - 1]$ (sum $n'$). Execute Lemma 1(3) step $n' \xrightarrow{m_1} 1$ (new sum $n' + 1$, $\delta = +1$ odd, $m_1 \ge 1$ odd): $n'$ retains $W_L = [1, (m_1+1)/2]$ and $W_R = [n' - (m_1-1)/2, n' - 1]$ (`cur` $= 1$, sum $n' + 1$, $|W_L| - |W_R| = 1$). Order $W_L \cup W_R$ as the alternating chain $C = (1, n'-1, 2, n'-2, \dots, (m_1+1)/2)$, assign all odd entries of $S_1$ to the prefix of $C$, all even entries of $S_1$ immediately after, and $0$ ($L_2$-leaves) to the last $p_1$ entries of $C$. By **Lemma 5a (Left start)**, Stage 2 completes gracefully with $f'(c) = 0$.

(3) Start with $0 \xrightarrow{1} n'$ (`cur` $= n'$, bag $[1, n'-1]$, sum $n'$), then execute $n' \xrightarrow{m_1} 2$ (new sum $n' + 2$, $\delta = +2$ even, $m_1 \ge 4$ even): $n'$ retains $W_L^{\text{all}} = [1, m_1/2 + 1]$ and $W_R^{\text{all}} = [n' - m_1/2 + 1, n' - 1]$ (`cur` $= 2$, sum $n' + 2$). Assign the $m_1^+$ non-leaf stars to the outermost contiguous subsets $W_L = [1, k_L] \subseteq W_L^{\text{all}}$ and $W_R = [n' - k_R, n' - 1] \subseteq W_R^{\text{all}}$ (placing a star of size $\ge 4$ at $n' - 1$ if $(k_L, k_R) = (3, 1)$), and leave the remaining $p_1$ inner vertices of $W_L^{\text{all}} \cup W_R^{\text{all}}$ as $L_2$-leaves. Since $w_{L,0} = 1, w_{R,0} = n' - 1$ satisfy $S_* = n'$ and `cur` $= 2 = w_{L,0} + 1$ with sum $S_* + 2$, **Lemma 5b (Left)** completes Stage 2 with $f'(c) = 0$. $\square$

---

## 3. Main Theorem 1: All-Even-$s(w)$ Diameter-6 Trees (Odd $m$, Height-$2$ Stars, and Even $m$)

We first establish a reusable **Odd-Block Engine (Proposition 3.1)** that simultaneously proves Theorem 1A (all odd $m \ge 3$) and serves as the exact reduction target for Theorem 1C (even $m \ge 4$).

### Proposition 3.1 (Unified Odd-Block Engine for All-Even $s(w) \ge 2$)

Suppose a TransferBag state on $\{0, \dots, n_0\}$ has already processed an initial set of $L_1$-vertices (with zero holes and net left-minus-right balance $0$, depositing $r_{\text{prev}} \ge 0$ vertices on $W_R$), leaving an unvisited odd-sized block of $D_{\text{rem}} = 2d + 1$ vertices in $L_1$:
$$L_{\text{rem}} = [L_{\text{start}}, q_{\text{edge}}] \text{ (size } d\text{)}, \qquad R_{\text{rem}} = [R_{\text{lo}}, R_{\text{end}}] \text{ (size } d + 1, \; R_{\text{lo}} = R_{\text{end}} - d\text{)},$$
with `cur` $= R_{\text{end}}$, bag sum $S_* := w_{L,0} + w_{R,0}$, $R_{\text{end}} + L_{\text{start}} = S_* + 1$, $q_{\text{edge}} + 1 = w_{L,0}$, and $R_{\text{lo}} - 1 = w_{R,0}$. Let the remaining $D_{\text{rem}}$ pure branches consist of $O$ odd-degree branches and $E$ even-degree branches ($O + E = 2d + 1$), all having even $s(w) \ge 2$, and let $M_{\text{tot}}$ be the total number of $L_2$-vertices across all branches (already processed plus remaining). Assume:
- If $E \equiv 1 \pmod 4$, then $M_{\text{tot}} \ge 4$, and moreover $s(w_{R,0}) \ge 4$ when $M_{\text{tot}} = 4$.
- If $E \equiv 3 \pmod 4$ and $O = 0$, then there exists an index $i^* \in \{1, \dots, E\}$ among the remaining even branches such that $m_{i^*}/2 \equiv r_{\text{prev}} + \sum_{i=1}^E (m_i/2) \pmod 2$.

Then the remaining $D_{\text{rem}}$ branches and all $M_{\text{tot}}$ vertices of $L_2$ are completed gracefully.

*Proof.* Note that for every $0 \le j \le d$, $(R_{\text{end}} - j) + (L_{\text{start}} + j) = S_* + 1$, and $(R_{\text{end}} - j - 1) + (L_{\text{start}} + j) = S_*$. We split on $E \bmod 4$:

1. **Case $E \equiv 0 \pmod 4$** (so $t = E/2$ is even and $O = 2(d - t) + 1 \ge 1$):
   - Process all $E$ even branches in $t/2$ four-vertex blocks ($p = 0, 2, \dots, t - 2$) via **Lemma 4(3)** on $(R_{\text{end}}-p, L_{\text{start}}+p, L_{\text{start}}+p+1, R_{\text{end}}-p-1)$ exiting to $R_{\text{end}}-p-2$. After all $t/2$ blocks, `cur` $= R_{\text{end}} - t$, sum $= S_*$, net balance $= 0$.
   - Process the first $2(d - t)$ odd branches ($j = t, t + 1, \dots, d - 1$): $R_{\text{end}} - j \xrightarrow{m} L_{\text{start}} + j$ (sum $S_* + 1, \delta = +1$), then $L_{\text{start}} + j \xrightarrow{m'} R_{\text{end}} - j - 1$ (sum $S_*, \delta = -1$). Net balance remains $0$, arriving at $R_{\text{lo}}$ with sum $S_*$.
   - Process the last odd branch at $R_{\text{lo}}$: $R_{\text{lo}} \xrightarrow{m} w_{L,0}$. Since $R_{\text{lo}} + w_{L,0} = (R_{\text{end}} - d) + (L_{\text{start}} + d) = S_* + 1$, $\delta = +1$ (odd), depositing all $m$ children and yielding zero holes with $|W_L| - |W_R| = +1$ (so $|W_L| = k + 1, |W_R| = k$ where $k = (M_{\text{tot}} - 1)/2$), `cur` $= w_{L,0}$, sum $S_* + 1$. **Lemma 5a (Left start)** completes Stage 2.

2. **Case $E \equiv 2 \pmod 4$** (so $t = E/2$ is odd and $O = 2(d - t) + 1 \ge 1$):
   - Place one odd branch at $R_{\text{end}}$: $R_{\text{end}} \xrightarrow{m} L_{\text{start}}$ (sum $S_* + 1, \delta = +1$, balance $+1$).
   - Process the $t$ even pairs ($p = 0, 1, \dots, t - 1$) alternating Lemma 4(2) and Lemma 4(1):
     - For even $p$: $L_{\text{start}}+p \xrightarrow{1} R_{\text{end}}-p-1 \xrightarrow{m'} L_{\text{start}}+p \xrightarrow{m-1} R_{\text{end}}-p-2$ (sum drops $S_*+1 \to S_* \to S_* \to S_*-1$, balance changes $+1 \to -1$).
     - For odd $p$: $R_{\text{end}}-p-1 \xrightarrow{1} L_{\text{start}}+p \xrightarrow{m'} R_{\text{end}}-p-1 \xrightarrow{m-1} L_{\text{start}}+p+1$ (sum rises $S_*-1 \to S_* \to S_* \to S_*+1$, balance changes $-1 \to +1$).
     Since $t$ is odd, the last pair has even $p = t - 1$, exiting at $R_{\text{end}} - t - 1$ with sum $S_* - 1$ and net balance $-1$. (If $t = d$, then $R_{\text{end}} - d - 1 = R_{\text{lo}} - 1 = w_{R,0}$, so Stage 1 is already complete!)
   - If $t < d$, process the remaining $2(d - t)$ odd branches ($j = t, \dots, d - 1$): $R_{\text{end}} - j - 1 \xrightarrow{m} L_{\text{start}} + j$ (sum $S_*, \delta = +1$), then $L_{\text{start}} + j \xrightarrow{m'} R_{\text{end}} - j - 2$ (sum $S_* - 1, \delta = -1$). For $j = d - 1$, $R_{\text{end}} - d - 1 = w_{R,0}$.
   - In both subcases we land at `cur` $= w_{R,0}$ with sum $S_* - 1$, zero holes, and $|W_R| - |W_L| = +1$. **Lemma 5a (Right start)** completes Stage 2.

3. **Case $E \equiv 1 \pmod 4$** (so $t = (E - 1)/2$ is even and $O = 2(d - t)$ is even):
   - Process all $O/2$ pairs of odd branches ($j = 0, \dots, O/2 - 1$): $R_{\text{end}} - j \xrightarrow{m} L_{\text{start}} + j$ ($\delta = +1$), $L_{\text{start}} + j \xrightarrow{m'} R_{\text{end}} - j - 1$ ($\delta = -1$), preserving sum $S_*$ and net balance $0$.
   - Process the first $E - 1 = 2t$ even branches in $t/2$ four-vertex blocks via Lemma 4(3), preserving sum $S_*$ and net balance $0$ and arriving at $R_{\text{lo}}$.
   - Process the last even branch at $R_{\text{lo}}$: $R_{\text{lo}} \xrightarrow{m} w_{L,0} + 1$. Since $R_{\text{lo}} + (w_{L,0} + 1) = S_* + 2$, we have $\delta = +2$ (even) and $m \ge 2 = |\delta|$ (even), so $R_{\text{lo}}$ retains $m$ children with net balance $+2$. Thus we land at `cur` $= w_{L,0} + 1$ with sum $S_* + 2$, zero holes, $|W_L| = k + 2$, and $|W_R| = k$ where $k = M_{\text{tot}}/2 - 1 \ge 1$ (since $M_{\text{tot}} \ge 4$ is even by hypothesis; and when $k = 1$, i.e., $M_{\text{tot}} = 4$, our hypothesis gives $s(w_{R,0}) \ge 4$). **Lemma 5b (Left)** completes Stage 2.

4. **Case $E \equiv 3 \pmod 4$:**
   - **Subcase 4(a) ($O \ge 2$):** Note $t = (E - 1)/2$ is odd and $O = 2(d - t) \ge 2$ is even. Place one odd branch at $R_{\text{end}} \to L_{\text{start}}$ (sum $S_* + 1$, balance $+1$), then process the first $E - 1 = 2t$ even branches in $t$ alternating pairs (exactly as in Case 2), arriving at $R_{\text{end}} - t - 1$ with sum $S_* - 1$ and balance $-1$. Process the next $O - 2$ odd branches in pairs ($j = t, \dots, d - 2$): $R_{\text{end}} - j - 1 \to L_{\text{start}} + j \to R_{\text{end}} - j - 2$, arriving at $R_{\text{lo}}$ with sum $S_* - 1$ and balance $-1$. Now place the last odd branch at $R_{\text{lo}} \to q_{\text{edge}}$ (sum $R_{\text{lo}} + q_{\text{edge}} = (R_{\text{end}}-d) + (L_{\text{start}}+d-1) = S_*$, $\delta = +1$, balance $0$), and place the last even branch at $q_{\text{edge}} \to w_{R,0} - 1$ (sum $q_{\text{edge}} + (w_{R,0}-1) = (w_{L,0}-1) + (w_{R,0}-1) = S_* - 2$, $\delta = -2$ even, balance $-2$). Thus we arrive at `cur` $= w_{R,0} - 1$ with sum $S_* - 2$, zero holes, $|W_L| = k$, $|W_R| = k + 2$ where $k = M_{\text{tot}}/2 - 1 \ge 2$ (since $E \ge 3, O \ge 2 \implies M_{\text{tot}} \ge 3\cdot 2 + 2\cdot 1 = 8 \implies k \ge 3$). **Lemma 5b (Right mirror)** completes Stage 2.
   - **Subcase 4(b) ($O = 0$, so $E = 2d + 1 \equiv 3 \pmod 4$ and $t = d$ is odd):** Choose $i^*$ satisfying $m_{i^*}/2 \equiv r_{\text{prev}} + \sum_{i=1}^E (m_i/2) \pmod 2$ and place branch $i^*$ last (at $R_{\text{lo}}$). Process the remaining $E - 1 = 2t$ even branches in $t$ alternating Lemma 4 pairs starting from $R_{\text{end}}$ (sum $S_*$):
     - For even $p \in \{0, 2, \dots, t - 1\}$: Lemma 4(1) on $(R_{\text{end}}-p, L_{\text{start}}+p)$ exiting to $L_{\text{start}}+p+1$ (sum $S_* \to S_* + 2$, balance $0 \to +2$).
     - For odd $p \in \{1, 3, \dots, t - 2\}$: Lemma 4(2) on $(L_{\text{start}}+p, R_{\text{end}}-p)$ exiting to $R_{\text{end}}-p-1$ (sum $S_* + 2 \to S_*$, balance $+2 \to 0$).
     Since $t$ is odd, the final pair has $p = t - 1 = d - 1$ (even), exiting directly to $L_{\text{start}} + d = q_{\text{edge}} + 1 = w_{L,0}$ with sum $S_* + 2$ and net balance $+2$! Notice that every vertex of $L_1$ except $R_{\text{lo}}$ is complete, and the number of $W_R$-vertices deposited so far is exactly
     $$h_1 = r_{\text{prev}} + \sum_{i \neq i^*} \frac{m_i}{2} - 1$$
     (each even pair $p$ puts $m_u/2 - 1 + m_v/2$ on $W_R$ when $p$ is even and $m_v/2 + 1 + m_u/2$ on $W_R$ when $p$ is odd, so consecutive $(p, p+1)$ pairs contribute $\sum m/2$, and the final unpaired even $p = t - 1$ contributes $-1$). By our choice of $i^*$,
     $$h_1 = \left(r_{\text{prev}} + \sum_{i=1}^E \frac{m_i}{2}\right) - \frac{m_{i^*}}{2} - 1 \equiv 0 - 1 \equiv 1 \pmod 2,$$
     so $h_1 \ge 1$ is strictly **odd**! (Note $h_1 \ge 1$ because $E \ge 3$ and every $m_i \ge 2 \implies \sum_{i \neq i^*} m_i/2 \ge 2 \implies h_1 \ge 1$.)

     Now execute the **Shell-Bounce** on $R_{\text{lo}}$:
     - $w_{L,0} \xrightarrow{1} R_{\text{lo}}$: since $w_{L,0} + R_{\text{lo}} = S_* + 1$, $\delta = (S_* + 1) - (S_* + 2) = -1$, so $w_{L,0}$ retains $1$ leaf at the right end `hole` $= R$ of the current bag (creating a single 1-element leaf-hole separating $W_R^{\text{hi}}$ of size $h_1$ above `hole` from subsequent $W_R$-vertices below `hole`).
     - $R_{\text{lo}} \xrightarrow{m_{i^*}} w_{L,0}$: $\delta = 0$, $m_{i^*} \ge 2$ even, so $R_{\text{lo}}$ retains $h_2 := m_{i^*}/2 \ge 1$ vertices on $W_L$ and $h_2$ vertices on $W_R$ strictly below `hole` (forming $W_R^{\text{lo}}$ of size $h_2$), leaving total $W_L$-count $h_1 + h_2 + 2$ (including $w_{L,0}$) and `cur` $= w_{L,0}$ at sum $S_* + 1$.
     - $w_{L,0} \xrightarrow{s(w_{L,0}) - 1} w_{R,0}$: since $w_{L,0} + w_{R,0} = S_*$, $\delta = -1$ (odd) and $s(w_{L,0}) - 1 \ge 1$ is odd, so $w_{L,0}$ is complete (total $1 + (s(w_{L,0})-1) = s(w_{L,0})$ leaves) and `cur` lands at $w_{R,0}$ with sum $S_*$.

     Let $W_L^{\text{rem}} = W_L \setminus \{w_{L,0}\}$ (contiguous starting at $w_{L,0} + 1$, size $h_1 + h_2 + 1$). Note $w_{R,0} + (w_{L,0} + 1) - 1 = S_*$. By **Lemma 5c**, Stage 2 completes gracefully. $\square$

---

### Theorem 1A (Complete Odd-$m$ All-Even-$s(w)$ Diameter-6 Theorem)

Let $T = (c; A_1, \dots, A_m; \emptyset; \ell_1, \dots, \ell_r)$ be a diameter-$6$ tree with $k = 0$, $p_i = 0$ for all $i$, **odd** $m = 2q + 1 \ge 3$, arbitrary child counts $m_1, \dots, m_m \ge 1$ (odd or even), arbitrary **even** $L_3$-leaf counts $s(w) \ge 2$ for every $w \in L_2$, and arbitrary $r \ge 0$ leaves at $c$. Then $T$ admits a $0$-centered graceful labeling.

*Proof.* By **Lemma 2**, it suffices to construct a $0$-centered graceful labeling of the $r = 0$ core $T_0$ on $n_0$ edges. Let $O$ and $E$ be the numbers of odd-$m_i$ and even-$m_i$ branches ($O + E = m = 2q + 1$).

- **Corner Case ($m = 3, E = 1, m_1 = 2, m_2 = m_3 = 1$, and $s(w_{2,1}) = s(w_{3,1}) = 2$):** Directly proved by **Lemma 5d**.
- **All Remaining Cases:** Start from $K_{1, n_0}$ rooted at $c = 0$ and execute the Lemma 1(4) step $0 \xrightarrow{m} n_0$: since $\Delta_0 = n_0 + 1 - n_0 = 1$ and $m = 2q + 1$ is odd, $p_0 = q$ and $q_0 = q + 1$, so $c = 0$ permanently retains $L_1 = [1, q] \cup [n_0 - q, n_0]$ (size $2q + 1 = m$) and $n_0$ receives $[q + 1, n_0 - q - 1]$ with sum $n_0$. Set $L_{\text{start}} = 1, q_{\text{edge}} = q, R_{\text{end}} = n_0, w_{L,0} = q + 1, w_{R,0} = n_0 - q - 1, S_* = n_0, r_{\text{prev}} = 0$.

  Check the two extra hypotheses of Proposition 3.1:
  - When $E \equiv 1 \pmod 4$: since $m \ge 3$ and $E \ge 1$, at least one branch has $m_i \ge 2$ and at least two other branches have $m_j \ge 1$, so $M_{\text{tot}} \ge 2 + 1 + 1 = 4$. Equality $M_{\text{tot}} = 4$ occurs only when $m = 3$ and $(m_1, m_2, m_3) = (2, 1, 1)$. Because we excluded the Lemma 5d corner above, at least one of the two $m_i = 1$ branches has $s \ge 4$. Placing that branch at $v = 1$ (the second odd step $1 \xrightarrow{1} n_0 - 1$ with $\delta = -1$, so $p = 0, q = 1$) deposits its unique child at $R = n_0 - q - 1 = w_{R,0}$, guaranteeing $s(w_{R,0}) \ge 4$.
  - When $E \equiv 3 \pmod 4$ and $O = 0$: we need $i^* \in \{1, \dots, E\}$ with $m_{i^*}/2 \equiv \sum_{i=1}^E (m_i/2) \pmod 2$. Because $E$ is **odd**, it is impossible for every $m_i/2$ to differ in parity from $\sum_{i=1}^E (m_i/2)$: if all $m_i/2$ have the same parity $b \in \{0, 1\}$, then $\sum_{i=1}^E (m_i/2) \equiv E \cdot b \equiv b \pmod 2$, so every $i^*$ matches; if two branches have opposite parities of $m_i/2$, one of them necessarily matches $\sum_{i=1}^E (m_i/2) \pmod 2$.

  Hence **Proposition 3.1** applies to every remaining instance and yields a $0$-centered graceful labeling of $T_0$. $\square$

---

### Theorem 1B (Arbitrary Height-$2$ Stars with All-Even $s(w) \ge 2$)

Let $T = (c; A_1, \dots, A_m; B_1, \dots, B_k; \ell_1, \dots, \ell_r)$ ($m \ge 1$, $k \ge 1$, so $T$ has height $3$ from $c$ and diameter $6$ whenever $m \ge 2$, or serves as a height-$3$ core for Theorem 2D when $m = 1$) have $p_i = 0$ for all $i$, $k \ge 1$ height-$2$ stars ($t_j \ge 1$), odd $D = m + k = 2q + 1 \ge 3$, even $E_A$, arbitrary even $s(w) \ge 2$ in $A_1, \dots, A_m$, and arbitrary $r \ge 0$ leaves at $c$. Set $M_A = \sum_{i=1}^m m_i$. Then $T$ admits a $0$-centered graceful labeling in each of the following four cases:
- **(B1)** $E_A \equiv 0 \pmod 4$ and $O_A$ even (so $k$ is odd): for **all** $(O_B, E_B)$ (all four residues of $E_B \bmod 4$, including $O_B = 0$), provided $M_A \ge 4$ when $E_B$ is odd.
- **(B2)** $E_A \equiv 2 \pmod 4$ and $O_A \ge 2$ even (so $k$ is odd): for **all** $(O_B, E_B)$ (all four residues of $E_B \bmod 4$, including $O_B = 0$).
- **(B3)** $E_A \equiv 0 \pmod 4$ and $O_A$ odd (so $k$ is even): whenever $E_B \equiv 0 \pmod 4$, OR ($E_B \equiv 1 \pmod 4$ and $M_A \ge 3$).
- **(B4)** $E_A \equiv 2 \pmod 4$ and $O_A$ odd (so $k$ is even): whenever $E_B \equiv 0 \pmod 4$, OR ($E_B \equiv 1 \pmod 4$ and $M_A \ge 3$).

*Proof.* Peel the $r$ center leaves by **Lemma 2**, leaving $T_0$ on $n_0$ edges. Start $0 \xrightarrow{D} n_0$ so $L_1 = [1, q] \cup [n_0 - q, n_0]$ (`cur` $= n_0$, sum $n_0$). In all four cases we process **all** height-$3$ branches $A_1, \dots, A_m$ first and **all** height-$2$ stars $B_1, \dots, B_k$ last. Because every Lemma 1 step deposits children at the outer ends of the shrinking bag $[L, R]$, all $M_A$ children of $A_1, \dots, A_m$ form two zero-hole outer intervals $W_L(A) = [q + 1, q + k_L]$ and $W_R(A) = [n_0 - q - k_R, n_0 - q - 1]$, while every leaf of every $B_j$ lands strictly inside $(q + k_L, n_0 - q - k_R)$ and is never touched by Stage 2.

- **Case (B1):** Process $E_A$ even $A$-branches in $E_A/4$ Lemma 4(3) four-tuples, then $O_A$ odd $A$-branches in $O_A/2$ pairs ($u \to v \to u - 1$). Setting $b = E_A/2 + O_A/2$, all $A$-branches finish with `cur` $= n_0 - b$ (sum $n_0$) and $k_L = k_R = k_A := M_A / 2$. The remaining $k$ vertices of $L_1$ form the odd block $[b+1, q] \cup [n_0 - q, n_0 - b]$ (sizes $q - b$ and $q - b + 1$). Process the $B$-stars on this odd block using the exact four Stage-1 schedules of Proposition 3.1:
  - $E_B \equiv 0 \pmod 4$: ends at `cur` $= q + 1$ (sum $n_0 + 1$); **Lemma 5a (Left start)** finishes $W_L(A) \cup W_R(A)$ since $k_L = k_R$.
  - $E_B \equiv 2 \pmod 4$: ends at `cur` $= n_0 - q - 1$ (sum $n_0 - 1$); **Lemma 5a (Right start)** finishes $W_L(A) \cup W_R(A)$ since $k_L = k_R$.
  - $E_B \equiv 1 \pmod 4$: ends at `cur` $= q + 2$ (sum $n_0 + 2$); since $k_A = M_A/2 \ge 2$, **Lemma 5b (Left)** with $\operatorname{bal} = 0$ finishes $W_L(A) \cup W_R(A)$.
  - $E_B \equiv 3 \pmod 4, O_B \ge 2$: ends at `cur` $= n_0 - q - 2$ (sum $n_0 - 2$); **Lemma 5b (Right mirror)** with $\operatorname{bal} = 0$ finishes $W_L(A) \cup W_R(A)$.
  - $E_B \equiv 3 \pmod 4, O_B = 0$: the $t_B = (k - 1)/2$ (odd) alternating Lemma 4 pairs of $B$-stars exit to `cur` $= q + 1 \in W_L(A)$ (sum $n_0 + 2$). Execute the Shell-Bounce $q + 1 \xrightarrow{1} n_0 - q$ (sum $n_0 + 1, \delta = -1$: the single bounce leaf of $q + 1$ lands at $R < n_0 - q - k_A$, **strictly inside the $B$-star leaves**, creating **zero holes** in $W_R(A)$!), $n_0 - q \xrightarrow{t_{\text{last}}} q + 1$ ($\delta = 0$, finishing the last $B$-star), and $q + 1 \xrightarrow{s(q+1)-1} n_0 - q - 1$ (sum $n_0, \delta = -1$, finishing $q + 1$). Now `cur` $= n_0 - q - 1$ (sum $n_0 = (q + 2) + (n_0 - q - 1) - 1$) with zero-hole sets $W_R(A)$ (size $k_A$) and $W_L(A) \setminus \{q + 1\} = [q + 2, q + k_A]$ (size $k_A - 1$), so **Lemma 5a (Right start)** finishes Stage 2!

- **Case (B2):** Place one odd $A$-branch at $n_0 \to 1$ ($\delta = +1$, balance $+1$), then $t_A = E_A/2$ (odd) alternating Lemma 4 pairs (arriving at $n_0 - t_A - 1$, sum $n_0 - 1$, balance $-1$), then the second odd $A$-branch $n_0 - t_A - 1 \to t_A + 1$ (sum $n_0, \delta = +1$, restoring balance $0$), and finally the remaining $(O_A - 2)/2$ odd $A$-pairs $v \to u \to v + 1$ ($\delta = -1, +1$, preserving sum $n_0$ and balance $0$). Setting $b_L = t_A + 1 + (O_A - 2)/2$, $d = q - b_L$, and $R_{\text{top}} = n_0 - b_L - 1$, we have $k_L = k_R = k_A = M_A/2 \ge 3$ (since $O_A \ge 2, E_A \ge 2 \implies M_A \ge 6$), and the remaining $k = 2d + 1$ vertices of $L_1$ form the left-dominant odd block $[b_L, q]$ (size $d + 1$) $\cup$ $[n_0 - q, R_{\text{top}}]$ (size $d$) starting at `cur` $= b_L$ (sum $n_0$, with $(b_L + j) + (R_{\text{top}} - j) = n_0 - 1$):
  - $E_B \equiv 0 \pmod 4$: process $E_B/4$ four-tuples via Lemma 4(3) (Lemma 4(2) on $(b_L + p, R_{\text{top}} - p) \to R_{\text{top}} - p - 1$ followed by Lemma 4(1) on $(R_{\text{top}} - p - 1, b_L + p + 1) \to b_L + p + 2$, preserving sum $n_0$), then $(O_B - 1)/2$ odd pairs $v \to u \to v + 1$ ($\delta = -1, +1$), then final odd star $q \xrightarrow{t} n_0 - q - 1$ (sum $n_0 - 1, \delta = -1$); **Lemma 5a (Right start)** finishes $W_L(A) \cup W_R(A)$.
  - $E_B \equiv 2 \pmod 4$: process one odd star $b_L \to R_{\text{top}}$ (sum $n_0 - 1, \delta = -1$), then $t_B = E_B/2$ (odd) alternating Lemma 4 pairs (even $p$: Lemma 4(1) from $R_{\text{top}} - p$ to $b_L + p + 2$; odd $p$: Lemma 4(2) from $b_L + p + 1$ to $R_{\text{top}} - p - 1$), exiting at $b_L + t_B + 1$ (sum $n_0 + 1$), then the remaining $(O_B - 1)/2$ odd pairs $v \to u \to v + 1$ exiting at `cur` $= q + 1$ (sum $n_0 + 1$); **Lemma 5a (Left start)** finishes Stage 2.
  - $E_B \equiv 1 \pmod 4$: process $O_B/2$ odd pairs $v \to u \to v + 1$ ($\delta = -1, +1$), then $(E_B - 1)/4$ four-tuples (preserving sum $n_0$, arriving at `cur` $= q$), then final even star $q \xrightarrow{t} n_0 - q - 2$ (sum $n_0 - 2, \delta = -2$ even); since $k_A \ge 3$, **Lemma 5b (Right mirror)** with $\operatorname{bal} = 0$ finishes Stage 2.
  - $E_B \equiv 3 \pmod 4, O_B \ge 2$: place one odd star $b_L \to R_{\text{top}}$ (sum $n_0 - 1, \delta = -1$), then $t_B = (E_B - 1)/2$ (odd) alternating Lemma 4 pairs exiting at $b_L + t_B + 1$ with sum $n_0 + 1$, then $(O_B - 2)/2$ odd pairs ($j = t_B, \dots, d - 2$: $b_L + j + 1 \xrightarrow{t} R_{\text{top}} - j$ at sum $n_0$, $\delta = -1$, followed by $R_{\text{top}} - j \xrightarrow{t'} b_L + j + 2$ at sum $n_0 + 1$, $\delta = +1$), ending at `cur` $= b_L + d = q$ with sum $n_0 + 1$ and $R_{\text{top}} - (d - 1) = n_0 - q$ remaining. Now execute $q \xrightarrow{t_{\text{odd}}} n_0 - q$ (sum $n_0, \delta = -1$) and $n_0 - q \xrightarrow{t_{\text{even}}} q + 2$ (sum $n_0 + 2, \delta = +2$ even). Since $k_A \ge 3$, **Lemma 5b (Left)** with $\operatorname{bal} = 0$ finishes Stage 2.
  - $E_B \equiv 3 \pmod 4, O_B = 0$: process $t_B = (k - 1)/2$ (odd) alternating Lemma 4 pairs starting from $b_L$ (sum $n_0$): even $p$ applies Lemma 4(2) on $(b_L + p, R_{\text{top}} - p) \to R_{\text{top}} - p - 1$ (sum $n_0 \to n_0 - 2$), odd $p$ applies Lemma 4(1) on $(R_{\text{top}} - p, b_L + p) \to b_L + p + 1$ (sum $n_0 - 2 \to n_0$). Since $t_B = d$ is odd, the final pair ($p = d - 1$ even) exits to $R_{\text{top}} - d = n_0 - q - 1 \in W_R(A)$ at sum $n_0 - 2$. Execute the Shell-Bounce $n_0 - q - 1 \xrightarrow{1} q$ (sum $n_0 - 1, \delta = +1$: the bounce leaf lands at $L > q + k_A$, strictly inside the $B$-star leaves, creating zero holes in $W_L(A)$), $q \xrightarrow{t_{\text{last}}} n_0 - q - 1$ (sum $n_0 - 1, \delta = 0$, finishing the last $B$-star), and $n_0 - q - 1 \xrightarrow{s(n_0 - q - 1) - 1} q + 1$ (sum $n_0, \delta = +1$, finishing $n_0 - q - 1$). Now `cur` $= q + 1$ (sum $n_0 = (q + 1) + (n_0 - q - 2) + 1$) with zero-hole sets $W_L(A)$ (size $k_A$) and $W_R(A) \setminus \{n_0 - q - 1\} = [n_0 - q - k_A, n_0 - q - 2]$ (size $k_A - 1$), so **Lemma 5a (Left start)** finishes Stage 2!

- **Case (B3):** Process $E_A$ even $A$-branches in $E_A/4$ four-tuples (net $0$), then $O_A - 1$ odd $A$-branches in pairs (net $0$), then the final odd $A$-branch $b_u \to b_v$ ($\delta = +1$, sum $n_0 + 1$), giving $k_R = (M_A - 1)/2$ and $k_L = k_R + 1$ ($\operatorname{bal} = +1$). The remaining $k$ (even) $L_1$-vertices form the balanced block $[b_v, q]$ (size $k/2$) $\cup$ $[n_0 - q, b_u - 1]$ (size $k/2$) starting at `cur` $= b_v$ (sum $n_0 + 1$, $b_v + (b_u - 1) = n_0$):
  - If $E_B \equiv 0 \pmod 4$: process $O_B/2$ odd $B$-pairs $v \to u \to v + 1$ ($\delta = -1, +1$, preserving sum $n_0 + 1$), then $E_B/4$ four-tuples via Lemma 4(3) (starting with Lemma 4(2) on $(v, u)$ exiting to $u - 1$ at sum $n_0 - 1$, followed by Lemma 4(1) on $(u - 1, v + 1)$ exiting to $v + 2$ at sum $n_0 + 1$). This exits directly to `cur` $= q + 1$ (sum $n_0 + 1$), where **Lemma 5a (Left start)** finishes $W_L(A) \cup W_R(A)$ ($\operatorname{bal} = +1$).
  - If $E_B \equiv 1 \pmod 4$ (so $O_B \ge 1$ is odd and $M_A \ge 3 \implies k_L \ge 2, k_R \ge 1$): process $(O_B - 1)/2$ odd $B$-pairs and $(E_B - 1)/4$ even $B$-four-tuples (preserving sum $n_0 + 1$ and arriving at `cur` $= q$), then $q \xrightarrow{t_{\text{odd}}} n_0 - q$ (sum $n_0, \delta = -1$) and $n_0 - q \xrightarrow{t_{\text{even}}} q + 2$ (sum $n_0 + 2, \delta = +2$ even). Now **Lemma 5b (Left)** with $\operatorname{bal} = +1$ finishes Stage 2!

- **Case (B4):** Place one odd $A$-branch at $n_0 \to 1$ ($\delta = +1$), then $t_A = E_A/2$ (odd) alternating Lemma 4 pairs (arriving at $n_0 - t_A - 1$, sum $n_0 - 1$, balance $-1$), then $(O_A - 1)/2$ odd $A$-pairs $u \to v \to u - 1$ ($\delta = +1, -1$, preserving sum $n_0 - 1$ and balance $-1$). Thus $k_L = (M_A - 1)/2$ and $k_R = k_L + 1$ ($\operatorname{bal} = -1$), and the remaining $k$ vertices form the balanced block $[n_0 - q, b_u] \cup [b_v, q]$ starting at `cur` $= b_u$ (sum $n_0 - 1$, $b_u + b_v = n_0$):
  - If $E_B \equiv 0 \pmod 4$: process $O_B/2$ odd $B$-pairs $u \to v \to u - 1$ ($\delta = +1, -1$) and $E_B/4$ four-tuples via Lemma 4(3) (Lemma 4(1) followed by Lemma 4(2)), exiting directly to `cur` $= n_0 - q - 1$ (sum $n_0 - 1$). **Lemma 5a (Right start)** finishes Stage 2 ($\operatorname{bal} = -1$).
  - If $E_B \equiv 1 \pmod 4$ ($M_A \ge 3 \implies k_R \ge 2, k_L \ge 1$): process $(O_B - 1)/2$ odd $B$-pairs and $(E_B - 1)/4$ even $B$-four-tuples (arriving at `cur` $= n_0 - q$, sum $n_0 - 1$), then $n_0 - q \xrightarrow{t_{\text{odd}}} q$ (sum $n_0, \delta = +1$) and $q \xrightarrow{t_{\text{even}}} n_0 - q - 2$ (sum $n_0 - 2, \delta = -2$ even). **Lemma 5b (Right mirror)** with $\operatorname{bal} = -1$ finishes Stage 2! $\square$

---

### Theorem 1C (Zero-Hole Opening Reductions for Even $m \ge 4$ with All-Even $s(w) \ge 2$)

Let $T = (c; A_1, \dots, A_m; \emptyset; \ell_1, \dots, \ell_r)$ have $k = 0$, $p_i = 0$ for all $i$, **even** $m = 2q \ge 4$, all $m_i \ge 2$, arbitrary even $s(w) \ge 2$, and arbitrary $r \ge 0$ leaves at $c$. Then $T$ admits a $0$-centered graceful labeling in each of the following three cases:
1. **(5-Even Opening, $E \ge 5$):** $E \ge 5$, and if $O = 0$ and $m \equiv 0 \pmod 4$, then at least one $m_i \equiv 0 \pmod 4$.
2. **(3-Vertex $\{O, E, O\}$ Opening, $O \ge 2, 1 \le E \le 4$):** $O \ge 2$ and $1 \le E \le 4$, and if $(m, O, E) = (6, 2, 4)$, then there exists an even branch $j^*$ such that $m_{j^*}/2 \equiv (m_1^{\text{odd}} + m_2^{\text{odd}})/2 + \sum_{i=1}^4 (m_i^{\text{even}}/2) \pmod 2$.
3. **(Triple Opening + Shell-Bounce, $m = 4, O = 0, E = 4$):** $m = 4$, all four $m_i \ge 2$ are even, and at least one $m_i \equiv 0 \pmod 4$.

*(Note: Even $m \ge 4$ with at least one $m_i = 1$ is already covered unconditionally by Theorem 2D wrapping $A_i$ onto Theorem 1A!)*

*Proof.* Peel the $r$ center leaves by **Lemma 2**, leaving $T_0$ on $n_0$ edges. Start $0 \xrightarrow{m} n_0 - 1$: since $\Delta_0 = n_0 + 1 - (n_0 - 1) = 2$ and $m = 2q$ is even, $p_0 = q - 1$ and $q_0 = q + 1$, so $c = 0$ permanently retains $L_1 = [1, q - 1] \cup [n_0 - q, n_0]$ (size $2q = m$), and `cur` $= n_0 - 1$ receives $[q, n_0 - q - 1]$ with bag sum $S_* := n_0 - 1$. Set $w_{L,0} = q$ and $w_{R,0} = n_0 - q - 1$, noting $w_{L,0} + w_{R,0} = n_0 - 1 = S_*$.

1. **Case 1 ($E \ge 5$, so $q \ge 3$):** Select five even branches $M_0, M_1, M_2, M_3, M_4$ (if $O = 0$ and $m \equiv 0 \pmod 4$, reserve one branch $M_{\text{pick}}$ with $m_{\text{pick}}/2 \equiv \sum_{i=1}^m (m_i/2) \pmod 2$ inside the remaining $E - 5$ branches; such a branch exists because if at least one $m_i \equiv 0 \pmod 4$ has even $m_i/2$ while some $m_j/2$ is odd then both parities occur, and if all $m_i/2$ are even then their sum is even so every branch works). Assign $n_0 - 1 \mapsto M_0$, $1 \mapsto M_1$, $n_0 \mapsto M_2$, $2 \mapsto M_3$, $n_0 - 2 \mapsto M_4$, and execute the **8-step 5-Even Opening Gadget**:
   - $n_0 - 1 \xrightarrow{1} 1$ (sum $n_0, \delta = +1$);
   - $1 \xrightarrow{1} n_0$ (sum $n_0 + 1, \delta = +1$);
   - $n_0 \xrightarrow{m_2} 1$ (sum $n_0 + 1, \delta = 0$, $n_0$ complete, balance $0$);
   - $1 \xrightarrow{m_1 - 1} n_0 - 1$ (sum $n_0, \delta = -1$, $1$ complete, net balance $(+1)+(-1) = 0$);
   - $n_0 - 1 \xrightarrow{m_0 - 1} 2$ (sum $n_0 + 1, \delta = +1$, $n_0 - 1$ complete, net balance $(+1)+(+1) = +2$);
   - $2 \xrightarrow{1} n_0 - 2$ (sum $n_0, \delta = -1$);
   - $n_0 - 2 \xrightarrow{m_4} 2$ (sum $n_0, \delta = 0$, $n_0 - 2$ complete, balance $0$);
   - $2 \xrightarrow{m_3 - 1} n_0 - 3$ (sum $n_0 - 1 = S_*, \delta = -1$, $2$ complete, net balance $(-1)+(-1) = -2$).

   Total net balance across $\{n_0 - 1, 1, n_0, 2, n_0 - 2\}$ is $(+2) + 0 + 0 + (-2) + 0 = 0$, with zero holes and $r_{\text{prev}} = \sum_{j=0}^4 m_j/2$ children on $W_R$. The remaining $D_{\text{rem}} = 2q - 5$ vertices of $L_1$ are $[3, q - 1] \cup [n_0 - q, n_0 - 3]$ starting at `cur` $= n_0 - 3$ with sum $S_* = n_0 - 1$ and $(n_0 - 3) + 3 = n_0 = S_* + 1$. Note that $M_{\text{tot}} \ge 2m \ge 12 > 4$, and in the $(O=0, D_{\text{rem}} \equiv 3 \pmod 4)$ subcase (i.e. $m \equiv 0 \pmod 4$) our reserved branch $M_{\text{pick}}$ satisfies the $h_1$-odd condition of Proposition 3.1. Thus **Proposition 3.1** finishes the tree gracefully.

2. **Case 2 ($O \ge 2, 1 \le E \le 4$):** Choose two odd branches $M_0^{\text{odd}}, M_1^{\text{odd}}$ (each $\ge 3$) and one even branch $M_0^{\text{even}}$ (when $(m, O, E) = (6, 2, 4)$, pick $M_0^{\text{even}}$ distinct from the branch $j^*$ guaranteed by hypothesis so $j^*$ remains in the odd block). Assign $n_0 - 1 \mapsto M_0^{\text{odd}}$, $1 \mapsto M_1^{\text{odd}}$, $n_0 \mapsto M_0^{\text{even}}$, and execute the **4-step $\{O, E, O\}$ Opening Gadget**:
   - $n_0 - 1 \xrightarrow{m_0^{\text{odd}}} 1$ (sum $n_0, \delta = +1$, $n_0 - 1$ complete, balance $+1$);
   - $1 \xrightarrow{1} n_0$ (sum $n_0 + 1, \delta = +1$);
   - $n_0 \xrightarrow{m_0^{\text{even}}} 1$ (sum $n_0 + 1, \delta = 0$, $n_0$ complete, balance $0$);
   - $1 \xrightarrow{m_1^{\text{odd}} - 1} n_0 - 2$ (sum $n_0 - 1 = S_*, \delta = -2$ even; valid since $m_1^{\text{odd}} \ge 3 \implies m_1^{\text{odd}} - 1 \ge 2$ is even! Vertex $1$ is complete with net balance $(+1) + (-2) = -1$).

   Total net balance across $\{n_0 - 1, 1, n_0\}$ is $(+1) + (-1) + 0 = 0$, with zero holes and $r_{\text{prev}} = (m_0^{\text{odd}} + m_1^{\text{odd}} + m_0^{\text{even}})/2$ children on $W_R$. The remaining $D_{\text{rem}} = 2q - 3$ vertices of $L_1$ are $[2, q - 1] \cup [n_0 - q, n_0 - 2]$ starting at `cur` $= n_0 - 2$ with sum $S_* = n_0 - 1$ and $(n_0 - 2) + 2 = n_0 = S_* + 1$. Since $m \ge 4$ and all $m_i \ge 2$, we have $M_{\text{tot}} \ge 8 > 4$ (satisfying the $M_{\text{tot}} \ge 4$ hypothesis of Proposition 3.1). Because $1 \le E \le 4$, the remaining even count $E' = E - 1 \in \{0, 1, 2, 3\}$ satisfies $E' \equiv 3 \pmod 4$ with $O' = O - 2 = 0$ exclusively when $(m, O, E) = (6, 2, 4)$, in which case the reserved branch $j^*$ satisfies the $h_1$-odd condition of Proposition 3.1. Thus **Proposition 3.1** finishes the tree gracefully.

3. **Case 3 ($m = 4, O = 0, E = 4$, at least one $m_i \equiv 0 \pmod 4$):** Pick $i^* \in \{1, 2, 3, 4\}$ with $m_{i^*}/2 \equiv \sum_{i=1}^4 (m_i/2) \pmod 2$ (which exists since at least one $m_i/2$ is even). Place the other three branches $M_0, M_1, M_2$ on $n_0 - 1, 1, n_0$ and $M_{i^*}$ on $n_0 - 2$. Execute the first five steps of Case 1 ($n_0 - 1 \xrightarrow{1} 1 \xrightarrow{1} n_0 \xrightarrow{m_2} 1 \xrightarrow{m_1 - 1} n_0 - 1 \xrightarrow{m_0 - 1} 2$), landing at `cur` $= 2 = w_{L,0}$ with sum $n_0 + 1$, net balance $+2$, and $h_1 = (m_0 + m_1 + m_2)/2 - 1 = (\sum_{i=1}^4 m_i/2) - m_{i^*}/2 - 1 \equiv 1 \pmod 2$ (odd, and $h_1 \ge 2$ since $m_0, m_1, m_2 \ge 2$). Now execute the Shell-Bounce on $n_0 - 2$: $2 \xrightarrow{1} n_0 - 2$ (sum $n_0, \delta = -1$, leaving a single hole at $R$ separating $W_R^{\text{hi}}$ of odd size $h_1$), $n_0 - 2 \xrightarrow{m_{i^*}} 2$ (sum $n_0, \delta = 0$, depositing $h_2 = m_{i^*}/2 \ge 1$ vertices on $W_L$ and $W_R^{\text{lo}}$), and $2 \xrightarrow{s(2)-1} n_0 - 3$ (sum $n_0 - 1, \delta = -1$, finishing $2$). Since $w_{R,0} = n_0 - 3$ and $W_L^{\text{rem}} = W_L \setminus \{2\}$ starts at $3$ with $(n_0 - 3) + 3 - 1 = n_0 - 1$, **Lemma 5c** finishes Stage 2 gracefully. $\square$

---

## 4. Main Theorem 2: 4-State Reflection-Transfer Automaton, Mixed-Parity Trees, Mirror-Split Lobsters, and General $\alpha$-Wrapping

### Theorem 2A (Even-Pair All-Odd-$s(w)$ Theorem with Height-$2$ Stars)

Let $T = (c; A_1, \dots, A_m; B_1, \dots, B_k; \ell_1, \dots, \ell_r)$ ($m \ge 1$, with $m \ge 2$ for diameter $6$ or $m = 1, k \ge 2$ as a height-$3$ core for Theorem 2D) have $p_i = 0$ for all $i$, **odd** $D = m + k = 2q + 1 \ge 3$, arbitrary **odd** $s(w) \ge 1$ for every $w \in L_2$ of $A_1, \dots, A_m$, even count $E_A$ of even-$m_i$ branches, and arbitrary $r \ge 0$ leaves at $c$. Then $T$ admits a $0$-centered graceful labeling whenever:
1. $k = 0$ (arbitrary even $E_A \in \{0, 2, \dots, m - 1\}$, generalizing Superdock Cor. 5 from $E_A = 0$ to all even $E_A$); OR
2. $k \ge 1$ is odd ($O_A$ even), $E_B$ is even, and either $E_A \equiv 0 \pmod 4$ or $O_A \ge 2$; OR
3. $k \ge 1$ is even ($O_A$ odd) and $E_B \equiv 0 \pmod 4$.

*Proof.* Peel the $r$ center leaves via **Lemma 2**, obtaining $T_0$ on $n_0$ edges. Start $0 \xrightarrow{D} n_0$ (`cur` $= n_0$, sum $n_0$, $L_1 = [1, q] \cup [n_0 - q, n_0]$).
- **Case 1 ($k = 0$):** Execute the exact Stage-1 schedule of **Proposition 3.1 Case 1** (when $E_A \equiv 0 \pmod 4$, exiting to `cur` $= q + 1$, sum $n_0 + 1$, $|W_L| - |W_R| = +1$, zero holes) or **Proposition 3.1 Case 2** (when $E_A \equiv 2 \pmod 4$, exiting to `cur` $= n_0 - q - 1$, sum $n_0 - 1$, $|W_R| - |W_L| = +1$, zero holes). Since every $s(w) \ge 1$ is odd, **Lemma 5a (Phase 1 only)** finishes Stage 2 with $f(c) = 0$.
- **Case 2 ($k \ge 1$ odd, $E_B$ even):** Execute the exact Stage-1 schedule of **Theorem 1B Case (B1)** (when $E_A \equiv 0 \pmod 4$) or **Theorem 1B Case (B2)** (when $E_A \equiv 2 \pmod 4, O_A \ge 2$), noting that because $E_B$ is even ($E_B \equiv 0$ or $2 \pmod 4$), the $B$-star suffix lands at `cur` $= q + 1$ (sum $n_0 + 1$) or `cur` $= n_0 - q - 1$ (sum $n_0 - 1$) with zero holes in $W_L(A) \cup W_R(A)$ and $|W_L(A)| = |W_R(A)| = M_A / 2$. **Lemma 5a (Phase 1 only)** finishes Stage 2 with $f(c) = 0$.
- **Case 3 ($k \ge 1$ even, $E_B \equiv 0 \pmod 4$):** Execute the $E_B \equiv 0 \pmod 4$ branch of **Theorem 1B Case (B3)** (when $E_A \equiv 0 \pmod 4$, exiting at `cur` $= q + 1$, sum $n_0 + 1$, $|W_L(A)| - |W_R(A)| = +1$) or **Theorem 1B Case (B4)** (when $E_A \equiv 2 \pmod 4$, exiting at `cur` $= n_0 - q - 1$, sum $n_0 - 1$, $|W_R(A)| - |W_L(A)| = +1$). **Lemma 5a (Phase 1 only)** finishes Stage 2 with $f(c) = 0$. $\square$

---

### Lemma 7 (The 4-State Reflection-Transfer Automaton)

Starting from $0 \xrightarrow{D} n_0$ for odd $D = 2q + 1 \ge 3$ ($L_1 = [1, q] \cup [n_0 - q, n_0]$, initial active pointers $L_{\text{lo}} = 1, R_{\text{hi}} = n_0$, `cur` $= n_0$, bag sum $n_0$), maintain the remaining unvisited $L_1$-vertices as $[L_{\text{lo}}, q] \cup [n_0 - q, R_{\text{hi}}]$ and define four invariant states $\Sigma = \{\mathcal{R}_0, \mathcal{L}_1, \mathcal{R}_{-1}, \mathcal{L}_0\}$ specifying the tuple $(\text{cur},\; L_{\text{lo}} + R_{\text{hi}},\; L + R,\; \operatorname{bal} := |W_L| - |W_R|)$:

| State | `cur` | $L_{\text{lo}} + R_{\text{hi}}$ | Bag sum $L + R$ | Cumulative balance $\operatorname{bal} = |W_L| - |W_R|$ |
|---|---|---|---|---|
| $\mathcal{R}_0$ | $R_{\text{hi}}$ | $n_0 + 1$ | $n_0$ | $0$ |
| $\mathcal{L}_1$ | $L_{\text{lo}}$ | $n_0$ | $n_0 + 1$ | $+1$ |
| $\mathcal{R}_{-1}$ | $R_{\text{hi}}$ | $n_0$ | $n_0 - 1$ | $-1$ |
| $\mathcal{L}_0$ | $L_{\text{lo}}$ | $n_0 - 1$ | $n_0$ | $0$ |

1. **(Atomic Transitions):** Whenever sufficient unvisited $L_1$-vertices remain (with $L_{\text{lo}} \to q + 1$ when $L_{\text{lo}} > q$ and $R_{\text{hi}} \to n_0 - q - 1$ when $R_{\text{hi}} < n_0 - q$), the following atomic moves preserve zero holes and satisfy Lemma 1(3):
   - **Single odd branch ($d$ odd $\ge 1$):**
     - From $\mathcal{R}_0$: $R_{\text{hi}} \xrightarrow{d} L_{\text{lo}}$ ($\delta = (n_0 + 1) - n_0 = +1$), $R_{\text{hi}} \leftarrow R_{\text{hi}} - 1 \implies \mathcal{L}_1$.
     - From $\mathcal{L}_1$: $L_{\text{lo}} \xrightarrow{d} R_{\text{hi}}$ ($\delta = n_0 - (n_0 + 1) = -1$), $L_{\text{lo}} \leftarrow L_{\text{lo}} + 1 \implies \mathcal{R}_0$.
     - From $\mathcal{R}_{-1}$: $R_{\text{hi}} \xrightarrow{d} L_{\text{lo}}$ ($\delta = n_0 - (n_0 - 1) = +1$), $R_{\text{hi}} \leftarrow R_{\text{hi}} - 1 \implies \mathcal{L}_0$.
     - From $\mathcal{L}_0$: $L_{\text{lo}} \xrightarrow{d} R_{\text{hi}}$ ($\delta = (n_0 - 1) - n_0 = -1$), $L_{\text{lo}} \leftarrow L_{\text{lo}} + 1 \implies \mathcal{R}_{-1}$.
   - **Single even pair ($d_1, d_2$ even $\ge 2$, via Lemma 4):**
     - From $\mathcal{L}_1$: Lemma 4(2) on $(L_{\text{lo}}, R_{\text{hi}})$ exiting to $R_{\text{hi}} - 1$ (since $L_{\text{lo}} + R_{\text{hi}} = n_0 = (n_0 + 1) - 1$, sum drops $n_0 + 1 \to n_0 - 1$, $\Delta\operatorname{bal} = -2$), $L_{\text{lo}} \leftarrow L_{\text{lo}} + 1, R_{\text{hi}} \leftarrow R_{\text{hi}} - 1 \implies \mathcal{R}_{-1}$.
     - From $\mathcal{R}_{-1}$: Lemma 4(1) on $(R_{\text{hi}}, L_{\text{lo}})$ exiting to $L_{\text{lo}} + 1$ (sum rises $n_0 - 1 \to n_0 + 1$, $\Delta\operatorname{bal} = +2$), $R_{\text{hi}} \leftarrow R_{\text{hi}} - 1, L_{\text{lo}} \leftarrow L_{\text{lo}} + 1 \implies \mathcal{L}_1$.
   - **Four-tuple of even branches ($d_1, d_2, d_3, d_4$ even $\ge 2$, via Lemma 4(3)):**
     - From $\mathcal{R}_0$: Lemma 4(1) on $(R_{\text{hi}}, L_{\text{lo}}) \to L_{\text{lo}} + 1$ followed by Lemma 4(2) on $(L_{\text{lo}} + 1, R_{\text{hi}} - 1) \to R_{\text{hi}} - 2$, $R_{\text{hi}} \leftarrow R_{\text{hi}} - 2, L_{\text{lo}} \leftarrow L_{\text{lo}} + 2 \implies \mathcal{R}_0$.
     - From $\mathcal{L}_0$: Lemma 4(2) on $(L_{\text{lo}}, R_{\text{hi}}) \to R_{\text{hi}} - 1$ followed by Lemma 4(1) on $(R_{\text{hi}} - 1, L_{\text{lo}} + 1) \to L_{\text{lo}} + 2$, $L_{\text{lo}} \leftarrow L_{\text{lo}} + 2, R_{\text{hi}} \leftarrow R_{\text{hi}} - 2 \implies \mathcal{L}_0$.
     - From $\mathcal{L}_1$ (resp. $\mathcal{R}_{-1}$): two consecutive even-pair transitions $\mathcal{L}_1 \to \mathcal{R}_{-1} \to \mathcal{L}_1$ (resp. $\mathcal{R}_{-1} \to \mathcal{L}_1 \to \mathcal{R}_{-1}$).

2. **(Closed-Form Group Transition Function $\tau(s; O_g, E_g)$):** For any group $G_g$ with $O_g \ge 0$ odd-degree branches and **even** $E_g \ge 0$ even-degree branches, processing the even branches first (when $E_g \equiv 0 \pmod 4$, or when $E_g \equiv 2 \pmod 4$ and $s \in \{\mathcal{L}_1, \mathcal{R}_{-1}\}$) or spending one odd branch first before the $E_g/2$ pairs (when $E_g \equiv 2 \pmod 4, s \in \{\mathcal{R}_0, \mathcal{L}_0\}, O_g \ge 1$) and then the remaining odd branches deterministically maps state $s$ to $\tau(s; O_g, E_g)$ given by:
   - If $E_g \equiv 0 \pmod 4$ and $O_g$ even: $\tau(s) = s$ for all $s \in \Sigma$.
   - If $E_g \equiv 0 \pmod 4$ and $O_g$ odd: $\tau(\mathcal{R}_0) = \mathcal{L}_1$, $\tau(\mathcal{L}_1) = \mathcal{R}_0$, $\tau(\mathcal{R}_{-1}) = \mathcal{L}_0$, $\tau(\mathcal{L}_0) = \mathcal{R}_{-1}$.
   - If $E_g \equiv 2 \pmod 4$:
     - $\tau(\mathcal{L}_1) = \mathcal{R}_{-1}$ ($O_g$ even), $\mathcal{L}_0$ ($O_g$ odd);
     - $\tau(\mathcal{R}_{-1}) = \mathcal{L}_1$ ($O_g$ even), $\mathcal{R}_0$ ($O_g$ odd);
     - For $O_g \ge 1$: $\tau(\mathcal{R}_0) = \mathcal{R}_{-1}$ ($O_g$ odd), $\mathcal{L}_0$ ($O_g$ even); $\tau(\mathcal{L}_0) = \mathcal{L}_1$ ($O_g$ odd), $\mathcal{R}_0$ ($O_g$ even).
     - Undefined if $s \in \{\mathcal{R}_0, \mathcal{L}_0\}$ and $O_g = 0$.

3. **(Termination):** Because initially $L_{\text{lo}} = 1, R_{\text{hi}} = n_0$ (so $(q - L_{\text{lo}} + 1) + (R_{\text{hi}} - (n_0 - q) + 1) = 2q + 1 = D$), every odd move decreases the unvisited $L_1$-count by $1$ and every even pair decreases it by $2$. Notice that in $\mathcal{R}_0$ (resp. $\mathcal{L}_0$), the count of remaining $R$-vertices minus remaining $L$-vertices is $+1$ (resp. $-1$), whereas in $\mathcal{L}_1$ and $\mathcal{R}_{-1}$ the remaining $L$- and $R$-counts are equal (even total remaining!). Hence after all $D = 2q + 1$ (odd!) vertices are consumed, the final state is necessarily $\mathcal{L}_1$ (with $L_{\text{lo}} = q + 1, R_{\text{hi}} = n_0 - q - 1$, `cur` $= q + 1$, sum $n_0 + 1$) or $\mathcal{R}_{-1}$ (with `cur` $= n_0 - q - 1$, sum $n_0 - 1$).

*Proof.* Every equation in (1)–(3) follows directly by verifying $L_{\text{lo}}' + R_{\text{hi}}'$, bag sum $L' + R'$, and $\operatorname{bal}' = \operatorname{bal} + \Delta\operatorname{bal}$ against Lemma 1(3) and Lemma 4(1)–(3). Note that on the very last odd move from $\mathcal{R}_0$ (where $L_{\text{lo}} = q + 1, R_{\text{hi}} = n_0 - q$), $(n_0 - q) + (q + 1) = n_0 + 1$ gives $\delta = +1$ and lands on `cur` $= q + 1$ with sum $n_0 + 1$; on the very last odd move from $\mathcal{L}_0$ (where $L_{\text{lo}} = q, R_{\text{hi}} = n_0 - q - 1$), $q + (n_0 - q - 1) = n_0 - 1$ gives $\delta = -1$ and lands on `cur` $= n_0 - q - 1$ with sum $n_0 - 1$; on the very last even pair from $\mathcal{L}_1$ (where $L_{\text{lo}} = q, R_{\text{hi}} = n_0 - q$), exiting to $R_{\text{hi}} - 1 = n_0 - q - 1$ lands on `cur` $= n_0 - q - 1$ with sum $n_0 - 1$; and on the very last even pair from $\mathcal{R}_{-1}$ (where $L_{\text{lo}} = q, R_{\text{hi}} = n_0 - q$), exiting to $L_{\text{lo}} + 1 = q + 1$ lands on `cur` $= q + 1$ with sum $n_0 + 1$. Thus in every exit case, all $D$ vertices of $L_1$ are consumed and `cur` lands strictly outside the final Stage-1 bag on $q + 1$ or $n_0 - q - 1$. $\square$

---

### Theorem 2B (Mixed-Parity Multi-Branch Odd-$D$ Theorem with Trailing $L_2$-Leaves and $B$-Stars)

Let $T = (c; A_1, \dots, A_m; B_1, \dots, B_k; \ell_1, \dots, \ell_r)$ ($m \ge 1$, with $m \ge 2$ for diameter $6$ or $m = 1, k \ge 2$ as a height-$3$ core for Theorem 2D) have **odd** $D = m + k = 2q + 1 \ge 3$ and arbitrary $r \ge 0$ leaves at $c$. Partition the height-$3$ branches $A_1, \dots, A_m$ into four disjoint sets:
- $G_{\text{odd}}$: pure ($p_i = 0$) branches with all $s(w) \ge 1$ odd;
- $G_{\text{mix}}$: pure ($p_i = 0$) branches having both odd and even $s(w)$;
- $G_{\text{even}}$: pure ($p_i = 0$) branches with all $s(w) \ge 2$ even;
- $G_{L_2}$: branches having $p_i \ge 1$ $L_2$-leaves;

and let $G_B = \{B_1, \dots, B_k\}$. Assume:
1. $|G_{\text{mix}}| \le 1$ and $|G_{L_2}| \le 1$;
2. If $G_{L_2} \neq \emptyset$ and $G_{\text{mix}} \cup G_{\text{even}} \neq \emptyset$, then the unique branch in $G_{L_2}$ has all non-leaf $s(w) \ge 2$ even;
3. Let $(G_1, \dots, G_s)$ be the nonempty groups among $(G_{\text{odd}}, G_{\text{mix}}, G_{\text{even}}, G_{L_2}, G_B)$ in that exact order, and let $g_A \in \{1, \dots, s\}$ denote the index of the last $A$-group (so $g_A = s$ if $k = 0$ and $g_A = s - 1$ if $k \ge 1$). Every group $G_g$ has an **even** number $E_g$ of even-degree branches (in particular, if $G_{\text{mix}}$ or $G_{L_2}$ is nonempty, its single branch has odd total child count $m_i$);
4. Setting $s_0 = \mathcal{R}_0$ and $s_g = \tau(s_{g-1}; O_g, E_g)$ for $g = 1, \dots, s$ via Lemma 7(2), every transition is defined, and:
   - either $s_s = \mathcal{L}_1$ and $\operatorname{bal}(s_g) \in \{0, +1\}$ for every $A$-group boundary $g \in \{0, \dots, g_A\}$, OR
   - $s_s = \mathcal{R}_{-1}$ and $\operatorname{bal}(s_g) \in \{-1, 0\}$ for every $A$-group boundary $g \in \{0, \dots, g_A\}$.

Then $T$ admits a $0$-centered graceful labeling.

*Proof.* Peel the $r$ center leaves via **Lemma 2**, obtaining $T_0$ on $n_0$ edges. Execute Stage 1 according to the exact Lemma 7 automaton on $(G_1, \dots, G_s)$. By Lemma 7(3), all $D$ vertices of $L_1$ are consumed with zero holes in the outer intervals $W_L(A) = [q + 1, q + k_L]$ and $W_R(A) = [n_0 - q - k_R, n_0 - q - 1]$ (all $B$-star leaves land strictly inside $(q + k_L, n_0 - q - k_R)$), landing at `cur` $= q + 1$ (sum $n_0 + 1$, $k_L - k_R \in \{0, 1\}$) when $s_s = \mathcal{L}_1$, or `cur` $= n_0 - q - 1$ (sum $n_0 - 1$, $k_R - k_L \in \{0, 1\}$) when $s_s = \mathcal{R}_{-1}$.

Form the canonical alternating chain $C = (w_0, w_1, \dots, w_{M_A - 1})$ of Lemma 5a (Left start if $s_s = \mathcal{L}_1$; Right start if $s_s = \mathcal{R}_{-1}$). Consider any $A$-group boundary $g \in \{0, \dots, g_A\}$ where the first $g$ groups have deposited $L_g$ vertices on $W_L(A)$ and $R_g$ vertices on $W_R(A)$.
- If $s_s = \mathcal{L}_1$, then $L_g - R_g = \operatorname{bal}(s_g) \in \{0, 1\}$ by hypothesis (4). Because $C$ alternates $(q+1, n_0-q-1, q+2, n_0-q-2, \dots)$, the union $[q + 1, q + L_g] \cup [n_0 - q - R_g, n_0 - q - 1]$ equals the **exact prefix** $\{w_0, w_1, \dots, w_{L_g + R_g - 1}\}$ of $C$!
- If $s_s = \mathcal{R}_{-1}$, then $R_g - L_g = -\operatorname{bal}(s_g) \in \{0, 1\}$ by hypothesis (4). Because $C$ alternates $(n_0-q-1, q+1, n_0-q-2, q+2, \dots)$, the union $[q + 1, q + L_g] \cup [n_0 - q - R_g, n_0 - q - 1]$ again equals the **exact prefix** $\{w_0, w_1, \dots, w_{L_g + R_g - 1}\}$ of $C$!

Consequently, the children of the four $A$-groups $(G_{\text{odd}}, G_{\text{mix}}, G_{\text{even}}, G_{L_2})$ partition $C$ into **contiguous consecutive segments** $C = C_{\text{odd}} \mathbin{\|} C_{\text{mix}} \mathbin{\|} C_{\text{even}} \mathbin{\|} C_{L_2}$! Moreover, since $|G_{\text{mix}}| \le 1$ and $|G_{L_2}| \le 1$, all vertices of $C_{\text{mix}}$ share the same parent $u_{\text{mix}} \in L_1$ and all vertices of $C_{L_2}$ share the same parent $u_{L_2} \in L_1$. Assign the star sizes of each $u \in L_1$ to its children in order of their index in $C$: all odd $s(w)$ first, then all even $s(w)$, then all $p_i$ zeros ($L_2$-leaves). By hypothesis (2), the resulting sequence $(s(w_0), \dots, s(w_{M_A - 1}))$ along $C$ consists of a contiguous prefix of odd integers $\ge 1$, followed by a contiguous block of even integers $\ge 2$, followed by a contiguous trailing suffix of zeros. By **Lemma 5a**, Stage 2 completes gracefully with $f(c) = 0$. $\square$

---

### Theorem 2C (Mixed-Parity Mirror-Split Theorem for $\deg(c) = 2$ and Infinite Non-$\alpha$ Family)

Let $T = (c; A_1, A_2; \emptyset; \ell_1, \dots, \ell_r)$ have $m = 2$, $k = 0$, arbitrary $r \ge 0$ leaves at $c$, and (up to indexing $A_1, A_2$) $p_2 = 0$, $p_1 \in \{0, 1\}$, $m_2 \le m_1$, and **even** $M = m_1 + m_2$. Set $a = M/2 + 1$. Let $o_1, o_2$ be the numbers of odd $s(w) \ge 1$ in $S_1, S_2$, let $O_{\text{tot}} = o_1 + o_2$, and set $L_{\text{pre}} = \lceil O_{\text{tot}}/2 \rceil$. Partition the reflection pairs $\{x, a - x\} \subset [1, a - 1]$ ($1 \le x < a - x$) into three disjoint classes:
$$n_2 = |\{x : x < a - x \le L_{\text{pre}}\}|, \qquad n_1 = |\{x : x \le L_{\text{pre}} < a - x\}|, \qquad n_0 = |\{x : L_{\text{pre}} < x < a - x\}|.$$
Set $\operatorname{rem} = \lfloor m_2/2 \rfloor$ and $\operatorname{need} = o_2 - \mathbf{1}[m_2 \text{ odd} \land a/2 \le L_{\text{pre}}]$. Assume:
1. Either $m_2$ is even, OR $a$ is even (equivalently, NOT ($M \equiv 0 \pmod 4$ and $m_1, m_2$ both odd)); AND
2. $\operatorname{need} \ge 0$ and
   $$\max\!\left(0,\; \left\lceil\frac{\operatorname{need} - n_1}{2}\right\rceil,\; \operatorname{need} - \operatorname{rem}\right) \;\le\; \min\!\left(n_2,\; \left\lfloor\frac{\operatorname{need}}{2}\right\rfloor,\; n_0 + \operatorname{need} - \operatorname{rem}\right).$$

Then $T$ admits a $0$-centered graceful labeling.

*Proof.* By **Lemma 2**, peel the $r$ center leaves, leaving $T_0$ on $n_0 = 2 + M + \sum_{s \in S_1} s + \sum_{s \in S_2} s$ edges. We construct a graceful labeling of $T_0$ with $f(c) = n_0$ (whose complement $v \mapsto n_0 - v$ has $f'(c) = 0$!).

First construct a symmetric subset $S \subseteq [1, a - 1]$ satisfying $a - S = S$, $|S| = m_2$, and $|S \cap [1, L_{\text{pre}}]| = o_2$:
- By hypothesis (2), let $c_2 = \max(0, \lceil(\operatorname{need} - n_1)/2\rceil, \operatorname{need} - \operatorname{rem})$, $c_1 = \operatorname{need} - 2 c_2$, and $c_0 = \operatorname{rem} - c_2 - c_1 = \operatorname{rem} - \operatorname{need} + c_2$.
- Check all six integer bounds explicitly:
  - $0 \le c_2 \le n_2$ directly from hypothesis (2);
  - $c_1 = \operatorname{need} - 2 c_2 \ge 0$ since $c_2 \le \lfloor \operatorname{need}/2 \rfloor$, and $c_1 \le n_1$ since $c_2 \ge \lceil(\operatorname{need} - n_1)/2\rceil$;
  - $c_0 = \operatorname{rem} - \operatorname{need} + c_2 \ge 0$ since $c_2 \ge \operatorname{need} - \operatorname{rem}$, and $c_0 \le n_0$ since $c_2 \le n_0 + \operatorname{need} - \operatorname{rem}$.
- Form $S$ by taking the center fixed point $a/2$ if and only if $m_2$ is odd (valid since $a$ is even by hypothesis (1)), together with $c_2$ pairs from the Type-$2$ class, $c_1$ pairs from the Type-$1$ class, and $c_0$ pairs from the Type-$0$ class.
- Then $a - S = S$ by construction, $|S| = (m_2 \bmod 2) + 2(c_2 + c_1 + c_0) = (m_2 \bmod 2) + 2\operatorname{rem} = m_2$, and
  $$|S \cap [1, L_{\text{pre}}]| = \mathbf{1}[m_2 \text{ odd} \land a/2 \le L_{\text{pre}}] + 2 c_2 + c_1 = \mathbf{1}[m_2 \text{ odd} \land a/2 \le L_{\text{pre}}] + \operatorname{need} = o_2.$$

Now build $T_0$ starting from $K_{1, n_0}$ rooted at $a_1 = 0$ via three **Lemma 1** transfers:
1. **Transfer $0 \to c = n_0$ on $[a, n_0 - a]$:** Since $a + (n_0 - a) = n_0 = 0 + n_0$ and $n_0 \notin [a, n_0 - a]$, Lemma 1(2) leaves $c = n_0$ plus $W_L = [1, a - 1]$ (size $a - 1 = M/2$) and $W_R = [n_0 - a + 1, n_0 - 1]$ (size $a - 1 = M/2$) on $a_1 = 0$, while $c = n_0$ receives $[a, n_0 - a]$.
2. **Non-contiguous symmetric transfer $0 \to a_2 = a$ on $S \subseteq W_L$:** Since $S \subseteq N(0)$, $a \notin S$, and $0 + a - S = S$, **Lemma 1(2)** transfers all $m_2$ vertices of $S$ from $a_1 = 0$ to $a_2 = a$! Notice $a_2 = a$ is already adjacent to $c = n_0$, so now $a_2 = a$ has exactly $m_2$ children ($S$) and $a_1 = 0$ has exactly $M - m_2 = m_1$ children ($(W_L \setminus S) \cup W_R$).
3. **Transfer $c = n_0 \to 1$ on $[a + 1, n_0 - a]$:** Since $(a + 1) + (n_0 - a) = n_0 + 1 = n_0 + 1$ and $1 \notin [a + 1, n_0 - a]$, Lemma 1(2) leaves only $\{0, a\}$ on $c = n_0$ ($\deg_{T_0}(c) = 2$!) and places the contiguous leaf bag $[a + 1, n_0 - a]$ of size $n_0 - 2a = n_0 - M - 2 = \sum S_1 + \sum S_2$ and sum $n_0 + 1$ onto `cur` $= 1$.

Finally, order $W_L \cup W_R$ as the alternating chain $C = (1, n_0 - 1, 2, n_0 - 2, \dots, a - 1, n_0 - a + 1)$ of length $M = 2(a - 1)$.
- The first $O_{\text{tot}}$ entries of $C$ contain $[1, L_{\text{pre}}]$ from $W_L$ (where $L_{\text{pre}} = \lceil O_{\text{tot}}/2 \rceil$) and $[n_0 - \lfloor O_{\text{tot}}/2 \rfloor, n_0 - 1]$ from $W_R$. By construction of $S$, exactly $o_2$ vertices of $S$ lie in this prefix, so the remaining $O_{\text{tot}} - o_2 = o_1$ vertices of this prefix belong to $a_1 = 0$.
- The last vertex $w_{M-1} = n_0 - a + 1$ lies in $W_R$, hence belongs to $a_1 = 0$ (never to $S \subseteq W_L$). If $p_1 = 1$, assign $s(w_{M-1}) = 0$ (the unique $L_2$-leaf of $A_1$).
- The middle segment $C[O_{\text{tot}} : M - p_1]$ contains the remaining $m_2 - o_2 = e_2$ vertices of $S$ and the remaining $(M - p_1 - O_{\text{tot}}) - e_2 = e_1$ vertices of $a_1 = 0$.

Assign the odd star sizes of $S_2, S_1$ to the prefix $C[0 : O_{\text{tot}}]$ and the even star sizes of $S_2, S_1$ to $C[O_{\text{tot}} : M - p_1]$. Since $w_{L,0} = 1, w_{R,0} = n_0 - 1$ satisfy $S_* = n_0$, $|W_L| = |W_R| = a - 1$, and `cur` $= 1$ has bag sum $n_0 + 1 = S_* + 1$, **Lemma 5a (Left start)** completes Stage 2 gracefully with $f(c) = n_0$. Complementing via $v \mapsto n_0 - v$ gives $f'(c) = 0$. $\square$

---

#### Corollary 2C-1 (Uniform-Parity Mirror-Split)
Every diameter-$6$ tree $T = (c; A_1, A_2; \emptyset; \ell_1, \dots, \ell_r)$ with $p_2 = 0$, $p_1 \in \{0, 1\}$, $m_2 \le m_1$ (automatic by indexing when $p_1 = p_2 = 0$), $M = m_1 + m_2$ even, NOT ($M \equiv 0 \pmod 4$ with both $m_1, m_2$ odd), arbitrary $r \ge 0$, and either all $s(w) \ge 1$ odd OR all $s(w) \ge 2$ even admits a $0$-centered graceful labeling.

*Proof.* Verify hypotheses (1) and (2) of Theorem 2C directly: hypothesis (1) holds by assumption since $a = M/2 + 1$ is odd if and only if $M \equiv 0 \pmod 4$. For hypothesis (2):
- If all $s(w)$ are odd: $o_2 = m_2$, $O_{\text{tot}} = M - p_1$, so $L_{\text{pre}} = \lceil(M - p_1)/2\rceil = M/2 = a - 1$ (since $M$ is even and $p_1 \in \{0, 1\}$). Hence $n_1 = n_0 = 0$, $n_2 = \lfloor(a - 1)/2\rfloor$, and $\operatorname{need} = 2\operatorname{rem}$. Hypothesis (2) reduces to $\operatorname{rem} \le \lfloor(a - 1)/2\rfloor$, which holds because $m_2 \le M/2 = a - 1$.
- If all $s(w)$ are even: $o_1 = o_2 = 0$, $L_{\text{pre}} = 0$, so $n_2 = n_1 = 0$, $n_0 = \lfloor(a - 1)/2\rfloor$, $\operatorname{need} = 0$. Hypothesis (2) reduces to $0 \le n_0 - \operatorname{rem}$, i.e., $\operatorname{rem} \le \lfloor(a - 1)/2\rfloor$, which again holds since $m_2 \le a - 1$. $\square$

#### Corollary 2C-2 (Infinite Non-$\alpha$ Family Resolution)
Every $\deg(c) = 2$ diameter-$6$ tree with $k = r = p_1 = p_2 = 0$, $m_1, m_2 \ge 2$ even, $m_1 + m_2 \equiv 2 \pmod 4$, and arbitrary odd $s(w) \ge 1$ admits **no** $\alpha$-labeling (Proposition 1), yet is graceful with $f(c) = 0$.

*Proof.* Immediate from Corollary 2C-1 (all $m_i$ even implies $M = m_1 + m_2$ even and $m_2$ even) combined with Proposition 1 below. $\square$

---

### Theorem 2D (General $\alpha$-Wrapping Extension and Mixed-Parity Lobster Theorem)

Let $T = (c; A_1, \dots, A_m; B_1, \dots, B_k; \ell_1, \dots, \ell_r)$ be a diameter-$6$ tree such that removing **either**:
- one caterpillar height-$3$ branch $A_i$ ($m_i^+ = 1$, arbitrary $s(w_{i,1}) \ge 1$ odd or even, arbitrary $p_i \ge 0$ sibling $L_2$-leaves) together with all $r$ center leaves, OR
- one height-$2$ star $B_j$ (arbitrary $t_j \ge 1$) together with all $r$ center leaves

leaves a tree $T'$ admitting a $0$-centered graceful labeling by **Lemma 6**, **Theorem 1A**, **Theorem 1B**, **Theorem 1C**, **Theorem 2A**, **Theorem 2B**, or **Theorem 2C**. Then $T$ is graceful.

*Proof.* Immediate from **Lemma 3** applied to the $0$-centered graceful labeling of $T'$ and the removed branch plus $r$ center leaves. $\square$

#### Corollary 2D (Infinite Mixed-Parity, Mixed-Depth Diameter-6 Lobster Family)
Every diameter-$6$ lobster $T = (c; A_1, A_2; \emptyset; \ell_1, \dots, \ell_r)$ in which $A_2$ has $m_2^+ = 1$ (arbitrary $s_2 \ge 1$ odd or even, arbitrary $p_2 \ge 0$ sibling $L_2$-leaves), $A_1$ has **odd** $m_1 = p_1 + m_1^+$ with completely arbitrary mixed odd and even $s(w) \ge 1$ and arbitrary $p_1 \ge 0$ sibling $L_2$-leaves, and $r \ge 0$ is arbitrary, is graceful.

*Proof.* Apply **Lemma 6(2)** to $T' = \{c\} \cup A_1$ and **Theorem 2D** to wrap $A_2$ plus $\ell_1, \dots, \ell_r$. $\square$

---

## 5. Structural Obstructions to Full Diameter-6 Closure

To accurately delineate the remaining open frontier without concealing any barrier, we prove three exact structural obstructions explaining why the full diameter-$6$ conjecture lies beyond pure $\alpha$-labelings, pure $\alpha$-gluing, and pure $0$-centered Stage-1-before-$L_3$ contiguous interval transfers.

### Proposition 1 (Rosa Parity Obstruction: Infinite Non-$\alpha$ Diameter-6 Family)

Let $T$ be any diameter-$6$ tree with $k = r = 0$, $p_i = 0$ for all $i$, even $\deg_T(c) = m \ge 2$, every $m_i \ge 2$ even, every $s(w) \ge 1$ odd, and $|L_2| = \sum_{i=1}^m m_i \equiv 2 \pmod 4$. Then $T$ admits **no** $\alpha$-labeling.

*Proof.* Every vertex $v \in V_{\text{even}} = \{c\} \cup L_2$ has even degree ($\deg(c) = m$ is even, and $\deg(w) = 1 + s(w)$ is even), whereas every vertex $u \in V_{\text{odd}} = L_1 \cup L_3$ has odd degree ($\deg(a_i) = 1 + m_i$ is odd, and every $x \in L_3$ has $\deg(x) = 1$). Since $T$ is bipartite between $V_{\text{even}}$ and $V_{\text{odd}}$, $n = \sum_{v \in V_{\text{even}}} \deg(v)$ is even, and $n + 1 = |V_{\text{even}}| + |V_{\text{odd}}|$, so $|V_{\text{odd}}| = n + 1 - (1 + |L_2|) = n - |L_2|$ is even with
$$\frac{n}{2} = \frac{|V_{\text{odd}}|}{2} + \frac{|L_2|}{2} \equiv \frac{|V_{\text{odd}}|}{2} + 1 \pmod 2.$$
Suppose for contradiction that $f : V(T) \to \{0, \dots, n\}$ is an $\alpha$-labeling. Because $T$ is connected and bipartite, $f(V_{\text{odd}})$ must be a contiguous block of $|V_{\text{odd}}|$ integers (either $\{0, \dots, |V_{\text{odd}}|-1\}$ or $\{n - |V_{\text{odd}}| + 1, \dots, n\}$). Since $|V_{\text{odd}}|$ is even, any block of $|V_{\text{odd}}|$ consecutive integers contains exactly $|V_{\text{odd}}|/2$ odd integers, whence $\sum_{u \in V_{\text{odd}}} f(u) \equiv |V_{\text{odd}}|/2 \pmod 2$. On the other hand, summing $|f(u) - f(v)| \equiv f(u) + f(v) \pmod 2$ over all $n$ edges of $T$ gives Rosa's global parity identity:
$$\sum_{\deg_T(v)\text{ odd}} f(v) \;\equiv\; \sum_{e=1}^n e \;=\; \frac{n(n+1)}{2} \;\equiv\; \frac{n}{2} \pmod 2.$$
Since $\{v : \deg_T(v)\text{ odd}\} = V_{\text{odd}}$, we obtain $|V_{\text{odd}}|/2 \equiv n/2 \equiv |V_{\text{odd}}|/2 + 1 \pmod 2$, a contradiction. The minimal instance has $m = 2$, $m_1 = 2$, $m_2 = 4$, all $s(w) = 1$ ($n = 14$ edges, $15$ vertices). $\square$

---

### Proposition 2 (Exact Boundary $\alpha$-Gluing Obstruction)

1. A depth-$2$ collection $H = (c; B_1, \dots, B_k; \ell_1, \dots, \ell_r)$ ($k \ge 1, t_j \ge 1$) admits an $\alpha$-labeling $h$ with $h(c) = 0$ **if and only if** $k = 1$.
2. A single height-$3$ branch $H = \{c\} \cup A_0$ admits an $\alpha$-labeling $h$ with $h(c) = 0$ **if and only if** $m_0^+ = 1$ (i.e., $A_0$ is a caterpillar branch).

*Proof.*
(1) Sufficiency for $k = 1$ is Lemma 3 Case 3(b). For necessity, let $T = \sum_{j=1}^k t_j$ and $e = T + k + r$. In any $\alpha$-labeling $h$ with $h(c) = 0$, the bipartition places $X = \{c\} \cup L_2 = \{0, 1, \dots, T\}$ and $Y = L_1 = \{T + 1, \dots, T + k + r\}$. The edges incident to $c = 0$ already realize every label in $Y = \{T + 1, \dots, e\}$, so the edges between $\{b_1, \dots, b_k\} \subseteq Y$ and $X \setminus \{0\} = \{1, \dots, T\}$ must realize exactly $\{1, 2, \dots, T\}$. To realize edge difference $1$, some $b_{j_1}$ must have label $T + 1$ and be adjacent to $T$. If $t_{j_1} < T$, let $d^* \in \{1, \dots, T\}$ be the smallest difference not realized by edges incident to $b_{j_1} = T + 1$; then $T + 1 - d^*$ is not adjacent to $b_{j_1}$, so it is adjacent to some $b_j \ge T + 2$, yielding edge difference $b_j - (T + 1 - d^*) \ge d^* + 1 > d^*$. Since every smaller label $x < T + 1 - d^*$ also gives $b_j - x > d^*$ for all $b_j \ge T + 2$ (and every $x > T + 1 - d^*$ is already attached to $b_{j_1}$), the difference $d^*$ cannot be realized at all. Thus $t_{j_1} = T$, forcing $k = 1$.

(2) Sufficiency for $m_0^+ = 1$ is Lemma 3 Case 3(a) with $r = 0$. For necessity, suppose $h$ is an $\alpha$-labeling of $\{c\} \cup A_0$ on $n_0$ edges with $h(c) = 0$. Because the tree is connected and bipartite, the two color classes are $X = \{c\} \cup L_2$ (mapped to $\{0, \dots, m_0\}$) and $Y = \{a_0\} \cup L_3$ (mapped to $\{m_0 + 1, \dots, n_0\}$). Since $h(c) = 0$ has unique neighbor $a_0$ and every $x \in X \setminus \{0\}$ satisfies $x \ge 1$ (giving $y - x \le n_0 - 1$), realizing edge difference $n_0$ forces $h(a_0) = n_0$. Thus the $m_0 + 1$ edges incident to $a_0 = n_0$ realize $\{n_0 - m_0, \dots, n_0\}$, and the remaining $S := |L_3| = n_0 - m_0 - 1$ edges between $L_2^+ \subseteq \{1, \dots, m_0\}$ and $L_3 = \{m_0 + 1, \dots, m_0 + S\}$ must bijectively realize $\{1, 2, \dots, S\}$. Summing $y - h(\text{parent}(y))$ over all $y \in L_3$ yields
$$\sum_{y = m_0 + 1}^{m_0 + S} y - \sum_{w \in L_2^+} s(w) h(w) = \sum_{d = 1}^{S} d,$$
which rearranges to
$$\sum_{w \in L_2^+} s(w) h(w) = \sum_{j = 1}^{S} ((m_0 + j) - j) = m_0 S.$$
Because $h(w) \le m_0$ for every $w \in L_2^+$, $s(w) \ge 1$, and $\sum_{w \in L_2^+} s(w) = S$, equality holds if and only if $h(w) = m_0$ for every $w \in L_2^+$. By injectivity of $h$, this forces $|L_2^+| = m_0^+ = 1$. $\square$

---

### Proposition 3 (Zero-Centered Contiguous Stage-1 Balance Obstruction)

Let $T = (c; A_1, \dots, A_m; \emptyset; \emptyset)$ be a complete diameter-$6$ tree ($k = r = p_i = 0$) with $M = |L_2|$ **even**. Suppose a graceful labeling of $T$ is built from $K_{1, n}$ ($c = 0$) by a contiguous interval Type-1 transfer walk that finishes all $L_1$-vertices before depositing any $L_3$-leaf (starting with $0 \to x_1$ and ending with $u_{\text{last}} \to w_1 \in L_2$, depositing zero holes in $W_L$ and $W_R$). Then
$$|W_L| - |W_R| = u_{\text{last}} + w_1 - x_1 \neq 0,$$
and since $|W_L| + |W_R| = M$ is even, $||W_L| - |W_R|| \ge 2$.

*Proof.* After $0 \to x_1$, the initial bag sum on $x_1$ is $L_1 + R_1 = x_1$. At every Stage-1 step $u_t \to u_{t+1}$ ($t = 1, \dots, \tau$) depositing $d_t$ children of $L_1$ into $W_L$ and $W_R$, Lemma 1(3) shows that the left-minus-right balance of $u_t$'s retained children equals $\delta_t = (L_{t+1} + R_{t+1}) - (L_t + R_t)$. Summing this telescoping identity over all Stage-1 steps from `cur` $= x_1$ (sum $x_1$) to the final Stage-1 transfer $u_{\text{last}} \to w_1$ (new sum $u_{\text{last}} + w_1$) yields
$$|W_L| - |W_R| = \sum_{t=1}^{\tau} \delta_t = (u_{\text{last}} + w_1) - x_1.$$
Since $L_1 = [1, p_0] \cup [n - q_0 + 1, n]$ with $\Delta_0 = q_0 - p_0 = n + 1 - x_1$ by Lemma 1(4), and $w_1 \in L_2$ lies strictly inside $[p_0 + 1, n - q_0]$:
- If $u_{\text{last}} \in [n - q_0 + 1, n]$, then $u_{\text{last}} + w_1 \ge (n - q_0 + 1) + (p_0 + 1) = n + 2 - \Delta_0 = x_1 + 1 > x_1$, so $|W_L| - |W_R| \ge 1$.
- If $u_{\text{last}} \in [1, p_0]$, then $u_{\text{last}} + w_1 \le p_0 + (n - q_0) = n - \Delta_0 = x_1 - 1 < x_1$, so $|W_L| - |W_R| \le -1$.

In both cases $|W_L| - |W_R| \neq 0$. Because $|W_L| - |W_R| \equiv |W_L| + |W_R| = M \equiv 0 \pmod 2$, we conclude $||W_L| - |W_R|| \ge 2$. When all $s(w) = 1$, every vertex of $L_2$ can be visited at most once along an alternating $W_L \leftrightarrow W_R$ walk, making $||W_L| - |W_R|| \ge 2$ unreachable by a single-pass alternating walk; by contrast, when all $s(w) \ge 2$ are even, Lemma 5b's $5$-step opening gadget overcomes $|W_L| - |W_R| = \pm 2$ cleanly, powering Theorems 1A–1C. $\square$

---

## 6. Exact Proof-to-Code Correspondence and Verification Summary

Every theorem and lemma proved above is implemented deterministically—with zero search, zero backtracking, zero recursion, and zero external solver imports—in `proofs/construct_labeling.py`:

| Paper Result | Exact Implementing Function(s) in `proofs/construct_labeling.py` |
|---|---|
| **Lemma 1** (Type-1 Reflection Transfer) | `TransferBag.step` |
| **Lemma 2** (Free Leaf Peeling) | `_apply_free_leaf_peeling` |
| **Lemma 3** (General $\alpha$-Wrapping) | `_apply_general_alpha_wrapping` |
| **Lemma 4** (3-Step Even-Pair Gadget) | Inline in `_run_odd_block_all_even_s`, `_build_2A_odd_m_odd_s`, `_build_2B_automaton`, `_build_B_stars_odd_D` |
| **Lemma 5a** (Prefix-Odd / Suffix-Even Stage 2) | `_stage2_all_odd`, `_stage2_all_even`, `_stage2_prefix_odd_suffix_even` |
| **Lemma 5b** (5-Step Offset-$2$ Opening & Mirror) | `_stage2_from_left_plus_2`, `_stage2_from_right_minus_2` |
| **Lemma 5c** (1-Hole Crossing for Odd $h_1$) | `_stage2_h1_odd_hole_cross` |
| **Lemma 5d** ($D=3, m=(2,1,1)$ Closed-Form) | `_solve_k1_s2_exact` |
| **Lemma 6** (Single-Branch $0$-Centered) | `_check_lemma6_single_branch`, `_build_lemma6_single_branch` |
| **Proposition 3.1 & Theorem 1A** | `_run_odd_block_all_even_s`, `_build_1A_odd_m_even_s` |
| **Theorem 1B** ($B$-Stars + All-Even $s$) | `_check_B_stars_odd_D`, `_build_B_stars_odd_D`, `_finish_odd_B_block_from_R/L` |
| **Theorem 1C** (Even $m \ge 4$, Zero-Hole) | `_check_1C_even_m_even_s`, `_build_1C_even_m_even_s` |
| **Theorem 2A** (Odd-$s$ Even-Pair + $B$-Stars) | `_build_2A_odd_m_odd_s`, `_build_B_stars_odd_D` |
| **Lemma 7 & Theorem 2B** (4-State Automaton) | `_automaton_group_transition`, `_check_2B_automaton`, `_build_2B_automaton` |
| **Theorem 2C** (Mixed-Parity Mirror-Split) | `_build_symmetric_S_prefix_split`, `_check_2C_mirror_split`, `_build_2C_mirror_split` |
| **Theorem 2D** (Unified $\alpha$-Wrapping) | `_select_route`, `construct_graceful_labeling` |
