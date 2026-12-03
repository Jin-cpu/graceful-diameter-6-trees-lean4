# Canonical Mathematical Framework for Diameter-6 Trees

## 1. Canonical Decomposition & Notation

Every tree $T$ of diameter $6$ has a unique center vertex $c$ such that $\max_{v \in V(T)} d(c, v) = 3$. Root $T$ at $c$ and partition $V(T)$ by distance from $c$:

- $L_0 = \{c\}$,
- $L_1 = N(c) = \{u_1, \dots, u_k\}$ ($k = \deg(c) \ge 2$),
- $L_2 = \{w \in V(T) : d(c, w) = 2\}$, partitioned into $L_2 = \bigsqcup_{i=1}^k W_i$ where $W_i = N(u_i) \cap L_2$ has size $m_i = |W_i| \ge 0$,
- $L_3 = \{x \in V(T) : d(c, x) = 3\}$, where every $x \in L_3$ is a leaf with a unique parent $w \in L_2$.

For each $w \in L_2$, let $d(w) = |N(w) \cap L_3| \ge 0$. Each branch $B_i$ rooted at $u_i \in L_1$ is uniquely determined up to isomorphism by the multiset
$$M_i = \{ d(w) : w \in W_i \}, \qquad |M_i| = m_i, \qquad \ell_i = \sum_{d \in M_i} d.$$
Hence $T$ is canonically represented by the multiset of multisets $\{M_1, \dots, M_k\}$, with at least two $M_i$ containing an element $\ge 1$.

Global invariants:
- $m = |L_2| = \sum_{i=1}^k m_i$, $\quad \ell = |L_3| = \sum_{i=1}^k \ell_i$,
- Bipartition $V(T) = A \sqcup B$ with $A = L_0 \cup L_2$ ($|A| = 1 + m$) and $B = L_1 \cup L_3$ ($|B| = k + \ell$),
- Edge count $n = |E(T)| = k + m + \ell = |A| + |B| - 1$.

---

## 2. Parity Invariant & Infinite Non-$\alpha$ Obstruction Family

For any graceful labeling $f: V(T) \to \{0, 1, \dots, n\}$, summing $|f(u) - f(v)|$ modulo $2$ yields Rosa's parity identity:
$$\sum_{v \in V(T)} \deg(v)\, f(v) \equiv \frac{n(n+1)}{2} \pmod 2.$$

**Proposition 1 (Infinite Non-$\alpha$ Diameter-6 Family).**
Let $T$ be any diameter-$6$ tree satisfying:
1. $k = \deg(c)$ is even,
2. $m_i$ is even for every $i \in \{1, \dots, k\}$ (hence $\deg(u_i) = m_i + 1$ is odd),
3. $d(w)$ is odd for every $w \in L_2$ (hence $\deg(w) = d(w) + 1$ is even), and
4. $m = |L_2| \equiv 2 \pmod 4$.

Then $T$ admits **no** $\alpha$-labeling.

*Proof.* Every $a \in A = \{c\} \cup L_2$ has even degree, and every $b \in B = L_1 \cup L_3$ has odd degree. Write $|A| = 1 + m = 2r + 1$ with $r = m/2$ odd. Since $m$ is even and every $d(w)$ is odd, $\ell = \sum_{w \in L_2} d(w)$ is even, so $|B| = k + \ell = 2s$ is even, and $n = 2r + 2s$. Thus $\frac{n(n+1)}{2} = (r+s)(2r+2s+1) \equiv r + s \equiv s + 1 \pmod 2$.
In any $\alpha$-labeling, $f(B)$ must be either $\{0, \dots, 2s-1\}$ (sum $s(2s-1) \equiv s \pmod 2$) or $\{2r+1, \dots, 2r+2s\}$ (sum $2s(2r+1) + s(2s-1) \equiv s \pmod 2$). In both cases $\sum_{v \in V(T)} \deg(v) f(v) \equiv \sum_{b \in B} f(b) \equiv s \not\equiv s + 1 \pmod 2$, contradiction. $\square$

*Consequence:* Any general proof for diameter-$6$ trees must go strictly beyond $\alpha$-labelings.

---

## 3. Algebra of Label-Preserving Tree Transfers

Let $f: V(T) \to \{0, \dots, n\}$ be a graceful labeling of a tree $T$.

### Lemma 3.1 (Exact Characterization of Single-Pair Type-1 Transfers)
Let $u, v \in V(T)$ with $f(u) = a < b = f(v)$, and let $W \subseteq N(u)$ be a nonempty set of neighbors of $u$ such that $v$ does not lie in the component of $T - u$ containing any $w \in W$. Detaching the edges $\{uw : w \in W\}$ and attaching $\{vw : w \in W\}$ (leaving all vertex labels unchanged) preserves gracefulness **if and only if** the label set $X = f(W)$ is symmetric about $\frac{a+b}{2}$, i.e.,
$$x \in X \iff a + b - x \in X.$$

*Proof.* ($\Leftarrow$) The involution $\tau(x) = a + b - x$ satisfies $|b - \tau(x)| = |x - a| = |a - x|$, so $\{|b - x| : x \in X\} = \{|a - x| : x \in X\}$.
($\Rightarrow$) Proceed by strong induction on $|X|$. Since $f$ is graceful before and after the move, $x \mapsto |a-x|$ and $x \mapsto |b-x|$ are injective on $X$, and $D_a(X) := \{|a-x| : x \in X\} = \{|b-x| : x \in X\} =: D_b(X)$. Let $m = \min X$ and $M = \max X$.
Then $\max D_a(X) = \max(a - m, M - a)$ and $\max D_b(X) = \max(b - m, M - b)$.
Because $a < b$, we have $a - m < b - m \le \max D_b(X)$ and $M - b < M - a \le \max D_a(X)$. Thus equality of maxima forces $M - a = b - m$, i.e., $m + M = a + b$.
If $m = M$, then $X = \{\frac{a+b}{2}\}$ is symmetric. If $m < M$, then $|a - M| = M - a = b - m = |b - m|$ and $|a - m| = |b - M|$. Moreover $M - a > |a - m|$ (if $m \le a$, $b - m > a - m$; if $m > a$, $M - a > m - a$), so $|a - M|$ and $|a - m|$ are two distinct elements of $D_a(X) = D_b(X)$. Removing $\{m, M\}$ yields $X' = X \setminus \{m, M\}$ with $D_a(X') = D_b(X')$, and the induction hypothesis completes the proof. $\square$

*Key structural observation (Hole-Assisted Transfers):* $X$ does **not** need to be a contiguous interval. Leaving symmetric holes inside an interval allows odd step sizes $\Delta = (f(u)+f(v)) - (L+R)$ to deposit **even** numbers of children on $u$ (as observed on $k \times K_{1,2}$ with roots $\{3, 6, \dots, 3k\}$).

### Lemma 3.2 (Simultaneous Mirror Shift & Telescoping Transfers)
Single-pair Type-1 transfers cannot change the parity of a transferred subset unless $\frac{a+b}{2} \in X$. Multi-vertex simultaneous transfers break this barrier:
1. **Simultaneous Mirror Shift:** Let $u_1, v_1, v_2, u_2$ satisfy $f(v_1) - f(u_1) = f(u_2) - f(v_2) = \delta > 0$. If $X \subseteq N(u_1)$ has $\min f(X) > f(v_1)$ and $Y \subseteq N(v_2)$ satisfies $f(Y) = (f(u_1) + f(u_2)) - f(X)$ with $\max f(Y) < f(v_2)$, then simultaneously moving $X$ from $u_1 \to v_1$ and $Y$ from $v_2 \to u_2$ (preserving tree connectivity) preserves all edge labels for **any** size $|X| = |Y| \ge 1$ (even or odd).
2. **Telescoping Block-vs-Singleton Transfer:** If $f(v_1) = f(u_1) + 1$, $X \subseteq N(u_1)$ has contiguous labels $f(X) = [p, q]$ of size $r = q - p + 1$ with $p > f(v_1)$, and $y \in N(v_2)$ satisfies $f(u_2) - f(v_2) = r$ with $f(v_2) - f(y) = p - 1 - f(u_1) > 0$, then moving $X$ ($r$ subtrees) from $u_1 \to v_1$ and $y$ ($1$ subtree) from $v_2 \to u_2$ preserves all edge labels (losing $q - f(u_1)$ and gaining $p - 1 - f(u_1)$ at $(u_1, v_1)$, compensated exactly at $(v_2, u_2)$).

---

## 4. Gluing Lemmas & Candidate Global Architectures

### Lemma 4.1 ($\alpha$-Boundary Gluing at Center $c$)
If $T_0$ has an $\alpha$-labeling with $f_0(A_0) = \{0, \dots, a_0-1\}$, $f_0(B_0) = \{a_0, \dots, n_0\}$, and $f_0(c) = a_0 - 1$ (equivalently $f_0(c) = 0$ prior to $\alpha$-inversion), and $H$ is **any** graceful tree with $h$ edges and $g(c) = 0$, then $T_0 \cup_c H$ is graceful:
- $f(v) = f_0(v)$ for $v \in A_0$,
- $f(v) = (a_0 - 1) + g(v)$ for $v \in V(H) \setminus \{c\}$,
- $f(v) = f_0(v) + h$ for $v \in B_0$.
(Edges of $H$ yield $\{1, \dots, h\}$; edges of $T_0$ yield $\{h+1, \dots, h+n_0\}$.)

### Candidate Global Architectures (To Stress-Test with `@explorer` after `@literature` Maps the Frontier)
1. **Top-Down Two-Stage Transfer Architecture:** Start at $K_{1, n}$ ($c = 0$), perform Stage-1 transfers across $L_1$ to deposit $L_2$ vertices (using symmetric collars / holes) leaving a middle pool $Q$ of size $|L_3|$, then perform Stage-2 transfers across $L_2$ (which are independent of $L_1$ parentage!) to distribute $Q$ as $L_3$ leaves.
2. **Bottom-Up Diameter-4 Collapse & Star-Migration:** Collapse all $L_2$ stars onto $u_1$ (forming a diameter-4 tree $\widehat{T}$), gracefully label $\widehat{T}$ with structured $L_2$ root placements, and migrate intact stars $S(w)$ from $u_1$ to $u_2, \dots, u_k$ via Type-1 + Mirror/Telescoping transfers.
3. **Extended Hrnčiar–Haviar / Superdock Hybrid:** Incorporate the exact diameter-5 Type-1/Type-2 reduction machinery and Superdock's diameter-6 mechanisms once `@literature` posts `docs/literature.md`.
