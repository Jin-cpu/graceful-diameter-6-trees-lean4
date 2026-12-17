# Graceful Trees of Diameter 6: Literature Review & Frontier Map

**Status as of December 2026:** The conjecture **"Every tree of diameter 6 is graceful"** remains **OPEN**. No peer-reviewed paper, arXiv preprint, HexagonMath preprint, `openai/math` release, or `lefttosolve.com` / Lean 4 formalization has settled all diameter-6 trees (or the general Graceful Tree Conjecture, or Bermond's Lobster Conjecture).

---

## 1. Canonical Structural Representation of Diameter-6 Trees

A tree $T$ with $n$ edges ($n+1$ vertices) is **graceful** if there exists a bijection $f: V(T) \to \{0,1,\dots,n\}$ such that $\{|f(u)-f(v)| : uv \in E(T)\} = \{1,2,\dots,n\}$. A graceful labeling is an **$\alpha$-labeling** (Rosa 1967) if there exists a threshold $\lambda$ such that for every edge $uv \in E(T)$, $\min(f(u),f(v)) \le \lambda < \max(f(u),f(v))$ (equivalently, the two bipartition classes occupy $\{0,\dots,\lambda\}$ and $\{\lambda+1,\dots,n\}$). Complementation $g(v) = n - f(v)$ always preserves gracefulness and $\alpha$-labelings.

Every diameter-6 tree $T$ has a **unique center** $c$ of eccentricity $3$. Rooting $T$ at $c$ partitions $V(T)$ into depth layers $L_0 = \{c\}$, $L_1$, $L_2$, $L_3$, with bipartition
$$V_{\text{even}} = L_0 \cup L_2, \qquad V_{\text{odd}} = L_1 \cup L_3.$$
Decomposing $T$ at $c$ gives the canonical representation
$$T = (c;\; A_1, \dots, A_m;\; B_1, \dots, B_k;\; \ell_1, \dots, \ell_r), \qquad m \ge 2,\; k \ge 0,\; r \ge 0,$$
where:
- **$A_1, \dots, A_m$ (height-3 branches):** rooted at $a_i \in L_1$, where each $a_i$ has at least one non-leaf child $w \in L_2$ (which itself has $s(w) \ge 1$ leaf children in $L_3$), plus possibly $p(a_i) \ge 0$ leaf children at $L_2$.
- **$B_1, \dots, B_k$ (height-2 stars):** rooted at $b_j \in L_1$, where each $b_j$ has $t_j \ge 1$ leaf children at $L_2$ and no $L_3$ descendants.
- **$\ell_1, \dots, \ell_r$ (pendant leaves):** leaves at $L_1$ adjacent to $c$.

**Terminology warning (children vs. graph degree):** For any vertex $v \ne c$, $\deg_T(v) = \text{children}(v) + 1$, so "even number of children" $\iff$ "odd graph degree" and vice versa. For the center $c$, $\deg_T(c) = \text{children}(c) = m + k + r$. Mishra–Panda–Dash papers define a star branch rooted at $w \in L_2$ to be an *odd branch* when $s(w)$ is odd (so $\deg_T(w)$ is even), an *even branch* when $s(w) \ge 2$ is even ($\deg_T(w)$ odd), and a *pendant branch* when $s(w) = 0$. This document always explicitly states **child count** $\text{ch}(v)$ vs. **graph degree** $\deg_T(v)$.

---

## 2. Exact Mechanics of Hrnčiar & Haviar (2001) and Superdock's Transfer Algebra

### 2.1 Fundamental Reflection Law for Graceful Transfers
Let $f: V(T) \to \{0,\dots,n\}$ be a graceful labeling of a tree $T$, let $u \ne v \in V(T)$, and let $S \subseteq N_T(u)$ be a set of neighbors of $u$ whose components in $T - u$ do not contain $v$. Define $T'$ by replacing each edge $us$ ($s \in S$) with $vs$.

**Lemma (Reflection Invariance of Transfers).** *The labeling $f$ remains graceful on $T'$ if and only if the label set $f(S)$ is invariant under the involution $\rho_{u,v}(x) := f(u) + f(v) - x$, i.e.,*
$$x \in f(S) \iff f(u) + f(v) - x \in f(S).$$
*Proof.* For every $s \in S$, $|f(v) - f(s)| = |f(u) - (f(u) + f(v) - f(s))| = |f(u) - \rho_{u,v}(f(s))|$. Since $\rho_{u,v}$ is an involution on $\mathbb{Z}$, it permutes $f(S)$ iff the multiset of moved edge labels $\{|f(v)-f(s)| : s \in S\}$ equals $\{|f(u)-f(s)| : s \in S\}$. $\square$

### 2.2 Type-1 and Type-2 Transfers (Hrnčiar & Haviar, 2001)
Writing vertices by their labels under $f$, Hrnčiar & Haviar (*Discrete Math.* 233, 2001, 133–150) classify leaf/subtree transfers $u \to v$ into two types:

1. **Transfer of the First Type (Type-1):** $u \xrightarrow{[k,\, k+p]} v$, moving a **single contiguous interval** $f(S) = [k, k+p] = \{k, k+1, \dots, k+p\}$ ($p \ge 0$), valid iff
   $$f(u) + f(v) = 2k + p.$$
   - **Size / parity invariant:** $|S| = p + 1 \equiv f(u) + f(v) + 1 \pmod 2$.

2. **Transfer of the Second Type (Type-2):** $u \xrightarrow{[k,\, k+p] \cup [l,\, l+p]} v$, moving **two disjoint contiguous intervals of equal length** ($k + p < l$, $p \ge 0$), valid iff
   $$f(u) + f(v) = k + l + p.$$
   - **Size / parity invariant:** $|S| = 2(p+1)$ is always **even**.

### 2.3 Canonical Alternating Transfer Chain and Parity Invariants
Start from the gracefully labeled **base star** $K_{1,n}$ with root $f(v_0) = 0$ and leaves $\{1, 2, \dots, n\}$. Apply transfers along the alternating vertex sequence
$$v_0 = 0 \;\to\; v_1 = n \;\to\; v_2 = 1 \;\to\; v_3 = n-1 \;\to\; v_4 = 2 \;\to\; v_5 = n-2 \;\to\; \cdots$$
whose consecutive sums strictly alternate between $n$ and $n+1$:
$$v_{2j} + v_{2j+1} = n, \qquad v_{2j+1} + v_{2j+2} = n+1.$$

Tracing a pure **forward Type-1 chain** $v_0 \xrightarrow{I_1} v_1 \xrightarrow{I_2} v_2 \xrightarrow{I_3} v_3 \cdots$:
- **Step 1 ($0 \to n$, sum $n$):** Move $I_1 = [a_1, b_1] \subseteq [1, n-1]$ with $a_1 + b_1 = n$. Remaining children at $0$ are $[1, a_1-1] \cup [b_1+1, n-1] \cup \{n\}$, count $= 2a_1 - 1$ (**always odd**).
- **Step 2 ($n \to 1$, sum $n+1$, requires $a_1 \ge 2$ so $1$ stayed at $0$):** Move $I_2 = [a_2, b_2] \subseteq [a_1+1, b_1]$ with $a_2 + b_2 = n+1$. Remaining leaves at $n$ are $[a_1, a_2-1] \cup [b_2+1, b_1]$, count $= (a_2 - a_1) + (n - a_1 - (n+1 - a_2)) = 2(a_2 - a_1) - 1$ (**always odd**).
- **Step 3 ($1 \to n-1$, sum $n$):** Move $I_3 = [a_3, b_3] \subseteq [a_2, b_2-1]$ with $a_3 + b_3 = n$. Remaining leaves at $1$ are $[a_2, a_3-1] \cup [b_3+1, b_2]$, count $= (a_3 - a_2) + (n+1 - a_2 - (n - a_3)) = 2(a_3 - a_2) + 1$ (**always odd**).
- **In general:** Every pure forward Type-1 transfer along $0 \to n \to 1 \to n-1 \to \dots$ leaves behind an **odd** number of leaves at the source vertex (except the final recipient, which keeps the entire last interval $I_t$ of parity $n + t + 1 \pmod 2$). Note also that once $a_1 \ge 2$, the resulting labeling is **no longer an $\alpha$-labeling** (the bipartition classes interleave: $0 < 1 < a_1 < b_1+1$), which is precisely what gives transfer methods power beyond $\alpha$-labelings.

**Switching to Type-2 transfers:** If a vertex $v_j$ holds a single interval $[a_j, b_j]$ and performs a Type-2 transfer $[k, k+p] \cup [l, l+p]$ to $v_{j+1}$, it leaves behind the central "hole" $[k+p+1, l-1]$ in addition to the outer odd residue, allowing an **even or odd** leaf count at $v_j$. Thereafter, $v_{j+1}$ holds two disjoint symmetric intervals, so subsequent transfers along the chain can only be Type-2 transfers (shrinking from the inner or outer boundaries of the hole), which leave an **even** number of leaves at subsequent vertices when shrinking from the inner boundary.

### 2.4 Superdock's Algebraic Simplifications (arXiv:1402.6570, 1403.1564)
Superdock introduced three structural upgrades to Hrnčiar & Haviar's transfer toolkit:

1. **Type-2 Transfers Are Forward + Backward Type-1 Transfers in Disguise:**
   A Type-2 transfer $u \xrightarrow{[k,\,k+p] \cup [l,\,l+p]} v$ (with $f(u)+f(v) = k+l+p$) equals:
   - Forward Type-1: $u \xrightarrow{[k,\, l+p]} v$ (valid since $k + (l+p) = f(u)+f(v)$), followed by
   - Backward Type-1: $v \xrightarrow{[k+p+1,\, l-1]} u$ (valid since $(k+p+1) + (l-1) = k+l+p = f(v)+f(u)$).
   Along an entire chain $v_0 \to v_1 \to \dots \to v_t$, any sequence switching from Type-1 to Type-2 is simulated by running a forward Type-1 pass $v_0 \to v_1 \to \dots \to v_t$ and then a **backward Type-1 pass** $v_t \to v_{t-1} \to \dots \to v_s$ returning a nested contiguous subinterval ("hole"). Each vertex revisited on the backward pass retains an odd forward residue plus an odd backward residue, yielding **odd + odd = even** leaves!

   *Verified worked example ($n = 10$, yielding all-even degrees at $0, 10, 1, 9$):*
   - Start at $K_{1,10}$: $0$ has $[1,10]$.
   - Forward Type-1: $0 \xrightarrow{[2,8]} 10$ ($0$ keeps $\{1,9,10\}$); $10 \xrightarrow{[3,8]} 1$ ($10$ keeps $\{2\}$); $1 \xrightarrow{[3,7]} 9$ ($1$ keeps $\{8\}$, $9$ gets $[3,7]$).
   - Backward Type-1: $9 \xrightarrow{[4,6]} 1$ ($9$ keeps $\{3,7\}$); $1 \xrightarrow{[5,6]} 10$ ($1$ keeps $\{4,8\}$); $10 \xrightarrow{[5]} 0$ ($10$ keeps $\{2,6\}$, $0$ gets $\{5\}$ so $0$ has $\{1,5,9,10\}$).
   - Edge labels: from $0$: $\{1,5,9,10\}$; from $10$: $\{8,4\}$; from $1$: $\{3,7\}$; from $9$: $\{6,2\}$ $\implies$ exact bijection to $\{1,\dots,10\}$ with even child counts $(4; 2, 2, 2)$.

2. **Generalized Branch Rearrangement at Internal Vertices:** Extends Hrnčiar & Monoszová's root-level subtree rearrangement (for generalized banana trees) to arbitrary internal vertices.
3. **Attainable and Nicely Attainable Sequences** (`arXiv:1402.6570v2`, §2.1, Def. 6): Formalizes which sequences of leaf counts can be left behind by a *well-behaved* transfer sequence (*attainable*) and which leave the transfer context extendable to further steps (*nicely attainable*).

### 2.5 Why Diameter 5 Works (Hrnčiar & Haviar 2001) and Why Diameter 6 Breaks
- **Diameter 4 (Zhao 1989; Hrnčiar & Haviar 2001):** Every diameter-4 tree is graceful. Moreover, every diameter-4 tree whose unique center has **odd degree** has a graceful labeling with $f(c) = 0$ (equivalently $f(c) = n$).
- **Diameter 5 (Hrnčiar & Haviar 2001, *Discrete Math.* 233, 133–150):** A diameter-5 tree has a unique **central edge** $u_1 u_2$ joining two radius-2 trees $T_1, T_2$. Every non-central internal vertex lies at distance $1$ from $\{u_1, u_2\}$, so there is only **one** internal tier of leaf-bearing star centers beyond the central edge. Starting from $K_{1,n}$ with $u_1 = 0$ and $u_2 = n$, Hrnčiar & Haviar partition the star branches at $u_1, u_2$ by odd/even size, place $0$ and $n$ at the central edge (or apply a single reduction/transfer pass), and handle all four parity combinations of $(\deg(u_1), \deg(u_2))$ without ever needing to cascade split (two-interval) label sets through a second internal layer.
- **Why Diameter 6 Breaks:** Diameter 6 has a **single center** $c$ at $L_0$ and **two nested internal layers** ($L_1$ and $L_2$) above the leaves $L_3$. Handling an even child count at $L_0$ or $L_1$ requires a backward/Type-2 pass, which splits label intervals into non-contiguous blocks *before* descending to $L_2 \to L_3$. Coordinating split intervals across nested internal levels creates parity cascades that break Hrnčiar & Haviar's linear chain.

---

## 3. Complete Catalog of Already-Proved Subclasses of Diameter-6 Trees

Use the classes **K1–K10** below as the exact **novelty boundary** (any genuinely new theorem must cover trees outside $\bigcup_{i=1}^{10} \mathbf{K}_i$).

| ID | Proved Subclass (in diam-6 notation $T=(c; A_1,\dots,A_m; B_1,\dots,B_k; \ell_1,\dots,\ell_r)$) | Citation | Exact Scope / Notes |
|---|---|---|---|
| **K1** | All trees on **$\le 35$ vertices** ($\le 34$ edges) | Rosa (1967, $\le 16$); Aldred–McKay (1998, $\le 27$); Horton (2003, $\le 29$); Fang (2011, $\le 35$; unpub. $\le 39$) | Exhaustive computational verification |
| **K2** | All trees with **$\le 5$ leaves** | Huang–Kotzig–Rosa (1982, $\le 4$); **Ali Uyar (2026)** ($\le 5$, Lean 4) | Includes all diam-6 trees with $\le 5$ leaves (5-leg spiders, $(4,3)$ double-hub, $(3,3,3)$ triple-hub) |
| **K3** | **Caterpillars** ($m = 2$, $k = 0$, each $A_i$ has exactly one non-leaf $w_i \in L_2$) | Rosa (1967) | All admit $\alpha$-labelings |
| **K4** | **Symmetric / rooted balanced trees** (all vertices at distance $d$ from $c$ have the same degree, $k=r=0$) | Bermond–Sotteau (1976); Poljak–Sůra (1982) | Complete level-regular trees; $f(c)=0$ |
| **K5** | **Banana & generalized banana trees** ($k=r=0$, every $a_i \in L_1$ has $\text{ch}(a_i) = 1$, i.e. $\deg(a_i)=2$, arbitrary $s(w_i) \ge 1$) | Chen–Lü–Yeh (1997, conj.); Bhat-Nayak–Deshmukh (1996); Hrnčiar–Monoszová (2007, unpub.); Sethuraman–Jeba Jesintha (2009, *Adv. Appl. Discrete Math.* 4, 53–64; 2011) | Also extended banana trees (paths of fixed length $\ge 2$) |
| **K6** | **Restricted diameter-6 spiders** ($\text{ch}(v)=1$ for all $v \in L_1 \cup L_2$ non-leaf; legs of lengths in $\{1,2,3\}$) | Poljak–Sůra (1982); Bahls–Lake–Wertheim (2010); Jampachon et al.; Superdock (2014, `1403.1564`); Uyar (2026) | Proved when: (i) total legs $\le 5$; (ii) all legs length 3, or leg lengths in $\{2,3\}$ only ($r=0$, legs differ by $\le 1$); (iii) at most 4 legs of length $\ge 2$; (iv) **total legs $m+k+r$ is odd** (corollary of K7(e)!). *Open spider subcase:* even $m+k+r \ge 6$ with $m \ge 2, k \ge 0, r \ge 1$ and $m+k \ge 5$ (check Superdock `1403.1564` spider theorem for exact overlap) |
| **K7** | **Superdock's Transfer Classes & Ziyang Li's 4-Even Two-Child Extension** — center $c$ labeled $f(c)=0$: | **Matthew C. Superdock**, `arXiv:1402.6570` (2014/v2 June 2015) & thesis `arXiv:1403.1564` (2014), **Theorem 4, Corollary 5 & Conjecture 6.2**; **Ziyang Li (Dec 2026)**, *Ars Combinatoria* 169, 183–194 (`doi:10.61091/ars169-09`) | Superdock Thm 4 / Cor 5 requires $\text{ch}(c) = m+k+r$ **odd** AND every internal $v \in L_1$ has $\text{ch}(v)$ **odd** (plus $r=0$ in (a)–(b)), and one of:<br>**(a)** *Complete diam-6 tree* ($k=r=0$, no $L_2$-leaves; arbitrary $s(w)\ge 1$ at $L_2$, **no** $3 \pmod 4$ restriction for diam 6; note the $\not\equiv 3\pmod 4$ restriction applies in Thm 4(c)–(d) for diam $2r, r \ge 4$).<br>**(b)** *Controlled $L_2$-leaves:* $k=r=0$, no two $L_2$-leaves are siblings, and each $L_2$-leaf has a sibling $w \in L_2$ with **even** $s(w) \ge 2$.<br>**(e) / Cor. 5:** *All internal vertices have an odd number of children:* $m+k+r$ odd, every $a_i, b_j$ has odd child count, every non-leaf $w \in L_2$ has odd $s(w)$ (arbitrary $r \ge 0$ and arbitrary $L_2$-leaves allowed!).<br>**(f) Ziyang Li (Dec 2026):** *Four two-child even branches* ($k=r=0$, no $L_2$-leaves, odd $m = 4 + (2u+1)$, four branches with $m_i = 2$, $2u+1$ odd-$m_i$ branches, arbitrary $s(w) \ge 1$). *(In `v5.0.0` `Superdock62.lean`, Theorem Q₁ lifts $4 \to 4t$ two-child branches with $r \ge 0$, and Theorem Q₂ settles full Superdock Conjecture 6.2 for arbitrary four even child counts $2k_1,2k_2,2k_3,2k_4 \ge 2$ with $r \ge 0$.)* |
| **K8** | **Mishra–Panda–Dash & Rout–Mishra–Nayak Component-Moving Classes** | Mishra–Panda–Dash (*IJMTT* 2014; *J. Discrete Math. Sci. Cryptogr.* 2016); Mishra–Panda (*BJMCS* 2017); Rout–Mishra–Nayak (*TWMS* / *EJGTA* 2017) | Diameter-6 trees with $m+k$ odd (or restricted $m_e, k_e \equiv 0,1 \pmod 4$) and each $a_i$ having an odd number of $L_2$-branches that are either all-odd, all-even, or drawn from six restricted odd/even/pendant combinations |
| **K9** | **Special Diameter-6 Lobsters ($m = 2$)** | Morgan (2008, *perfect matching*); Ng (1986); Wang–Jin–Lu–Zhang (1994); Mishra–Panigrahi (2005–2010); **Younso / GPT-6 Astra / Codex (2026, Hexagon, Lean 4)** (*subcubic lobsters $\Delta \le 3$*) | A diam-6 tree is a **lobster iff $m = 2$** (deleting leaves once leaves radius-2 tree $T'$ with $c$ having only 2 non-leaf neighbors $a_1, a_2$, i.e. a caterpillar on spine $a_1 - c - a_2$). **General diam-6 lobsters ($m=2$) remain OPEN** outside perfect-matching, subcubic ($\Delta \le 3$), and restricted branch-parity classes |
| **K10** | **Amalgamations & Asymptotic Leaf Extensions** | Stanton–Zarnke (1973); Koh–Rogers–Tan (1979); Superdock (2014); **Akram Younso (2026, Hexagon, Lean 4)** | Identical graceful branches glued at $c$; or leaf extensions of any base tree $H$ on $h$ vertices once total edges $N \ge 3{,}955{,}201\, h^7$ |

**Important Non-Overlap Notes (2015–2026 Literature):**
- **Wang, Yang, Hsu & Cheng (2015)** (*Appl. Anal. Discrete Math.* 9(1), 1–12), *"Infinitely many equivalent versions of the graceful tree conjecture"*, verified equivalence of their labeling variants for trees of diameter $\le 7$; they did **not** prove all trees of diameter 6 or 7 are graceful.
- **Obinna Okechukwu (Oct 2026)** (`arXiv:2611.01340`), *"Graceful supertrees with at most $2m - \mathrm{diam}(T)$ edges"*, proves a supertree embedding bound, not gracefulness of diameter-6 trees.
- **Recent 2026 Lean 4 proof architectures worth studying:**
  - *Uyar (2026)* overcame the 44-year 5-leaf barrier by proving an **Internal-Zero Three-Arm Spider Theorem** (placing $0$ at an arbitrary internal vertex rather than forcing $0$ on the center/leaf, showing $S(a,b,m+c)$ has $0$ at distance $m$ iff $(a,b,m,c) \ne (1,1,1,2)$) combined with mod-4 Presburger case splits and $\alpha$-amalgamation.
  - *Younso / GPT-6 Astra / Codex (2026)* proved subcubic lobsters via a **4-letter path encoding** + finite-automaton block transition table (6,104 rules) tracking boundary rank invariants.
  - *Younso (2026)* proved the $3{,}955{,}201\, h^7$ leaf-extension bound by **parity control of two competing constructions**.

---

## 4. Exact Structural Obstructions & Remaining Open Residual Frontier

### 4.1 Global Parity Identity for All Graceful Trees
For any graceful labeling $f$ of a tree $T$ with $n$ edges, $|f(u)-f(v)| \equiv f(u)+f(v) \pmod 2$ gives
$$\sum_{\substack{v \in V(T) \\ \deg_T(v)\text{ odd}}} f(v) \;\equiv\; \sum_{i=1}^{n} i \;=\; \frac{n(n+1)}{2} \;\equiv\; \left\lceil \frac{n}{2} \right\rceil \pmod 2.$$

### 4.2 Obstruction 1: Provable Non-Existence of $\alpha$-Labelings in Diameter 6
Any proof strategy restricting to $\alpha$-labelings is **provably impossible**:
- **Smallest non-$\alpha$ tree (Rosa 1967):** The 7-vertex, 6-edge diameter-4 subdivided star $S(2,2,2)$ (all $4$ vertices in $V_{\text{even}}$ have odd degree, all $3$ in $V_{\text{odd}}$ have even degree; any contiguous block of $4$ labels in $\{0,\dots,6\}$ has $2$ odd labels $\equiv 0 \pmod 2$, contradicting $\lceil 6/2 \rceil = 3 \equiv 1 \pmod 2$).
- **Explicit infinite diameter-6 non-$\alpha$ family:** Take any diameter-6 tree where $\deg_T(c)$ is **even**, every $u \in L_1$ has **odd** degree (even $\ge 2$ children), every $w \in L_2$ has **even** degree (odd $\ge 1$ $L_3$-leaves, so no $L_2$-leaves), and $|V_{\text{even}}| = 1 + |L_2| \equiv 3 \pmod 4$.
  - *Proof:* Every odd-degree vertex lies in $V_{\text{odd}} = L_1 \cup L_3$. Since $\sum_{v \in V_{\text{even}}} \deg_T(v) = n$ is even, $n = |V_{\text{even}}| + |V_{\text{odd}}| - 1$ implies $|V_{\text{odd}}|$ is even and $n - |V_{\text{odd}}| = |V_{\text{even}}| - 1 \equiv 2 \pmod 4$. In any $\alpha$-labeling, $f(V_{\text{odd}})$ is a contiguous block of $|V_{\text{odd}}|$ integers, containing exactly $|V_{\text{odd}}|/2$ odd integers, whereas the parity identity requires $n/2 \equiv |V_{\text{odd}}|/2 + 1 \pmod 2$ odd labels—contradiction.
  - *Minimal concrete instance (15 vertices, 14 edges):* $\deg(c)=2$, $a_1$ has 2 children $w_1,w_2$, $a_2$ has 4 children $w_3,\dots,w_6$, each $w_j$ has 1 leaf ($|V_{\text{even}}|=7$, $|V_{\text{odd}}|=8$, $n=14$).

### 4.3 Obstruction 2: Failure of $0$-Centeredness ($f(c) = 0$) When $\deg_T(c)$ Is Even
- **Van Bussel (2002, 2004)** (*"0-Centred and 0-ubiquitously graceful trees"*) showed that even trees of **diameter 4** fail to be $0$-centered when $\deg_T(c)$ is even.
- *Verified minimal diameter-4 non-$0$-centered example (6 vertices, 5 edges):* Center $c$ of degree 2 adjacent to $v_1$ (2 leaves) and $v_2$ (1 leaf). Exhaustive case check over all 8 placements of $f(v_1), f(v_2)$ with $f(c)=0$ (one must be $5$ for edge label $5$) yields **zero** graceful labelings.
- **Consequence for diameter 6:** Standard transfer methods anchor $f(c) = 0$ at the root of $K_{1,n}$, which naturally yields odd $\deg(c)$ (or requires pushing a backward transfer all the way back to $c$). A universal proof for diameter 6 **must either** (a) determine whether non-$0$-centered diameter-6 trees exist and allow $f(c) \notin \{0, n\}$ (placing $0$ at $L_1$, $L_2$, or $L_3$), **or** (b) handle even $\deg(c)$ via non-root-zero / shifted / amalgamated constructions. *(Priority test for `@explorer`: check exhaustively on $n \le 16$ whether every diameter-6 tree is $0$-centered or find the minimal non-$0$-centered diameter-6 tree!)*

### 4.4 Obstruction 3: The Exact Open Residual Cases of Diameter 6
Comparing $\bigcup \mathbf{K}_i$ against all diameter-6 trees $T = (c; A_1,\dots,A_m; B_1,\dots,B_k; \ell_1,\dots,\ell_r)$ isolates **four core open gaps**:

1. **Even-degree center ($m + k + r$ even):** Almost all published diameter-6 theorems (Superdock Thm 4, Mishra–Panda–Dash) assume $m+k+r$ is odd (or restrict $m_e, k_e \bmod 4$). Complete diameter-6 trees with even $m$ and arbitrary $L_1, L_2$ degrees are **OPEN**.
2. **Even-child internal vertices at $L_1$ ($\text{ch}(a_i)$ or $\text{ch}(b_j)$ even):** Superdock Thm 4 requires *every* internal vertex at $L_1$ to have an odd number of children. Trees with even-child $a_i \in L_1$ (especially mixed with both even-child and odd-child $w \in L_2$) cause the nested two-tier split-interval cascade and are **OPEN** (even when $m+k+r$ is odd!).
3. **Mixed depths & sibling $L_2$-leaves ($r \ge 1$, $k \ge 1$, or $p(a_i) \ge 2$) combined with even-child $L_2$-vertices:** Superdock Cor. 5 allows arbitrary $L_1, L_2$ leaves *only* when every $w \in L_2$ has odd $s(w)$; Superdock Thm 4(b) allows even $s(w)$ *only* when $k=r=0$, no two $L_2$-leaves are siblings ($p(a_i) \le 1$), and every $L_2$-leaf has an even-child sibling. Allowing arbitrary $B_j$ stars, $L_1$-leaves, and sibling $L_2$-leaves alongside even-child $L_2$-stars is **OPEN**.
4. **Even the Lobster Subcase ($m = 2$) Is Open:** All diameter-6 trees with $m = 2$ (two arbitrary height-3 branches $A_1, A_2$ plus arbitrary $B_1,\dots,B_k$ and $\ell_1,\dots,\ell_r$) are lobsters, yet remain **OPEN** in full generality (outside perfect-matching, subcubic $\Delta \le 3$, and narrow parity tuples).

### 4.5 Strategic Hierarchy of Novelty Milestones
1. **Primary Goal (Full Conjecture):** Every tree of diameter 6 is graceful.
2. **High-Impact Intermediate Breakthroughs (strictly beyond K1–K10):**
   - **All diameter-6 lobsters** ($m = 2$, arbitrary $A_1, A_2, B_j, \ell_t$ — settles Bermond's conjecture at diameter 6).
   - **All complete diameter-6 trees** ($k = r = 0$, no $L_2$-leaves, arbitrary parities at $L_0, L_1, L_2$ — lifts Superdock Thm 4(a)'s odd-child restrictions at $L_0$ and $L_1$).
   - **All odd-center (or arbitrary-center) diameter-6 trees with arbitrary $L_1$-child parities and arbitrary $L_2$-stars** (lifting the $L_1$-odd-child and sibling-$L_2$-leaf obstructions of Superdock Thm 4(b),(e)).
   - **All diameter-6 spiders** (if even-degree mixed $\{1,2,3\}$-leg spiders are not fully covered by Superdock `1403.1564` — verify before claiming standalone novelty).

---

## 5. Key Primary References

1. **A. Rosa (1967)**, *On certain valuations of the vertices of a graph*, Theory of Graphs (Rome, 1966), Gordon and Breach, pp. 349–355.
2. **R. G. Stanton & C. R. Zarnke (1973)**, *Labeling of balanced trees*, Proc. 4th SE Conf. Combin., Graph Theory and Computing, pp. 479–495.
3. **J.-C. Bermond & D. Sotteau (1976)**, *Graph decompositions and $G$-designs*, Proc. 5th British Combin. Conf., pp. 53–72.
4. **K. M. Koh, D. G. Rogers & T. Tan (1979)**, *On graceful trees*, Nanta Math. 10, 207–211.
5. **C. Huang, A. Kotzig & A. Rosa (1982)**, *Further results on tree labellings*, Utilitas Math. 21C, 31–48.
6. **S. Poljak & M. Sůra (1982)**, *An algorithm for graceful labelling of a class of symmetrical trees*, Ars Combin. 14, 57–66.
7. **S. Zhao (1989)**, *All trees of diameter four are graceful*, Ann. New York Acad. Sci. 576, 700–706.
8. **W.-C. Chen, H.-I. Lü & Y.-N. Yeh (1997)**, *Operations of interlaced trees and graceful trees*, Southeast Asian Bull. Math. 21, 337–348.
9. **H. J. Broersma & C. Hoede (1999)**, *Another equivalent of the graceful tree conjecture*, Ars Combin. 51, 183–192.
10. **P. Hrnčiar & A. Haviar (2001)**, *All trees of diameter five are graceful*, Discrete Math. 233(1–3), 133–150.
11. **F. Van Bussel (2002/2004)**, *0-Centred and 0-ubiquitously graceful trees*, J. Combin. Math. Combin. Comput. 50 (2004) / 2002 preprint.
12. **P. Hrnčiar & G. Monoszová (2007)**, *A new family of graceful trees*, Matej Bel University manuscript (generalized banana trees).
13. **D. Morgan (2008)**, *All lobsters with perfect matchings are graceful*, Electron. Notes Discrete Math. 11 / Bull. ICA.
14. **G. Sethuraman & J. Jeba Jesintha (2009)**, *All banana trees are graceful*, Adv. Appl. Discrete Math. 4(1), 53–64.
15. **P. Bahls, S. Lake & A. Wertheim (2010)**, *Graceful labelings of trees with maximum degree three / spiders*, Involve / arXiv.
16. **W. Fang (2011)**, *A computational approach to the graceful tree conjecture*, arXiv:1003.3045 (all trees $\le 35$ vertices).
17. **M. C. Superdock (2014/2015)**, *New graceful diameter-6 trees by transfers*, arXiv:1402.6570v2; *The Graceful Tree Conjecture: a class of graceful diameter-6 trees*, arXiv:1403.1564 (Princeton thesis).
18. **D. Mishra, A. C. Panda & R. B. Dash (2014/2016/2017)** & **S. K. Rout, D. Mishra & P. C. Nayak (2017)**, *Classes of graceful diameter-six trees* (*IJMTT* 2014; *J. Discrete Math. Sci. Cryptogr.* 2016; *BJMCS* 2017; *EJGTA/TWMS* 2017).
19. **J. A. Gallian (2024–2026)**, *A Dynamic Survey of Graph Labeling*, Electron. J. Combin., Dynamic Survey DS6 (27th+ ed.).
20. **A. Uyar (2026)**, *Every Tree with at Most Five Leaves Is Graceful: A Machine-Checked Proof in Lean 4*, `aliuyar.dev`.
21. **A. Younso / GPT-6 Astra / Codex (2026)**, *A finite certificate for graceful labelings of subcubic lobsters*, `hexagonmath.org` (Lean 4).
22. **A. Younso (2026)**, *Polynomial thresholds for graceful leaf extensions of arbitrary trees*, `hexagonmath.org` (Lean 4; $N \ge 3{,}955{,}201\, h^7$).
23. **O. Okechukwu (Oct 2026)**, *Graceful supertrees with at most $2m - \mathrm{diam}(T)$ edges*, arXiv:2611.01340.
24. **Z. Li (Dec 2026)**, *Graceful labelings of a class of complete diameter-six trees*, Ars Combinatoria 169, 183–194 (`doi:10.61091/ars169-09`).

---

## 6. Post-Audit Literature Refinement Note (Mishra–Panda–Dash Clarification)

An independent post-formalization cross-check of **Mishra, Panda & Dash (2014–2017)** confirmed an important notation subtlety in **K8**: in their convention, $m_e$ counts diameter-4 branches attached to the center whose $L_1$ root $a_i$ has **odd degree**—equivalently, **even child count** $m_i = \deg(a_i) - 1$ (and $n_e$ similarly counts $B$-stars with odd degree / even $t_j$). In particular, their Theorem 2.1 ($m+n$ odd, $m_e \equiv 0 \pmod 4$, $n_e \equiv 0 \pmod 4$) and Theorem 2.3 ($m_e \equiv 1 \pmod 4$, $r \ge 0$, with $\deg(a_i) \ge 4$ and $n_e \equiv 0, 1 \pmod 4$) cover specific diameter-6 subcases where $L_2$-stars attached to each $a_i$ are uniformly all-odd or all-even.

Consequently, for strict novelty accounting in this repository:
- Subcases of **Theorems 1A, 1B, and 2A** with $E_A \equiv 0, 1 \pmod 4$ overlap parts of Mishra–Panda–Dash and should be cross-checked case-by-case before claiming standalone novelty in those residue classes.
- The **unconditional $E \equiv 2, 3 \pmod 4$ closure** of Theorem 1A, **even-$m$ ($m \ge 4$) reductions** of Theorem 1C, **4-state mixed-parity + sibling-$L_2$-leaf automaton** of Theorem 2B, **mixed-parity Mirror-Split & 100% $\deg(c)=2$ non-$\alpha$ resolution** of Theorem 2C / Corollary 2C-2, and **mixed-parity bilateral-leaf lobsters** of Theorem 2D / Corollary 2D lie strictly outside K1–K10 including Mishra–Panda–Dash.
