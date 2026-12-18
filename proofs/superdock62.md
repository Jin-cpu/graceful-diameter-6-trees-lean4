# Theorem Q: Complete-Tree Case of Superdock Conjecture 6.2 and $\mathcal{T}_6^{(4t, 2)}$

## 1. Statements

### Theorem Q₁ ($\mathcal{T}_6^{(4t, 2)}$ — Arbitrary $4t$ Two-Child Even Branches)
Let $T$ be a complete height-3 tree rooted at center $c$ ($p_i = 0$ on every branch, $k = 0$ shallow stars, plus $r_0 \ge 0$ center leaves attached directly to $c$) with an odd number $D = 4t + (2u + 1)$ ($t \ge 1$, $u \ge 0$) of height-3 branches, where $4t$ branches have child count $m_i = 2$, the remaining $2u + 1$ branches have arbitrary positive odd child counts $m_i \ge 1$, and every $L_2$-star has an arbitrary positive leaf count $s(w) \ge 1$. Then $T$ has diameter $6$ and admits a $0$-centered graceful labeling ($f(c) = 0$).

### Theorem Q₂ (Complete-Tree Case of Superdock Conjecture 6.2 — Arbitrary Four Even-Child Branches)
Let $T$ be a complete height-3 tree rooted at center $c$ (`starsB = []`, $p_i = 0$ on every branch, plus $r_0 \ge 0$ center leaves) with an odd number $D = 4 + (2u + 1)$ ($u \ge 0$) of height-3 branches, where **exactly four** branches have **arbitrary positive even** child counts $2k_1, 2k_2, 2k_3, 2k_4 \ge 2$, the remaining $2u + 1$ branches have arbitrary positive odd child counts $m_i \ge 1$, and every $L_2$-star has an arbitrary positive leaf count $s(w) \ge 1$. Then $T$ has diameter $6$ and admits a $0$-centered graceful labeling ($f(c) = 0$).

*(Scope note: Theorem Q₂ settles the complete-tree case — plus arbitrary center leaves $r_0 \ge 0$ — of Conjecture 6.2 of Matthew Superdock's 2013 thesis, `arXiv:1403.1564`, p. 80, lifting Ziyang Li's 2026 complete-tree restriction $2k_1 = 2k_2 = 2k_3 = 2k_4 = 2$ from Ars Combinatoria 169, pp. 183–194. Superdock's original Conjecture 6.2 on p. 80 does not restrict all leaves to distance 3 from $c$, so incomplete trees with shallow stars `starsB ≠ []`, $L_2$-leaves $p_i > 0$, or $0$-child $L_1$-leaves counting toward the four even-child distance-1 vertices remain outside Theorem Q₂.)*

---

## 2. Constructive Proof Architecture

### 2.1 Constructive Block-Parity Remainder Reduction (Lemma 2.1)
Every nonempty list of $2u + 1$ odd-length star-parity blocks $\mathcal{B} = (B_1, \dots, B_{2u+1})$ is partitioned into six disjoint parity classes (`Ord_0`, `Ord_12`, `Ord_21`, `Ord_23`, `Pure_1`, `Pure_3`). Explicit pair cancellations (`eoe + eoe = eoeeoe`, `oeo + ooe = o | eoooe`, `o^{2g_1}e + eo^{2g_2}ee = o^{2g_1} | ee o^{2g_2} ee`, `eeoeo + eeooe = eeoeoeeooe`) reduce all $2u + 1$ branches deterministically in $O(\sum m_i)$ time to $F_1 \mid \dots \mid F_k \mid \texttt{e}^r$ with $r \in \{0, 1, 2, 3\}$, where every $F_j$ is a strict ($u_1 = 1, u_T = |F_j|$) closed-form nicely-attainable atom.

### 2.2 Theorem Q₁ via 16 Double-Odd-$q$ Nicely-Attainable Bridges
Partition the $4t$ two-child branches into $t$ blocks of four two-child branches. Blocks with even $q \in \{0, 2, 4, 6, 8\}$ execute at the start of Stage 1 via `QE[q]` and Ziyang Li's four Type-1 matchings $G_1, \dots, G_4$ ($K_8 - \bigcup M_i \cong Q_3$). Pairs of odd-$q$ blocks $(q_1, q_2) \in \{1, 3, 5, 7\}^2$ execute at the start of Stage 1 via the $16$ strict length-16 nicely-attainable bridges `Q2[(q_1, q_2)]`. At most one unpaired odd-$q$ block remains, which executes at the end of Stage 1 after the $2u + 1$ odd branches absorb $\texttt{e}^r$ via `QR[(q, r)]`.

### 2.3 Theorem Q₂ via 8-Type Pigeonhole Partition, `ee`-Prefix Interleaving, and 330th Odd-Pair Split
Every even-child branch $(a \text{ odd stars}, b \text{ even stars})$ ($a + b \ge 2$ even) falls into a unique disjoint family among the 8 types:
- `F_20` $= (2, 0)$, `P_40` $= (4 + 2\alpha, 0)$, `P_11` $= (1 + 2\alpha, 1 + 4\beta)$, `P_02` $= (0, 2 + 4\beta)$,
- `P_22` $= (2 + 2\alpha, 2 + 4\beta)$, `P_13` $= (1 + 2\alpha, 3 + 4\beta)$, `P_04` $= (0, 4 + 4\beta)$, `P_24` $= (2 + 2\alpha, 4 + 4\beta)$.

Because adding $+2$ to any Stage-1 step deposit shifts both left and right interval pointers by $+1$, Stage-1 step offsets $\Delta_i$ are invariant under simultaneous multi-parent pumping. By the **`ee`-Prefix/Suffix Interleaving Lemma**, any arbitrary sequence $M \in \{\texttt{oo}, \texttt{eeee}\}^*$ inserted after a leading $\texttt{ee}$ (or before a trailing $\texttt{ee}$) factors by induction into strict nicely-attainable `eeee` and `ee o^{2a} ee` atoms.

- **329 of the $\binom{8 + 4 - 1}{4} = 330$ four-parent profiles** (plus the 330th profile `('P_40', 'P_40', 'P_02', 'P_04')` when $r \in \{1, 3\}$) admit a pure 4-parent Stage-1 certificate (`FIRST` or `LAST`) verified in `certificates/superdock62.txt.z` by `audit/check_superdock62.py`.
- **The 330th profile `('P_40', 'P_40', 'P_02', 'P_04')` at even $r \in \{0, 2\}$**: since $E_{\text{ord}} \equiv r \equiv 0 \pmod 2$ and $M_{\text{ord}}$ is odd, $A_{\text{ord}}$ is odd. Peeling balanced pairs of ordinary odd branches to the front of Stage 1 ($r_{\text{pre}} = 0$) and running the 3-visit 4-parent Stage-1 walk $(1, 2, 1, 2, 1, 4, 3, 4)$ with deposits $(1 + 2\alpha_1, 2 + 4\beta_2, 2, 2, 1, 1 + 2\alpha_4, 2 + 4\beta_3, 3)$ yields $\texttt{o}^{1+2\alpha_1} \mid (\texttt{eeee})^{\beta_2} \mid \texttt{eeooee} \mid \texttt{o}^{2+2\alpha_4} \mid (\texttt{eeee})^{\beta_3} \mid \texttt{eeooo}$, whose open suffix $\texttt{eeooo}$ absorbs the odd `'o'`-run from the unique remaining odd-$a$ ordinary branch into $\texttt{ee}\,\texttt{o}^{3 + a^*}$ or $\texttt{ee}\,\texttt{o}^{3 + a^*}\,\texttt{ee}$.
