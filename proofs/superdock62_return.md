# Returning to level one during the leaf transfer

The target is [Superdock, Conjecture 6.2, p. 80](https://arxiv.org/pdf/1403.1564#page=86).
The center has odd degree, exactly four neighbors have an even number
of children (including zero), and the center must receive label 0.
The results here are a computer-assisted theorem for at most eleven noncentral
non-leaves and a direct construction with unboundedly many non-leaves.

Work with a tree rooted at 0. Each row is the list of counts of children of its
level-two vertices. A zero represents one leaf at level two. An empty row is a
direct leaf at 0. All permutations of rows and of entries within a row are free.

## Mixed six-row family

Start with at least one direct leaf. Put all but one aside for now. Take integers
$a,b,c,d,e,f\ge0$. In the following display positive entries shown are minima.
Each such entry independently admits any even increment. The last positive
entry in row E may instead be ANY positive integer. Write $0^k$ for $k$ zeros.

* A = $(4,3,3,4,0^{1+2a})$
* F = $(1,1,0^{2+2f})$
* B = $(1,1,0^{3+2b})$
* C = $(1,1,0^{3+2c})$
* D = $(1,0^{2+2d})$
* E = $(1,0^{2+2e})$

The core has $n$ edges. Start with a star at 0 on $0,\ldots,n$.
The notation $u\to v:k$ leaves $k$ vertices at $u$ from its current bag,
transferring the inside interval to $v$. From bag $[l,h]$ remove
$(k+\delta)/2$ from the left and $(k-\delta)/2$ from the right,
where $\delta=u+v-l-h$. If $k\ge|\delta|$ and $k\equiv\delta\bmod2$,
these counts are nonnegative integers. The sent interval reflects around
$(u+v)/2$. Pairing $z$ with $u+v-z$ shows that every old weight
$|z-u|$ reappears as $|(u+v-z)-v|$. The bag consists of pendant
vertices and the destination lies outside the sent interval. Consequently
the move also preserves the tree property.

1. Perform $0\to n:7,\ n\to1:1,\ 1\to n:2,\ n\to2:3,\
2\to n-2:2,\ n-2\to3:1,\ 3\to n-3:3,\ n-3\to4:1$.
The root labels $(n,1,2,3,n-2,n-3)$ represent $(A,F,B,C,D,E)$.
The vertex $n-1$ is the direct leaf. Put $X_i=4+i$ and $Y_j=n-3-j$.
The owners of $X_0,Y_1,X_1,\ldots,Y_6,X_6$ are
$A,F,F,A,A,B,A,B,D,C,C,C,E$. Keep $Y_6$ as a leaf at C.
The remaining bag belongs to $X_0$ and its endpoints sum to $X_0+Y_0$.

2. Visit these hosts in order. At each host retain the amount below and
send the remaining interval to the next host. The last retains everything.

| hosts | retentions |
| --- | --- |
| $X_0,Y_{-3},X_{-1},Y_{-1},X_{-2},Y_0$ | $3,1,2,1,1,1$ |
| $X_{-3},Y_0,X_{-2},Y_2,X_0,Y_1$ | $2,1,2,2,1,1$ |
| $X_1,Y_2,X_2,Y_{-1},X_3,Y_3$ | $1,1,3,1,4,1$ |
| $X_4,Y_4,X_5,Y_5,X_6$ | $1,1,1,1,1$ |

For each host add any extra even quota to its first visit. This includes
additional pairs of zeros at any of the six roots. Each positive star is at
its named slot and the last quota at $X_6$ absorbs the unrestricted size.
Restore the direct leaves as the next largest labels, each joined to 0.
Exactly three direct leaves give odd degree and four even rows counting empties.

## Paired extension of the six-row construction

The later [closed excursion construction](superdock62_seam.md) removes the
residual bound for these additional rows at fixed original minima, lowers
the four star minima in A, and allows further types of additional rows.

We may add **any** $2g$ nonempty rows. A deep new row has a positive odd
number of positive entries, of arbitrary sizes, and an even number of zeros.
A shallow new row consists of a positive odd number of zeros. Set aside one
slot at a shallow row and one slot per positive entry at a deep row. Its
**residual** is the number of zeros left after setting aside those slots.

Choose one of two bounds.

* Direct transfers use $b=g$ and have no lower bound on the residual.
* Short transfers use $g\ge4$ and $b=g\bmod 2$. It suffices that every new
  row have residual at least 8. The required sizes of the four large stars
  then stay bounded as the number of rows increases.

In the six original rows, raise all four displayed star minima in A by $b$
and raise the two zero minima in A and B by $b$ each. Keep the independent
even increments. If any new row is deep, require the unique positive entry
of E to be positive even. All other hypotheses stay unchanged.

The labeling allows any $r\ge1$ direct leaves. For Superdock 6.2 choose
$r=3$ if $g$ is even and $r=1$ otherwise. F has even length, A and B
are even exactly for odd $g$, and all other nonempty rows are odd.
There are always at least two deep rows.

### First transfer stage

Put all but one direct leaf aside, and let $n$ be the remaining edge count.
Write $L_i=4+i$, $H_j=n-3-j$, $X_i=L_{g+i}$ and $Y_j=H_{g+j}$.
Use the eight initial transfers of the six-row construction, changing the
first retention from 7 to $7+2g$. The additional row roots are
$L_0,H_1,L_1,H_2,\ldots,L_{g-1},H_g$. The initial 13 slots have the
same owners as before, now starting at $X_0$. The eighth transfer sends
the bag to $L_0$.

Order the deep new rows and their active stars by the odd-row lemma
([OddBranchCalculus.lean](../lean/GracefulDiam6/OddBranchCalculus.lean),
theorem `oddBranches_lemma21`). It only assumes odd row lengths
and also works for an even number of rows. Use the positive entries for this
lemma. Append the shallow rows. From each new root transfer to the next
one, finally to $X_0$, retaining exactly its odd number of slots.
Since alternating differences are $-1,+1,-1,+1,\ldots$, these are
consecutive blocks in $Y_7,X_7,Y_8,X_8,\ldots$. Now the current host is
$X_0$, and the endpoint sum is $X_0+Y_0$.

### Second transfer stage

The following sequence replaces the original host sequence. Semantically
the predecessor is $H_g$.

$$
\begin{aligned}
&L_g,H_{-3},L_{-1},H_{-1},L_{-2},H_0,L_{-3},H_0,L_{-2},\\
&H_{g+2},L_g,H_{g+1},L_{g+1},H_{g+2},L_{g+2},H_{-1},\\
&L_{g+3},H_{g+3},L_{g+4},H_{g+4},L_{g+5},H_{g+5},L_{g+6}.
\end{aligned}
$$

If a deep new row exists, the next host is $H_{g+7}$. This jump passes
the unused $Y_6$ at cost 2. Otherwise the last host keeps the bag.
For each nonterminal visit $u_i$ the minimum retention is
$|u_{i+1}-u_{i-1}|$, since the bag endpoint sum is $u_{i-1}+u_i$.
For direct transfers the first 22 minima, followed by the jump cost if needed, are

$$
3+g,1+g,2,1,1,1,0,1,2+g,2+g,1,1,1,1,3+g,1,4+g,1,1,1,1,1,\quad 2.
$$

The seventh host takes an additional two, the two zeros at F.
These costs sum at each old host to the prescribed minima, counting
the one zero already placed at C in the first stage.

For short transfers put $w=g-b$, even and at least four. Insert the
following successive pairs in the indicated gaps of that same sequence.

| Gap (before and after) | Indices in order | Pairs inserted |
| --- | --- | --- |
| $L_g,H_{-3}$ | $y=w-3,w-5,\ldots,1$ | $(H_y,L_{y+b+1})$ for $y>1$, then $(H_1,L_b)$ |
| second $L_{-2},H_{g+2}$ | $x=0,2,\ldots,w-2$ | $(H_{x+2-b},L_x)$ except the last pair $(H_g,L_{w-2})$ |
| $L_{g+2},H_{-1}$ | $y=w-1,w-3,\ldots,1$ | $(H_y,L_{y+b})$ |
| second $H_{-1},L_{g+3}$ | $y=3,5,\ldots,w-1$ | $(L_{y-1+b},H_y)$ |

The four pairs of minimum costs at the old endpoints become, respectively,
$(3+b,1+b),(2-b,2+b),(3+b,1),(1,4+b)$. At the left endpoint
of the second gap add $2b$ to the minimum. The old rows therefore meet
exactly the requirements for parameter $b$.

Here are the charges to the new roots. Each entry is per visit. They
follow by subtracting the indices immediately before and after that visit.

| Gap | Low roots | High roots |
| --- | --- | --- |
| 1 | 2 except 4 at $L_b$ | 2 except 4 at $H_1$ |
| 2 | 2 except $2+2b$ at $L_{w-4}$ | 2 |
| 3 | 2 | 2 except 3 at $H_{w-1}$ |
| 4 | 2 except 4 at $L_{2+b}$ | 2 except 5 at $H_{w-1}$ |

In particular the two odd charges at $H_{w-1}$ sum to 8. This root
does not occur in gaps 1 or 2. The other high roots cost at most 8
in total, since $H_1$ is absent from gap 4. For low roots, gaps 1 and 4
use indices of parity $b$, while gap 3 has the opposite parity.
When $b=0$, the four-unit exceptions in gaps 1 and 4 are at 0 and 2,
respectively, and gap 1 omits index 2. Thus even indices cost at most
6 and odd ones at most 2. When $b=1$ gap 2 touches only even indices.
Its exceptional even index $w-4$ costs at most $4+2=6$ overall,
and the exceptional odd indices 1 and 3 each cost 4. All low totals
are even. These formulas include $w=4$, when gaps 1 and 4 each
contain just one pair. The bound 8 is attained for this route.
A row need only cover the sum actually charged to its root.

An unvisited new root can receive its residual in an intermediate stop.
In a segment with predecessor $p$, current host $u$ and destination $v$,
take a new root $z$ between $p$ and $v$ on their side, possibly $z=p$.
Replace $u,v$ by $u,z,u,v$. The middle cost is zero, and the two costs
at $u$ total $|z-p|+|v-z|=|v-p|$. Thus $z$ can keep any even residual.
The descent from $(g,g)$ to $(-1,-3)$ in index coordinates is monotone
for either construction and passes every new root coordinate. This covers
all omitted roots, including the initial high coordinate.

Finally the positive tail has a concatenation of strict nicely attainable
words and a terminal string of at most three even stars by the odd-row
lemma. Use the existing closed-form walks, starting at $Y_7$ with
predecessor $X_6$. The indices advance with unit stride and the first
step has the required orientation with the high side first. Shallow slots
follow all active slots and need no visits. Give every even excess to one
visit at that host, reserving the remaining quota at the terminal host.
All destinations are outside the residual interval and the final positive
quota ensures no earlier transfer empties it. The construction uses no
certificate archive.

## Insertion at a cut, allowing all old vertices as hosts

Let a gracefully labeled skeleton on $0,\ldots,m$ have a cut after vertex
label $t$. Suppose precisely its edges of weight $>k$ cross the cut.
Increase all labels $>t$ by $L$, the number of new pendant vertices to add.
The absent vertex labels are $t+1,\ldots,t+L$ and the missing weights are
$k+1,\ldots,k+L$. Prescribe quota $q_h\ge0$ for every old host $h$,
including the root and first-level hosts, with $\sum q_h=L$.
Use the original labels when indexing hosts. Put
$i=h-(t-k)$ for $h\le t$ (host $X_i$),
$j=t+k+1-h$ for $h>t$ (host $Y_j$).
At new label $t+1+z$ the normalized weight $d=$ weight $-(k+1)$
is $z-i$ or $L-1-z-j$ respectively. Indices may be negative.

Start a grid walk at $(x,y)=(0,0)$. A unit vertical step in either direction
uses one token of $X_x$. A horizontal one uses one token of $Y_y$.
It suffices that a walk consumes all quotas and ends anywhere.
To see this, start with two unused intervals $[a,b]=[0,L-1]$ of labels
and $[c,d]=[0,L-1]$ of weights in normalized coordinates.
Maintain $x=a-c$ and $y=L-1-b-c$. The hosts $X_x$ and $Y_y$ map the
label interval onto the weight interval in increasing and decreasing order.
For U remove $(b,d)$, D remove $(a,c)$, R remove $(a,d)$ and L remove
$(b,c)$, respectively (label,weight). Each step changes the indicated
coordinate by the unit increment and keeps the formulas true.

Thus quotas may first be reduced independently by the rule
$0\mapsto0$, positive odd $\mapsto1$, positive even $\mapsto2$.
Any walk for these representatives lifts by inserting out-and-back pairs
at the first step charged to that host. This implication is one-way.
Adding any further direct leaves at the root labeled 0 is free.

### Three branches of lengths at least 2, 2, 1

Use an eight-edge skeleton with three root neighbors. Two have two children
apiece and the third has one. The five children are slots for arbitrary
nonnegative leaf counts. Additional children of the three neighbors are
all leaves and are also quotas in the walk. We may spend zero, one, or two
of the direct leaves at the root on the walk and append all others later.
For even additional quotas on each neighbor, there are 12 reduced types on
each two-slot branch (six unordered pairs from 0,1,2 times two choices of
extra quota 0 or 2), hence 78 unordered pairs of branches. The singleton
branch has six reduced types. This makes 468 reduced configurations.
A finite forward recurrence from (0,0) with each vector of unspent quotas,
merging equal states and keeping a single prefix, suffices.

## Computer-assisted theorem for a bounded number of non-leaves

**Theorem.** Superdock 6.2 holds if there are at most eleven non-leaves
other than the center. The total edge count is unbounded.

Write $d_i$ for the number of active second-level stars in a nonempty
row and $p_i$ for the number of zeros in the row. The row length is
$m_i=d_i+p_i$. Let $B$ be the number of nonempty rows and let
$K=B+\sum d_i$. This is the count in the hypothesis. A shallow star
contributes one, an empty row contributes zero. At least two rows have
$d_i>0$, so $4\le K\le11$ under this hypothesis.

### Reduction

For each positive star reduce its leaf count to 1 or 2 according to parity.
Independently reduce $p_i$ to 0, 1 or 2 by the same rule, keeping zero
distinct. A reduced nonempty row with $d$ active stars is specified by its
number of odd stars in $0,\ldots,d$ and its reduced zero count. For $d=0$
the zero count must be positive. The required number of direct leaves is

$$
r=4-\#\{i:m_i\text{ is even}\}.
$$

Require $r\ge0$ and $B+r$ odd. Neither condition changes under lifting.
Enumerate unordered rows by partitioning $K$ into contributions $1+d$.
For each group of equal contributions form multisets of the allowed types,
then discard cases with fewer than two active rows or the wrong center data.

### Generating and checking witnesses

The initial skeleton has a root, the $B$ neighbors and the $\sum d_i$
active stars. We can keep some direct leaves in it. We can also keep one
zero as an additional slot of quota zero, subtracting one from its parent's
quota. Other zeros are attached directly to their level-one parent in the
cut insertion. Any remaining direct leaves can be appended after insertion,
and up to two of them can instead be spent as a quota at the center.

To generate a skeleton template on $m$ edges, choose a set $R$ of labels
of root neighbors including $m$. Put $W=[1,m]\setminus R$. Each $w\in W$
chooses a parent $u\in R$ with $|w-u|\in W$. Retain the products with
distinct differences and the desired child counts. All edges connect a
vertex to its preceding level, so the result is a tree. The differences
partition $[1,m]$ into $R,W$. Use any cut meeting the criterion above,
assign sibling types according to the slots, and apply the forward recurrence.
A state is $(x,y,\mathbf q)$ with unspent quotas $\mathbf q$. From it one
can spend one $X_x$ to change $y$ by one in either direction or one $Y_y$
to change $x$ by one in either direction. Store one prefix per state.
All states at a given step have the same total remaining count, and no
step is undone. Only successful witnesses are used in the proof.

The initial parity filter follows directly from the weight equations. Let
$P,Q$ be the sums of the X and Y quotas, $W_1$ their index-weighted total,
and $Z$ the set of normalized labels given to high hosts. Summing all
normalized weights and using their equality as a set to the labels gives

$$
W_1=Q(P+Q-1)-2\sum_{z\in Z}z \equiv PQ \pmod 2.
$$

It also gives $-PQ\le W_1\le PQ$ even for noncontiguous assignments.
This necessary condition applies only to the chosen cut.

The regular pass keeps up to two direct leaves, or one zero on a row with
positive even $p_i$ and at most one direct leaf. In the latter case the
residual $p_i-1$ is still positive odd at every lift. For the seven profiles
left over through $K=10$, split every odd $p_i$ into $1$ and $3+2j$ **before**
reserving a single zero. This distinguishes a vanishing residual from a
positive even residual. The second pass allows up to three fixed direct
leaves, optionally reserving a zero on an odd row. Every variable residual
therefore stays positive with the same parity. Pair insertion at its first
visit proves the infinite lift. A slot of quota zero always stays a leaf.

The following counts come from a fresh run of
[the checker](../audit/check_superdock62_return.py). It independently
reconstructs the target row multiset from undirected edges at root 0,
checks connectivity, vertex range, all differences and the leaf depths.

| $K$ | Reduced profiles | Profiles needing the split pass | Checked witnesses |
|---:|---:|---:|---:|
| 4 | 8 | 0 | 8 |
| 5 | 51 | 0 | 51 |
| 6 | 165 | 0 | 165 |
| 7 | 496 | 0 | 496 |
| 8 | 1,265 | 0 | 1,265 |
| 9 | 3,085 | 4 | 3,098 |
| 10 | 7,075 | 3 | 7,078 |
| **Total** | **12,145** | **7** | **12,161** |

For a separate count, use one factor
$(1-x^{d+1}u^{[d+p\ {\rm even}]}v^{[d+p\ {\rm odd}]}z^{[d>0]})^{-(d+1)}$
for each $d\ge0$, $p\in\{0,1,2\}$ with $d+p>0$.
Sum the coefficients at degree $K$ in $x$, degree at most four in $u$,
odd degree in $v$ and degree at least two in $z$. The exponent $d+1$
counts the possible numbers of odd active stars.

### Extension to eleven and a fixed third-level leaf

The [eleven-vertex audit](../audit/check_superdock62_cut11.py) uses
the same multiset product with a separate counter for nonempty rows.
The counts for $B=2,3,\ldots,9$ are respectively 500, 2,505, 5,042,
4,463, 2,052, 893, 192 and 52. This gives **15,699** additional
profiles. Three profiles require the split of odd quotas and one uses
the direct formula below. The audit checks 15,712 witnesses in total.
For every lifting argument that reserves one zero from an odd quota,
apply the same split as above.

One class uses a different cut. The following formula works for all
$s\ge1$. Take a single positive even star on one branch, $2s$ positive
odd stars on another, and three direct leaves. There are no zeros on
the two nonempty branches. Fix one leaf of the even star, keep two
direct leaves and put the third aside. With $m=2s+6$ use these
skeleton edges on $0,\ldots,m$.

* Join 0 to $1,m-3,m-1,m$.
* Join $m$ to 2 and 2 to $m-2$.
* Join 1 to $3,\ldots,m-4$.

The last group gives weights $2,\ldots,m-5$. The other edges give
$1,m-4,m-3,m-2,m-1,m$. At the vertex cut $t=s+1$, the edges on the
same side of the cut are exactly the edges of weights $1,\ldots,s$.
Thus $k=s$. Each of the hosts $v=2,\ldots,m-4$ has a positive odd
remaining quota, including host 2 because of its fixed leaf. The
vertical lines have indices $v-1=1,\ldots,s$ and the horizontal
lines have indices $2s+2-v=0,\ldots,s$. The walk $(RU)^sR$ visits
each required line once. Add even increments by pairs, then restore
the third center leaf with the next maximum label. This proves the
whole family, including $s=4$ at $K=11$. The callable
**two_deep_edges** has no bound on $s$.

Together the two size ranges give a computer-assisted theorem for
**27,844** profiles through $K=11$, with arbitrary even increases
of the relevant positive quotas. The bound on internal vertices
other than the center leaves the number of edges unbounded.

### The 16-edge obstruction

For the two pairs $(2,2),(1,1)$ and one shallow row $(0)$ start at
the skeleton with root neighbors $1,6,7$, slots $2,4$ at 7 and $3,5$ at 1.
The cut $(t,k)=(4,2)$ has exactly the required property. Insert seven
leaves with the word **UURDRUU**, then append two direct leaves.
The nonempty child lists of the resulting labeling are

$$
0\mapsto(1,13,14,15,16),\quad
1\mapsto(3,12),\quad 13\mapsto(7),\quad 14\mapsto(2,4),
$$
$$
2\mapsto(11,10),\quad 3\mapsto(6),\quad
4\mapsto(9,8),\quad 12\mapsto(5).
$$

The shallow leaf is inserted with the level-three leaves. Consequently the
construction does not assume a contiguous first-stage assignment of all
second-level vertices. The fixed shape $(1,2,2,0,0)$ has $K\le8$ for
arbitrary child counts. The separate 468-type check also allows arbitrary
even numbers of additional zeros on the three nonempty rows.

### Reproduction and limits

Both constructors return edges whose endpoints are the final vertex labels.
The following calls reproduce the two boundary examples.

```python
from proofs.superdock62_return import mixed_edges, small_core_edges

edges16 = small_core_edges([[0], [1, 1], [2, 2], [], []])
edges56 = mixed_edges([4, 3, 3, 4, 0], [1, 1, 0, 0],
                      [1, 1, 0, 0, 0], [1, 1, 0, 0, 0],
                      [1, 0, 0], [1, 0, 0], r=3)
```

For the paired extension supply the additional rows via `tail` and
select the bounded-anchor route with `short=True`. The first six rows
must be ordered as in the formulas above.

From the repository root run
`python -B audit/check_superdock62_return.py` and
`python -B audit/check_superdock62_cut11.py`.
The implementation is in
[superdock62_return.py](superdock62_return.py). The small-core program
generates bounded templates and forward walks, with no stored per-instance
solutions. The paired extension uses formulas and the odd-row lemma.
The finite verification is part of the bounded-core argument. The separate
large-input regression tests are only tests. The [Lean development](superdock62_lean.md)
proves the pinned two-deep-branch family for arbitrary width and verifies
individual outputs of both constructions. The full bounded-core classification and
paired extension still use the arguments above. No general cut for unbounded $K$ follows.
