# Closed excursions and inactive slots in Superdock 6.2

This note extends the [six-row construction](superdock62_return.md) for
[Superdock, Conjecture 6.2, p. 80](https://arxiv.org/pdf/1403.1564#page=86).
A row lists the leaf counts at the children of one neighbor of the center.
A positive entry is an active star, a zero is a level-two leaf, and an
empty row is a leaf at the center. The labeling puts 0 at the center.

## Results

The [layered extension](superdock62_uniform.md) additionally permits
**all** odd-length additional rows whose positive entries are odd,
including arbitrarily many rows $(1,1,0)$. It also handles the entire
uniform-parity case with four empty rows and gives a separate test
when some even-length rows are nonempty.

Call a nonempty odd-length row admissible here if one of the following holds.

* It consists only of zeros. A single zero is allowed.
* It has an odd number of active stars. Their sizes are arbitrary positive
  integers and there can be any even number of zeros, including none.
* It has a positive even number of active stars, at least three of which
  have positive even size. There can be any odd number of zeros, including one.

**Six-row theorem.** Take three empty rows and the six rows below.
Each positive entry may increase by any even amount independently. Each
zero multiplicity may also increase independently by any even amount.
The single star at E may have any positive size.

| Row | Minimum positive entries | Minimum zeros |
| --- | --- | --- |
| A | 1, 2, 2, 3 | 1 |
| F | 1, 1 | 2 |
| B | 1, 1 | 3 |
| C | 1, 1 | 3 |
| D | 1 | 2 |
| E | 1 | 2 |

Append **any even number** of admissible rows in any combination.
The resulting tree has a graceful labeling with center 0. Its degree at
the center is odd. The only even-length rows are F and the three empty
rows. The construction works with any positive number of empty rows if
the four-even-row condition is dropped.

The smallest displayed tree has 50 edges. The previous 56-edge tree
is included. The number and sizes of the added rows do not increase
any of the minima. In particular the old short route's residual bound
of eight is removed for the entire class of additional rows it used.

**Four-leaf theorem.** Take four empty rows and an odd number of
admissible rows, with at least two deep rows for diameter six. No
distinguished six rows are required. Use the partition and reduction
below to get the two words $P e^i$ and $Q e^j$. The same conclusion
holds if $i=0$, or $Q$ is empty, or $i+j=4$. This includes both cases
in which all deep rows are on one side of the partition.

Both results are constructive. The six-row proof includes a finite
computation. Neither result is a proof of the full conjecture.

## A grid of unused labels and edge weights

Keep one empty row Z in the six-row construction and none in the
four-leaf construction. Add back the omitted center leaves at the end
by using successive new maximum labels. Each contributes exactly its
own label as a new weight.

Let $n$ be the number of edges before this restoration. The number of
remaining roots of rows is $d=2q+1$. Join the center 0 to the vertices
of ranks $0,\ldots,d-1$ in the order
$u(2a)=n-a,\ u(2a+1)=a+1$. The unused vertex labels and unused edge
weights are now both $[q+1,n-q-1]$.

At a general step let the unused intervals be $[a,b]$ and $[c,f]$,
of equal length. Put $x=a-c$ and $y=n-b-c$. The following four steps
attach one unused vertex to a previously assigned host.

| Step | Host | Vertex | Weight | Coordinate change |
| --- | --- | --- | --- | --- |
| R | $n-y$ | $a$ | $f$ | $x+1$ |
| L | $n-y$ | $b$ | $c$ | $x-1$ |
| U | $x$ | $b$ | $f$ | $y+1$ |
| D | $x$ | $a$ | $c$ | $y-1$ |

Indeed $f=c+b-a$. Removing the designated endpoints gives the indicated
new coordinates. Horizontal steps charge the current row, vertical
steps the current column. A pair RL at a row or UD at a column spends
two extra units at that host and restores both coordinates. Such a pair
can be inserted on a visit even when the original walk only crossed the
line. All hosts used below are outside the remaining interval. Every
step attaches a new vertex and uses a new weight, so exhausting the
assigned quotas proves both the tree shape and gracefulness.

## Partition and the zero-slot lemma

Postpone all shallow rows. In a deep admissible row set aside one slot
for each positive entry. If there are evenly many positive entries,
also set aside one zero. The resulting number of slots is odd and the
remaining number of zeros is even. Put rows with no remaining zeros
in the outer group and those with at least two in the inner group.

Apply the odd-row reduction separately to the two groups, treating a
set-aside zero as a temporary even star. The underlying positive-row
result is [Lemma 2.1](../lean/GracefulDiam6/OddBranchCalculus.lean)
($\texttt{oddBranches_lemma21}$), implemented by
**reduce_odd_branches_lemma21** in [superdock62.py](superdock62.py).
Each group becomes a concatenation of strict factors followed by
$r<4$ even entries. Write these two decompositions as $P e^i,Q e^j$.
Only the finite remainder and the strict-factor property are used.
The following refinement is needed because a zero cannot pay for
two mandatory steps.

Count slots from 0. For a positive walk started at $(0,0)$ a vertical
step charges slot $2x$ and a horizontal step charges slot $2y-1$.
A strict word of length $m$ ends at
$(\lfloor m/2\rfloor,\lceil m/2\rceil)$. The next word exchanges
horizontal and vertical if $m$ is odd. For every $k\ge0$ the factor
$ee\,o^{2k}ee$ has the walk
$$
UU(RU)^k RR.
$$
It charges $(2,0,1^{2k},0,2)$ and crosses the two unpaid lines $y=1$
and $x=k+1$. Thus either interior even position can be a real zero.
For $k=0$ this is the ordinary four-even factor. Any positive even
quota at an unpaid line is restored by pairs. The strict endpoints
also show that reflecting a factor and reversing the order of its
visits preserves the unpaid positions in reverse order.

Here is why every row with a temporary even star has one such
position **within that row**. Let $a,b$ be its odd and even counts
after inserting the temporary star. By hypothesis $b\ge4$.
These cases refer to the actual ordering in the cited reduction.

1. If $a$ is odd, then $b$ is even. For $4\mid b$ the row contains a
   whole four-even factor. For $b\equiv2\bmod4$ the reduction leaves
   $(b-2)/4\ge1$ such factors in the row, including the special case
   $a=1$.
2. If $a>0$ is even, $b$ is odd and at least five. A paired row keeps
   $(b-1)/4$ or $(b-3)/4$ whole four-even factors according to its
   residue. An unpaired row either begins the final even run with all
   $b$ evens, or contributes both trailing evens of $ee\,o^a ee$.
   In the latter case the penultimate position is free.
3. If $a=0$ then $b\ge5$. In the final run of evens, full groups of
   four start at indices $0,4,8,\ldots$ followed by at most three
   unused entries. Every consecutive five entries contain a second
   or third position of a full group, even at the end. In the special
   case where the first pure row lends one even to a preceding factor,
   it starts the remaining run with at least four evens.

Swap the temporary zero with the even position just found. This changes
neither the parity word nor the row multiset. In particular all $i+j$
remainder entries are positive. This argument uses the explicit
reduction in addition to the statement of Lemma 2.1.

For clarity, the other mandatory walks in the reduction can be checked
by the same charge rule.

| Factor | Walk |
| --- | --- |
| $o$ | U |
| $eoooe$ | UURDRUU |
| $eoeeoe$ | UURDRULURR |
| $eeoeoeeooe$ | UURURDRURULURR |

The implementation converts a 1-based nice visit sequence into unit
steps using sentinel visits $0,m+1$. A visit at position $v$ between
visits $a,b$ gives $(b-a)/2$ signed vertical steps if $v$ is odd and
horizontal steps otherwise. A negative count reverses the direction.
This also gives the reflected walks by reversing the visit sequence
and replacing $v$ by $m+1-v$.

## Additional groups with very few even stars

Both results also allow the following groups of odd-length rows. In
each row put aside the positive entries and one zero. Every row of a
given group must be on the same side of the partition. The zero counts
may be any positive odd numbers subject to that condition. The symbols
1, 2 and 3 allow independent even increases.

| Group | Rows of slots | Strict walk |
| --- | --- | --- |
| Two rows, one even star each | 120 and 021 | URRUUR |
| Two rows, two even stars and at least two odd stars each | 12012 and 12102 | URRURULURURR |
| Four rows, only two even stars each | 202, 220, 022, 022 | UURUDRUURRUURUDR |
| Four rows, two odd stars each, one at least 3 | 130, 013, 310, 031 | URRRUUULDRRRUUUR |

In either two-row group, prepend any even number of odd stars to the
first row and append any even number to the second. The padding is a
sequence of strict singletons. Each displayed walk directly realizes
the concatenated digits with the strict endpoint. Put these strict
groups before the ordinary reduction on their side. They make no
contribution to $i,j$. If reversed, reflect the strict path or compute
the walk for the reversed digits. The audit checks both directions.

For instance, two rows $(1,2,0)$ give the word 120021. The initial U
pays slot 0, the next RR pays slot 1 twice, UU pays slot 4 twice,
and the final R pays slot 5. The two skipped lines are genuine leaves.
The four-row construction for two odd stars requires at least one of
them to be at least 3. The separate layered construction covers repeated
$(1,1,0)$ when the additional positive entries are odd.

## Placing slots and returning to earlier roots

Start the grid at $(0,0)$. With the original orientation a horizontal
step charges root rank $2y$ and a vertical step rank $2x-1$.
For a simple row with $2m+1$ slots at rank $k$, execute $(RL)^mR$,
exchanging R with U and L with D for odd $k$. After $k$ roots the
grid point is $(\lceil k/2\rceil,\lfloor k/2\rfloor)$. The slots
appear in the order $u(d),u(d+1),\ldots$, low end first. More precisely,
interleave the list of RD deposits and the list of LU deposits, each
in its own time order. This convention applies also to a block with
several owners. A block starting at an odd rank transposes both
directions, interchanging the two lists. The number of slots in each
block has the parity of its number of roots.

Place the outer rows first, then the chosen distinguished block (empty
in the four-leaf theorem), then the inner rows. In some layouts C is
moved out of the block and placed last among the inner rows. It has
three slots and at least two residual zeros. The number $h$ of inner
rows includes this possible C. Write $K$ for the number of roots so
far, excluding the postponed shallow rows.

We now pay the residual zeros at these roots **before** placing the
shallow rows. Measure outward displacement by reversing both axes
from the point just reached. When $K$ is even also exchange the axes.
In these coordinates a horizontal step charges rank $K-1-2y$ and a
vertical step rank $K-2x$. Walk the first $h$ steps of RURU…, execute
the distinguished closed walk translated to that point and transposed
if $h$ is odd, then retrace the staircase. The two traversals charge
each inner root exactly twice. Extra pairs cover its remaining zeros.

For the rank calculation, let $k$ be the size of the distinguished
block and $p$ the number of outer roots, so $K=p+k+h$. If $h=2m+1$
the local point $(u,v)$ maps to $(m+1+v,m+u)$. Its local horizontal
charge is $K-2(m+1+v)=p+k-1-2v$ and its vertical charge is
$K-1-2(m+u)=p+k-2u$. For $h=2m$ the map $(m+u,m+v)$ gives the same
charges. Thus the closed walk has exactly its original effect and the
outer rows pay nothing. There is no restriction on the parity of $h$.

Back at the original point, take one ordinary simple step at each
shallow root and insert pairs for any extra zeros. This reaches
$(q+1,q)$. All of these new leaves, as well as the deposits made on
the excursion, lie past the active slots on their respective sides.
Their lines never have to be crossed to reach an active slot.
This is the reason a shallow row of length one is allowed.

All positive walks can now start at local $(0,0)$ relative to $(q+1,q)$.
The low label of slot $2x$ is $q+1+x$ and the high label of slot
$2y-1$ is $n-q-y$, giving precisely the earlier positive charge rule.
A terminal walk need only spend its quotas. Its endpoint is unrestricted.

## The six-row connector

Let $t=1$ for an odd E star and $t=2$ for an even E star. Let $a,b$
now denote the zero counts at A and B. A word in the first column
of directions is used for the distinguished block during slot placement.
The next word is its outward closed walk. In the latter use the local
charges $k-1-2y,k-2x$ derived above. Each line is an identity for a
family of trees, independent of the number of extra branches.

| Condition | Root order | Slot walk | Closed walk |
| --- | --- | --- | --- |
| $i\equiv t\pmod2,\ t=1$ | ADZBCEF | RRRLUULURDRUR | RURUURDDLLDL |
| $i\equiv t\pmod2,\ t=2,\ a=1$ | AZBDEFC | RRRLRULRULURR | RUURRLDRLDLL |
| $i\equiv t\pmod2,\ t=2,\ a>1$ | FBDCZEA | RRRULUULDURRR | RUURURDUDLDDLL |
| opposite parity, $j=3,\ t=2$ | ADZBCEF | RRRLUULURDRUR | RURUURDDLLDL |
| opposite parity, $j=3,\ t=1,\ a=1$ | AZBEDFC | RRRLRULRLURURLR | RURURLDLDL |
| opposite parity, $j=3,\ t=1,\ a>1$ | BDZCAEF | RRUURLULDRRUR | RURUURLRDDLLDL |
| opposite parity, $j<3,\ a=1$ | AZBEDF | RRRLRULRLURU | RURUDLDL |
| opposite parity, $j<3,\ a>1,\ b=3,\ t=1$ | BZDAEF | RRUDRULDRLUURU | RURUDLDL |
| opposite parity, $j<3,\ a>1,\ b=3,\ t=2$ | BZDAEF | RRRULUDDRLUURU | RURUDLDL |
| opposite parity, $j<3,\ a>1,\ b>3$ | AZDBEF | RRRULDRLUURU | RURUDRUDLLDL |

For example the first slot walk ends at $(4,3)$ and the interleaved
owners are AAABABFCBDCEF. Its closed walk charges
$(1,2,0,2,3,2,2)$ in the displayed root order. One of the three B
slots is a zero. All remaining B zeros are assigned on the excursion.

Write $W$ for the slots of the block with sizes assigned to their
owners. Use the positive minima above, with E represented by $t$.
The finite lemma below supplies their ordering. There are three ways to
finish the positive walk.

* When $i\equiv t\pmod2$, use the strict factors of $P$, a strict
  connector for $e^i W$, then the strict factors of $Q$ and a terminal
  walk for $e^j$.
* For opposite parity and $j=3$, reverse the order of the inner rows
  and reverse the slots of each. Use the strict factors of $P$, a
  strict connector for $e^i W e^3$, then the reflected strict factors
  of $Q$ in reverse order.
* For opposite parity and $j<3$, move C to the end. Use the strict
  factors of $P$, a strict connector for $e^i W$, then the strict
  factors of $Q$. Combine $e^j$ with C. For $j=0,1,2$ respectively,
  the terminal words are 110, 2011, 22110 with walks UR, UURU, UURDRR.
  Here 2 represents a positive even star and 1 a positive odd star.

The terminal words consisting of zero to three even entries can be
checked by the same finite recursion used for connectors. Any even
increment to a positive star is inserted on a visit to its line.
This includes an increase at E after its parity has been selected.

### Finite lemma and its verification

For all $2\cdot4\cdot4\cdot2\cdot2=128$ choices of $t,i,j$ and the
two flags $a=1,b=3$, the indicated connector exists and every root
with unbounded extra zeros can accept them. To reproduce the finite
part run the following in the repository root.

~~~powershell
python -B audit/check_superdock62_seam.py
~~~

The [constructor](superdock62_seam.py) derives the owner list from
the directions. Within each owner it takes all distinct permutations
of its minimum positive entries and the required number of zero slots.
The number of slots in a connector is at most 20. For each word $w$
the following forward recurrence suffices.

1. Use the state $(x,y,X,Y)$, initially $(0,0,w_{even},0\,w_{odd})$
   with one extra zero at the upper end of each array. The indices in
   $w$ start at 0. Each state carries a witness prefix.
2. If $X_x>0$, lower it by one and move $y$ by either sign of one.
   If $Y_y>0$, lower it by one and move $x$ by either sign of one.
   Stay in the finite array bounds. Merge identical states at each
   total remaining quota. A terminal path may spend its last units
   on the current line when nothing else is owed.
3. A strict word of length $m$ must finish at
   $(\lfloor m/2\rfloor,\lceil m/2\rceil)$. The implementation also
   prunes impossible spans and parities. The parity filter follows
   from the change in $xy$ at each step modulo two.

Only existence is needed. The [audit](../audit/check_superdock62_seam.py)
independently replays each path, checks its charges and endpoints,
reconstructs the two lists of owners, and checks the residual quotas.
It uses $a=1,3$ and $b=3,5$ as representatives. Whenever a flag permits
further increments the corresponding root gets positive closed-walk
charge. This is also checked for C, D, E and F when present. When C
is moved out it is already on the doubled staircase. The even-increment
argument therefore applies without any upper bound. There is no stored
list of labelings or instance-dependent input to the recurrence.

## Four direct leaves

With no distinguished block the staircase is simply retraced immediately.
If $i=0$ concatenate $P,Q$ and finish with $e^j$. If $Q$ is empty,
combine $e^i e^j$ into strict four-even groups and a terminal remainder
of length at most three. If $i+j=4$, reverse the inner group and use
one strict four-even group between $P$ and the reflected $Q$.
These three cases form the final reduction in **four_leaf_edges**.
The dispatcher also tries the uniform, mixed-layer and
[two-state row constructions](superdock62_mixed_rows.md). These include
[even counts of odd stars](superdock62_cross_rows.md) in folded rows
or in rows passing the pivot test. [Mixed returns](superdock62_mixed_fold_zh.md)
allow eligible rows to change groups before the test. The [turn and terminal
extensions](superdock62_turn_zh.md) also use paired even crossings,
absorb zeros in a prefix or borrow a zero at the final deep row.
A separate Python construction can
pair one surplus positive even pivot with a zero from the same group.
A return value of **None** conveys no impossibility claim.

## Scope of the checks

The finite lemma is part of the six-row proof. Separately the audit
reconstructs labeled trees from undirected edges, checks all labels
and differences, and recovers the rooted rows up to permutation.
It includes shallow singletons, zero substitutions, large even increments
and long runs of both types of deep rows. The audit checks 50,653 ordered
triples in both orientations and makes 12,288 graph checks (6,168 with
the distinguished rows and 6,120 with four empty rows). The largest
graph has 168,829 edges. These graph and triple checks are regression
tests. The unbounded claims depend on the arguments above. The
[Lean modules](superdock62_lean.md) now verify the grid rules, layer counts,
and the uniform four-empty-row theorem. The general zero-substitution
and six-row arguments still require the proof in this note.

The full problem still includes arbitrary four even-length rows, small
odd rows such as $(1,1,0)$ mixed with positive even stars outside the
covered families, and mixed remainders in the four-leaf case. Failure of these constructions
on a profile is not a counterexample to the conjecture.
