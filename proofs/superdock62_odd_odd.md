# Four even rows with both counts odd

**Theorem.** Suppose the degree of the center is odd and exactly four rows
have even length. In each of these four rows the number $a$ of positive
entries and the number $z$ of zeros are both odd. Suppose also that all
positive entries in the tree have the same parity. Then the tree has a
graceful labeling with center 0. There is no size bound on any entry, row
or set of rows. Four deep branches already ensure diameter six.

The proof below uses finite calculations in the last two sections.
[uniform_edges](superdock62_uniform.py) implements the theorem, calling
[the minimal construction](superdock62_odd_odd.py) when necessary.
The [Lean structural theorem](../lean/GracefulDiam6/Superdock62Uniform.lean)
covers the case where some even row has length at least four. The minimal
case has executable witnesses and a mathematical reduction. Its general
existence proof has not been formalized in Lean.

## The two loops and the exceptional profile

Use the [grid conventions](superdock62_uniform.md). A horizontal step
charges rank $2y$, a vertical step rank $2x-1$. The corner after $r$ ranks
is $P_r=(\lceil r/2\rceil,\lfloor r/2\rfloor)$. Transpose a local diagram
when it starts after an odd number of ranks. The ordinary rows split as follows.

| Group | $a$ | $z$ |
| --- | --- | --- |
| O | odd | zero |
| I | odd | positive even |
| J | positive even | odd |
| S | zero | odd |

Write C for one of the four even rows. A crossing can pay any positive
odd count by inserting inverse pairs. A nonempty even count can be paid
by going out and returning over its line.

* If some $a\ge3$, put that C first in the block of four. From $P_0$ the
  word RRULDL returns to $P_0$ with charges $0,0,3,2,1,0$. Insert
  pairs as needed. Use the order O I J CCCC S. Cross O and I, cross J
  paying $a-1$, perform the loop and retrace J paying one each. Retrace
  I and advance across it with $z-1$, then sweep J CCCC S for zeros.
* If some $z\ge3$, put that C last. From $P_4$ the word DLDRUU returns
  to $P_4$ with charges $3,2,1,0,3,3$. Use the order O CCCC I J S.
  Cross O CCCC I, go out and back over J with even active counts, retrace
  I, perform the loop, advance through I with $z-1$, then sweep J S.

In the second loop the fourth and fifth steps are the same corner as in
the first loop. The corner lists the two children in reverse order so
that slots alternate sides. See [plan_odd_odd](../lean/GracefulDiam6/Superdock62OddOdd.lean).
The proof works for actual counts. The count of 34 successful profiles
out of 35 refers to unordered quadruples from $\{1,3\}^2$ after reduction.

Henceforth every C is $(1,1)$. With four unit charges from each end,
the possible endpoints from $P_0$ are $(2,2),(2,0)$ and from $P_4$ are
$(0,0),(2,0)$. These lists follow by taking the only available unused
line at each turn. The common endpoint $(2,0)$ lies in the square and
violates balance. RURD followed by LURU realizes it. The area parity
constraint holds since the sum of the four line indices is $0+1+1+2=4$.
The obstruction is the demand for consecutive active positions.

Even one interposed ordinary rank never suffices in that two-walk model,
with arbitrary multiplicities and no square bound. If the new rank is
vertical, both walks use three horizontal steps, so their final abscissas
differ in parity. If horizontal, both use two vertical steps. The meeting
ordinate is 0 or 2, so the only balanced targets are $P_0,P_1,P_4,P_5$.
Allow free horizontal travel along the distinguished line. Between the
other four steps a stretch on that line can end only at a vertical line
or at the target. Thus allowing jumps to abscissas 0 through 3 is complete
for this relaxation. Four forward updates give the following target sets.

| Inserted rank | From $P_0$ | From $P_5$ |
| --- | --- | --- |
| 0 or 4 | $P_4,P_5$ | $P_0,P_1$ |
| 2 | $P_5$ | $P_0$ |

This excludes just the specified meeting condition. The constructions
below change the order of the payments or use a different skeleton.

## Interleaving when I and J are both present

Let $p=|I|>0$, $q=|J|>0$ and $n=p+q+4$. Keep O before the block and S
after it. Seek walks $A$ from $P_0$ and $B$ from $P_n$ with charges
$(1,2)$ on I, $(2,1)$ on J and $(1,1)$ on C. Follow $A$ and then
the inverse of $B$. Place rows **after** calculating which lines are
doubled. Both walks visit all lines, so all additional pairs can be paid.

In the table $g=\lfloor(p-1)/2\rfloor$, $h=\lfloor(q-1)/2\rfloor$.
For odd $p$ and even $q$, exchange $p,q$ first. For even $p>2,q=2$
also exchange them. Undo an exchange by swapping the walks and reflecting
rank $r$ to $n-1-r$. For odd $n$ negate both coordinate directions
about the midpoint of the two corners. For even $n$ also transpose.
Both transformations preserve the balanced staircase.

| $p,q$ after normalization | $A$ | $B$ |
| --- | --- | --- |
| odd, odd | $(RU)^{g+h+2}RD(LD)^hL$ | $(DL)^h DLD(DL)^g DLU(RU)^gR$ |
| even, odd | $(RU)^{g+2}(UR)^{h+1}D(DL)^hL$ | $(LD)^h LDDL(DL)^{g+1}UUR(UR)^g$ |
| even, even with $q\ge4$ | $(RU)^{g+2}(UR)^{h+1}R(DL)^{h+1}L$ | $(DL)^h DLDDL(DL)^{g+1}UUR(UR)^g$ |
| $2,2$ | RURRURULLD | DLDDLDLUUR |

Here is a direct count. A repeated two-step word translates both coordinates
by 1 or both by $-1$, hence translates its two rank charges by 2 or $-2$
each repetition. Adding the fixed steps gives one copy of $[0,n-1]$
in each walk, plus the following sets. Reversed intervals mean the empty set.

| Case | Doubled in $A$ | Doubled in $B$ |
| --- | --- | --- |
| odd, odd | $\{p+1\}\cup[p+3,n-3]$ | $[2,p]\cup\{p+2\}$ |
| even, $q=1$ | $\{p+1\}$ | $\{1,p+3\}\cup[3,p]$ |
| even, $q\ge3$ | $\{p+1,p+2,n-2\}\cup[p+4,n-4]$ | $\{1,p+3\}\cup[3,p]$ |
| $2,2$ | $\{2,6\}$ | $\{1,5\}$ |

The sets are disjoint with sizes $q,p$. In each case the meeting point
is $P_{p+2}$, by counting signed steps. This proves the construction
independently of the number of ordinary rows. Reflection takes this point to the desired corner for the original counts. Finish by the ordinary common-parity leaf
walk, which will also be used after the next constructions.

## Exchanging positions in a block

Suppose at most one of I and J occurs. The following identity lets us
do several payments simultaneously. At the start of a block count local
roots from 0 and alternate vertex positions from the next available side.
For position $j$ owned by root $r$, put $i=\lfloor j/2\rfloor$ and
$u=\lceil r/2\rceil$. The index of the weight from the indicated end is

$$
 \begin{cases}
 i+u & j\equiv r\pmod2 \quad\text{(from the top)},\\
 i-u & j\not\equiv r\pmod2 \quad\text{(from the bottom)}.
 \end{cases}
$$

Indeed, at a corner with next slot low, the local high host is
$n_{\rm edges}-y-u$ for $r$ even and the low host is $x+u$ for $r$ odd.
Subtract the slot label from the larger endpoint. Starting on the other
side exchanges the roles of the two axes and yields the same formula.
For a run starting at a later corner use ranks relative to that corner,
which can be negative.

Thus a word of $N$ owners with the initial $L$ bottom indices and
$N-L$ top indices each exactly once reaches the corner $N-2L$ ranks
ahead. For a whole block of $n$ roots, $N=n+2L$. Reversing the owner
word and replacing every rank by $n-1-r$ reverses each index interval.
This follows by substituting $N-1-j,n-1-r$ in the formula. It exchanges
active and terminal quotas if the two parts of the word are exchanged.
Consequently the proof for I alone also works for J alone. Reflect the
block, exchange O and S, and interchange the two counts. The independent
outside sweeps of O and S remain available. Work in the orientation with
$k$ rows I below.

### Paying extra pairs

The seven-position word $0,1,4,2,0,0,3$ uses bottom indices 0 through 2
and top indices 0 through 3. It advances by one rank, paying three slots
of rank 0 and one each of the four ranks after it. The reversed, reflected
word $1,4,4,2,0,3,4$ advances from rank 4 to rank 5. Both statements
follow from the index formula.

* If one I has at least three active entries, place it last in I, with
  order O I CCCC S. Sweep to this I, pay its excess pairs and use the
  seven positions for its last three entries and all four C entries.
  Return over I for zeros, then sweep CCCC S. With no I the same
  construction works for the last O, without the return.
* If one I has at least four zeros, put it first in I, with order
  O CCCC I S. Sweep all active entries, retrace I with one zero per
  row and use the reflected word. Pay the remaining pairs of the first
  I, then $z-1$ on the rest of I, then sweep S. With no I the reflected
  word works for a first S with at least three zeros.

The rest of the proof thus needs only $(1,2)$ on I.
If there are no rows I and both O and S occur, only unit counts remain.
Use one of each in the order C O C C S C with owners
$0,1,2,5,3,2,0,3,4,5$. The first five slots are active and the two
weight intervals have lengths 2 and 8. Extra O and S stay outside.

### Four or more I rows

For $k\ge4$ set $g=\lfloor(k-4)/2\rfloor$. Use $k+4$ roots, placing I
on doubly charged terminal ranks and C elsewhere. Pay one active slot
per rank in the order

$$
 0,1,\ldots,k-1,\quad k+2,k+3,k+1,k .
$$

The first terminal owner is $k-4$. The last five payments together give
top indices $k+1,k+2,k$ and bottom indices $0,1$. Thus the walk is at
$P_{k+1}$. From there follow

$$
 DLD\,(DL)^g\,ULU\,(RU)^g\,RRURU
$$

for even $k$. For odd $k$ transpose this word, then replace the first
two steps of its central RDR. These RD steps start at $(1,2)$ and
would end at $(2,1)$. Instead take three low positions with owners
$1,4,0$ and one high position with owner 2. With current unused label
and weight intervals $[a,b],[c,f]$, their weights are $c,f-1,f,c+1$,
respectively. This leaves exactly the same end point and consumes two
extra positions.

For even $k$ the terminal charges including $k-4$ are one each on
$\{0,1,k+2,k+3\}$ and two each on its complement. This follows by
reading the descending and ascending runs, whose successive pairs differ
by two ranks. For odd $k$ transposition of the even construction at
$k-1$ adds 1 to every rank. Replacing charges $4,3$ with $1,4,0,2$
leaves precisely $\{0,3,k+2,k+3\}$ single. The final corner is $P_{k+4}$.
There are always four C and $k$ I. The change of coordinates also covers
$g=0$. This explains why the construction works for arbitrarily many
rows of the form $(1,1,0)$ under reflection.

### At most three I rows

Let $o$ count O. First handle $1\le k\le3$.

1. If an O has at least three active entries, let it immediately precede
   I CCCC. Use pairs for the excess above three. On the remaining
   $k+5$ roots assign three active slots to rank 0
   and one to each other rank. The first finite check below
   gives a permutation with three bottom weights, ending at $P_{k+1}$.
   Retrace I, sweep I and then CCCC for zeros.
2. If $o+k\ge4$, use one C, then the last $4-k$ unit O, the $k$ rows I,
   and the last three C. Use the active word $0,1,2,3,6,7,5,4$.
   Paying one zero on rank 0 reaches $P_5$ by the same five-payment
   identity as above. Retrace I and sweep I and the last three C.
   The case $k=0$ includes four unit O. Reflect for four unit S.
3. If $o+k<4$ and S exists, take one S and the $k$ rows I with the
   four C. All O and all other S remain outside. The second finite check
   below supplies the order of the $k+5$ roots and a payment for one
   zero at S, with a cut for every additional pair.

For the first check, use the weight-index identity to form the possible
pairs (position, weight) for each required owner. An occupied-position
mask and an occupied-weight mask determine the remaining choices.
Advance one owner at a time, retaining one word per pair of masks.
For the second check, enumerate the ranks of I and S, assign all active
positions first, and apply the same recurrence with $L=k+2$. To increase
the zero count of S, cut the low and high vertex lists at indices $i,j$
after all active positions. Compute the two weight indices for S at
positions $2i,2j+1$. Cut the weight lists at these indices. Require an
old vertex to be on or beyond its cut exactly when its weight is on or
beyond the corresponding cut. Inserting $b$ new entries on each side
then translates exactly the two suffixes by $b$. The new weights fill
the gaps by the same index identity. This handles every $z=1+2b$.

The functions `_assignment`, `_cut`, `_end_plan` implement these finite checks.
Each succeeds for all three values of $k$.

## Last finite reduction

If none of the preceding moves applies, there is no S in the chosen
orientation. The $h=o+k$ ordinary rows have $h=1$ or $3$ by odd center
degree. They are O with $(1,0)$ or I with $(1,2)$. In the reflected
orientation the alternatives are S with $(0,1)$ or J with $(2,1)$.
This includes the cases with only one or three unit O or unit S.
Each of the four C has $(1,1)$.

Build the height-two skeleton on the center, its $d=4+h$ neighbors and
all active stars. If $m$ is its edge count, $m=2d$ in the first orientation
and $m=d+4+2k$ in the second. In particular $m\le17$. Use the
[cut lemma](superdock62_return.md) with vertex cut $t=\lfloor m/2\rfloor$.
In the first orientation try weight cuts $t-1,t-2$ and in the second
use $t$. Enumerate $d$ root labels including $m$. For each remaining
label $v$, a possible parent $r$ must consume a weight $|v-r|$ outside
the root labels, small exactly when both endpoints are on the same side
of the vertex cut. A forward recurrence records used weights and the roots
with one or two assigned stars. Accept the required multiplicities.

Assign zero quotas to the roots according to their rows and the common
representative 1 or 2 to each star. The cut recurrence exhausts these
quotas. Each extra pair at a star is inserted on a visit to that host,
so the positive sizes can increase independently without bound. In this
step the roots' zero counts are fixed. Every resulting tree has the
required rows, with the center still labeled 0.

There are $2(2+4)2=24$ cases, counting orientation, $(h,k)$ and parity.
`_kernel` succeeds in all 24. The finite search generates every witness
from the parameters. It reads no stored labeling.

## Reproduction

Run from the main repository.

~~~powershell
python -B audit/check_superdock62_odd_odd.py --lean
~~~

The audit checks the six short permutations, reconstructs the 24 finite
cuts and verifies actual graphs with inflated sizes. The optional flag
also builds 24 generated representative certificates with the Lean kernel
in four sequential protected builds. It additionally tests 2,500 pairs
of row counts and 10,906 whole graphs. Those last tests are regression
checks. The unbounded cases follow from the formulas and reductions above.
The [Lean regression](../audit/check_superdock62_lean.py) also checks
the two structural loops and generated minimal examples. Mixed positive
parities remain outside this theorem.
