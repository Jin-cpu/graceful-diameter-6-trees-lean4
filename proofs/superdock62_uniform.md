# A reduction to four rows for uniform star parity

Use the notation and grid steps of the [closed excursion proof](superdock62_seam.md).
In a row let $a$ be the number of positive entries, and $z$ the number
of zero entries. Thus $a+z$ is the number of children of the root of
the row. Uniform parity means that **all positive entries in the tree**
are odd, or all are even. The integers $a,z$ themselves can vary in parity.

## Theorems

1. If four rows are empty, all remaining rows have odd length, and
   the number of these remaining rows is odd, uniform parity suffices
   for a graceful labeling with center 0. There is no restriction on
   how the zero entries are distributed. This includes arbitrarily many
   copies of $(1,1,0)$.
2. For general Superdock 6.2 trees with uniform parity, only the four
   even-length rows need a finite test. In particular they always pass
   when their four active counts are all positive even numbers, or
   when their four zero counts are all positive even numbers. The more
   general sufficient test and its coverage are given below. A separate
   [odd/odd theorem](superdock62_odd_odd.md) now covers all four rows
   with both counts odd, including four copies of (1,1).
3. In the [six-row theorem](superdock62_seam.md), if the **additional**
   rows have only odd positive entries, their lengths need only be
   positive and odd. Their number must still be even. The six base
   rows keep precisely their old hypotheses in that theorem. This
   statement does not require uniform parity in the base rows.

For diameter six assume there are at least two rows with positive
entries. The edge constructions are valid also in smaller heights.
The first result has a direct proof independent of the finite test.

## Depositing pairs by layers

Divide the odd-length rows into four groups.

| Group | Condition | Role |
| --- | --- | --- |
| O | $a$ odd, $z=0$ | initial active slots |
| I | $a$ odd, $z>0$ even | active slots and a later return |
| J | $a>0$ even, $z$ odd | active slots in pairs and a later forward pass |
| S | $a=0$ | final shallow rows |

An ordinary staircase over consecutive roots is RURU… starting at an
even rank and URUR… starting at an odd rank. The corner after rank
count $K$ is $(\lceil K/2\rceil,\lfloor K/2\rfloor)$. Each step
charges the next rank. Its exact reverse charges the same ranks in
reverse order, since each step and its inverse lie on the same line.

Order J by decreasing $a=2b$. At the corner just before J, for
$t=1,\ldots,\max b$ take the staircase over its first
$k_t=\#\{b\ge t\}$ rows and immediately retrace it. Every round
starts and ends at **the same corner**. Each of those $k_t$ rows
receives one low and one high slot. The deposits alternate sides
even at the turn, so the interleaved owner order is the forward order
followed by its reverse. The proof works for even and odd $k_t$.
The row with parameter $b$ gets exactly $2b$ slots. The order of its
positive entries in these slots is immaterial for uniform parity.

Keep all zeros for a separate phase. I needs a reverse and a forward
traversal, J and S need only a forward traversal. Extra pairs on the
same line give the required zero counts.

## Four empty rows

Set aside all four empty rows. Use root order O, I, J, S.
Give O and I their positive slots by ordinary forward steps and pairs.
Use the layers for J. Now return over I and retrace, then advance over
J and S. This gives all required zeros and reaches the corner for the
positive walk. The only slots which must pay for third-level leaves
are the initial consecutive positive slots. With all sizes odd, use
one alternating step per slot starting vertically, with pairs for the
extra leaves. With all sizes even, use strict groups of four via UURR
and finish with at most three even slots. The terminal walks for
one, two and three even slots are UU, URLU and URUDLU respectively. The implementation recomputes
the short terminal paths by the forward recurrence.
Restore the four empty rows by new maximum labels at the center.

## Insertion in the six-row construction

Use O and I on the two sides of the distinguished block as in the
six-row theorem. All their positive entries are odd, so $i=j=0$.
If C is moved out, put it in J with its two odd stars and **all** its
zeros. In particular it no longer needs a terminal zero slot. Just
after placing I's slots, deposit the layers of J. This does not change
the starting point of the negative excursion through I and the block.
After this excursion make the usual forward pass over J and S. The
strict connector is followed by only odd positive slots, including
those of J. Hence it extends to the full labeling.

## The general four-row test

Keep all four even-length rows, including any empty ones. Put
$\rho(0)=0,\ \rho(1)=1,\ \rho(2s)=2,\ \rho(2s+1)=3$ for $s\ge1$.
An even-length row has one of eight types
$(\rho(a),\rho(z))$ in $\{0,1,2,3\}^2$ of even sum.
There are $\binom{11}{4}=330$ unordered four-row profiles.

In each order of these rows use the local square $[0,2]^2$ with
corners $L=(0,0)$ and $R=(2,2)$. A horizontal step charges rank
$2y$ and a vertical step charges $2x-1$. Steps charging ranks outside
$0,\ldots,3$ are forbidden. Find a path $A$ from L using the active
quotas and a path $B$ from R using the zero quotas, ending at the same
point $M=(x,y)$. Require $x-y\in\{0,1\}$. Write $Z$ for the reverse
of $B$. The paths use the reduced quotas. Extra even units are
realized by pairs at already charged lines. These pairs can briefly
leave the local square. They have no net displacement.

The condition on $M$ is needed for the active deposits. The number
of low deposits minus the number of high deposits changes by the
change of $x-y$ in each step. When the block follows an odd number
of ordinary ranks, transpose the local directions. The global
difference at $M$ is then $1-(x-y)$, which is again 0 or 1.
Thus the active deposits fill consecutive alternating slots, and
the subsequent zero deposits do not split that list.

Use any of the following three arrangements. Here C4 denotes the
four even-length rows, $A$ deposits active slots, and $Z$ deposits
zeros. A backwards traversal always reverses the step order and
inverts each step.

* **$M=R$.** Use O, C4, I, J, S. Deposit O, then $A$, then I,
  then the layers of J. Go backwards across I, run $Z$ from R
  to R, and advance across I, J, S.
* **$M=L$.** Use O, I, J, C4, S. Deposit O and I. Advance across
  J retaining $a-1$ slots per row, run $A$ from L to L, then return
  across J retaining one more slot each. Go backwards and forwards
  across I, advance across J, run $Z$, and advance across S.
* **Interior meeting or another balanced meeting.** Use O, I, C4, J, S.
  Require $A$ to visit R if J is nonempty. Require $Z$ to visit L
  if I is nonempty. After O and I run $A$, inserting the layers of J
  on its visit to R. Run $Z$, inserting the backward and forward
  traversal of I on its visit to L. Finish across J and S.

All insertions at corners are closed. The resulting root walk fills
the active slots first, then all zero slots. Finish exactly as in the
four-empty-row proof. At every step the host is an assigned root or
an already assigned active slot. The grid charge identity proves
gracefulness and the reconstruction from owners gives the desired
branches.

For the first unconditional case of Theorem 2, all four reduced
active counts are 2. The walk RUDRURLU has these charges and reaches R.
Sort the rows with positive zero counts last. Use a backwards
staircase over this suffix followed by its reverse as $Z$. The other
unconditional case uses the same walk for $Z$ and an out-and-back
active staircase on a prefix. This explains the two sufficient
conditions without a computer.

## Finite coverage and verification

The [forward recurrence](superdock62_uniform.py) keeps just the
current point, remaining four quotas and a flag recording whether
the opposite corner was visited. Each step decreases their sum.
It carries one path per state and joins the two collections at
common endpoints. There is no instance lookup or backtracking.

| J nonempty | I nonempty | Sufficient profiles out of 330 |
| --- | --- | --- |
| no | no | 281 |
| no | yes | 181 |
| yes | no | 181 |
| yes | yes | 111 |

These counts are for the original local test. The new odd/odd construction
adds the one common missing profile (1,1) repeated four times, giving
282, 182, 182, 112 sufficient profiles respectively for the extended algorithm.
Each count includes the independent four-empty-row construction.
Each successful profile represents arbitrarily large rows under
the indicated reduction. The four figures are conditional counts
over the same set of types and must not be added to count distinct
profiles. The test is sufficient. An omitted profile may still be
graceful by other methods.

From the main repository run

~~~powershell
python -B audit/check_superdock62_uniform.py
python -B audit/check_superdock62_seam.py
~~~

The [first audit](../audit/check_superdock62_uniform.py) checks all
four sets of 330 profiles, directly replays the local witnesses, and
runs 7,120 graph checks including the layered extensions. The second
audit checks the six-row connectors and odd-row reduction. The [Lean proofs](superdock62_lean.md)
now cover Theorem 1 and both unconditional cases of Theorem 2.
The other core profiles and the six-row extension still use the arguments
and computations above.
