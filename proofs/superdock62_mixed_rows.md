# Mixed odd and even star sizes in every odd row

This note records Lean-verified families for the zero-centered
Superdock 6.2 labeling problem. The full conjecture is still open in this
development.

## Two corners for mixed rows

Write `o`, `e`, and `z` for counts of odd positive sizes, even positive
sizes, and zeros in a row. For a tree satisfying `Hyp` with four direct
center leaves, **it suffices that each deep row contains an odd number
of odd stars**. This is `Covered.of_four_odd_stars`. The number of positive
even stars may be zero. Shallow rows are unrestricted under `Hyp`.

Equivalently, when the center-leaf count is unknown, check each nonempty
row with `PhaseBranch` using the following tests.

| Kind | Row condition |
| --- | --- |
| Deep | `o` odd and `e ≡ z (mod 2)` |
| Shallow | `o = e = 0` and `z` odd |

All these rows have odd length. Hence the four even rows in the hypothesis
are exactly the direct center leaves. `PhaseRows.of_hyp` proves this and
the required odd count of nonempty rows. The entry point is

~~~lean
theorem Covered.of_phase_branches {T : Diam6Tree} (h : Hyp T)
    (rows : ∀ x ∈ Ranks.roots {T.toRootedH3Tree with centerLeaves := 0}, PhaseBranch x) :
    Covered T
~~~

Apply `superdock62` to that result. There is no label certificate to supply.
`PhaseRows.of_three_odd` specializes the proof to odd `o,e,z`, with
`e ≡ 1` and `e ≡ 3` modulo four allowed independently in every row.
If four center leaves are given, `Hyp` already forces each other row
to have odd length. Thus odd `o` implies equal parities of `e` and `z`.
This permits all even values of `e` with even `z`, including zeros.

### Local proof

[Phase](../lean/GracefulDiam6/Superdock62Phase.lean) keeps a Boolean state
at each positive rank `k`. The coordinates of the two possible corners are

| Next rank | Normal | Displaced |
| --- | --- | --- |
| `2t+1` | `(t+1,t)` | `(t,t+1)` |
| `2t+2` | `(t+1,t+1)` | `(t+2,t)` |

In the normal state the first of the next two hosts can pay immediately.
In the displaced state the second host can pay immediately. At an odd rank
the following words suffice. At an even rank exchange R and U. Extra pairs
of charges are paid by a step and its inverse on the corresponding line.

| Host sizes | Normal | Displaced | Effect |
| --- | --- | --- | --- |
| Two odd | UR | RU | Keep the state |
| Two even | UU | RR | Switch state |

Only the host paying the two forward steps of an even pair must be
positive. The intermediate corner is on the other host's line. If the
partner is a zero, place it second in the normal state and first in the
displaced state.

[PhaseRows](../lean/GracefulDiam6/Superdock62PhaseRows.lean) reserves one
odd star in each deep row. Pair the other odd stars within that row.
Pair the positive even stars too, using a single zero as a partner when
their count is odd. This leaves an even number of unused zeros. The
blocks composed by `Flexible.append` work for both incoming states.

The remaining issue is a single reserved odd star in the displaced state.
For two consecutive deep rows, put the first reserved star last in its row
and the second one first in its row. These adjacent odd stars can now be
paid as one pair. The order of the row parents stays unchanged. If the
number of deep rows is odd, put the unpaired row first and pay its reserved
star immediately in the normal state. Pair all later rows as before.
Either corner accepts the empty suffix. This is why the construction also
works for rows such as `[1,0,0]`, with no positive even star.

### Assembly

`MixedRow.zero_with_ends` is applied first to deep
rows with no leftover zeros, then those with positive even leftovers,
and finally shallow rows. The first sweep assigns the selected slots.
A closed return pays the leftover zeros, then a sweep pays the shallow
rows. The final walk starts at the normal corner and pays the star sizes.
The proof checks the full vertex permutation, parent lists and edge weights,
then restores the direct leaves with `add_leaves`.

The Python function `mixed_pair_edges` implements the same two states and
returns concrete edges. Its output is tested independently. There is no
formal verification of the Python interpreter or a Python-to-Lean translation.

## Earlier count theorem for `MixedRows`

Consider the non-root vertices below each center neighbor. Count the
second-level vertices according to the number of their third-level leaves.

* `oddChildren` counts second-level vertices with a positive odd number of
  third-level leaves.
* `evenChildren` counts second-level vertices with a positive even number
  of third-level leaves.
* `leafChildren` counts second-level vertices with no third-level leaves.

If every center neighbor satisfies

~~~text
oddChildren ≡ 1 (mod 2)
evenChildren ≡ 1 (mod 4)
leafChildren ≡ 1 (mod 2),
~~~

and the number of center neighbors is odd, then the tree has a graceful
labeling with center zero. Every count and every positive star size is
unbounded. There is no lookup table or finite size restriction in the Lean
proof.

This family consists of deep branches. Each branch has an odd number of
odd-size stars, one modulo four positive even-size stars, and an odd number
of second-level leaves. An automatic finite-list rearrangement separates
the stars into an even prefix of odd entries and groups of four even entries,
then leaves one odd star, one even star and one second-level leaf for the
paired row construction. The other second-level leaves are assigned during
the return walk.

The theorem is exposed as `MixedRows.of_counts`, followed by `mixed_rows`.
It is part of `Covered.mixedRows` and the common `superdock62` entry point.
The conditions refer to branch-internal counts, so callers do not need to
provide a vertex ordering.

## A focused family: `MixedTriples`

There is also a simpler special case where each center neighbor has exactly
one odd-size star, one even-size star and one second-level leaf. An odd
number of these rows is graceful with center zero. `MixedTriples.zero`
proves the statement on the rooted tree, and `mixed_triples` restores the
center leaves. It is included in `Covered.mixedTriples`.

## Construction and proof components

`Superdock62MixedRows.lean` defines `StarBlocks`, which represents any
sequence of odd quotas and blocks of four positive even quotas. Its
`prepend` theorem attaches these blocks to a prescribed continuation.
`MixedRow.arrangement_chain` pairs successive rows in opposite order and
uses the arbitrary-size two-even-plus-odd-tail construction from
`Superdock62Mixed.lean`. A final-list chain is passed to `realize_remaining`,
which fills the omitted third-level leaves while preserving the labels and
parent relations of all earlier vertices.

The central leaves are restored through the existing `add_leaves` theorem.
Thus a tree satisfying the original hypothesis can use the result whenever
its rooted tree with direct leaves removed satisfies `MixedRows` or `MixedTriples`.

## Structural regression witness

`audit/superdock62_mixed_witnesses.lean` proves `countsVerified` directly
from `MixedRows.of_counts`. Its three branches have respectively 1, 5 and 9
positive even stars, with differing odd-star counts and second-level leaf
counts. The witness supplies no concrete labeling and does not invoke the
certificate checker.

The `residuesVerified` kernel regression mixes 1, 3 and 7 positive even
stars. `phaseVerified` and `fourOddStarsVerified` cover one tree with both
odd residues, positive even counts, deep rows with no even star, and two
shallow rows. `outsidePhase` checks a tree satisfying `Hyp` outside the test.

The Python audit retains 1,368 odd-count cases with up to 16,095 edges.
It also checks 4,000 triples spanning zero and all four positive even-star count residues, both
return cases, two choices of sizes, and optional exterior rows. Both the
direct constructor and the four-leaf dispatcher are checked against
the input tree. These finite tests are separate from the general proof.

## Remaining cases

The newer [cross-row proof](superdock62_cross_rows.md) allows any number
of rows such as `[1,1,0]` and pairs of rows such as `[1,1,2]` subject
to its count test. [New extensions](superdock62_turn_zh.md) also cover
the complete odd core and mixed rows admitting a turn or a terminal
zero. The full classification of nonempty even rows and
the implication `Hyp T → Covered T` remain open.

## Reproduction

From the repository root:

~~~powershell
python -B audit/check_superdock62_mixed_pairs.py
~~~

From `lean/`:

~~~powershell
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Phase
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62MixedRows
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Cross
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62PhaseRows
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Fold
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62CrossCounts
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62MixedFold
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Turn
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62ShiftTail
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Terminal
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Shell
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62DoubleGap
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62LatePivot
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62SeamParity
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62SplitTail
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Unified
python safe_lean.py --max-mb 2560 --timeout 180 -- lake env lean -j 1 ../audit/superdock62_mixed_witnesses.lean
~~~

For an independent check of all exported theorem axioms and banned-token
scans, run `python -B audit/audit_lean.py` from the repository root.
