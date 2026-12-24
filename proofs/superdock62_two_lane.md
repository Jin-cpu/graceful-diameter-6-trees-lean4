# Superdock 6.2: two-lane realization

The entry points are `SD62.Covered.mixedSquare` for zero or one direct
center leaf and `SD62.Covered.shifted` for two or three. Both take the
original `Hyp T` and a structural plan. `SD62.superdock62` returns
`Hyp T ∧ Result T`. Neither plan takes a labeling, edge list, or proof of
gracefulness as input.

## What a plan checks

`TwoLane.profile` represents a branch by its positive star sizes followed
by one zero for each level-two leaf. A shallow row is all zeros, and a
direct center leaf is an empty row. A frame permutes these rows. Within
a row, star sizes can be assigned to its slots in any order.

`TwoLane.Walk` records the root rank owning each successive low or high
label, not the chronological order of all labels together. At `(x,y)`,
horizontal moves use rank `2*y`; vertical moves use rank `2*x-1` and
require `x > 0`. Right and down consume low labels, left and up high ones.
`Walk.bounds` implies that at the specified corner the opening lane has
exactly one more slot than the other lane. Thus `Deal` alternates without
padding, low first for square and high first for shifted.

`TwoLane.Pays` pairs each slot with a size and checks a permutation of the
entire `(root rank, size)` inventory, including repeated sizes and zeros.
`Accept` contracts the intermediate states of the Python `move` generator
into complete transitions. With `O` odd, `E` positive even, and `Z` zero,
the transitions are:

| From | Input | To | Relative moves before surplus pairs |
|---|---|---|---|
| N | O | N | R |
| N | EZ, EE | D | RR, RUDR |
| D | OO | D | UR |
| D | ZE, EE | N | UU, URLU |
| D | ZO, EO | done | U, URL |
| N | EOOO | done | RRULU |
| N | EOOOE | N | RRULURR |
| N | EOEEOE | N | transpose of UURDRULURR |
| N | EEE | done | RURLDR |
| D | OEOOO | done | URULUR |
| D | OEOOE | N | URULURR |

The three final rows of this table are used by [the odd-degree constructor](odd_degree_zh.md).
Its symbolic derivations are checked separately from the legacy `move` generator.
The two closing rules EEE and OEOOO require the exact end of the word.

The broader theorem [OddDegree.full_4t2](../lean/GracefulDiam6/OddDegreeFull.lean)
uses `realizeCover`. A segment can consume the two outer difference intervals
in a prescribed permutation. Its `Cover.fill` proof leaves the middle interval
to the next segment. The original `Walk` case embeds via `Walk.cover`.
The independent `Discharge` obligation accepts the 44 additional path
certificates checked in [OddDegreeTiles](../lean/GracefulDiam6/OddDegreeTiles.lean).

Any final size from N, or zero from D, can enter `done`; only zeros may
follow. All three states accept the empty suffix. The orientation flips
after an odd number of consumed slots. `Accept.sound` uses the full
natural sizes, not bounded representatives: each visited lane can absorb
any number of out-and-back pairs. `TwoLane.realize` routes these sizes to
actual vertices, fills both residual intervals, and proves `Zero`.

`MixedSquare.Frame.walk` proves the square turn and trailing compacted
fringe. `Shifted.Frame.walk` proves the displaced staircase, where adjacent
tail rows exchange ranks. The Python `shifted` function always restores
**two** center leaves. With three, the remaining leaf is the empty partner
in the walk, so the reduced degree is still odd. Both frames use the same
wet, folded and shallow sweep. Their plans allow any compatible ordering
and strip widths, not just the Python sorting heuristics.

## Unbounded examples

`MixedSquare.Family.witness` and `Shifted.Family.witness` need no plan
argument. For every `pairs`, `even`, `odd : Nat`, put `E = 2*even+2` and
`O = 2*odd+1`. Both families have degree `2*pairs+5`.

* Square: `[O,E]`, `[1,1]`, either `[0,0]` or `[]`, `[1,0]`, followed by
  `2*pairs+1` copies of `[0]`. The Boolean selects one center leaf when true.
* Shifted: `[E]`, `[O,0]`, either `[0,0]` or `[]`, followed by `2*pairs`
  copies of `[0]` and two direct leaves. True selects three center leaves.

## Regression

Run `python -B audit/check_superdock62_two_lane.py` for all four small
suites and a seeded sample at degrees 7, 9 and 11. Add `--full` for the
1,559 small trees plus 8,000 mixed trees at degrees 5, 7, 9 and 11.
The independent checker reconstructs the tree from the undirected edges
and checks the labels and differences. The supplied constructor gives
7,762 valid outputs and 1,797 misses in the full run. This counts **all**
Python rules, not just the two Lean frames. A miss is not a counterexample;
the soundness proofs do not assert that every tree has an accepted payment.
