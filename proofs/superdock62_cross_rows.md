# Pairing deep rows with even counts of odd stars

Assume `Hyp T` and four direct leaves at the center. Every other row
then has odd length. Write `o,e,z` for the numbers of odd positive
entries, even positive entries, and zeros. They count stars or zero
slots, independently of the actual sizes of the stars.

## Lean theorem

Use `superdock62 (.crossRows h hc test)` with the original hypothesis,
the direct-leaf count and the arithmetic test below. The predicate is
[`CrossCounts`](../lean/GracefulDiam6/Superdock62CrossCounts.lean)
on the rooted tree after deleting the direct leaves. The proof builds
its own ordering and has no size bound.

* A row with odd `o` reserves an odd star.
* A row with even `o` and positive `e` reserves a positive even star.
* A row with even `o` and `e = 0` goes into the final group. This includes
  all shallow rows and any number of rows such as `[1,1,0]`.

Call the reserved star the pivot. Split the rows with pivots into four
groups and denote their counts by lower-case letters.

| Group | Pivot | Zero slots | Count |
| --- | --- | --- | --- |
| A | Odd | 0 or 1 | a |
| B | Positive even | 0 or 1 | b |
| C | Odd | At least 2 | c |
| D | Positive even | At least 2 | d |

The final group contributes to none of these counts. Any one line of
the next table suffices. Adjacent groups in parentheses are paired as
a single list.

| Test | Row order | Why pairing works |
| --- | --- | --- |
| `b = 0` and `d` even | (AC) D | The initial odd pivots may have either parity of count. |
| `b+d` even and `c` even | A (BD) C | A pair of even pivots may straddle the return boundary. |
| `b,d,a+c` all even | B (AC) D | Every group has a partner for each pivot. |
| `b,d,a` even, `a>0`, `c` odd | A₁ B (A′ C) D | Remove one initial A. The remaining A′ and C have odd sizes. |

For this fixed split, `CrossRow.schedule_iff` and `joinCounts_iff` prove
the four orders are exhaustive. Their disjunction reduces to

```
b+d even  and  (c even  or  b=0  or  (b even and a>0)).
```

Every even pivot needs an even partner. When c is odd and b is
positive, a C cannot be the initial singleton because early rows
come first. Thus a pair must cross the cut from A to C, using the
only crossing. All B must then be paired within the early rows.
This proves necessity. The table gives sufficiency. This equivalence
concerns the prescribed pivot model only.

The [mixed return theorem](superdock62_mixed_fold_zh.md) lets a row
with positive even o and positive z join the folded group even when
e is positive. `Covered.of_fold_test` uses two parity tests to decide
how many such rows to retain before applying this table.

In particular, if each nonempty row has either odd `o` or `e = 0`, then
`b = d = 0`. The theorem `Covered.of_odd_or_fold` proves coverage without
requiring a separate group-count calculation.

## Proof

After reserving a pivot, the remaining odd stars in that row occur in
pairs. The number of remaining even stars has the parity of `z`, since
the row has odd length. When that number is odd, use one zero as the
partner of a positive even star. All remaining unused zeros come in
pairs. There are no unused zeros in A and B, and a positive even number
in every row of C and D.

Order the groups by the applicable line above. In each pair of rows, put
the two reserved stars at the common boundary of their slot lists. If
there is a single initial unpaired odd pivot, put it first. The
[two corners](superdock62_mixed_rows.md) let the walk pay two odd stars
in either state without changing the state. Two positive even stars are
always payable together and change the state. The zero partner within a
row is placed on the intermediate line. The order of the adjacent roots
is preserved. [CrossRow.arrange](../lean/GracefulDiam6/Superdock62Cross.lean)
proves this for either terminal state and a compatible suffix.

Place the final group after the pivot rows, with shallow rows last.
For a deep row in this group, the number of odd stars is positive even
and the number of zeros is odd. On the outward pass issue all but one
of its stars. On the reverse pass issue the remaining star in each row,
traversing the rows in reverse order. The excursion is closed. It adds
an even number of odd stars, so its slots can be paid in consecutive
pairs from either state. There is no pivot requirement on these rows.

Now make a closed return to pay the unused zeros of C and D. Sweep the
odd zero quotas of the final group, including the shallow rows. The
star charges follow in the order constructed above.
[CrossRow.zero](../lean/GracefulDiam6/Superdock62Fold.lean) verifies the
permutation of actual vertices, parents and charges using
`MixedRow.zero_scheduled`. Restoring the direct leaves proves the result.

## Additional zero partner construction in Python

This extension is separate from the Lean theorem. The function
`zero_partner_edges` in [superdock62_seam.py](superdock62_seam.py)
handles some cases with odd `b+d`. Exactly one of B and D then has odd
size. Use the following sufficient conditions.

1. That group contains a row P with positive `e ≡ 0` or `1` modulo four.
2. The final group contains a row Z with the same return status as P.
   For B it must have exactly one zero, for D at least three.
3. Adding Z to the odd-sized group makes the resulting counts pass the
   table above.

Reserve a zero of Z as a pivot, leaving an even number of unused zeros.
Z has only odd pairs in its remaining body. P has one positive even
pivot and exactly `floor(e/2)` even pairs in its body, counting any
internal zero partner. This number is even, so both bodies preserve
the incoming state.

Put the two rows at the start of the chosen even-pivot group. Both
even-pivot groups now have even size, so the two rows form a pair.
In the normal state choose P then Z. In the displaced state choose Z
then P. Swapping the two entire rows respects the return boundary.
The two forward steps are therefore always charged to the positive
pivot. The zero pivot lies on the intermediate line. The state switches
as for an ordinary even pair. The rest of the construction is unchanged.

For example, with four empty rows the rows `[1,1,2]`, `[1,1,0]` and
`[1,2,0]` use the displaced case. No instance-specific labeling is needed.

## Verification and limits

The [Lean regressions](../audit/superdock62_mixed_witnesses.lean)
check all four schedules and examples requiring mixed returns. No
label list is supplied. The independent Python audit
`python -B audit/check_superdock62_mixed_pairs.py` checks a box of
1,250 count and size combinations. The four tests accept 150, 300, 48
and 48 inputs in priority order. The other 704 fail this particular test.
In a different box of 4,096 count combinations the mixed return test
accepts 3,272, including 992 that require a proper subset of optional rows.
Another 1,080 inputs verify the zero partner construction with both
return groups and both incoming states. These are finite checks.

The exporter accepts `--method cross`, `--method fold` and `--method partner`.
The full regression checks 51 generated inputs and two optional grid examples
in separate kernel builds. The [new methods](superdock62_turn_zh.md)
add a turn, an absorbed prefix and a terminal zero bridge. The
[latest methods](superdock62_shell_zh.md) include an outer return, a
positive terminal partner and a translated staircase.
To reproduce the displaced case from the repository root, run

~~~powershell
python -B audit/export_superdock62_lean.py --method partner --rows '[[1,1,2],[1,1,0],[1,2,0],[],[],[],[]]' --check
~~~

The two partner examples verify concrete labelings. The general zero
partner argument above has not yet been formalized.

The table alone requires even `b+d`. It also misses some even totals,
for example `(a,b,c,d) = (0,1,1,1)`. The zero partner extension requires
a compatible donor and a suitable positive row. Failure of these tests
gives no nonexistence statement. Arbitrary nonempty even-length rows
and the full implication `Hyp T → Covered T` remain open.
