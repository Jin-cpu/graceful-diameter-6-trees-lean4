# Mixed star parities with four direct leaves

The target remains Superdock Conjecture 6.2 with center label zero.
The full conjecture is open in this development.

## A sufficient family

Set aside four direct leaves of the center. Assume there are oddly many
remaining rows, all of odd length. Divide those rows into three classes.

* A complete row has an odd number of positive entries and no zeros. Its
  positive entries can have arbitrary sizes and mixed parities.
* A folded row has a positive even number of positive entries and a positive
  odd number of zeros. All positive entries in all folded rows have one
  common parity.
* A shallow row has no positive entries and a positive odd number of zeros.

Apply the existing odd-row reduction to the complete rows. It orders rows
and their entries into a strict nicely attainable prefix followed by fewer
than four even entries. Let the number of trailing entries be e.

The constructor [mixed_layer_edges](superdock62_seam.py) succeeds under
either of these additional conditions.

* The folded entries are all even. Every e in {0,1,2,3} is allowed.
* The folded entries are all odd and e is zero or two.

With no folded rows, every e is allowed. The row count, number of positive
entries, zero counts and positive sizes have no upper bounds. At least two
deep rows give diameter six. The edge construction also works at smaller
heights. Restoring exactly four direct leaves gives the Superdock 6.2
hypothesis. Further direct leaves preserve the zero-centered labeling,
although they change that hypothesis.

## Construction

Order complete rows by the existing Lemma 2.1 reduction. Next put folded
rows in decreasing order of their positive-entry counts, followed by shallow
rows. Cross the complete rows with their odd active quotas. Deposit the
folded rows by the shrinking-prefix out-and-back construction. This returns
to the corner immediately after the complete rows and puts every active
slot before every terminal slot.

Sweep the folded and shallow roots using their odd zero quotas. This reaches
the corner for the first active slot. Follow the strict prefix from the
complete rows. What remains is a word of e positive even star sizes followed
by the folded star sizes.

If these remaining sizes are all even, use UURR in blocks of four, with
UU, URLU or URUDLU for terminal lengths one, two or three. When the folded
sizes are odd, their total number is even. For e=0 use the ordinary odd
walk. For e=2 use URLU followed by RU once per pair of odd stars. Reflect
the two coordinate directions when the starting rank changes parity.

For the last rule, start at (x,y). The first two even hosts are the vertical
line x and horizontal line y+1. The word URLU pays each twice, ending at
(x,y+2). The next RU pays the next two odd hosts in reversed order and
ends one unit farther in both coordinates. Repeating RU handles any even
number of odd hosts. Every surplus even quota is paid by an out-and-back
pair at a visit to that host. Thus actual star sizes need not equal their
parity representatives.

The existing interval endpoint rule supplies the labeling and all edge
differences. Restoring the four center leaves uses the next four maximum
labels. The constructor generates all edges from these rules without a
table of instance labelings.

## Lean scope

[Superdock62Mixed.lean](../lean/GracefulDiam6/Superdock62Mixed.lean) proves
the following general statements.

* `Chain.evens` handles an arbitrary list of positive even sizes at either
  starting parity.
* `Chain.even_pair_odds` handles two positive even sizes followed by an even
  number of odd sizes, at either starting parity.
* `realize_ordered` turns an ordered active-star walk and a terminal leaf
  walk into a zero-centered labeling of the original `RootedH3Tree`.
* `realize_layers` permits any active-child permutation supplied by the
  shrinking-prefix layers while preserving the original parent map.
* `mixed_layers_zero` allows a complete-row prefix of odd sizes ending in
  two positive even sizes, followed by folded rows with odd star sizes.
* `even_layers_zero` allows a complete-row prefix of odd sizes followed by
  any number of positive even sizes, followed by folded rows with even sizes.

`MixedLayers` and `EvenLayers` record the corresponding structural row
conditions. In these definitions, the active-star list in each complete row
uses its stored order. A chosen order of the complete rows is allowed. The
public theorems `mixed_layers` and `even_layers` restore all original center
leaves. They are included in `Covered.mixedLayers` and `Covered.evenLayers`
at the common `superdock62` entry point.

The general Python reduction can produce more complicated strict prefixes.
Its full translation to these Lean structural predicates has not been proved.
The Lean statements above are unbounded structural theorems within their
stated hypotheses. A checked example does not certify the full generator.

## Verification

From the repository root, the independent graph audit checks 4,152 positive
inputs, including lifted quotas and up to 250 folded rows. Its largest
checked input has 13,311 edges. Another 1,344 bounded tests fall outside
the sufficient family and return no witness. These figures describe tests
of this constructor and do not count all trees of those sizes.

~~~powershell
python -B audit/check_superdock62_mixed_layers.py
~~~

From the `lean` directory, compile and check the structural witnesses.
The witnesses invoke the general structural theorems without supplying
concrete labelings.

~~~powershell
python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6.Superdock62Unified
python safe_lean.py --max-mb 2560 --timeout 180 -- lake env lean -j 1 ../audit/superdock62_mixed_witnesses.lean
~~~

The existing exporter can check a specified output with `--method four`.
That provides a separate proof of the selected input.

## Remaining gaps

The family excludes rows with odd active count and positive even zero count.
It also excludes mixed parities among folded stars. When folded stars are
odd, the current construction excludes complete-row residues one and three.
Other placements of the four even rows remain outside this argument.

The separate [mixed-row proof](superdock62_mixed_rows.md) covers four
direct center leaves when each deep row contains an odd number of odd
stars. It allows any count of positive even stars, including zero.
The remaining classifications above are still open.
