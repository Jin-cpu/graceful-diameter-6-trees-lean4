# Lean coverage of Superdock 6.2

Import [GracefulDiam6.Superdock62Unified](../lean/GracefulDiam6/Superdock62Unified.lean).
All names below are in `GracefulDiam6.SD62` unless qualified otherwise.

For a diameter-six tree, a row lists the leaf counts of the level-two vertices
below one neighbor of the center. A zero is a leaf at level two. An empty row
is a direct leaf of the center. In the Lean representation a deep row has
`b.p` zeros and positive sizes `b.stars`. The list `starsB` contains the lengths
of the nonempty all-zero rows. The field `centerLeaves` counts empty rows.

`Hyp T` says that the center has odd degree and that exactly four rows have
even length, including empty rows. `Result T` asserts diameter six and a
graceful labeling with the center labeled zero. The common theorem is

~~~lean
theorem superdock62 {T : Diam6Tree} (proof : Covered T) : Hyp T ∧ Result T
~~~

Theorem `positive` proves the implication for **every tree with no level-two leaves**.
Direct leaves at the center are allowed. Its two additional assumptions are
`T.starsB = []` and `∀ b ∈ T.branchesA, b.p = 0`. Theorem `positive_extra_leaves`
generalizes `three_even_rows`, `three_even_positive`, and `one_even_positive` to
any `0 ≤ r ≤ 4` with `r ≤ D.centerLeaves`, restoring arbitrary extra direct leaves
even beyond the four-even-row hypothesis. Theorem `target_iff_zero`
proves the following exact reduction.

~~~lean
(∀ T : Diam6Tree, Hyp T → Result T) ↔
(∀ T : Diam6Tree, Hyp T → HasZero T → Result T)
~~~

Here `HasZero T` means that a nonempty row contains zero. The full problem remains open.
In particular, no proof of `Hyp T → Covered T` is claimed.
[Partition.target_iff](../lean/GracefulDiam6/Superdock62Partition.lean) splits the
full implication into five goals by the number of direct leaves. See the
[remaining cases and reproducible boundary tests](superdock62_status_zh.md).

## Structural cases

| Case | Hypotheses in addition to the target shape | Proof |
| --- | --- | --- |
| Complete | No direct leaves, shallow rows or level-two leaves | [complete](../lean/GracefulDiam6/Superdock62Unified.lean) uses the existing complete-tree theorem |
| One direct leaf | All entries of every nonempty row positive | [one_leaf](../lean/GracefulDiam6/Superdock62Four.lean) via Covered.onePositive. The earlier Covered.oneComplete remains available for six or more deep rows |
| Two direct leaves | All entries of every nonempty row positive, including the three-branch case | [two_leaves](../lean/GracefulDiam6/Superdock62Two.lean) via Covered.twoPositive. The earlier Covered.twoComplete remains available for five or more deep rows |
| Three direct leaves | All entries of every nonempty row positive | [three_leaves](../lean/GracefulDiam6/Superdock62Three.lean) via Covered.threePositive. Covered.threeShort handles two rows |
| Four direct leaves | Every positive size has one common parity | [four_uniform](../lean/GracefulDiam6/Superdock62Uniform.lean) |
| Four nonempty even rows | No direct leaves. The four even rows each have a positive even number of active stars, or each has a positive even number of zeros. All positive sizes have one common parity | [four_nonempty_uniform](../lean/GracefulDiam6/Superdock62Uniform.lean) |
| Odd counts on both sides | All four even rows have odd active and zero counts. At least one of them has length ≥ 4. All positive sizes have one common parity | [four_odd_odd](../lean/GracefulDiam6/Superdock62Uniform.lean) via Covered.oddOdd |
| Two deep rows | Three direct leaves, one singleton row of positive even size, one row of 2s odd sizes with s ≥ 1 | [TwoDeep.superdock](../lean/GracefulDiam6/Superdock62TwoDeep.lean) on the canonical tree |
| Mixed star sizes | Complete odd rows have an odd-size prefix ending in two even sizes. Later rows have even active counts, odd zero counts and odd star sizes | [mixed_layers](../lean/GracefulDiam6/Superdock62Mixed.lean) via Covered.mixedLayers |
| Even folded stars | Complete odd rows have an odd-size prefix and an even-size suffix. Later rows have even active counts, odd zero counts and even star sizes | [even_layers](../lean/GracefulDiam6/Superdock62Mixed.lean) via Covered.evenLayers |
| Mixed triples | Oddly many rows, each with one odd-size star, one even-size star and one second-level leaf | [mixed_triples](../lean/GracefulDiam6/Superdock62Pairs.lean) via Covered.mixedTriples |
| Mixed row counts | Every branch has oddChildren = 1 mod 2, evenChildren = 1 mod 4, and leafChildren = 1 mod 2 | [MixedRows.of_counts](../lean/GracefulDiam6/Superdock62MixedRows.lean) via Covered.mixedRows |
| Odd count of odd stars | Four direct leaves. Every deep row has odd `o`. Any number of shallow rows is allowed | [Covered.of_four_odd_stars](../lean/GracefulDiam6/Superdock62Unified.lean) via Covered.of_odd_or_fold |
| Even counts of odd stars | Four direct leaves. Arbitrarily many rows with even `o` and no positive even stars. Remaining rows meet one of four [count tests](superdock62_cross_rows.md) | [cross_counts](../lean/GracefulDiam6/Superdock62CrossCounts.lean) via Covered.crossRows |
| Mixed returns | Four direct leaves. Rows with positive even `o` and positive `z` may fold for any `e`. Count the remaining pivots using [two parity tests](superdock62_mixed_fold_zh.md) | [mixed_fold](../lean/GracefulDiam6/Superdock62MixedFold.lean) via Covered.of_fold_test or Covered.of_mixed_fold |
| Paired crossings and a turn | Four direct leaves. The [group test](superdock62_turn_zh.md) allows rows with no odd stars to return in pairs or singly at the turn | [mixed_turn](../lean/GracefulDiam6/Superdock62Turn.lean) via Covered.turn or Covered.of_turn |
| Complete odd core | Four direct leaves. All nonempty rows have only positive entries of arbitrary sizes | [four_complete](../lean/GracefulDiam6/Superdock62Terminal.lean) via Covered.fourComplete |
| Absorbed zeros | Four direct leaves. The deep prefix satisfies Terminal.Front. One optional last deep row has even o and e ≠ 1. Shallow rows are unrestricted | [four_terminal](../lean/GracefulDiam6/Superdock62Terminal.lean) via Covered.of_terminal |
| Terminal zero | Four direct leaves. A last deep row with a zero follows a compatible prefix and odd-then-even run. Shallow rows are unrestricted | [four_bridge](../lean/GracefulDiam6/Superdock62Terminal.lean) via Covered.bridge or Covered.of_bridge |
| Outer odd hosts | Four direct leaves. A row with positive even o and a zero surrounds a closed return, optionally preceded by all-odd complete rows | [four_shell](../lean/GracefulDiam6/Superdock62Shell.lean) via Covered.shell |
| Even o with zeros | Four direct leaves. Each nonempty row has only positive odd stars or has even o and positive z. This includes shallow rows | [four_even_zero](../lean/GracefulDiam6/Superdock62Shell.lean) via Covered.evenZero |
| Last partner or spare zeros | Four direct leaves. One deep row has z > 0 and (e > 0 or z ≥ 2), and every other deep row has z ≤ e. No restriction on shallow rows | [four_partner](../lean/GracefulDiam6/Superdock62Terminal.lean) via Covered.partner |
| Two skipped ranks | Four direct leaves. One singleton even star and two rows of odd stars with zeros satisfying [the length test](superdock62_shell_zh.md) | [four_double_gap](../lean/GracefulDiam6/Superdock62DoubleGap.lean) via Covered.doubleGap |
| Extra odd pairs and an even host | Four direct leaves. The first of three rows has one even star and arbitrarily many odd pairs. The second may use one even star at the skipped rank. See [Theorem 5](superdock62_late_pivot_zh.md) for the other counts | [four_wide_gap](../lean/GracefulDiam6/Superdock62DoubleGap.lean) via Covered.wideGap |
| Even pivot count | Four direct leaves. An even number of rows have even o and positive e. No restriction on z | [four_even_pivots](../lean/GracefulDiam6/Superdock62LatePivot.lean) via Covered.evenPivots |
| Swapping two outer rows | Four direct leaves. Use a Rotation plan or the [three odd counts and spare zero](superdock62_late_pivot_zh.md) | [four_rotation](../lean/GracefulDiam6/Superdock62LatePivot.lean) via Covered.rotation or Covered.of_rotation |
| Donated zero | Four direct leaves. A complete row with e ≡ 1 mod 4 takes a zero from a row with even o and e = 0, with the other rows as in Donation | [four_donation](../lean/GracefulDiam6/Superdock62LatePivot.lean) via Covered.donation |
| Direction at a boundary | Choose how many zeros to spend per row. Either pivot can be zero if [the count test](superdock62_seam_parity_zh.md) selects the other one | [four_seam_parity](../lean/GracefulDiam6/Superdock62SeamParity.lean) via Covered.seamParity |
| Split final charges | The first of three distinguished rows has z = 0 and e ≡ 3 mod 4. The other two share the skipped slots as in [Theorem 2](superdock62_seam_parity_zh.md) | [four_split_tail](../lean/GracefulDiam6/Superdock62SplitTail.lean) via Covered.splitTail |
| Five final charges | One unmatched even pivot and two folded rows with odd counts of odd stars, under [Theorem 1](superdock62_five_zh.md) | [four_five_bridge](../lean/GracefulDiam6/Superdock62FiveBridge.lean) via Covered.fiveBridge |
| Mixed opening rows | Rows with odd o, z ≤ e and e + z divisible by four may precede a closed shell | [four_normal_shell](../lean/GracefulDiam6/Superdock62NormalShell.lean) via Covered.normalShell |
| Even pivot before a return | A mixed outer row can absorb an even pivot and retain an odd star for its return | [four_open_shell](../lean/GracefulDiam6/Superdock62OpenShell.lean) via Covered.openShell |
| Pivot at the turn | Place one even pivot at the innermost return under the count condition in [Section 5](superdock62_five_zh.md) | [oneReturn_plan](../lean/GracefulDiam6/Superdock62LatePivot.lean) via Covered.of_one_return |
| Hook & normal layers (`I`-rows) | Four direct leaves. Odd-active rows (including terminal-bearing `I`-rows) reduced via `OddBranchCalculus` + Hook (`EOOO`/`EOOOw`/`EOOOE`), followed by uniform-parity even-active `J`-layers (`HookFamily.witness` closes `[1],[1],[1,2,1],[1,0,0],[1,0,0]`) | [four_normal_layers](../lean/GracefulDiam6/Superdock62Hook.lean) via Covered.normalLayers |
| Unified mixed return | Four direct leaves. Count-only odd-`q` folding allowing `Q`-rows with `z > 0` (`o > 0` or `o = 0` under `Fits`) inside the return alongside `P`-rows and optional late odd `tip` | [four_mixed_return](../lean/GracefulDiam6/Superdock62MixedReturn.lean) via Covered.mixedReturn |
| Two-lane mixed square (`r = 0, 1`) | Zero or one direct leaf. General mixed-parity incomplete `[0,2]^2` block + arbitrary `O/I/J/S` odd rows via two-lane transducer (`MixedSquare.Family.witness` gives unbounded `D = 2k + 5` mixed families) | [MixedSquare.sound](../lean/GracefulDiam6/Superdock62MixedSquare.lean) via Covered.mixedSquare ([notes](superdock62_two_lane.md)) |
| Two-lane shifted frame (`r = 2, 3`) | Two or three direct leaves. Displaced staircase + arbitrary `O/I/J/S` odd rows via two-lane transducer (`Shifted.Family.witness` gives unbounded `D = 2k + 5` mixed families) | [Shifted.sound](../lean/GracefulDiam6/Superdock62Shifted.lean) via Covered.shifted ([notes](superdock62_two_lane.md)) |
| Four-quadrant `OpenCut` (`r = 2` wall) | Two direct leaves. General `OpenCut` realization engine `QuadCut.realize` + unconditional 5-parameter family `[[0^{2z+1}],[2o_1+1,2o_2+1],[2e_1+2,2e_2+2],[],[]]` lifting the 16-edge contiguous-grid obstruction | [quadCut_r2_obstruction_family](../lean/GracefulDiam6/Superdock62QuadCut.lean) via Covered.quadCutR2 |
| Four-quadrant `OpenCut` (`r = 4` unbounded `D`) | Four direct leaves. General `t = w + 1` frame pumping `QuadR4.pump`/`pumpN`, unbounded `stage1U`/`stage1D` families, and unconditional unbounded-degree (`D = 4m + 7`) mixed-parity family: `4m + 1` odd pivot rows (`z = 0`, arbitrary positive even stars) + two `(1, 0, 2)` rows (arbitrary odd stars & even zero counts) | [QuadR4.unbounded_family](../lean/GracefulDiam6/Superdock62QuadR4.lean) via Covered.quadCutR4 |
| Shared-leaf `Gap.share` lift (`r = 0, 1, 3` `HasZero`) | Table-free lifting of `Arch`, `Duo.eo`, and unbounded-degree `Relay.eo` (`D = 2q + 7`) via [SD62Gap](../lean/GracefulDiam6/SD62Gap.lean). Covers `r = 0` with even shallow branch `starsB = [2s]`, `r = 1`, and `r = 3` absorbing arbitrary even level-2 leaves across `q + 3` branches simultaneously (concrete witnesses in [superdock62_mixed_witnesses.lean](../audit/superdock62_mixed_witnesses.lean)) | [GapLift.Witness.zero](../lean/GracefulDiam6/SD62GapLift.lean) via Covered.gapLift |
| Terminal cap library (`r = 4` `HasZero` building blocks) | All 13 terminal cap families (`cap_e2_std_e1`, `cap_even_hp_e0/e1`, `cap_odd_hp_e0/e1`, `cap_e2_std_e0`, `cap_udu_uu_s1`, `cap_udu_e0_s1`, `cap_udu_uu_s0_diag`, `cap_udu_e0_s0`, `cap_udu_uu_s0`, `cap_udu_gap2_top`, `cap_udu_gap2_a1`) plus `solveSymOdd_bijective` and `solveTK1Hole_complete_bijective`, each bridged to `SD62.Filled` given per-edge `IntervalCover.At` witnesses | [cap_box_sd62_filled](../lean/GracefulDiam6/Superdock62TerminalCaps.lean) (48 exported theorems) |
| Double-gap extension (`r = 4` `HasZero`, `UDUR` & `UDUL`) | Four direct leaves. Odd number of all-even positive rows with total active star count `4g + 1` (`Plan`, `UDUR`) or `4g + 3` (`PlanRem3`, `UDUL`), unified in `PlanAll`, plus two sparse single-odd rows `wa, wb` with even terminal counts `≥ 2` | [four_double_gap_ext_all](../lean/GracefulDiam6/Superdock62DoubleGapExt.lean) via `Covered.doubleGapExt`, `Covered.doubleGapExtRem3`, `Covered.doubleGapExtAll` |
| Unbounded `Stage1D` (`r = 4` `HasZero`, odd `D = 2h + 1 ≥ 5`) | Four direct leaves. Arbitrary odd `D = 2h + 1 ≥ 5` (`h ≥ 2`): `2(h - 2)` prefix sparse single-odd rows (requiring `≥ 4` terminal leaves on the designated retreat row `pref[2*k+2]` when `h ≥ 4`), one all-even positive row `eRow` of arbitrary odd length (dual-phase `E*`: Phase 0 `rem = 1` and Phase 1 `rem = 3`), and four sparse single-odd rows `w3, w2, w1, w0` with even terminal counts `≥ 2` | [four_stage1d](../lean/GracefulDiam6/Superdock62Stage1D.lean) via `Covered.stage1D` |

The uniform cases allow arbitrary multiplicities of odd-length rows, including
shallow rows. With all sizes odd, any number of rows of the form (1,1,0) is
allowed subject to the degree, row count and diameter conditions.
`uniform_zero` also allows any number of direct leaves when the nonempty
rows have odd length and there are oddly many such rows. `TwoDeep.zeroCentered`
allows any number of direct leaves starting at two.

The two new mixed-size cases use structural predicates with a chosen row
order and the stored active-star order within each complete row. They allow
unbounded row counts and arbitrary positive sizes satisfying their parity
conditions. See [the mixed-layer proof](superdock62_mixed_layers.md) for
the distinction between these Lean theorems and the wider Python reduction.

The [mixed-row proof](superdock62_mixed_rows.md) constructs the child
order from counts. `PhaseRows.of_three_odd` covers arbitrary mixtures of
1 and 3 modulo four positive even stars. The stronger
`Covered.of_four_odd_stars` permits every even-star count, including zero.
`Covered.of_phase_branches` derives coverage from `Hyp` and local tests
when the center-leaf count has not been supplied.

## How the proofs fit together

* [Grid](../lean/GracefulDiam6/Superdock62Grid.lean) removes one endpoint
  of the unused labels and one endpoint of the unused differences in each step.
  [OpenCut](../lean/GracefulDiam6/OpenCut.lean) exposes the two coverage statements
  separately so the cut proof can retain the center value.
  [OddGap](../lean/GracefulDiam6/Superdock62OddGap.lean) places odd quotas
  into the cut after pinning one leaf in the two-deep-row construction.
* [Ranks](../lean/GracefulDiam6/Superdock62Ranks.lean) assigns the successive
  labels n, 1, n−1, 2, … . After i positions, with the walk at rank k,
  the lower endpoints are ⌊i/2⌋+1 and ⌊(i−k)/2⌋+1.
  The extra two-step corner move visits ranks j and j+3, starting at j+1.
  The children are recorded in the opposite order so that the successive
  vertex labels still alternate sides. The interval argument checks both
  possible starting parities.
  [Layers](../lean/GracefulDiam6/Superdock62Layers.lean) proves that after t
  out-and-back walks on shrinking prefixes a row of even demand w has received
  min(2t,w) slots. A permutation of parent visits lifts to a permutation of
  actual children, even when many parent names repeat.
* [Travel](../lean/GracefulDiam6/Superdock62Travel.lean) realizes a prescribed
  multiset of host visits on the remaining leaves and preserves earlier labels.
  [Blocks](../lean/GracefulDiam6/Superdock62Blocks.lean) handles the all-odd
  and all-even tails. The strict four-even block uses UURR or the transposed
  RRUU. The short terminal paths use UU, URLU and URUDLU with extra pairs.
* [Rows](../lean/GracefulDiam6/Superdock62Rows.lean) puts all active slots first.
  When all four active counts are positive even, the corner move gives the
  minimal active order 0,1,1,3,0,2,2,3. Extra pairs stay at the same rank.
  Roots with no terminal slots go first so that the suffix can be retraced.
  When all four zero counts are positive even, the active slots use a single
  excursion with the all-zero rows placed last. The final walk pays the four
  terminal quotas before the remaining shallow rows and third-level leaves.
  All uniform cases share this realization on `H3Vertex` and the original parent map.

* [OddOdd](../lean/GracefulDiam6/Superdock62OddOdd.lean) joins a left or
  right loop to any number of odd rows. Its rank argument needs only a
  single extra pair. For four copies of (1,1) the [new construction](superdock62_odd_odd.md)
  covers every uniform input mathematically. The Lean bridge currently
  verifies its output one tree at a time.
* [Mixed](../lean/GracefulDiam6/Superdock62Mixed.lean) proves the terminal
  mixed-size walk and realizes the stated structural row families on the
  original tree. [Insert](../lean/GracefulDiam6/Superdock62Insert.lean) proves
  a general charge identity for repeated pair insertion. Its connection to
  the Python [interleaving search](superdock62_interleave.md) remains to be
  formalized.
* [Pairs](../lean/GracefulDiam6/Superdock62Pairs.lean) proves an unbounded
  family of mixed-parity rows. [MixedRows](../lean/GracefulDiam6/Superdock62MixedRows.lean)
  extends the row prefix to arbitrary odd stars and blocks of four even stars,
  and realizes arbitrary odd terminal-leaf counts.
* [Phase](../lean/GracefulDiam6/Superdock62Phase.lean) proves that odd
  pairs preserve the grid state and even pairs switch it.
  [PhaseRows](../lean/GracefulDiam6/Superdock62PhaseRows.lean) pairs
  reserved odd stars across adjacent row boundaries. This includes rows
  with no positive even stars and arbitrarily many pairs of zeros.
* [Cross](../lean/GracefulDiam6/Superdock62Cross.lean) treats adjacent
  rows with equal pivot parity. [Fold](../lean/GracefulDiam6/Superdock62Fold.lean)
  adds an even number of odd stars per folded row via a closed excursion.
  [CrossCounts](../lean/GracefulDiam6/Superdock62CrossCounts.lean) chooses
  the row order and proves exactly when it exists for a fixed split.
  [MixedFold](../lean/GracefulDiam6/Superdock62MixedFold.lean) pairs two
  outward crossings and then the two returns, retaining at most one
  optional early and one optional late pivot if needed.
  [Turn and Terminal](superdock62_turn_zh.md) also use pairs of even
  crossings and the last deep row's zeros. The complete odd core uses the
  odd-branch reduction independently of the grid schedule.
  [The new proofs](superdock62_shell_zh.md) include a last positive
  partner, a return ending with an odd host, and a translated staircase.
  [LatePivot](superdock62_late_pivot_zh.md) removes one late odd pivot
  if necessary and orders the two outside rows according to the return state.
  [ShiftTail](../lean/GracefulDiam6/Superdock62ShiftTail.lean) handles a
  detached even host followed by odd hosts with spare zeros.
  [SeamParity and SplitTail](superdock62_seam_parity_zh.md) compute the state
  at a boundary from the number of even pairs and allow two nonzero charges
  on a displaced final staircase.
  The separate Python method named `partner` uses a zero in the same pivot
  group. Its general proof remains open. The positive-partner theorem
  `Covered.partner` is implemented by the Python method named `bridge`.

The [three-row result](superdock62_five_zh.md) uses finite computation for
655 reduced types. The full three-row classification remains outside Lean.
The general Lean theorems in the table and the per-tree certificate checker
have independent scope.

## Certificates and limits

The [exporter](../audit/export_superdock62_lean.py) aligns the labeled edges
with the supplied rows and star sizes in deterministic order. The tree term
is built from the input rows. The [checker](../lean/GracefulDiam6/Superdock62Check.lean)
recomputes labels and differences on that tree. It includes the root of
weight zero. Coverage of the whole interval 0 through n for both functions
suffices by the existing finite cardinality lemmas. `decide +kernel` proves the
Boolean check for each generated witness. No instance label table is imported.

The [bounded core](superdock62_return.md) with K ≤ 11 has 27,844 reduced profiles
in the computer-assisted proof. The general [six-row construction](superdock62_seam.md),
its extra branches and the remaining [four-row tests](superdock62_uniform.md)
still use mathematical arguments and bounded Python computations. Some of these
programs enumerate finite combinations or permutations. The four counts 281,
181, 181 and 111 refer to overlapping tests on the same 330 profiles.
A successful certificate proves one input. The checks do not establish that a
generator succeeds for every input in its claimed range.

## Reproduction on Windows

From the repository root with the existing Lean 4.36.0 dependency cache, build
one target at a time. Keep the Lake cache.

~~~powershell
Push-Location lean
try {
  $parts = 'OpenCut','Superdock62Grid','Superdock62OddGap','Superdock62TwoDeep',
    'Superdock62Check','Superdock62Ranks','Superdock62Layers','Superdock62Travel',
    'Superdock62Blocks','Superdock62Rows','Superdock62OddOdd','Superdock62Uniform',
    'Superdock62Insert','Superdock62Mixed','Superdock62Pairs','Superdock62MixedRows',
    'Superdock62Phase','Superdock62Cross','Superdock62PhaseRows','Superdock62Fold',
    'Superdock62CrossCounts','Superdock62MixedFold','Superdock62Turn',
    'Superdock62ShiftTail','Superdock62Terminal','Superdock62Shell',
    'Superdock62DoubleGap','Superdock62LatePivot','Superdock62SeamParity',
    'Superdock62SplitTail','Superdock62Unified'
  foreach ($part in $parts) {
    python safe_lean.py --max-mb 2560 --timeout 180 -- lake build "GracefulDiam6.$part"
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $part" }
  }
  python safe_lean.py --max-mb 2560 --timeout 180 -- lake build GracefulDiam6
  if ($LASTEXITCODE -ne 0) { throw "Umbrella build failed" }
} finally {
  Pop-Location
}
python -B audit/export_superdock62_lean.py --rows '[[0],[1,1],[2,2],[],[]]' --check
python -B audit/check_superdock62_lean.py
python -B audit/export_sd62_one.py
python -B audit/check_sd62_one.py
python -B audit/export_sd62_two.py
python -B audit/check_sd62_two.py
python -B audit/export_sd62_four.py
python -B audit/check_sd62_four.py
python -B audit/export_sd62_duo.py
python -B audit/check_sd62_duo.py
python -B audit/export_sd62_recall.py
python -B audit/check_sd62_recall.py
python -B audit/check_sd62_center.py
python -B audit/export_superdock62_lean.py --method center --rows '[[],[],[],[1,1],[2],[2],[2]]' --check
python -B audit/check_superdock62_mixed_pairs.py
python -B audit/check_superdock62_turn.py
python -B audit/check_superdock62_odd_odd.py --lean
~~~

Use `--method center` for the [unified constructor](superdock62_center.py).
It covers the whole positive theorem and tries additional constructions on
rows containing zeros. Its output is checked on the actual tree. The exporter
also accepts `--method small`, `two`, `seam`, `mixed`, `short`, `four`,
`cross`, `fold`, `partner`, `turn`, `terminal`, `bridge`, `shell`, `gap`, `pivots`,
`rotation`, `donation`, `parity`, `split`, `five`, `one`, `normal`, `open`, `three` or `uniform`.
The methods `parity` and `split` use the boundary count and the split final walk.
The methods `five`, `one`, `normal` and `open` implement sufficient conditions
in the [five-charge and shell proofs](superdock62_five_zh.md). The method `three`
uses the three-row classification, also available as a fallback in `four`.
The `shell` and `gap` methods implement the per-row theorem and the two skipped ranks.
The `cross`, `fold` and `partner` methods
select the fixed split, mixed return and zero partner constructions. Supply every
row including direct leaves. For the six-row methods,
give the first six nonempty rows in A,F,B,C,D,E order. Use `--json` for a
grid-Euler file containing `profiles` and `edges`. Use `--out` to keep the
generated Lean source in a new file. Otherwise `--check` builds a temporary
module and removes only the source it created. The regression script includes
the two external grid-Euler examples when their adjacent workspace package is
present. It also checks missing labels and reflections that keep the vertex
permutation while breaking edge differences on these inputs.
