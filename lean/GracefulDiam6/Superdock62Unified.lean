import GracefulDiam6.Superdock62Ext
import GracefulDiam6.Superdock62Uniform
import GracefulDiam6.Superdock62TwoDeep
import GracefulDiam6.Superdock62Check
import GracefulDiam6.Superdock62Mixed
import GracefulDiam6.Superdock62Pairs
import GracefulDiam6.Superdock62MixedRows
import GracefulDiam6.Superdock62PhaseRows
import GracefulDiam6.Superdock62Terminal
import GracefulDiam6.Superdock62Shell
import GracefulDiam6.Superdock62DoubleGap
import GracefulDiam6.Superdock62TerminalCaps
import GracefulDiam6.Superdock62DoubleGapExt
import GracefulDiam6.Superdock62Stage1D
import GracefulDiam6.Superdock62LatePivot
import GracefulDiam6.Superdock62SeamParity
import GracefulDiam6.Superdock62SplitTail
import GracefulDiam6.Superdock62FiveBridge
import GracefulDiam6.Superdock62NormalShell
import GracefulDiam6.Superdock62OpenShell
import GracefulDiam6.Superdock62Hook
import GracefulDiam6.Superdock62MixedReturn
import GracefulDiam6.Superdock62Shifted
import GracefulDiam6.Superdock62MixedSquare
import GracefulDiam6.Superdock62QuadCut
import GracefulDiam6.Superdock62QuadR4
import GracefulDiam6.OddDegreeEven
import GracefulDiam6.Superdock62One
import GracefulDiam6.Superdock62Two
import GracefulDiam6.Superdock62Four
import GracefulDiam6.Superdock62Three
import GracefulDiam6.SD62GapLift

/-! Unified entry point for the proved cases of Superdock 6.2.
    The hypothesis counts every neighbor of the center, including direct leaves. -/
namespace GracefulDiam6.SD62

/-- Reduce the literal four-even-row condition to the earlier complete-tree theorem. -/
theorem complete (T : Diam6Tree) (h : Hyp T)
    (hc : T.centerLeaves = 0) (hb : T.starsB = [])
    (hp : ∀ b ∈ T.branchesA, b.p = 0) : Result T := by
  have hf : (T.branchesA.filter fun b => b.numL2 % 2 == 0) =
      (T.branchesA.filter fun b => decide (b.stars.length % 2 = 0)) := by
    apply List.filter_congr
    intro b hm
    apply Bool.eq_iff_iff.mpr
    simp [BranchA.numL2, hp b hm]
  apply superdock_conjecture_6_2_zeroCentered T hb hp
  · simpa [degree, hc, hb] using h.1
  · simpa only [evenRows, hf, hb, hc, List.filter_nil, List.length_nil, Nat.add_zero] using h.2

/-- A structural proof or a verified witness for the given input tree. -/
inductive Covered : Diam6Tree → Prop where
  | complete {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 0)
      (hb : T.starsB = []) (hp : ∀ b ∈ T.branchesA, b.p = 0) : Covered T
  | uniform {T : Diam6Tree} {bit : Nat} (h : Hyp T) (hc : T.centerLeaves = 4)
      (hp : UniformStars T.toRootedH3Tree bit) : Covered T
  | nonempty {T : Diam6Tree} {bit : Nat} (h : Hyp T) (hc : T.centerLeaves = 0)
      (hz : ∀ b ∈ T.branchesA, b.numL2 % 2 = 0 → b.p % 2 = 0)
      (mode : (∀ z ∈ T.starsB, z % 2 = 1) ∨
        (∀ b ∈ T.branchesA, b.numL2 % 2 = 0 → 0 < b.p))
      (hp : UniformStars T.toRootedH3Tree bit) : Covered T
  | oddOdd {T : Diam6Tree} {bit : Nat} (h : Hyp T) (hc : T.centerLeaves = 0)
      (hb : ∀ v ∈ T.starsB, v % 2 = 1)
      (hz : ∀ b ∈ T.branchesA, b.numL2 % 2 = 0 → b.p % 2 = 1)
      (large : ∃ b ∈ T.branchesA, b.numL2 % 2 = 0 ∧ 4 ≤ b.numL2)
      (hp : UniformStars T.toRootedH3Tree bit) : Covered T
  | pinned (p : TwoDeep) : Covered (p.tree 3)
  | quadCutR2 (zeros odd₁ odd₂ even₁ even₂ : Nat) :
      Covered (QuadCut.obstruction zeros odd₁ odd₂ even₁ even₂)
  | quadCutR4 (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
      (o₁ o₂ z₁ z₂ : Nat) :
      Covered (QuadR4.family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 4)
  | shifted {T : Diam6Tree} (h : Hyp T) (plan : Shifted.Plan T.toRootedH3Tree) : Covered T
  | mixedSquare {T : Diam6Tree} (h : Hyp T) (plan : MixedSquare.Plan T.toRootedH3Tree) : Covered T
  | mixedLayers {T : Diam6Tree} (h : Hyp T)
      (p : MixedLayers {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | evenLayers {T : Diam6Tree} (h : Hyp T)
      (p : EvenLayers {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | normalLayers {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (test : NormalLayers {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | mixedTriples {T : Diam6Tree} (h : Hyp T)
      (p : MixedTriples {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | mixedRows {T : Diam6Tree} (h : Hyp T)
      (p : MixedRows {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | phaseRows {T : Diam6Tree} (h : Hyp T)
      (p : PhaseRows {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | crossRows {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (test : CrossCounts {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | mixedFold {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (test : MixedFoldCounts {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | mixedReturn {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (test : MixedReturn.Test {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | turn {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : MixedFold.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | onePositive {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 1)
      (hs : T.starsB = []) (hz : ∀ b ∈ T.branchesA, b.p = 0) : Covered T
  | oneComplete {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 1)
      (hs : T.starsB = []) (hz : ∀ b ∈ T.branchesA, b.p = 0) (size : 6 ≤ T.branchesA.length) : Covered T
  | twoPositive {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 2)
      (hs : T.starsB = []) (hz : ∀ b ∈ T.branchesA, b.p = 0) : Covered T
  | twoComplete {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 2)
      (hs : T.starsB = []) (hz : ∀ b ∈ T.branchesA, b.p = 0) (size : 5 ≤ T.branchesA.length) : Covered T
  | threePositive {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 3)
      (hs : T.starsB = []) (hz : ∀ b ∈ T.branchesA, b.p = 0) : Covered T
  | threeShort {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 3)
      (hs : T.starsB = []) (hz : ∀ b ∈ T.branchesA, b.p = 0) (size : T.branchesA.length = 2) : Covered T
  | fourComplete {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (hs : T.starsB = []) (hz : ∀ b ∈ T.branchesA, b.p = 0) : Covered T
  | terminal {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : Terminal.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | bridge {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : Terminal.Bridge.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | openShell {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : OpenShell.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | normalShell {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : NormalShell.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | fiveBridge {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : FiveBridge.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | splitTail {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : SplitTail.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | seamParity {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : SeamParity.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | evenPivots {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : LatePivot.Test {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | rotation {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : LatePivot.Rotation {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | donation {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : LatePivot.Donation {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | partner {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (test : Terminal.Bridge.Partner {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | doubleGap {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : DoubleGap.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | wideGap {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : DoubleGap.WidePlan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | doubleGapExt {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : DoubleGapExt.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | doubleGapExtRem3 {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : DoubleGapExt.PlanRem3 {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | doubleGapExtAll {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : DoubleGapExt.PlanAll {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | stage1D {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : Stage1D.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | shell {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (plan : MixedFold.Shell.Plan {T.toRootedH3Tree with centerLeaves := 0}) : Covered T
  | evenZero {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
      (rows : let S := {T.toRootedH3Tree with centerLeaves := 0}
              ∀ x ∈ Ranks.roots S, MixedFold.Shell.Local x) : Covered T
  | gapLift {T : Diam6Tree} (h : Hyp T)
      (w : Flex.GapLift.Witness T.toRootedH3Tree) : Covered T
  | checked {T : Diam6Tree} (e : Labels) (ok : check62 T e = true) : Covered T

/-- For this family the original hypothesis and per-branch tests suffice.
    No ordering, center-leaf count or concrete labels are required. -/
theorem Covered.of_phase_branches {T : Diam6Tree} (h : Hyp T)
    (rows : ∀ x ∈ Ranks.roots {T.toRootedH3Tree with centerLeaves := 0}, PhaseBranch x) :
    Covered T :=
  .phaseRows h (PhaseRows.of_hyp h rows).2

theorem Covered.of_normal_layers {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : NormalLayers {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .normalLayers h hc test

theorem Covered.of_mixed_return {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : MixedReturn.Test {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .mixedReturn h hc test

/-- There is no restriction on the number or sizes of the folded rows. -/
theorem Covered.of_odd_or_fold {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (rows : ∀ x ∈ Ranks.roots {T.toRootedH3Tree with centerLeaves := 0},
      (oddChildren x).length % 2 = 1 ∨ evenChildren x = []) : Covered T :=
  .crossRows h hc (CrossCounts.of_odd_or_fold rows)

/-- A final row with spare zeros may accept an unmatched even pivot. -/
theorem Covered.of_bridge {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : Terminal.Bridge.Test {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .bridge h hc (Terminal.Bridge.of_test test)

/-- Absorb any number of zeros into distinct positive even stars.
    There may be a final deep row with an unrestricted number of zeros. -/
theorem Covered.of_terminal {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : Terminal.Test {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .terminal h hc (Terminal.of_test test)

/-- Count-only entry for the two possible orders of the outer rows. -/
theorem Covered.of_rotation {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : LatePivot.RotationTest {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .rotation h hc (LatePivot.Rotation.of_test (four_odd_lengths T h hc) test)

/-- Move one pivot to the turn, even when the weak and rich rows
    would otherwise be two separate odd groups. -/
theorem Covered.of_one_return {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : LatePivot.OneReturn {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .turn h hc (LatePivot.oneReturn_plan (four_odd_lengths T h hc) test)

/-- Pure even rows with spare zeros can now enter the closed return. -/
theorem Covered.of_turn {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : MixedFold.Test {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .turn h hc (MixedFold.of_test (four_odd_lengths T h hc) test)

/-- Decide whether to keep an optional pivot in either group by parity. -/
theorem Covered.of_fold_test {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : FoldTest {T.toRootedH3Tree with centerLeaves := 0}) : Covered T :=
  .mixedFold h hc (MixedFoldCounts.of_window (four_odd_lengths T h hc) test)

/-- Remove all eligible rows before testing the remaining pivots. -/
theorem Covered.of_fixed_pivots {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (test : JoinTest ((Ranks.roots {T.toRootedH3Tree with centerLeaves := 0}).filter fixedPivot)) :
    Covered T :=
  .mixedFold h hc (MixedFoldCounts.of_test (four_odd_lengths T h hc) test)

/-- An even number of odd stars is allowed with any number of even stars
    whenever there are two odd crossings and a spare zero. -/
theorem Covered.of_mixed_fold {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (rows : ∀ x ∈ Ranks.roots {T.toRootedH3Tree with centerLeaves := 0},
      (oddChildren x).length % 2 = 1 ∨ evenChildren x = [] ∨
        (0 < (oddChildren x).length ∧ 0 < (leafChildren x).length)) : Covered T :=
  .mixedFold h hc (MixedFoldCounts.of_local (four_odd_lengths T h hc) rows)

/-- With four direct leaves, it suffices that each deep row has an odd
    number of odd stars. No parity or positivity test on the even stars
    or number of level-two leaves is needed. -/
theorem Covered.of_four_odd_stars {T : Diam6Tree} (h : Hyp T) (hc : T.centerLeaves = 4)
    (localRows : ∀ x ∈ Ranks.roots {T.toRootedH3Tree with centerLeaves := 0},
      (oddChildren x).length % 2 = 1 ∨ ∀ y ∈ Ranks.children x, (Ranks.third y).length = 0) :
    Covered T := by
  apply Covered.of_odd_or_fold h hc
  intro x hx
  rcases localRows x hx with ho | hs
  · exact .inl ho
  · right
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    have pos := ((partition_children x).2.2.1 y hy).1
    rw [hs y (List.mem_filter.mp (List.mem_filter.mp hy).1).1] at pos
    omega

theorem superdock62 {T : Diam6Tree} (proof : Covered T) : Hyp T ∧ Result T := by
  cases proof with
  | complete h hc hb hp => exact ⟨h, complete _ h hc hb hp⟩
  | uniform h hc hp => exact ⟨h, four_uniform _ h hc hp⟩
  | nonempty h hc hz mode hp => exact ⟨h, four_nonempty_uniform _ h hc hz mode hp⟩
  | oddOdd h hc hb hz large hp => exact ⟨h, four_odd_odd _ h hc hb hz large hp⟩
  | pinned p => exact p.superdock
  | quadCutR2 zeros odd₁ odd₂ even₁ even₂ =>
      exact quadCut_r2_obstruction_family zeros odd₁ odd₂ even₁ even₂
  | quadCutR4 m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ =>
      exact QuadR4.unbounded_family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂
  | shifted h plan => exact ⟨h, Shifted.sound _ h plan⟩
  | mixedSquare h plan => exact ⟨h, MixedSquare.sound _ h plan⟩
  | mixedLayers h p => exact ⟨h, mixed_layers _ p⟩
  | evenLayers h p => exact ⟨h, even_layers _ p⟩
  | normalLayers h hc test => exact ⟨h, four_normal_layers _ h hc test⟩
  | mixedTriples h p => exact ⟨h, mixed_triples _ p⟩
  | mixedRows h p => exact ⟨h, mixed_rows _ p⟩
  | phaseRows h p => exact ⟨h, phase_rows _ p⟩
  | crossRows h hc test => exact ⟨h, cross_counts _ h hc test⟩
  | mixedFold h hc test => exact ⟨h, mixed_fold _ h hc test⟩
  | mixedReturn h hc test => exact ⟨h, four_mixed_return _ h hc test⟩
  | turn h hc plan => exact ⟨h, mixed_turn _ h hc plan⟩
  | onePositive h hc hs hz => exact ⟨h,one_leaf _ h hc hs hz⟩
  | oneComplete h hc hs hz size => exact ⟨h,sd62_one_leaf _ h hc hs hz size⟩
  | twoPositive h hc hs hz => exact ⟨h,two_leaves _ h hc hs hz⟩
  | twoComplete h hc hs hz size => exact ⟨h,TwoLane.OddDegree.sd62_two_leaves _ h hc hs hz size⟩
  | threePositive h hc hs hz => exact ⟨h,three_leaves _ h hc hs hz⟩
  | threeShort h hc hs hz size => exact ⟨h,three_short h hc hs hz size⟩
  | fourComplete h hc hs hz => exact ⟨h, four_complete _ h hc hs hz⟩
  | terminal h hc test => exact ⟨h, four_terminal _ h hc test⟩
  | bridge h hc test => exact ⟨h, four_bridge _ h hc test⟩
  | openShell h hc test => exact ⟨h, four_open_shell _ h hc test⟩
  | normalShell h hc test => exact ⟨h, four_normal_shell _ h hc test⟩
  | fiveBridge h hc test => exact ⟨h, four_five_bridge _ h hc test⟩
  | splitTail h hc test => exact ⟨h, four_split_tail _ h hc test⟩
  | seamParity h hc test => exact ⟨h, four_seam_parity _ h hc test⟩
  | evenPivots h hc test => exact ⟨h, four_even_pivots _ h hc test⟩
  | rotation h hc plan => exact ⟨h, four_rotation _ h hc plan⟩
  | donation h hc plan => exact ⟨h, four_donation _ h hc plan⟩
  | partner h hc test => exact ⟨h, four_partner _ h hc test⟩
  | doubleGap h hc plan => exact ⟨h, four_double_gap _ h hc plan⟩
  | wideGap h hc plan => exact ⟨h, four_wide_gap _ h hc plan⟩
  | doubleGapExt h hc plan => exact ⟨h, four_double_gap_ext _ h hc plan⟩
  | doubleGapExtRem3 h hc plan => exact ⟨h, four_double_gap_ext_rem3 _ h hc plan⟩
  | doubleGapExtAll h hc plan => exact ⟨h, four_double_gap_ext_all _ h hc plan⟩
  | stage1D h hc plan => exact ⟨h, four_stage1d _ h hc plan⟩
  | shell h hc plan => exact ⟨h, four_shell _ h hc plan⟩
  | evenZero h hc rows => exact ⟨h, four_even_zero _ h hc rows⟩
  | gapLift h w => exact ⟨h, T.hasDiameter6, w.zero⟩
  | checked _ ok => exact check62_sound ok

/-- All nonempty rows positive. An empty row is allowed and counts as
one of the four even-length rows in Hyp. -/
theorem Covered.positive {T : Diam6Tree} (h : Hyp T) (hb : T.starsB = [])
    (hp : ∀ b ∈ T.branchesA, b.p = 0) : Covered T := by
  have l := (Partition.part_iff.mpr (show Hyp T ∧ T.centerLeaves = T.centerLeaves from
    ⟨h,rfl⟩)).bounds.1
  have cases : T.centerLeaves = 0 ∨ T.centerLeaves = 1 ∨ T.centerLeaves = 2 ∨
      T.centerLeaves = 3 ∨ T.centerLeaves = 4 := by omega
  rcases cases with k|k|k|k|k
  · exact .complete h k hb hp
  · exact .onePositive h k hb hp
  · exact .twoPositive h k hb hp
  · exact .threePositive h k hb hp
  · exact .fourComplete h k hb hp

theorem positive (T : Diam6Tree) (h : Hyp T) (hb : T.starsB = [])
    (hp : ∀ b ∈ T.branchesA, b.p = 0) : Result T :=
  (superdock62 (.positive h hb hp)).2

/-- All-positive trees with `4 - r` even deep branches and at least `r` direct leaves
    (for any `0 ≤ r ≤ 4`), even when extra direct leaves exceed the four-even-row count. -/
theorem positive_extra_leaves (D : Diam6Tree) {r : Nat}
    (hc : r ≤ D.centerLeaves) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (count : (TwoLane.OddDegree.evenPart D).length + r = 4) (par : (D.branchesA.length + r) % 2 = 1) :
    Result D :=
  restore_positive hc hb hp count par (fun h => positive _ h hb hp)

def HasZero (T : Diam6Tree) :=
  ∃ r ∈ Partition.nonemptyRows T.toRootedH3Tree, 0 ∈ r

/-- A solution for all profiles with at least one level-two leaf would
now solve the literal problem. -/
theorem target_iff_zero :
    (∀ T : Diam6Tree, Hyp T → Result T) ↔
    (∀ T : Diam6Tree, Hyp T → HasZero T → Result T) := by
  constructor
  · exact fun f T h _ => f T h
  · intro f T h
    by_cases z : HasZero T
    · exact f T h z
    have p : ∀ r ∈ Partition.nonemptyRows T.toRootedH3Tree, TwoLane.OddDegree.Positive r := by
      intro r m x u
      exact Nat.pos_of_ne_zero (fun eq => z ⟨r,m,eq ▸ u⟩)
    obtain ⟨a,b⟩ := Partition.positive_iff.mp p
    exact positive T h a b

end GracefulDiam6.SD62
