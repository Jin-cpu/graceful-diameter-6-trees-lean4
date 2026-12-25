import GracefulDiam6.Superdock62Unified
import GracefulDiam6.Superdock62Insert

namespace GracefulDiam6.SD62.MixedWitnesses

def tree : Diam6Tree where
  branchesA := [
    ⟨0, [1,2,4], by decide, by decide⟩,
    ⟨1, [1,3], by decide, by decide⟩,
    ⟨3, [5,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

abbrev core : RootedH3Tree := {tree.toRootedH3Tree with centerLeaves := 0}

/-- A structural proof with mixed star parities and level-two leaves.
    No concrete labeling or checker invocation is used. -/
theorem structural : MixedLayers core := by
  refine ⟨[.aRoot ⟨0, by decide⟩],
    [.aRoot ⟨1, by decide⟩, .aRoot ⟨2, by decide⟩], [1], 2, 4, ?_⟩
  decide +kernel

theorem verified : Hyp tree ∧ Result tree :=
  superdock62 (.mixedLayers (by unfold Hyp; decide +kernel) structural)

def evenTree : Diam6Tree where
  branchesA := [
    ⟨0, [3,1,2], by decide, by decide⟩,
    ⟨1, [2,4], by decide, by decide⟩,
    ⟨3, [6,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem evenStructural : EvenLayers {evenTree.toRootedH3Tree with centerLeaves := 0} := by
  refine ⟨[.aRoot ⟨0, by decide⟩],
    [.aRoot ⟨1, by decide⟩, .aRoot ⟨2, by decide⟩], [3,1], [2], ?_⟩
  decide +kernel

theorem evenVerified : Hyp evenTree ∧ Result evenTree :=
  superdock62 (.evenLayers (by unfold Hyp; decide +kernel) evenStructural)

def pairsTree : Diam6Tree where
  branchesA := [
    ⟨1, [1,2], by decide, by decide⟩,
    ⟨1, [3,4], by decide, by decide⟩,
    ⟨1, [5,6], by decide, by decide⟩,
    ⟨1, [7,8], by decide, by decide⟩,
    ⟨1, [9,10], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

abbrev pairsCore : RootedH3Tree := {pairsTree.toRootedH3Tree with centerLeaves := 0}

def triple (i : Fin pairsCore.branchesA.length) : MixedTriple pairsCore where
  root := .aRoot i
  oddStar := .aL2Star i ⟨0, by revert i; decide +kernel⟩
  evenStar := .aL2Star i ⟨1, by revert i; decide +kernel⟩
  leaf := .aL2Leaf i ⟨0, by revert i; decide +kernel⟩
  slots := by revert i; decide +kernel
  odd_size := by revert i; decide +kernel
  even_size := by revert i; decide +kernel
  leaf_size := rfl

theorem pairsStructural : MixedTriples pairsCore := by
  refine ⟨(List.finRange pairsCore.branchesA.length).map triple, ?_⟩
  decide +kernel

theorem pairsVerified : Hyp pairsTree ∧ Result pairsTree :=
  superdock62 (.mixedTriples (by unfold Hyp; decide +kernel) pairsStructural)

def rowsTree : Diam6Tree where
  branchesA := [
    ⟨1, [1,2], by decide, by decide⟩,
    ⟨3, [3,5,7,4], by decide, by decide⟩,
    ⟨5, [1,3,5,7,9,6], by decide, by decide⟩,
    ⟨1, [11,8], by decide, by decide⟩,
    ⟨7, [13,15,17,10], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

abbrev rowsCore : RootedH3Tree := {rowsTree.toRootedH3Tree with centerLeaves := 0}

def mixedRow (i : Fin rowsCore.branchesA.length) : MixedRow rowsCore where
  root := .aRoot i
  prefixStars := (List.finRange (rowsCore.branchesA[i].stars.length-2)).map
    (fun j => .aL2Star i ⟨j.val, by have := j.isLt; omega⟩)
  oddStar := .aL2Star i ⟨rowsCore.branchesA[i].stars.length-2, by revert i; decide +kernel⟩
  evenStar := .aL2Star i ⟨rowsCore.branchesA[i].stars.length-1, by revert i; decide +kernel⟩
  leaf := .aL2Leaf i ⟨0, by revert i; decide +kernel⟩
  extra := (List.finRange (rowsCore.branchesA[i].p-1)).map
    (fun j => .aL2Leaf i ⟨j.val+1, by have := j.isLt; omega⟩)
  layout := by revert i; decide +kernel
  prefix_even := by revert i; decide +kernel
  prefix_blocks := StarBlocks.of_odds _ (by revert i; decide +kernel)
  odd_size := by revert i; decide +kernel
  even_size := by revert i; decide +kernel
  leaf_size := rfl
  extra_even := by revert i; decide +kernel
  extra_zero := by revert i; decide +kernel

theorem rowsStructural : MixedRows rowsCore := by
  refine ⟨(List.finRange rowsCore.branchesA.length).map mixedRow, ?_⟩
  decide +kernel

theorem rowsVerified : Hyp rowsTree ∧ Result rowsTree :=
  superdock62 (.mixedRows (by unfold Hyp; decide +kernel) rowsStructural)

def countsTree : Diam6Tree where
  branchesA := [
    ⟨1, [2,1], by decide, by decide⟩,
    ⟨3, [2,1,4,6,3,8,10,5], by decide, by decide⟩,
    ⟨5, [2,4,6,8,1,10,12,14,16,18], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem countsStructural : MixedRows {countsTree.toRootedH3Tree with centerLeaves := 0} := by
  apply MixedRows.of_counts
  · decide +kernel
  · unfold MixedRowCounts
    decide +kernel

theorem countsVerified : Hyp countsTree ∧ Result countsTree :=
  superdock62 (.mixedRows (by unfold Hyp; decide +kernel) countsStructural)

/-- Counts (o,e,z) are (1,1,1), (3,3,3), (1,7,1). -/
def residuesTree : Diam6Tree where
  branchesA := [
    ⟨1, [2,1], by decide, by decide⟩,
    ⟨3, [1,2,4,3,6,1], by decide, by decide⟩,
    ⟨1, [2,2,4,1,2,6,8,8], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem residuesVerified : Hyp residuesTree ∧ Result residuesTree := by
  apply superdock62
  apply Covered.phaseRows (by unfold Hyp; decide +kernel)
  apply PhaseRows.of_three_odd <;> decide +kernel

/-- Complete, shallow, both odd residues, positive even counts and zero
    unused leaves all occur in the same input. -/
def phaseTree : Diam6Tree where
  branchesA := [
    ⟨0, [2,1,2], by decide, by decide⟩,
    ⟨3, [1,2,4,2], by decide, by decide⟩,
    ⟨0, [1,3,1], by decide, by decide⟩,
    ⟨2, [6,1,4,3,2,1,4], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨4, [5,1,1], by decide, by decide⟩,
    ⟨1, [1,4], by decide, by decide⟩]
  starsB := [1,3]
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

theorem phaseVerified : Hyp phaseTree ∧ Result phaseTree := by
  apply superdock62
  apply Covered.of_phase_branches (by unfold Hyp; decide +kernel)
  unfold PhaseBranch PhaseCounts OddShallow
  decide +kernel

theorem fourOddStarsVerified : Hyp phaseTree ∧ Result phaseTree := by
  apply superdock62
  apply Covered.of_four_odd_stars (by unfold Hyp; decide +kernel) (by decide +kernel)
  decide +kernel

/-- The local test is only sufficient. An odd row with two odd stars and
    one even star need not pass it. -/
def outsideTree : Diam6Tree where
  branchesA := [
    ⟨0, [1,1,2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨1, [1,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem outsidePhase : Hyp outsideTree ∧
    ¬PhaseRows {outsideTree.toRootedH3Tree with centerLeaves := 0} := by
  unfold Hyp PhaseRows PhaseBranch PhaseCounts OddShallow
  decide +kernel

/-- No even pivots. Two folded rows meet an odd pivot. -/
def foldedTree : Diam6Tree where
  branchesA := [
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨3, [1,3,5,1], by decide, by decide⟩,
    ⟨1, [1,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem foldedVerified : Hyp foldedTree ∧ Result foldedTree := by
  apply superdock62
  apply Covered.of_odd_or_fold (by unfold Hyp; decide +kernel) (by decide +kernel)
  decide +kernel

/-- The early even group is empty. Both even pivots are late. -/
def latePairTree : Diam6Tree where
  branchesA := [
    ⟨0, [1], by decide, by decide⟩,
    ⟨2, [1,3,2], by decide, by decide⟩,
    ⟨3, [2,4], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem latePairVerified : Hyp latePairTree ∧ Result latePairTree := by
  apply superdock62
  apply Covered.crossRows (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

/-- One early and one late even pivot pair across the return boundary. -/
def crossPairTree : Diam6Tree where
  branchesA := [
    ⟨0, [1,1,2], by decide, by decide⟩,
    ⟨1, [1,2], by decide, by decide⟩,
    ⟨3, [3,1,2,4], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨3, [1,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem crossPairVerified : Hyp crossPairTree ∧ Result crossPairTree := by
  apply superdock62
  apply Covered.crossRows (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

/-- The two odd pivots meet between an early pair and the folded row. -/
def splitPairTree : Diam6Tree where
  branchesA := [
    ⟨0, [1,1,2], by decide, by decide⟩,
    ⟨0, [1], by decide, by decide⟩,
    ⟨1, [2,2], by decide, by decide⟩,
    ⟨2, [1,3,5], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem splitPairVerified : Hyp splitPairTree ∧ Result splitPairTree := by
  apply superdock62
  apply Covered.crossRows (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

/-- Only the split A order applies, with counts (2,2,1,0). -/
def splitATree : Diam6Tree where
  branchesA := [
    ⟨0, [1], by decide, by decide⟩,
    ⟨1, [1,2], by decide, by decide⟩,
    ⟨0, [2], by decide, by decide⟩,
    ⟨0, [2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem splitAVerified : Hyp splitATree ∧ Result splitATree := by
  apply superdock62
  apply Covered.crossRows (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

theorem outsideCross : ¬CrossCounts {outsideTree.toRootedH3Tree with centerLeaves := 0} := by
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

/-- Three mixed folds with respectively one, two and three even stars.
    The preceding pivot [1,2,0] switches to the displaced corner. -/
def mixedFoldTree : Diam6Tree where
  branchesA := [
    ⟨1, [1,2], by decide, by decide⟩,
    ⟨2, [1,1,2], by decide, by decide⟩,
    ⟨1, [1,1,2,2], by decide, by decide⟩,
    ⟨2, [1,1,2,2,2], by decide, by decide⟩]
  starsB := [1]
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem mixedFoldVerified : Hyp mixedFoldTree ∧ Result mixedFoldTree := by
  apply superdock62
  apply Covered.of_mixed_fold (by unfold Hyp; decide +kernel) (by decide +kernel)
  decide +kernel

theorem mixedFoldOutsideCross :
    ¬CrossCounts {mixedFoldTree.toRootedH3Tree with centerLeaves := 0} := by
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

/-- Two compulsory even pivots remain after a mixed row is folded. -/
def fixedTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨0, [4], by decide, by decide⟩,
    ⟨2, [1,1,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem fixedVerified : Hyp fixedTree ∧ Result fixedTree := by
  apply superdock62
  apply Covered.of_fixed_pivots (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold JoinTest JoinCounts
  decide +kernel

theorem fixedOutsideCross :
    ¬CrossCounts {fixedTree.toRootedH3Tree with centerLeaves := 0} := by
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

/-- Keeping either both or neither optional B rows leaves an odd total. -/
def partialTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨1, [1,1,2,2], by decide, by decide⟩,
    ⟨1, [1,1,2,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem partialVerified : Hyp partialTree ∧ Result partialTree := by
  apply superdock62
  apply Covered.of_fold_test (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold FoldTest WindowTest FoldWindow
  decide +kernel

theorem partialExtremesFail :
    let S := {partialTree.toRootedH3Tree with centerLeaves := 0}
    ¬CrossCounts S ∧ ¬JoinTest ((Ranks.roots S).filter fixedPivot) := by
  dsimp only
  unfold CrossCounts JoinTest JoinCounts
  decide +kernel

/-- Two mixed returns, two even returns and a one-star turn.
    The other two one-star rows stay in the late pivot group. -/
def turnTree : Diam6Tree where
  branchesA := [
    ⟨1, [1,2], by decide, by decide⟩,
    ⟨0, [3], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨3, [3,5], by decide, by decide⟩,
    ⟨1, [2,4], by decide, by decide⟩,
    ⟨2, [2,4,6], by decide, by decide⟩,
    ⟨2, [2], by decide, by decide⟩,
    ⟨2, [4], by decide, by decide⟩,
    ⟨4, [6], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem turnVerified : Hyp turnTree ∧ Result turnTree := by
  apply superdock62
  apply Covered.of_turn (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold MixedFold.Test JoinTest JoinCounts
  decide +kernel

theorem turnOutside : ¬FoldTest {turnTree.toRootedH3Tree with centerLeaves := 0} := by
  unfold FoldTest WindowTest FoldWindow
  decide +kernel

def tipTree : Diam6Tree where
  branchesA := [
    ⟨3, [1,2,2,2], by decide, by decide⟩,
    ⟨0, [1], by decide, by decide⟩,
    ⟨0, [1,1,2,4,6], by decide, by decide⟩]
  starsB := [1,3]
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem tipVerified : Hyp tipTree ∧ Result tipTree := by
  apply superdock62
  apply Covered.of_terminal (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold Terminal.Test Terminal.Front
  decide +kernel

theorem tipOutside :
    let S := {tipTree.toRootedH3Tree with centerLeaves := 0}
    ¬FoldTest S ∧ ¬MixedFold.Test S := by
  dsimp only
  unfold FoldTest WindowTest FoldWindow MixedFold.Test JoinTest JoinCounts
  decide +kernel

def coreTree : Diam6Tree where
  branchesA := [
    ⟨0, [1,2,4], by decide, by decide⟩,
    ⟨0, [1,1,2], by decide, by decide⟩,
    ⟨0, [1,3,5], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem coreVerified : Hyp coreTree ∧ Result coreTree := by
  apply superdock62
  exact .fourComplete (by unfold Hyp; decide +kernel) rfl rfl (by decide +kernel)

/-- Smallest omission of the old four-leaf constructor in the triple audit. -/
def bridgeTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩]
  starsB := [1]
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem bridgeVerified : Hyp bridgeTree ∧ Result bridgeTree := by
  apply superdock62
  apply Covered.of_bridge (by unfold Hyp; decide +kernel) (by decide +kernel)
  unfold Terminal.Bridge.Test Terminal.Bridge.Compatible Terminal.Front
  decide +kernel

theorem bridgeOutside :
    let S := {bridgeTree.toRootedH3Tree with centerLeaves := 0}
    ¬FoldTest S ∧ ¬MixedFold.Test S ∧ ¬Terminal.Test S := by
  dsimp only
  unfold FoldTest WindowTest FoldWindow MixedFold.Test JoinTest JoinCounts
    Terminal.Test Terminal.Front
  decide +kernel

/-- The former 18-edge gap, via only the new row condition. -/
def shellTree : Diam6Tree where
  branchesA := [
    ⟨2, [2], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩]
  starsB := [1]
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem shellVerified : Hyp shellTree ∧ Result shellTree := by
  apply superdock62
  apply Covered.evenZero (by unfold Hyp; decide +kernel) rfl
  dsimp only
  unfold MixedFold.Shell.Local MixedFold.ReturnRow
  decide +kernel

theorem shellOutside :
    let S := {shellTree.toRootedH3Tree with centerLeaves := 0}
    ¬FoldTest S ∧ ¬MixedFold.Test S ∧ ¬Terminal.Test S ∧ ¬Terminal.Bridge.Test S := by
  dsimp only
  unfold FoldTest WindowTest FoldWindow MixedFold.Test JoinTest JoinCounts
    Terminal.Test Terminal.Bridge.Test Terminal.Bridge.Compatible Terminal.Front
  decide +kernel

/-- One row with four even stars surrounding two single-even rows. -/
def richShellTree : Diam6Tree where
  branchesA := [
    ⟨0, [1,3,7], by decide, by decide⟩,
    ⟨3, [3,5,2,4], by decide, by decide⟩,
    ⟨1, [2,4,4,6], by decide, by decide⟩,
    ⟨2, [2], by decide, by decide⟩,
    ⟨4, [8], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem richShellVerified : Hyp richShellTree ∧ Result richShellTree := by
  apply superdock62
  apply Covered.evenZero (by unfold Hyp; decide +kernel) rfl
  dsimp only
  unfold MixedFold.Shell.Local MixedFold.ReturnRow
  decide +kernel

/-- The last row keeps its only zero. Two positive even hosts meet across rows. -/
def partnerTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨0, [1], by decide, by decide⟩,
    ⟨1, [2,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem partnerVerified : Hyp partnerTree ∧ Result partnerTree := by
  apply superdock62
  apply Covered.partner (by unfold Hyp; decide +kernel) rfl
  unfold Terminal.Bridge.Partner
  decide +kernel

def gapTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem gapVerified : Hyp gapTree ∧ Result gapTree := by
  apply superdock62
  apply Covered.doubleGap (by unfold Hyp; decide +kernel) rfl
  refine ⟨.aRoot ⟨0,by decide⟩, .aRoot ⟨1,by decide⟩, .aRoot ⟨2,by decide⟩,
    .refl _, ?_⟩
  unfold DoubleGap.Fits
  decide +kernel

def balancedTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨2, [2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem balancedVerified : Hyp balancedTree ∧ Result balancedTree := by
  apply superdock62
  apply Covered.evenPivots (by unfold Hyp; decide +kernel) rfl
  unfold LatePivot.Test
  decide +kernel

#print axioms balancedVerified

def donateTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem donateVerified : Hyp donateTree ∧ Result donateTree := by
  apply superdock62
  apply Covered.donation (by unfold Hyp; decide +kernel) rfl
  refine ⟨[], .aRoot ⟨0,by decide⟩, .aRoot ⟨1,by decide⟩, [.aRoot ⟨2,by decide⟩],
    .refl _, ?_⟩
  unfold FoldOdd LatePivot.Late
  decide +kernel

#print axioms donateVerified

def rotateTree : Diam6Tree where
  branchesA := [
    ⟨2, [1], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨2, [2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem rotateVerified : Hyp rotateTree ∧ Result rotateTree := by
  apply superdock62
  apply Covered.of_rotation (by unfold Hyp; decide +kernel) rfl
  unfold LatePivot.RotationTest MixedFold.ReturnRow
  decide +kernel

#print axioms rotateVerified

def stairTree : Diam6Tree where
  branchesA := [
    ⟨0, [2,2,2], by decide, by decide⟩,
    ⟨0, [1], by decide, by decide⟩,
    ⟨2, [1,1,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem stairVerified : Hyp stairTree ∧ Result stairTree := by
  apply superdock62
  apply Covered.partner (by unfold Hyp; decide +kernel) rfl
  unfold Terminal.Bridge.Partner
  decide +kernel

#print axioms stairVerified

/-- An early odd row flips the state. The next row gives its last
    zero to the following positive even pivot. -/
def seamTree : Diam6Tree where
  branchesA := [
    ⟨1, [1,2], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨1, [2,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem seamVerified : Hyp seamTree ∧ Result seamTree := by
  apply superdock62
  apply Covered.seamParity (by unfold Hyp; decide +kernel) rfl
  refine ⟨[⟨.aRoot ⟨0,by decide⟩,1⟩, ⟨.aRoot ⟨1,by decide⟩,1⟩, ⟨.aRoot ⟨2,by decide⟩,1⟩],
    [], [], .refl _, ?_, ?_, ?_, ?_, .inl (by simp)⟩ <;> decide +kernel

def splitOddTree : Diam6Tree where
  branchesA := [
    ⟨0, [2,2,2], by decide, by decide⟩,
    ⟨4, [1,1,1,2,2], by decide, by decide⟩,
    ⟨2, [1,1,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem splitOddVerified : Hyp splitOddTree ∧ Result splitOddTree := by
  apply superdock62
  apply Covered.splitTail (by unfold Hyp; decide +kernel) rfl
  refine ⟨[], .aRoot ⟨0,by decide⟩, .aRoot ⟨1,by decide⟩, .aRoot ⟨2,by decide⟩,
    [], .refl _, by simp, ?_, ?_, ?_, by simp⟩
  · decide +kernel
  · decide +kernel
  · unfold SplitTail.Fits
    decide +kernel

#print axioms splitOddVerified

def splitEvenTree : Diam6Tree where
  branchesA := [
    ⟨0, [2,2,2], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem splitEvenVerified : Hyp splitEvenTree ∧ Result splitEvenTree := by
  apply superdock62
  apply Covered.splitTail (by unfold Hyp; decide +kernel) rfl
  refine ⟨[], .aRoot ⟨0,by decide⟩, .aRoot ⟨1,by decide⟩, .aRoot ⟨2,by decide⟩,
    [], .refl _, by simp, ?_, ?_, ?_, by simp⟩
  · decide +kernel
  · decide +kernel
  · unfold SplitTail.Fits
    decide +kernel

#print axioms splitEvenVerified

def splitShortTree : Diam6Tree where
  branchesA := [
    ⟨0, [2,2,2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem splitShortVerified : Hyp splitShortTree ∧ Result splitShortTree := by
  apply superdock62
  apply Covered.splitTail (by unfold Hyp; decide +kernel) rfl
  refine ⟨[], .aRoot ⟨0,by decide⟩, .aRoot ⟨1,by decide⟩, .aRoot ⟨2,by decide⟩,
    [], .refl _, by simp, ?_, ?_, ?_, by simp⟩
  · decide +kernel
  · decide +kernel
  · unfold SplitTail.Fits
    decide +kernel

#print axioms splitShortVerified

/-- The outer wing returns three odd stars after the inner O,E. -/
def fiveOddTree : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨2, [1,1,1], by decide, by decide⟩,
    ⟨3, [1,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem fiveOddVerified : Hyp fiveOddTree ∧ Result fiveOddTree := by
  apply superdock62
  apply Covered.fiveBridge (by unfold Hyp; decide +kernel) rfl
  refine ⟨[⟨.aRoot ⟨0,by decide⟩,0⟩], [], [], ⟨.aRoot ⟨0,by decide⟩,0⟩,
    .aRoot ⟨1,by decide⟩, .aRoot ⟨2,by decide⟩, [], rfl, .refl _, ?_, ?_, ?_,
    rfl, ?_, by simp⟩
  · decide +kernel
  · decide +kernel
  · simp
  · unfold FiveBridge.Fits FiveBridge.Wide
    decide +kernel

/-- The inner row pays O,E,0,E. The incoming pivot is displaced. -/
def fiveEvenTree : Diam6Tree where
  branchesA := [
    ⟨0, [2,2,2], by decide, by decide⟩,
    ⟨3, [1,2], by decide, by decide⟩,
    ⟨4, [1,2,2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem fiveEvenVerified : Hyp fiveEvenTree ∧ Result fiveEvenTree := by
  apply superdock62
  apply Covered.fiveBridge (by unfold Hyp; decide +kernel) rfl
  refine ⟨[⟨.aRoot ⟨0,by decide⟩,0⟩], [], [], ⟨.aRoot ⟨0,by decide⟩,0⟩,
    .aRoot ⟨1,by decide⟩, .aRoot ⟨2,by decide⟩, [], rfl, .refl _, ?_, ?_, ?_,
    rfl, ?_, by simp⟩
  · decide +kernel
  · decide +kernel
  · simp
  · unfold FiveBridge.Fits FiveBridge.Wide
    decide +kernel

#print axioms fiveOddVerified
#print axioms fiveEvenVerified
#print axioms four_five_bridge

def oneReturnTree : Diam6Tree where
  branchesA := [
    ⟨0, [1,1,2], by decide, by decide⟩,
    ⟨3, [2,2], by decide, by decide⟩,
    ⟨2, [2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem oneReturnVerified : Hyp oneReturnTree ∧ Result oneReturnTree := by
  apply superdock62
  apply Covered.of_one_return (by unfold Hyp; decide +kernel) rfl
  unfold LatePivot.OneReturn
  refine ⟨?_,.aRoot ⟨2,by decide⟩,?_,?_,.inl ?_,.inl ?_⟩ <;>
    first | decide +kernel | unfold MixedFold.ReturnRow; decide +kernel

#print axioms oneReturnVerified

def normalTree : Diam6Tree where
  branchesA := [
    ⟨1, [1,2,2,2], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩,
    ⟨2, [2], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem normalVerified : Hyp normalTree ∧ Result normalTree := by
  apply superdock62
  apply Covered.normalShell (by unfold Hyp; decide +kernel) rfl
  refine ⟨[.aRoot ⟨0,by decide⟩],.aRoot ⟨1,by decide⟩,[.aRoot ⟨2,by decide⟩],
    [], [], .refl _, ?_, ?_, ?_, ?_⟩
  · unfold NormalShell.Clear
    decide +kernel
  · unfold MixedFold.ReturnRow
    decide +kernel
  · decide +kernel
  · refine ⟨?_,True.intro,by simp,.inl rfl,by simp⟩
    unfold MixedFold.ReturnRow
    decide +kernel

#print axioms normalVerified
#print axioms four_normal_shell

def openShellTree : Diam6Tree where
  branchesA := [
    ⟨0, [2,2,2], by decide, by decide⟩,
    ⟨3, [1,2], by decide, by decide⟩,
    ⟨1, [1,1], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem openShellVerified : Hyp openShellTree ∧ Result openShellTree := by
  apply superdock62
  apply Covered.openShell (by unfold Hyp; decide +kernel) rfl
  refine ⟨[],.aRoot ⟨0,by decide⟩,.aRoot ⟨1,by decide⟩,[.aRoot ⟨2,by decide⟩],
    [], [], .refl _, by simp, ?_, ?_⟩
  · unfold OpenShell.Fits
    decide +kernel
  · refine ⟨?_,True.intro,by simp,.inl rfl,by simp⟩
    unfold MixedFold.ReturnRow
    decide +kernel

#print axioms openShellVerified
#print axioms four_open_shell
#print axioms four_split_tail
#print axioms four_seam_parity
#print axioms seamVerified
#print axioms four_even_pivots
#print axioms four_donation
#print axioms four_rotation
#print axioms four_double_gap
#print axioms gapVerified

def wideTree : Diam6Tree where
  branchesA := [
    ⟨0, [1,2,3], by decide, by decide⟩,
    ⟨1, [4,5], by decide, by decide⟩,
    ⟨2, [3], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by decide

theorem wideVerified : Hyp wideTree ∧ Result wideTree := by
  apply superdock62
  apply Covered.wideGap (by unfold Hyp; decide +kernel) rfl
  refine ⟨.aRoot ⟨0,by decide⟩, .aRoot ⟨1,by decide⟩, .aRoot ⟨2,by decide⟩,
    .refl _, ?_⟩
  unfold DoubleGap.Wide
  decide +kernel

#print axioms four_wide_gap
#print axioms wideVerified
#print axioms four_partner
#print axioms partnerVerified
#print axioms four_even_zero
#print axioms four_shell
#print axioms shellVerified
#print axioms shellOutside
#print axioms richShellVerified
#print axioms bridgeVerified
#print axioms bridgeOutside
#print axioms Covered.of_bridge
#print axioms four_bridge
#print axioms coreVerified
#print axioms tipVerified
#print axioms tipOutside
#print axioms Covered.of_terminal
#print axioms four_terminal
#print axioms four_complete
#print axioms turnVerified
#print axioms turnOutside
#print axioms Covered.of_turn
#print axioms mixed_turn
#print axioms partialVerified
#print axioms partialExtremesFail
#print axioms Covered.of_fold_test
#print axioms foldWindow_iff
#print axioms mixedFoldVerified
#print axioms mixedFoldOutsideCross
#print axioms fixedVerified
#print axioms fixedOutsideCross
#print axioms mixed_fold
#print axioms Covered.of_mixed_fold
#print axioms Covered.of_fixed_pivots
#print axioms foldedVerified
#print axioms latePairVerified
#print axioms crossPairVerified
#print axioms splitPairVerified
#print axioms splitAVerified
#print axioms joinCounts_iff
#print axioms CrossRow.schedule_iff
#print axioms CrossRow.Ready.counts
#print axioms outsideCross
#print axioms residuesVerified
#print axioms phaseVerified
#print axioms fourOddStarsVerified
#print axioms outsidePhase
#print axioms PhaseRows.of_hyp
#print axioms Covered.of_phase_branches
#print axioms structural
#print axioms verified
#print axioms evenVerified
#print axioms pairsVerified
#print axioms rowsVerified
#print axioms countsVerified
#print axioms Insert.insert_sound
#print axioms Ranks.Chain.even_pair_odds
#print axioms Ranks.realize_ordered
#print axioms Ranks.mixed_layers_zero
#print axioms MixedTriple.zero
#print axioms MixedRow.zero

/-- Concrete `r = 0` `HasZero` tree with an even shallow branch `starsB = [4]` and
    even level-2 leaves `b.p ∈ {2, 4}` on two deep branches, solved by `SD62GapLift.arch_zeros`. -/
def gapLiftArchR0Tree : Diam6Tree where
  branchesA := [
    ⟨0, [1, 3], by decide, by decide⟩,
    ⟨2, [5, 7], by decide, by decide⟩,
    ⟨4, [2, 4], by decide, by decide⟩,
    ⟨0, [6], by decide, by decide⟩]
  starsB := [4]
  starsB_pos := by decide
  centerLeaves := 0
  m_ge_two := by decide

theorem gapLiftArchR0Verified :
    Hyp gapLiftArchR0Tree ∧ HasZero gapLiftArchR0Tree ∧ Result gapLiftArchR0Tree := by
  have h : Hyp gapLiftArchR0Tree := by unfold Hyp; decide +kernel
  have hz : HasZero gapLiftArchR0Tree :=
    ⟨[0, 0, 0, 0], by decide +kernel, by decide +kernel⟩
  have hw : Flex.GapLift.Witness gapLiftArchR0Tree.toRootedH3Tree :=
    .arch (a := 0) (b := 0) (h := 0) (w := 6) (s := 2) (z₁ := 1) (z₂ := 2)
      (xs := [1, 3]) (ys := [5, 7]) (es := [2, 4])
      rfl rfl rfl
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact ⟨by omega, by omega⟩)
      ⟨by omega, by omega⟩ (by omega)
      (List.Perm.refl _)
  have res := superdock62 (.gapLift h hw)
  exact ⟨res.1, hz, res.2⟩

/-- Concrete `r = 3`, `q = 2` (center degree `D = 11`) `HasZero` tree with even level-2 leaves
    across 5 branches simultaneously, solved by `SD62GapLift.relayEO_zeros_r3`. -/
def gapLiftRelayR3Tree : Diam6Tree where
  branchesA := [
    ⟨2, [10, 2], by decide, by decide⟩,
    ⟨4, [1], by decide, by decide⟩,
    ⟨2, [3], by decide, by decide⟩,
    ⟨0, [5], by decide, by decide⟩,
    ⟨4, [3], by decide, by decide⟩,
    ⟨2, [5], by decide, by decide⟩,
    ⟨0, [7], by decide, by decide⟩,
    ⟨0, [9], by decide, by decide⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 3
  m_ge_two := by decide

theorem gapLiftRelayR3Verified :
    Hyp gapLiftRelayR3Tree ∧ HasZero gapLiftRelayR3Tree ∧ Result gapLiftRelayR3Tree := by
  have h : Hyp gapLiftRelayR3Tree := by unfold Hyp; decide +kernel
  have hz : HasZero gapLiftRelayR3Tree :=
    ⟨[10, 2, 0, 0], by decide +kernel, by decide +kernel⟩
  have hw : Flex.GapLift.Witness gapLiftRelayR3Tree.toRootedH3Tree :=
    .relay (a := 0) (q := 2) (u := 10) (w := 1) (s := 3) (t := 5) (z₀ := 1) (zw := 2) (zs := 1)
      (xs := [2]) (bl := [(3, 2), (5, 1)]) (bh := [7, 9])
      rfl rfl rfl ⟨by omega, by omega⟩ (by omega)
      (by intro x hx; simp at hx; subst hx; exact ⟨by omega, by omega⟩)
      rfl rfl rfl
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
      (List.Perm.refl _)
  have res := superdock62 (.gapLift h hw)
  exact ⟨res.1, hz, res.2⟩

#print axioms gapLiftArchR0Verified
#print axioms gapLiftRelayR3Verified
#print axioms positive
#print axioms positive_extra_leaves
#print axioms Flex.GapLift.arch_zeros
#print axioms Flex.GapLift.duoEO_zeros
#print axioms Flex.GapLift.relayEO_zeros_r3

end GracefulDiam6.SD62.MixedWitnesses
