import GracefulDiam6.PairedFamily
import GracefulDiam6.OpenCut
import GracefulDiam6.EndpointLift
import GracefulDiam6.ThreePairs
import GracefulDiam6.SkipTape
import GracefulDiam6.Superdock62

open GracefulDiam6 GracefulDiam6.ThreePairs

-- Three pairs of unit stars. The edge count includes all three center edges.
private def unitPairs : Params := ⟨0,0,0,0,0,0,0⟩
example : unitPairs.T.numEdges = 15 := by decide
example : HasDiameter6 unitPairs.T.toGraph ∧ HasGracefulLabeling 15 unitPairs.T.toGraph :=
  ⟨unitPairs.tree.hasDiameter6, unitPairs.three_pairs_graceful⟩

private def variedPairs : Params := ⟨0,0,2,1,4,5,6⟩
example : variedPairs.T.numEdges = 45 := by decide
example : HasDiameter6 variedPairs.T.toGraph ∧ HasGracefulLabeling 45 variedPairs.T.toGraph :=
  ⟨variedPairs.tree.hasDiameter6, variedPairs.three_pairs_graceful⟩

-- Both unrestricted star counts even. The first branch has seven sibling leaves.
private def mixedPairs : Params := ⟨7,1,0,2,1,3,7⟩
example : HasDiameter6 mixedPairs.T.toGraph ∧
    HasGracefulLabeling mixedPairs.T.numEdges mixedPairs.T.toGraph :=
  ⟨mixedPairs.tree.hasDiameter6, mixedPairs.three_pairs_graceful⟩

#print axioms GracefulDiam6.IntervalCover.graceful
#print axioms GracefulDiam6.IntervalCover.shrink
#print axioms GracefulDiam6.ThreePairs.Params.three_pairs_graceful
#print axioms GracefulDiam6.EndpointLift.attach_star_at_endpoint
#print axioms GracefulDiam6.OpenCut.graceful_of_open_cut

private def mixedRows : PairedFamily.Params :=
  ⟨5,1,3,0,by decide,by decide,by decide⟩

example : mixedRows.T.numEdges = 46 := by decide
example : HasDiameter6 mixedRows.T.toGraph ∧
    HasGracefulLabeling 46 mixedRows.T.toGraph :=
  mixedRows.diameter_and_graceful

#print axioms GracefulDiam6.PairedFamily.Params.diameter_and_graceful

-- Non-vacuity witness for SkipTape pure-odd zero-skip bridge at m = 3 (k = 12) and Stage-1 handovers
example : GracefulDiam6.SkipTape.halfSpanCharge 1 (GracefulDiam6.SkipTape.extPureOdd 3) = 5 ∧
    GracefulDiam6.SkipTape.halfSpanCharge 12 (GracefulDiam6.SkipTape.extPureOdd 3) = 5 :=
  ⟨(GracefulDiam6.SkipTape.pureOddBridge_endpoints 3).1,
   (GracefulDiam6.SkipTape.pureOddBridge_endpoints 3).2.2.2⟩

#print axioms GracefulDiam6.SkipTape.zero_turn_covers
#print axioms GracefulDiam6.SkipTape.tape_revisit_half_span
#print axioms GracefulDiam6.SkipTape.pureOddBridge_endpoints
#print axioms GracefulDiam6.SkipTape.pureOddBridge_skipped_zeros
#print axioms GracefulDiam6.SkipTape.five_even_opening_state
#print axioms GracefulDiam6.SkipTape.even_M_K4_handover_state

-- Non-vacuity concrete Diam6Tree witnesses for Theorem T_6^{(4t, 2)} and Full Superdock Conjecture 6.2
private def mkCompleteBranch (s : List Nat) (hne : s ≠ [] := by decide)
    (hpos : ∀ x ∈ s, x ≥ 1 := by decide) : BranchA :=
  ⟨0, s, hne, hpos⟩

private def witnessT6_4t_2 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [1, 2], mkCompleteBranch [2, 4],
    mkCompleteBranch [1, 3], mkCompleteBranch [2, 1],
    mkCompleteBranch [3, 5], mkCompleteBranch [4, 2],
    mkCompleteBranch [1, 1], mkCompleteBranch [2, 6],
    mkCompleteBranch [1, 2, 3], mkCompleteBranch [2],
    mkCompleteBranch [1, 4, 5, 2, 3]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 3
  m_ge_two := by decide

example : HasDiameter6 witnessT6_4t_2.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful witnessT6_4t_2.toRootedH3Tree.numEdges
      witnessT6_4t_2.toRootedH3Tree.toGraph .center :=
  theorem_T6_4t_2_zeroCentered witnessT6_4t_2 2 (by decide) rfl
    (by decide) (by decide) (by decide) (by decide)

-- Concrete 70th-base-state / 330th-profile witnesses (P_40, P_40, P_02, P_04) at both r = 0 and r = 2
private def witnessSuperdock62_330 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [1, 3, 5, 7, 1, 3],
    mkCompleteBranch [1, 1, 3, 5],
    mkCompleteBranch [2, 4, 6, 8, 2, 4],
    mkCompleteBranch [2, 2, 4, 6],
    mkCompleteBranch [2, 1, 3],
    mkCompleteBranch [4, 1, 5],
    mkCompleteBranch [1, 3, 5]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 2
  m_ge_two := by decide

example : HasDiameter6 witnessSuperdock62_330.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful witnessSuperdock62_330.toRootedH3Tree.numEdges
      witnessSuperdock62_330.toRootedH3Tree.toGraph .center :=
  superdock_conjecture_6_2_zeroCentered witnessSuperdock62_330 rfl
    (by decide) (by decide) (by decide)

private def witnessSuperdock62_330_r2 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [1, 3, 5, 7, 1, 3],
    mkCompleteBranch [1, 1, 3, 5],
    mkCompleteBranch [2, 4, 6, 8, 2, 4],
    mkCompleteBranch [2, 2, 4, 6],
    mkCompleteBranch [2, 4, 1]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 1
  m_ge_two := by decide

example : HasDiameter6 witnessSuperdock62_330_r2.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful witnessSuperdock62_330_r2.toRootedH3Tree.numEdges
      witnessSuperdock62_330_r2.toRootedH3Tree.toGraph .center :=
  superdock_conjecture_6_2_zeroCentered witnessSuperdock62_330_r2 rfl
    (by decide) (by decide) (by decide)

-- Concrete mixed pumped 4-even-branch witness (lengths 6, 8, 4, 6; P_13, P_11, P_22, P_24) at odd r = 3
private def witnessSuperdock62_mixed : Diam6Tree where
  branchesA := [
    mkCompleteBranch [1, 2, 3, 4, 5, 6],
    mkCompleteBranch [1, 2, 4, 6, 8, 2, 3, 5],
    mkCompleteBranch [1, 3, 2, 4],
    mkCompleteBranch [2, 4, 6, 8, 1, 3],
    mkCompleteBranch [2, 4, 6]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

example : HasDiameter6 witnessSuperdock62_mixed.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful witnessSuperdock62_mixed.toRootedH3Tree.numEdges
      witnessSuperdock62_mixed.toRootedH3Tree.toGraph .center :=
  superdock_conjecture_6_2_zeroCentered witnessSuperdock62_mixed rfl
    (by decide) (by decide) (by decide)

#print axioms GracefulDiam6.theorem_T6_4t_2_zeroCentered
#print axioms GracefulDiam6.superdock_conjecture_6_2_zeroCentered
