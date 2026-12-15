import GracefulDiam6.PairedFamily
import GracefulDiam6.OpenCut
import GracefulDiam6.EndpointLift
import GracefulDiam6.ThreePairs
import GracefulDiam6.SkipTape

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
