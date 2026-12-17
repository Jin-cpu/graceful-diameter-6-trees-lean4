import GracefulDiam6.PairedFamily
import GracefulDiam6.OpenCut
import GracefulDiam6.EndpointLift
import GracefulDiam6.ThreePairs
import GracefulDiam6.SkipTape
import GracefulDiam6.Superdock62
import GracefulDiam6.KCutClosure
import GracefulDiam6.DoubledForest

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

-- ============================================================================
-- Non-vacuity concrete Diam6Tree witnesses for KCutClosure (non-alpha k = 2
-- interior cut + endpoint batch + two-anchor compositions + star-lift)
-- ============================================================================

private def kcutRestTree : RootedH3Tree where
  branchesA := [mkCompleteBranch [1]]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 0

private def kcutCoreTree : RootedH3Tree :=
  EndpointLift.prepend (KCutClosure.mkBranchWithHeadStar 0 1 (by decide) [] (by decide)) kcutRestTree

-- Explicit non-alpha graceful labeling of P_7 (`2 - 4 - 3 - 0 - 6 - 1 - 5`, m₀ = 6)
-- admitting an exact interior (g = 3, k = 2)-cut with anchor `.aL2Star 0 0` at label 1.
private def kcutCoreRaw : H3Vertex kcutCoreTree → Nat
  | .center => 0
  | .l1Leaf i => Fin.elim0 i
  | .bRoot j => Fin.elim0 j
  | .bLeaf j _ => Fin.elim0 j
  | .aRoot ⟨0, _⟩ => 6
  | .aRoot ⟨1, _⟩ => 3
  | .aRoot ⟨_ + 2, h⟩ => False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at h; omega)
  | .aL2Leaf ⟨0, _⟩ k => Fin.elim0 k
  | .aL2Leaf ⟨1, _⟩ k => Fin.elim0 k
  | .aL2Leaf ⟨_ + 2, h⟩ _ => False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at h; omega)
  | .aL2Star ⟨0, _⟩ ⟨0, _⟩ => 1
  | .aL2Star ⟨0, _⟩ ⟨_ + 1, hj⟩ =>
      False.elim (by simp [kcutCoreTree, EndpointLift.prepend, KCutClosure.mkBranchWithHeadStar] at hj)
  | .aL2Star ⟨1, _⟩ ⟨0, _⟩ => 4
  | .aL2Star ⟨1, _⟩ ⟨_ + 1, hj⟩ =>
      False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree, mkCompleteBranch] at hj)
  | .aL2Star ⟨_ + 2, h⟩ _ => False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at h; omega)
  | .aL3Leaf ⟨0, _⟩ ⟨0, _⟩ ⟨0, _⟩ => 5
  | .aL3Leaf ⟨0, _⟩ ⟨0, _⟩ ⟨_ + 1, hk⟩ =>
      False.elim (by simp [kcutCoreTree, EndpointLift.prepend, KCutClosure.mkBranchWithHeadStar] at hk)
  | .aL3Leaf ⟨0, _⟩ ⟨_ + 1, hj⟩ _ =>
      False.elim (by simp [kcutCoreTree, EndpointLift.prepend, KCutClosure.mkBranchWithHeadStar] at hj)
  | .aL3Leaf ⟨1, _⟩ ⟨0, _⟩ ⟨0, _⟩ => 2
  | .aL3Leaf ⟨1, _⟩ ⟨0, _⟩ ⟨_ + 1, hk⟩ =>
      False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree, mkCompleteBranch] at hk)
  | .aL3Leaf ⟨1, _⟩ ⟨_ + 1, hj⟩ _ =>
      False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree, mkCompleteBranch] at hj)
  | .aL3Leaf ⟨_ + 2, h⟩ _ _ => False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at h; omega)

private theorem kcutCore_numEdges : kcutCoreTree.numEdges = 6 := by decide

private theorem kcutCore_vertex_hits : ∀ j, j ≤ kcutCoreTree.numEdges → IntervalCover.Hit kcutCoreRaw j := by
  rw [kcutCore_numEdges]
  intro j hj
  match j with
  | 0 => exact ⟨.center, rfl⟩
  | 1 => exact ⟨.aL2Star ⟨0, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 2 => exact ⟨.aL3Leaf ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 3 => exact ⟨.aRoot ⟨1, by decide⟩, rfl⟩
  | 4 => exact ⟨.aL2Star ⟨1, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 5 => exact ⟨.aL3Leaf ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 6 => exact ⟨.aRoot ⟨0, by decide⟩, rfl⟩
  | _ + 7 => omega

private theorem kcutCore_weight_hits :
    ∀ d, d ≤ kcutCoreTree.numEdges → IntervalCover.Hit (IntervalCover.weight kcutCoreRaw) d := by
  rw [kcutCore_numEdges]
  intro d hd
  match d with
  | 0 => exact ⟨.center, rfl⟩
  | 1 => exact ⟨.aL2Star ⟨1, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 2 => exact ⟨.aL3Leaf ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 3 => exact ⟨.aRoot ⟨1, by decide⟩, rfl⟩
  | 4 => exact ⟨.aL3Leaf ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 5 => exact ⟨.aL2Star ⟨0, by decide⟩ ⟨0, by decide⟩, rfl⟩
  | 6 => exact ⟨.aRoot ⟨0, by decide⟩, rfl⟩
  | _ + 7 => omega

private noncomputable def kcutCoreLabel :
    H3Vertex kcutCoreTree → Fin (kcutCoreTree.numEdges + 1) :=
  KCutClosure.mkGracefulFin kcutCoreRaw kcutCore_vertex_hits

private theorem kcutCore_isGraceful :
    IsGraceful kcutCoreTree.numEdges kcutCoreTree.toGraph kcutCoreLabel :=
  KCutClosure.isGraceful_of_hits kcutCore_vertex_hits kcutCore_weight_hits

private theorem kcutCore_parent_cut (w : H3Vertex kcutCoreTree) (hw : w ≠ .center) :
    (kcutCoreRaw w < kcutCoreRaw w.parent →
      ((kcutCoreRaw w < 3 ∧ 3 ≤ kcutCoreRaw w.parent) ↔ 2 ≤ kcutCoreRaw w.parent - kcutCoreRaw w)) ∧
    (kcutCoreRaw w.parent < kcutCoreRaw w →
      ((kcutCoreRaw w.parent < 3 ∧ 3 ≤ kcutCoreRaw w) ↔ 2 ≤ kcutCoreRaw w - kcutCoreRaw w.parent)) := by
  cases w with
  | center => exact False.elim (hw rfl)
  | l1Leaf i => exact Fin.elim0 i
  | bRoot j => exact Fin.elim0 j
  | bLeaf j _ => exact Fin.elim0 j
  | aRoot i =>
      rcases i with ⟨_ | _ | i, hi⟩
      · constructor <;> (intro h; simp [kcutCoreRaw, H3Vertex.parent] at h ⊢)
      · constructor <;> (intro h; simp [kcutCoreRaw, H3Vertex.parent] at h ⊢)
      · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at hi; omega)
  | aL2Leaf i k =>
      rcases i with ⟨_ | _ | i, hi⟩
      · exact Fin.elim0 k
      · exact Fin.elim0 k
      · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at hi; omega)
  | aL2Star i j =>
      rcases i with ⟨_ | _ | i, hi⟩
      · rcases j with ⟨_ | j, hj⟩
        · constructor <;> (intro h; simp [kcutCoreRaw, H3Vertex.parent] at h ⊢)
        · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, KCutClosure.mkBranchWithHeadStar] at hj)
      · rcases j with ⟨_ | j, hj⟩
        · constructor <;> (intro h; simp [kcutCoreRaw, H3Vertex.parent] at h ⊢)
        · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree, mkCompleteBranch] at hj)
      · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at hi; omega)
  | aL3Leaf i j k =>
      rcases i with ⟨_ | _ | i, hi⟩
      · rcases j with ⟨_ | j, hj⟩
        · rcases k with ⟨_ | k, hk⟩
          · constructor <;> (intro h; simp [kcutCoreRaw, H3Vertex.parent] at h ⊢)
          · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, KCutClosure.mkBranchWithHeadStar] at hk)
        · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, KCutClosure.mkBranchWithHeadStar] at hj)
      · rcases j with ⟨_ | j, hj⟩
        · rcases k with ⟨_ | k, hk⟩
          · constructor <;> (intro h; simp [kcutCoreRaw, H3Vertex.parent] at h ⊢)
          · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree, mkCompleteBranch] at hk)
        · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree, mkCompleteBranch] at hj)
      · exact False.elim (by simp [kcutCoreTree, EndpointLift.prepend, kcutRestTree] at hi; omega)

private theorem kcutCore_isKCut_3_2 :
    KCutClosure.IsKCut kcutCoreTree kcutCoreLabel 3 2 := by
  refine ⟨by rw [kcutCore_numEdges]; omega, by omega, by rw [kcutCore_numEdges]; omega, ?_⟩
  intro u v hadj hlt
  change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at hadj
  rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact (kcutCore_parent_cut u hu).1 hlt
  · exact (kcutCore_parent_cut v hv).2 hlt

-- Non-vacuity 1: Interior (g = 3, k = 2)-cut batch insertion (t₁ = 3 leaves on `.aL2Star 0 0`)
-- composed with endpoint batch insertion (t₂ = 4 center leaves on preserved `0`-endpoint `.center`),
-- producing a concrete 13-edge diameter-6 graceful tree!
private def witnessKCutTwoAnchorTree : Diam6Tree where
  branchesA := [
    KCutClosure.mkBranchWithHeadStar 0 (1 + 3) (by decide) [] (by decide),
    mkCompleteBranch [1]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

example : witnessKCutTwoAnchorTree.toRootedH3Tree.numEdges = 13 := by decide

example : HasDiameter6 witnessKCutTwoAnchorTree.toRootedH3Tree.toGraph ∧
    HasGracefulLabeling witnessKCutTwoAnchorTree.toRootedH3Tree.numEdges
      witnessKCutTwoAnchorTree.toRootedH3Tree.toGraph := by
  refine ⟨witnessKCutTwoAnchorTree.hasDiameter6, ?_⟩
  let E₁ := KCutClosure.extAtAL2StarHead 0 1 (by decide) [] (by decide) kcutRestTree 3
  let T₁ := EndpointLift.prepend (KCutClosure.mkBranchWithHeadStar 0 (1 + 3) (by decide) [] (by decide)) kcutRestTree
  let E₂ := KCutClosure.extAtCenter T₁ 4
  exact KCutClosure.kCut_then_endpoint_graceful (u₁ := .aL2Star ⟨0, by decide⟩ ⟨0, by decide⟩)
    (u₂ := .center) E₁ E₂ kcutCore_isGraceful (g := 3) (k := 2)
    (by decide) (by decide) kcutCore_isKCut_3_2
    (Or.inl rfl) (Or.inl rfl)

-- Non-vacuity 2: Interior (g = 3, k = 2)-cut batch insertion (t₁ = 2 leaves) composed with
-- endpoint α-wrapping of a caterpillar branch (2, [3]) + 1 center leaf!
example :
    let T₁ := EndpointLift.prepend (KCutClosure.mkBranchWithHeadStar 0 (1 + 2) (by decide) [] (by decide)) kcutRestTree
    let A₀ : BranchA := { p := 2, stars := [3], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (T₁.wrapBranchA A₀ 1).numEdges (T₁.wrapBranchA A₀ 1).toGraph := by
  let E₁ := KCutClosure.extAtAL2StarHead 0 1 (by decide) [] (by decide) kcutRestTree 2
  exact KCutClosure.kCut_then_alphaWrap_caterpillar E₁ rfl kcutCore_isGraceful
    (g := 3) (k := 2) (by decide) (by decide)
    kcutCore_isKCut_3_2 (Or.inl rfl) (Or.inl rfl) 2 3 1 (by decide)

-- Non-vacuity 3: Endpoint star-lift (`lift_star_l1Leaf_end`) on a concrete
-- diameter-6 tree (`KCutClosure.addCenterLeaves kcutCoreTree 1` with new center leaf at label 0).
example :
    let A_new : BranchA := { p := 2, stars := [3 + 1], stars_ne := by simp,
                             stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (EndpointLift.prepend A_new kcutCoreTree).numEdges
      (EndpointLift.prepend A_new kcutCoreTree).toGraph := by
  let E_c := KCutClosure.extAtCenter kcutCoreTree 1
  have hf_comp := isGraceful_complement kcutCore_isGraceful
  have hc_max : (complementLabel kcutCoreTree.numEdges kcutCoreLabel .center).val =
      kcutCoreTree.numEdges := by
    change kcutCoreTree.numEdges - 0 = kcutCoreTree.numEdges
    omega
  have hf_l1 := E_c.graceful_atMax hf_comp hc_max
  have hl_zero : ((E_c.attachAtMax hf_comp)
      (.l1Leaf ⟨kcutCoreTree.centerLeaves, Nat.lt_succ_self _⟩)).val = 0 := by
    change (E_c.kCutRaw (complementLabel kcutCoreTree.numEdges kcutCoreLabel) 0
      (E_c.newLeaf ⟨0, Nat.zero_lt_one⟩)) = 0
    dsimp [KCutClosure.LeafBatchExt.kCutRaw]
    rw [E_c.labelMap_new]; rfl
  exact KCutClosure.lift_star_l1Leaf_end kcutCoreTree 2 3 hf_l1 (Or.inl hl_zero)

-- Non-vacuity 4: Two-anchor `kCut_then_endpointLift_graceful` (interior k = 2 cut on `.aL2Star 0 0`
-- + endpoint star-lift at `.aRoot 0` labeled `6 = numEdges`) and `kCut_then_alphaWrap_starB`.
example :
    let b1 := KCutClosure.mkBranchWithHeadStar 0 (1 + 2) (by decide) [] (by decide)
    HasGracefulLabeling (EndpointLift.big b1 kcutRestTree 2 3).numEdges
      (EndpointLift.big b1 kcutRestTree 2 3).toGraph := by
  let E₁ := KCutClosure.extAtAL2StarHead 0 1 (by decide) [] (by decide) kcutRestTree 2
  exact KCutClosure.kCut_then_endpointLift_graceful (u₁ := .aL2Star ⟨0, by decide⟩ ⟨0, by decide⟩)
    (u_hub := .aRoot ⟨0, by decide⟩) E₁ rfl kcutCore_isGraceful
    (g := 3) (k := 2) (by decide) (by decide)
    kcutCore_isKCut_3_2 (Or.inl rfl) (Or.inr rfl)

example :
    let T₁ := EndpointLift.prepend (KCutClosure.mkBranchWithHeadStar 0 (1 + 2) (by decide) [] (by decide)) kcutRestTree
    HasGracefulLabeling (T₁.wrapStarB 3 (by decide) 2).numEdges
      (T₁.wrapStarB 3 (by decide) 2).toGraph := by
  let E₁ := KCutClosure.extAtAL2StarHead 0 1 (by decide) [] (by decide) kcutRestTree 2
  exact KCutClosure.kCut_then_alphaWrap_starB E₁ rfl kcutCore_isGraceful
    (g := 3) (k := 2) (by decide) (by decide)
    kcutCore_isKCut_3_2 (Or.inl rfl) (Or.inl rfl) 3 (by decide) 2

-- Non-vacuity 5: Endpoint star-lift from a shallow star (`lift_star_bRoot_end` via `extAtL1Leaf`).
example :
    let A_new : BranchA := { p := 2 + 1, stars := [2 + 1], stars_ne := by simp,
                             stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (EndpointLift.prepend A_new kcutCoreTree).numEdges
      (EndpointLift.prepend A_new kcutCoreTree).toGraph := by
  let E_c := KCutClosure.extAtCenter kcutCoreTree 1
  have hf_comp := isGraceful_complement kcutCore_isGraceful
  have hc_max : (complementLabel kcutCoreTree.numEdges kcutCoreLabel .center).val =
      kcutCoreTree.numEdges := by
    change kcutCoreTree.numEdges - 0 = kcutCoreTree.numEdges
    omega
  have hf_l1 := E_c.graceful_atMax hf_comp hc_max
  have hl_zero : ((E_c.attachAtMax hf_comp)
      (.l1Leaf ⟨kcutCoreTree.centerLeaves, Nat.lt_succ_self _⟩)).val = 0 := by
    change (E_c.kCutRaw (complementLabel kcutCoreTree.numEdges kcutCoreLabel) 0
      (E_c.newLeaf ⟨0, Nat.zero_lt_one⟩)) = 0
    dsimp [KCutClosure.LeafBatchExt.kCutRaw]
    rw [E_c.labelMap_new]; rfl
  let E_b := KCutClosure.extAtL1Leaf kcutCoreTree 2 (by decide)
  have hf_b := E_b.graceful_atZero hf_l1 hl_zero
  have hb_zero : ((E_b.attachAtZero hf_l1)
      (.bRoot ⟨0, by decide⟩)).val = 0 := by
    have hemb : E_b.embed (.l1Leaf ⟨kcutCoreTree.centerLeaves, Nat.lt_succ_self _⟩) =
        .bRoot ⟨0, by decide⟩ := rfl
    rw [← hemb]
    change (E_b.kCutRaw (E_c.attachAtMax hf_comp) ((KCutClosure.addCenterLeaves kcutCoreTree 1).numEdges + 1)
      (E_b.embed (.l1Leaf ⟨kcutCoreTree.centerLeaves, Nat.lt_succ_self _⟩))) = 0
    dsimp [KCutClosure.LeafBatchExt.kCutRaw]
    rw [E_b.labelMap_embed, hl_zero, KCutClosure.shiftAt_lt (by omega)]
  exact KCutClosure.lift_star_bRoot_end 2 (by decide) kcutCoreTree 1 2 hf_b (Or.inl hb_zero)

#print axioms GracefulDiam6.KCutClosure.isGraceful_of_hits
#print axioms GracefulDiam6.KCutClosure.LeafBatchExt.kCut_graceful
#print axioms GracefulDiam6.KCutClosure.LeafBatchExt.kCut_preserves_ends
#print axioms GracefulDiam6.KCutClosure.LeafBatchExt.endpoint_graceful
#print axioms GracefulDiam6.KCutClosure.alphaWrap_caterpillar_at_endpoint
#print axioms GracefulDiam6.KCutClosure.alphaWrap_starB_at_endpoint
#print axioms GracefulDiam6.KCutClosure.lift_star_bRoot_end
#print axioms GracefulDiam6.KCutClosure.lift_star_l1Leaf_end
#print axioms GracefulDiam6.KCutClosure.kCut_then_endpoint_graceful
#print axioms GracefulDiam6.KCutClosure.kCut_then_endpointLift_graceful
#print axioms GracefulDiam6.KCutClosure.kCut_then_liftBRoot_graceful
#print axioms GracefulDiam6.KCutClosure.kCut_then_liftL1Leaf_graceful
#print axioms GracefulDiam6.KCutClosure.kCut_then_alphaWrap_caterpillar
#print axioms GracefulDiam6.KCutClosure.kCut_then_alphaWrap_starB
#print axioms GracefulDiam6.KCutClosure.atZero_then_kCut_graceful
#print axioms GracefulDiam6.KCutClosure.atMax_then_kCut_graceful

-- ============================================================================
-- Non-vacuity concrete witnesses for DoubledForest (universal diameter-≤-4
-- zero-at-any-star, coronaDiam4, nearCoronaCenter, nearCoronaBRoot, PeelCorona)
-- ============================================================================

-- 1. Universal Zero-at-Any-Star (`diam4_zero_bRoot`) on an even-degree r = 0
--    diameter-4 tree `mkDiam4Tree 0 [2, 4]` (8 edges) at the second star `j = 1`.
private def dfEvenDiam4 : RootedH3Tree :=
  DoubledForest.mkDiam4Tree 0 [2, 4] (by decide)

example : dfEvenDiam4.numEdges = 8 := by decide

example : ∃ f : H3Vertex dfEvenDiam4 → Fin (dfEvenDiam4.numEdges + 1),
    IsGraceful dfEvenDiam4.numEdges dfEvenDiam4.toGraph f ∧
    (f (.bRoot ⟨1, by decide⟩)).val = 0 :=
  DoubledForest.diam4_zero_bRoot dfEvenDiam4 rfl ⟨1, by decide⟩

-- 2. Family 1 (`coronaDiam4_graceful`): 17-edge sparse diameter-6 corona tree.
private def dfCoronaWitness : Diam6Tree where
  branchesA := (DoubledForest.coronaDiam4 1 [2, 3]).branchesA
  starsB := (DoubledForest.coronaDiam4 1 [2, 3]).starsB
  starsB_pos := (DoubledForest.coronaDiam4 1 [2, 3]).starsB_pos
  centerLeaves := (DoubledForest.coronaDiam4 1 [2, 3]).centerLeaves
  m_ge_two := by decide

example : (DoubledForest.coronaDiam4 1 [2, 3]).numEdges = 17 := by decide

example : HasDiameter6 (DoubledForest.coronaDiam4 1 [2, 3]).toGraph ∧
    HasGracefulLabeling (DoubledForest.coronaDiam4 1 [2, 3]).numEdges
      (DoubledForest.coronaDiam4 1 [2, 3]).toGraph :=
  ⟨dfCoronaWitness.hasDiameter6, DoubledForest.coronaDiam4_graceful 1 [2, 3] (by decide)⟩

-- 3. Family 2 (`nearCoronaCenter_graceful`): 18-edge pure sparse `(1, [1, 1])^3`
--    diameter-6 tree with `r = 0` and zero shallow stars.
private def dfNearCenterWitness : Diam6Tree where
  branchesA := (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).branchesA
  starsB := (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).starsB
  starsB_pos := (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).starsB_pos
  centerLeaves := (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).centerLeaves
  m_ge_two := by decide

example : (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).numEdges = 18 := by decide

example : HasDiameter6 (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).toGraph ∧
    HasGracefulLabeling (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).numEdges
      (DoubledForest.nearCoronaCenter 0 [2, 2, 2]).toGraph :=
  ⟨dfNearCenterWitness.hasDiameter6,
   DoubledForest.nearCoronaCenter_graceful 0 [2, 2, 2] (by decide) (Or.inl (by decide))⟩

-- 4. Family 3 (`nearCoronaBRoot_graceful`): 14-edge even-branch (`k = 2`, `r = 0`)
--    sparse diameter-6 tree `(0, [1, 1]) + (1, [1, 1, 1])` via `diam4_max_bRoot`.
private def dfNearBRootWitness : Diam6Tree where
  branchesA := (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).branchesA
  starsB := (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).starsB
  starsB_pos := (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).starsB_pos
  centerLeaves := (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).centerLeaves
  m_ge_two := by decide

example : (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).numEdges = 14 := by decide

example : HasDiameter6 (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).toGraph ∧
    HasGracefulLabeling (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).numEdges
      (DoubledForest.nearCoronaBRoot 0 [2, 3] 0).toGraph :=
  ⟨dfNearBRootWitness.hasDiameter6,
   DoubledForest.nearCoronaBRoot_graceful 0 [2, 3] (by decide) ⟨0, by decide⟩⟩

-- 5. Concrete `PeelCorona.peelL` + `PeelCorona.base1` derivation (`7-0-8-2-6-4-3`
--    with center leaf `5` on `2` and L2 leaf `1` on `6`, `n = 8`) verifying
--    `peel_corona_sound` on a concrete diameter-6 tree.
private def dfPeelTree : RootedH3Tree :=
  DoubledForest.nearCoronaBRoot 0 [1, 1] 0

private def dfPeelRaw : H3Vertex dfPeelTree → Nat
  | .center => 2
  | .l1Leaf _ => 5
  | .bRoot j => Fin.elim0 j
  | .bLeaf j _ => Fin.elim0 j
  | .aRoot ⟨0, _⟩ => 8
  | .aRoot ⟨1, _⟩ => 6
  | .aRoot ⟨_ + 2, h⟩ => False.elim (by simp [dfPeelTree, DoubledForest.nearCoronaBRoot, DoubledForest.mkNearBranches] at h; omega)
  | .aL2Leaf ⟨0, _⟩ k => Fin.elim0 k
  | .aL2Leaf ⟨1, _⟩ _ => 1
  | .aL2Leaf ⟨_ + 2, h⟩ _ => False.elim (by simp [dfPeelTree, DoubledForest.nearCoronaBRoot, DoubledForest.mkNearBranches] at h; omega)
  | .aL2Star ⟨0, _⟩ _ => 0
  | .aL2Star ⟨1, _⟩ _ => 4
  | .aL2Star ⟨_ + 2, h⟩ _ => False.elim (by simp [dfPeelTree, DoubledForest.nearCoronaBRoot, DoubledForest.mkNearBranches] at h; omega)
  | .aL3Leaf ⟨0, _⟩ _ _ => 7
  | .aL3Leaf ⟨1, _⟩ _ _ => 3
  | .aL3Leaf ⟨_ + 2, h⟩ _ _ => False.elim (by simp [dfPeelTree, DoubledForest.nearCoronaBRoot, DoubledForest.mkNearBranches] at h; omega)

private theorem dfPeel_cert : DoubledForest.PeelCorona dfPeelRaw 0 3 := by
  refine DoubledForest.PeelCorona.peelL (by decide)
    ⟨.aL3Leaf ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, rfl, rfl⟩ ?_
  refine DoubledForest.PeelCorona.base1 (L := 0) (R := 2) (by decide) ?_
  intro a haL haR
  match a with
  | 1 => exact ⟨.l1Leaf ⟨0, by decide⟩, rfl, rfl⟩
  | 2 => exact ⟨.aL3Leaf ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩, rfl, rfl⟩
  | 3 => exact ⟨.aL2Leaf ⟨1, by decide⟩ ⟨0, by decide⟩, rfl, rfl⟩
  | 0 => omega
  | _ + 4 => omega

example :
    (∀ k, 0 ≤ k → k ≤ 3 → IntervalCover.Hit dfPeelRaw (2 * k + 1)) ∧
    (∀ w, w ≤ 3 → IntervalCover.Hit (IntervalCover.weight dfPeelRaw) (2 * w + 1)) :=
  DoubledForest.peel_corona_sound dfPeel_cert

#print axioms GracefulDiam6.DoubledForest.diam4_odd_sorted
#print axioms GracefulDiam6.DoubledForest.diam4_zero_center
#print axioms GracefulDiam6.DoubledForest.diam4_zero_bRoot
#print axioms GracefulDiam6.DoubledForest.diam4_max_bRoot
#print axioms GracefulDiam6.DoubledForest.diam4_graceful
#print axioms GracefulDiam6.DoubledForest.doubled_forest_graceful
#print axioms GracefulDiam6.DoubledForest.bh_odd_contree_graceful
#print axioms GracefulDiam6.DoubledForest.bh_even_contree_graceful
#print axioms GracefulDiam6.DoubledForest.peel_corona_sound
#print axioms GracefulDiam6.DoubledForest.peel_corona_graceful
#print axioms GracefulDiam6.DoubledForest.coronaDiam4_graceful
#print axioms GracefulDiam6.DoubledForest.nearCoronaCenter_graceful
#print axioms GracefulDiam6.DoubledForest.nearCoronaBRoot_graceful
