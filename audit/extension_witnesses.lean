import GracefulDiam6.PairedFamily
import GracefulDiam6.OpenCut
import GracefulDiam6.EndpointLift
import GracefulDiam6.ThreePairs
import GracefulDiam6.SkipTape
import GracefulDiam6.Superdock62
import GracefulDiam6.KCutClosure
import GracefulDiam6.DoubledForest
import GracefulDiam6.ShiftReflect
import GracefulDiam6.TwoCursor
import GracefulDiam6.ShiftReflectExt
import GracefulDiam6.Superdock62Ext
import GracefulDiam6.AlphaGlue
import GracefulDiam6.TwoCursorStretchCerts
import GracefulDiam6.TwoCursorStretch
import GracefulDiam6.TwoCursorStretchWm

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

-- Non-vacuity concrete Diam6Tree witnesses for Theorem T_6^{(4t, 2)} and Complete-Tree Superdock Conjecture 6.2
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

-- ============================================================================
-- Non-vacuity concrete Diam6Tree witnesses for ShiftReflect (uniform11,
-- n24_300 pure-s=1, n24_198 E3 transfer, n24_325 E4 twin-pump, and E5 k-cut)
-- ============================================================================

-- 1. Uniform [[1, 1]] * 6 (30 edges, r = 0):
example : (ShiftReflect.uniform11Diam6 6 0 (by decide)).toRootedH3Tree.numEdges = 30 := by decide

example :
    let T := ShiftReflect.uniform11Diam6 6 0 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ShiftReflect.uniform11_graceful 6 0 (by decide)

-- 2. Pure-s=1 mixed-parity `E = 3, O = 2` witness (21 edges, r = 0, branches `[(1,1)]^3 + [(1,)]^2`):
example :
    let a : List Nat := [1, 2]
    let bs : List Nat := [1, 2]
    let T := ShiftReflect.srEvenDiam6 a 2 bs 0 0 (by decide)
    T.toRootedH3Tree.numEdges = 21 ∧
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ⟨by decide,
   ShiftReflect.pure_s1_Ege1_b4_graceful 0 1 0 1 0 0 [] [] [] []
     (by decide) (by decide) rfl (by decide) (by decide) (Or.inl rfl) .nil⟩

-- 3. Residual witness `n23_146` (23 edges, r = 0, E3 transfer `[[2, 1, 0, 0]] + [[1, 1]]^3`):
private theorem srHint22_22 : ShiftReflect.InterleavedEven [2, 2] [2, 2] :=
  .cons 2 2 [2] [2] rfl rfl (by decide) (by decide)
    (.cons 2 2 [] [] rfl rfl (by decide) (by decide) .nil)

example : (ShiftReflect.srE3FamilyDiam6 2 [2] [2, 2] 0 0 (by decide)).toRootedH3Tree.numEdges = 23 := by
  decide

example :
    let T := ShiftReflect.srE3FamilyDiam6 2 [2] [2, 2] 0 0 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ShiftReflect.sr_e3_family_graceful 2 [2] [2, 2] 0 0
    (by decide) (by decide) (by decide) rfl srHint22_22

-- 4. Residual witness `n24_325` (24 edges, r = 0, E4 twin-pump `[[2, 2, 0, 0]] + [[1, 1]]^3`):
example : (ShiftReflect.srE4FamilyDiam6 2 1 1 0 (by decide)).toRootedH3Tree.numEdges = 24 := by decide

example :
    let T := ShiftReflect.srE4FamilyDiam6 2 1 1 0 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ShiftReflect.sr_e4_family_graceful 2 1 1 0 (by decide)

-- 5. E5 interior (6q, 4q - 1)-cut witness (`q = 2, t = 2, r = 1`, 23 edges):
example : (ShiftReflect.srE5FamilyDiam6 2 2 1 (by decide)).toRootedH3Tree.numEdges = 23 := by decide

example :
    let T := ShiftReflect.srE5FamilyDiam6 2 2 1 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ShiftReflect.sr_e5_uniform_kcut_graceful 2 2 1 (by decide)

-- 6. E2d `F_mix_evenD` EndpointLift witnesses (`T(0; [1, 1, s_extra], [1, 1]^{2t-2}, [1]^k)`):
example : (ShiftReflect.srMixEvenDDiam6 2 3 0 2 0 (by decide)).toRootedH3Tree.numEdges = 25 := by decide

example :
    let T := ShiftReflect.srMixEvenDDiam6 2 3 0 2 0 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasGracefulLabeling T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph :=
  ShiftReflect.sr_mix_evenD_graceful 2 3 0 2 0 (by decide) (by decide)

example : (ShiftReflect.srMixEvenDDiam6 3 4 2 3 1 (by decide)).toRootedH3Tree.numEdges = 42 := by decide

example :
    let T := ShiftReflect.srMixEvenDDiam6 3 4 2 3 1 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasGracefulLabeling T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph :=
  ShiftReflect.sr_mix_evenD_graceful 3 4 2 3 1 (by decide) (by decide)

#print axioms GracefulDiam6.ShiftReflect.sr_even_shift_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_odd_shift_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_odd_shallow_graceful
#print axioms GracefulDiam6.ShiftReflect.uniform11_graceful
#print axioms GracefulDiam6.ShiftReflect.pure_s1_even_graceful
#print axioms GracefulDiam6.ShiftReflect.pure_s1_D4t_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_e1_b0_kcut_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_e2_wrap_starB
#print axioms GracefulDiam6.ShiftReflect.sr_e2_wrap_caterpillar
#print axioms GracefulDiam6.ShiftReflect.sr_e2_max_arm_lift_even
#print axioms GracefulDiam6.ShiftReflect.sr_e2_max_arm_lift_odd
#print axioms GracefulDiam6.ShiftReflect.sr_mix_evenD_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_e3_family_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_e4_family_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_e5_uniform_kcut_graceful

-- ============================================================================
-- Non-vacuity concrete Diam6Tree witnesses for TwoCursor (T1, T2, T3, T4, T5)
-- ============================================================================

-- 1. T1 syntactic (D = 4 even gadget G1, mixed arm [3, 4, 3], r = 1, 37 edges):
private def witnessTwoCursorT1 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [3, 4, 3],
    mkCompleteBranch [3, 4],
    mkCompleteBranch [3],
    mkCompleteBranch [5]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 1
  m_ge_two := by decide

example : witnessTwoCursorT1.numEdges = 37 := by decide

example : HasDiameter6 witnessTwoCursorT1.toGraph ∧
    HasZeroCenteredGraceful witnessTwoCursorT1.numEdges witnessTwoCursorT1.toGraph .center :=
  TwoCursor.twocursor_T1_syntactic witnessTwoCursorT1 rfl (by decide)
    (by unfold TwoCursor.Stage2Admissible; decide) (by decide) (by decide) (Or.inr (by decide))

-- 2. T2 syntactic (D = 4 even gadget G5, mixed arm [2, 3, 2, 2], M = 10, M % 4 = 2 ≠ 0, r = 1, 39 edges):
private def witnessTwoCursorT2 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [2, 3, 2, 2],
    mkCompleteBranch [2, 3],
    mkCompleteBranch [2, 2],
    mkCompleteBranch [3, 3]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 1
  m_ge_two := by decide

example : witnessTwoCursorT2.numEdges = 39 := by decide

example : HasDiameter6 witnessTwoCursorT2.toGraph ∧
    HasZeroCenteredGraceful witnessTwoCursorT2.numEdges witnessTwoCursorT2.toGraph .center :=
  TwoCursor.twocursor_T2_syntactic witnessTwoCursorT2 rfl (by decide)
    (by unfold TwoCursor.Stage2Admissible; decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)

-- 3. T3 syntactic (odd shallow stars k = 3: `[3, 3, 4]`, r = 2, 50 edges):
private def witnessTwoCursorT3 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [3, 4, 3],
    mkCompleteBranch [3, 5],
    mkCompleteBranch [4, 3]
  ]
  starsB := [3, 3, 4]
  starsB_pos := by decide
  centerLeaves := 2
  m_ge_two := by decide

example : witnessTwoCursorT3.numEdges = 50 := by decide

example : HasDiameter6 witnessTwoCursorT3.toGraph ∧
    HasGracefulLabeling witnessTwoCursorT3.numEdges witnessTwoCursorT3.toGraph :=
  TwoCursor.twocursor_T3_syntactic witnessTwoCursorT3 (by decide)
    (by unfold TwoCursor.Stage2Admissible; decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

-- 4. T4 syntactic (odd shallow stars k = 3: `[2, 2, 3]`, M + 2 * (3 / 2) = 9, 9 % 4 ≠ 0, r = 2, 38 edges):
private def witnessTwoCursorT4 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [2, 3, 2],
    mkCompleteBranch [2, 3],
    mkCompleteBranch [2, 2]
  ]
  starsB := [2, 2, 3]
  starsB_pos := by decide
  centerLeaves := 2
  m_ge_two := by decide

example : witnessTwoCursorT4.numEdges = 38 := by decide

example : HasDiameter6 witnessTwoCursorT4.toGraph ∧
    HasGracefulLabeling witnessTwoCursorT4.numEdges witnessTwoCursorT4.toGraph :=
  TwoCursor.twocursor_T4_syntactic witnessTwoCursorT4 (by decide)
    (by unfold TwoCursor.Stage2Admissible; decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)

-- 5. T5 matched (1, 1) outer B_1 prefix + q_min = 2 core + wrapped odd B_1 star (r = 1, 33 edges):
private def witnessTwoCursorT5 : Diam6Tree where
  branchesA := [
    mkCompleteBranch [2, 4],
    mkCompleteBranch [2, 2, 2],
    mkCompleteBranch [2, 2]
  ]
  starsB := [1, 1, 1]
  starsB_pos := by decide
  centerLeaves := 1
  m_ge_two := by decide

example : witnessTwoCursorT5.numEdges = 33 := by decide

example : HasDiameter6 witnessTwoCursorT5.toGraph ∧
    HasGracefulLabeling witnessTwoCursorT5.numEdges witnessTwoCursorT5.toGraph :=
  TwoCursor.twocursor_T5_prefix witnessTwoCursorT5 (by decide)
    [mkCompleteBranch [2, 4]] [mkCompleteBranch [2, 2, 2], mkCompleteBranch [2, 2]]
    [1] [1] 1 1 [2, 2, 2] [2, 4, 2, 2]
    0 0 2 .R1 [0] [0, 0]
    [.R, .L, .R, .U, .R, .L, .U]
    rfl rfl
    (TwoCursor.ListPerm.refl _)
    (Or.inr ⟨1, by decide, TwoCursor.ListPerm.refl _⟩)
    (Or.inl ⟨rfl, rfl⟩)
    rfl rfl rfl rfl rfl (Or.inl rfl)
    (by dsimp [TwoCursor.coreQL, TwoCursor.coreQbx, TwoCursor.coreSimS2,
          TwoCursor.PartialGPT.toSimPar, TwoCursor.PartialGPT.initStarBag, mkCompleteBranch]; rfl)
    (by dsimp [TwoCursor.coreQR, TwoCursor.coreQbx, TwoCursor.coreSimS2,
          TwoCursor.PartialGPT.toSimPar, TwoCursor.PartialGPT.initStarBag, mkCompleteBranch]; rfl)
    (by decide) (by decide)
    (by unfold TwoCursor.ValidQuotas; decide) (by unfold TwoCursor.ValidQuotas; decide) rfl

#print axioms GracefulDiam6.TwoCursor.stage2_zero_gap_sound
#print axioms GracefulDiam6.TwoCursor.twocursor_adj_swap_exists
#print axioms GracefulDiam6.TwoCursor.twocursor_T1b_graceful
#print axioms GracefulDiam6.TwoCursor.twocursor_T1_syntactic
#print axioms GracefulDiam6.TwoCursor.twocursor_T3_shallow
#print axioms GracefulDiam6.TwoCursor.twocursor_T3_syntactic
#print axioms GracefulDiam6.TwoCursor.twocursor_T2_graceful
#print axioms GracefulDiam6.TwoCursor.twocursor_T2_syntactic
#print axioms GracefulDiam6.TwoCursor.twocursor_T4_shallow
#print axioms GracefulDiam6.TwoCursor.twocursor_T4_syntactic
#print axioms GracefulDiam6.TwoCursor.twocursor_T5_prefix

section ShiftReflectExtWitnesses
open GracefulDiam6

-- 1. S3_odd_6_3..13 (D = 6 = 4*1 + 2, r = 2, n = 104, v6_route = None):
example :
    let a := (2 * 1 + 1) :: [2, 3].map (fun k => 2 * k + 1)
    let bs := [5, 6].map (fun k => 2 * k + 1)
    (ShiftReflect.srEvenDiam6 a (2 * 4 + 1) bs 0 2 (by decide)).toRootedH3Tree.numEdges = 104 := by
  decide

example :
    let a := (2 * 1 + 1) :: [2, 3].map (fun k => 2 * k + 1)
    let bs := [5, 6].map (fun k => 2 * k + 1)
    let T := ShiftReflect.srEvenDiam6 a (2 * 4 + 1) bs 0 2 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ShiftReflect.sr_S3_all_odd_D4t2_graceful 1 2 (by decide) 1 4 [2, 3] [5, 6] (by decide) (by decide)

-- 2. S3 with p0 = 3 L_2-leaves on b_0 (D = 6, r = 4, n = 109):
example :
    let a := (2 * 1 + 1) :: [2, 3].map (fun k => 2 * k + 1)
    let bs := [5, 6].map (fun k => 2 * k + 1)
    let T := ShiftReflect.srDelta1Diam6 a (2 * 4 + 1) bs 3 4 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ShiftReflect.sr_S3_all_odd_D4t2_p0_graceful 1 3 4 (by decide) 1 4 [2, 3] [5, 6] (by decide) (by decide)

-- 3. S3 base D = 2 (t = 0, r = 2, n = 8):
example :
    let T := ShiftReflect.srEvenDiam6 [1] 1 [] 0 2 (by decide)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  ShiftReflect.sr_S3_all_odd_D4t2_graceful 0 2 (by decide) 0 0 [] [] (by decide) (by decide)

-- 4. S5.1 mod-2 parity wall (a = [3, 5, 7], b = [9, 11, 13], D = 6):
example : ¬ Nonempty (ShiftReflect.SRPart [3, 5, 7] [9, 11, 13] 0) :=
  ShiftReflect.sr_S5_parity_wall [3, 5, 7] [9, 11, 13] (by decide) (by decide) (by decide) (by decide)

end ShiftReflectExtWitnesses

#print axioms GracefulDiam6.ShiftReflect.sr_all_odd_delta1_part
#print axioms GracefulDiam6.ShiftReflect.sr_delta1_shift_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_S3_all_odd_D4t2_p0_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_S3_all_odd_D4t2_graceful
#print axioms GracefulDiam6.ShiftReflect.sr_S3_all_odd_D4t2_wrap_starB
#print axioms GracefulDiam6.ShiftReflect.sr_S3_all_odd_D4t2_wrap_cat
#print axioms GracefulDiam6.ShiftReflect.sr_S5_parity_wall
#print axioms GracefulDiam6.ShiftReflect.sr_S2_adjacent_cut_graceful

section Superdock62ExtWitnesses
open GracefulDiam6

private def mkC_s62e (s : List Nat) (hne : s ≠ [] := by decide)
    (hpos : ∀ x ∈ s, x ≥ 1 := by decide) : BranchA := ⟨0, s, hne, hpos⟩

-- 1. Q3: E_A = 8 (t = 2, arbitrary even lengths 2, 4, 6; 330th-profile tail at r = 2)
private def witnessQ3_EA8 : Diam6Tree where
  branchesA := [
    mkC_s62e [1, 3], mkC_s62e [1, 3], mkC_s62e [1, 3], mkC_s62e [1, 3],
    mkC_s62e [1, 3, 5, 7, 1, 3], mkC_s62e [1, 1, 3, 5],
    mkC_s62e [2, 4, 6, 8, 2, 4], mkC_s62e [2, 2, 4, 6],
    mkC_s62e [2, 4, 1]
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 2
  m_ge_two := by decide

example : HasDiameter6 witnessQ3_EA8.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful witnessQ3_EA8.toRootedH3Tree.numEdges
      witnessQ3_EA8.toRootedH3Tree.toGraph .center :=
  theorem_Q3_superdock_4t_zeroCentered witnessQ3_EA8 2 (by decide) rfl
    (by decide) (by decide) (by decide)

-- 2. B1 minimal instance (n = 27, r = 0, isomorphic to comp_008) and r = 3
private def witnessB1_min : B1Params := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
example : (witnessB1_min.tree 0).toRootedH3Tree.numEdges = 27 := by decide
example : HasDiameter6 (witnessB1_min.tree 0).toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful 27 (witnessB1_min.tree 0).toRootedH3Tree.toGraph .center :=
  theorem_B1_d4_2223_zeroCentered witnessB1_min 0
example : HasDiameter6 (witnessB1_min.tree 3).toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful (witnessB1_min.tree 3).toRootedH3Tree.numEdges
      (witnessB1_min.tree 3).toRootedH3Tree.toGraph .center :=
  theorem_B1_d4_2223_zeroCentered witnessB1_min 3

-- 3. B2 minimal instance (n = 26, r = 0, isomorphic to c12_042)
private def witnessB2_min : B2Params := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
example : (witnessB2_min.tree 0).toRootedH3Tree.numEdges = 26 := by decide
example : HasDiameter6 (witnessB2_min.tree 0).toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful 26 (witnessB2_min.tree 0).toRootedH3Tree.toGraph .center :=
  theorem_B2_d4_2223_zeroCentered witnessB2_min 0

end Superdock62ExtWitnesses

#print axioms GracefulDiam6.theorem_Q3_superdock_4t_zeroCentered
#print axioms GracefulDiam6.theorem_B1_d4_2223_zeroCentered
#print axioms GracefulDiam6.theorem_B1_d4_2223_equiv_zeroCentered
#print axioms GracefulDiam6.theorem_B2_d4_2223_zeroCentered
#print axioms GracefulDiam6.theorem_B2_d4_2223_equiv_zeroCentered

section AlphaGlueWitnesses
open GracefulDiam6 GracefulDiam6.AlphaGlue

example : (vmDiam6 4 0).toRootedH3Tree.numEdges = 40 := by decide
example : (vmDiam6 8 0).toRootedH3Tree.numEdges = 132 := by decide
example : (u2mDiam6 4 0 0).toRootedH3Tree.numEdges = 46 := by decide
example : (u2mDiam6 5 0 0).toRootedH3Tree.numEdges = 63 := by decide
example : (u2mDiam6 10 0 0).toRootedH3Tree.numEdges = 208 := by decide
example : (u2mDiam6 5 3 2).toRootedH3Tree.numEdges = 68 := by decide

-- V_8 (n = 132, v6-uncovered)
example : HasDiameter6 (vmDiam6 8 0).toRootedH3Tree.toGraph ∧
    ∃ f, IsGraceful 132 (vmDiam6 8 0).toRootedH3Tree.toGraph f ∧ (f .center).val = 10 :=
  alphaGlue_Vm_graceful 8 0 (by decide)

-- Odd U_{2,5} at r = 0 (n = 63, q = 0, r = 0)
example : HasDiameter6 (u2mDiam6 5 0 0).toRootedH3Tree.toGraph ∧
    ∃ f, IsGraceful 63 (u2mDiam6 5 0 0).toRootedH3Tree.toGraph f ∧ (f .center).val = 14 :=
  alphaGlue_U2m_graceful 5 0 0 (by decide)

-- Inflated U_{2,10}(q = 3, r = 2) (n = 213)
example : HasDiameter6 (u2mDiam6 10 3 2).toRootedH3Tree.toGraph ∧
    ∃ f, IsGraceful 213 (u2mDiam6 10 3 2).toRootedH3Tree.toGraph f ∧ (f .center).val = 17 :=
  alphaGlue_U2m_graceful 10 3 2 (by decide)

end AlphaGlueWitnesses

#print axioms GracefulDiam6.AlphaGlue.rosaInvert_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.rosaInvert_isZeroAlpha
#print axioms GracefulDiam6.AlphaGlue.alphaGlue_center_graceful
#print axioms GracefulDiam6.AlphaGlue.inflateHead_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.capSpec_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.u2Cap_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.u2_3Cap_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.vCap_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.vCapEq4_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.u2CapInfl_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.u2_3CapInfl_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.vCapEq4Infl_isThresholdAlpha
#print axioms GracefulDiam6.AlphaGlue.alphaGlue_shiftReflect_cap_graceful
#print axioms GracefulDiam6.AlphaGlue.staircaseCore_zeroCentered
#print axioms GracefulDiam6.AlphaGlue.staircaseCore_arms_mem
#print axioms GracefulDiam6.AlphaGlue.staircaseCore_arms_count
#print axioms GracefulDiam6.AlphaGlue.alphaGlue_Vm_graceful
#print axioms GracefulDiam6.AlphaGlue.alphaGlue_U2m_graceful
#print axioms GracefulDiam6.AlphaGlue.alphaGlue_U2_3cap_graceful
#print axioms GracefulDiam6.AlphaGlue.alphaGlue_VcapEq4_graceful

section TwoCursorStretchWitnesses
open GracefulDiam6
open GracefulDiam6.TwoCursor

example : stretchTransAll.length = 2235 := stretchTransAll_length
example : stretchEndsAll.length = 203 := stretchEndsAll_length
example : t6AliveIds.length = 34 := t6_alive_count
example : checkStaticGPT 13 6 5 1 10 g9Par g9Rank = true := g9_valid
example : checkStaticGPT 12 7 5 2 11 g10Par g10Rank = true := g10_valid
example : simWalk (-1) 0 [3, 3] [3, 3] g8TermPath = some (1, 4, [0, 0], [0, 0]) := g8_term_base_valid

example : SolvesState16 1 [1, 2, 1, 4] [2, 1, 2, 1] :=
  t6_eq_sound (bL := 0) (bR := 1) rfl (by decide) (by decide)
    (by simp [IsAlt]) (by simp [IsAlt]) (by decide)

example : (wmTree 2 (by decide)).numEdges = 38 := by decide
example : HasDiameter6 (wmTree 2 (by decide)).toGraph ∧
    HasZeroCenteredGraceful 38 (wmTree 2 (by decide)).toGraph .center :=
  twocursor_stretch_Wm_graceful 2 (by decide)
example : (wmTree 3 (by decide)).numEdges = 85 := by decide
example : HasDiameter6 (wmTree 3 (by decide)).toGraph ∧
    HasZeroCenteredGraceful 85 (wmTree 3 (by decide)).toGraph .center :=
  twocursor_stretch_Wm_graceful 3 (by decide)
example : (wmTree 4 (by decide)).numEdges = 152 := by decide
example : HasDiameter6 (wmTree 4 (by decide)).toGraph ∧
    HasZeroCenteredGraceful 152 (wmTree 4 (by decide)).toGraph .center :=
  twocursor_stretch_Wm_graceful 4 (by decide)
example : (wmTree 5 (by decide)).numEdges = 239 := by decide
example : HasDiameter6 (wmTree 5 (by decide)).toGraph ∧
    HasZeroCenteredGraceful 239 (wmTree 5 (by decide)).toGraph .center :=
  twocursor_stretch_Wm_graceful 5 (by decide)
example : (wmTree 6 (by decide)).numEdges = 346 := by decide
example : HasDiameter6 (wmTree 6 (by decide)).toGraph ∧
    HasZeroCenteredGraceful 346 (wmTree 6 (by decide)).toGraph .center :=
  twocursor_stretch_Wm_graceful 6 (by decide)

end TwoCursorStretchWitnesses

#print axioms GracefulDiam6.TwoCursor.stretchTransAll_valid
#print axioms GracefulDiam6.TwoCursor.stretchEndsAll_valid
#print axioms GracefulDiam6.TwoCursor.twocursor_stretch_trans_cert_sound
#print axioms GracefulDiam6.TwoCursor.twocursor_stretch_end_cert_sound
#print axioms GracefulDiam6.TwoCursor.twocursor_stretch_L2_bridge
#print axioms GracefulDiam6.TwoCursor.g9_D4_2223_graceful
#print axioms GracefulDiam6.TwoCursor.g10_D4_2222_graceful
#print axioms GracefulDiam6.TwoCursor.g8_all_odd_r1_graceful
#print axioms GracefulDiam6.TwoCursor.t6_eq_sound
#print axioms GracefulDiam6.TwoCursor.t6_diff1_cleanR_sound
#print axioms GracefulDiam6.TwoCursor.evenPair_R_parity
#print axioms GracefulDiam6.TwoCursor.evenPair_L_parity
#print axioms GracefulDiam6.TwoCursor.twocursor_stretch_Wm_graceful
