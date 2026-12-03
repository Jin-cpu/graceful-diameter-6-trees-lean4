import GracefulDiam6

open GracefulDiam6

/-!
  Independent Non-Vacuity & End-to-End Witness Audit (`audit/_lean_nonvacuity_test.lean`).
  Instantiates concrete non-trivial diameter-6 trees (spanning all 4 open gaps + Prop 1 non-α)
  into EVERY main theorem exported by `GracefulDiam6` to verify zero vacuous/contradictory hypotheses.
-/

private def mkA (p : Nat) (stars : List Nat)
    (hne : stars ≠ [] := by decide)
    (hpos : ∀ s ∈ stars, s ≥ 1 := by decide) : BranchA :=
  { p := p, stars := stars, stars_ne := hne, stars_pos := hpos }

-- 1. Witness for Theorem 1A (m=3 odd, all even m_i=(2,2,4), all even s(w), r=1 => even deg(c)=4)
def w1A : Diam6Tree where
  branchesA := [mkA 0 [2, 4], mkA 0 [2, 6], mkA 0 [2, 4, 6, 8]]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 1
  m_ge_two := by decide

theorem witness_1A :
    IsTree w1A.toRootedH3Tree.toGraph ∧
    HasDiameter6 w1A.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful w1A.toRootedH3Tree.numEdges w1A.toRootedH3Tree.toGraph .center :=
  ⟨w1A.toRootedH3Tree.isTree, w1A.hasDiameter6,
   theorem1A_diam6 w1A rfl
     (fun b hb => by simp [w1A, mkA] at hb; rcases hb with rfl | rfl | rfl <;> rfl)
     (fun b hb s hs => by simp [w1A, mkA] at hb; rcases hb with rfl | rfl | rfl <;> (simp at hs; omega))
     (by decide) (by decide)⟩

-- 2. Witness for Theorem 1B (B1 with O_B = 0, E_B = 3 even B-stars, m=4 even A-branches, r=1)
def w1B : RootedH3Tree where
  branchesA := [mkA 0 [2, 4], mkA 0 [2, 6], mkA 0 [4, 4], mkA 0 [2, 8]]
  starsB := [2, 4, 2]
  starsB_pos := by decide
  centerLeaves := 1

theorem witness_1B :
    HasZeroCenteredGraceful w1B.numEdges w1B.toGraph .center :=
  theorem1B_B_stars_all_even_s w1B
    (fun a ha => by simp [w1B, mkA] at ha; rcases ha with rfl | rfl | rfl | rfl <;> rfl)
    (fun a ha s hs => by simp [w1B, mkA] at ha; rcases ha with rfl | rfl | rfl | rfl <;> (simp at hs; omega))
    (by decide) (by decide) (by decide)
    (Or.inl ⟨by decide, by decide, fun _ => by decide⟩)

-- 3. Witness for Theorem 1C Case 3 (m=4 even, O=0, E=4, m_i=(4,2,2,2), all even s(w), r=0)
def w1C : RootedH3Tree where
  branchesA := [mkA 0 [2, 2, 4, 6], mkA 0 [2, 4], mkA 0 [4, 6], mkA 0 [2, 8]]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 0

theorem witness_1C :
    HasZeroCenteredGraceful w1C.numEdges w1C.toGraph .center :=
  theorem1C_even_m_all_even_s w1C rfl
    (fun b hb => by simp [w1C, mkA] at hb; rcases hb with rfl | rfl | rfl | rfl <;> rfl)
    (fun b hb => by simp [w1C, mkA] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide)
    (fun b hb s hs => by simp [w1C, mkA] at hb; rcases hb with rfl | rfl | rfl | rfl <;> (simp at hs; omega))
    (by decide) (by decide)
    (Or.inr (Or.inr ⟨rfl,
      fun b hb => by simp [w1C, mkA] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide,
      ⟨mkA 0 [2, 2, 4, 6], by simp [w1C], by decide⟩⟩))

-- 4. Witness for Theorem 2A (m=3 odd, E_A=2 even L1 branches, all odd s(w), k=0, r=1)
def w2A : RootedH3Tree where
  branchesA := [mkA 0 [1, 3], mkA 0 [3, 5], mkA 0 [1, 3, 5]]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 1

theorem witness_2A :
    HasZeroCenteredGraceful w2A.numEdges w2A.toGraph .center :=
  theorem2A_odd_s_even_pair w2A
    (fun a ha => by simp [w2A, mkA] at ha; rcases ha with rfl | rfl | rfl <;> rfl)
    (fun a ha s hs => by simp [w2A, mkA] at ha; rcases ha with rfl | rfl | rfl <;> (simp at hs; omega))
    (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)

-- 5. Witness for Theorem 2B (all 5 groups active: G_odd + G_mix + G_even + G_L2 (p=2) + G_B, r=1)
-- R0 --G_odd(O=1)--> L1 --G_mix(O=1)--> R0 --G_even(O=1)--> L1 --G_L2(O=1)--> R0 --G_B(O=1)--> L1
def w2B : RootedH3Tree where
  branchesA := [mkA 0 [1, 3, 5], mkA 0 [1, 2, 3], mkA 0 [2, 4, 6], mkA 2 [2, 4, 6]]
  starsB := [3]
  starsB_pos := by decide
  centerLeaves := 1

theorem witness_2B :
    HasZeroCenteredGraceful w2B.numEdges w2B.toGraph .center :=
  theorem2B_mixed_parity_automaton w2B
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ b hb s hs => by
      have hmem : b = mkA 2 [2, 4, 6] := by
        simp [w2B, branchIsL2, mkA] at hb; exact hb
      subst hmem; simp [mkA] at hs; omega)
    .L1 .R0 .L1 .R0 .L1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl ⟨rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩)

-- 6. End-to-End Witness uniting Prop 1 + Cor 2C-2 on `prop1MinimalTree` (n = 14):
--    simultaneously IsTree, HasDiameter6, NO α-labeling, AND 0-centered graceful!
theorem witness_prop1_and_2C2 :
    IsTree prop1MinimalTree.toRootedH3Tree.toGraph ∧
    HasDiameter6 prop1MinimalTree.toRootedH3Tree.toGraph ∧
    (∀ f : H3Vertex prop1MinimalTree.toRootedH3Tree → Fin (prop1MinimalTree.toRootedH3Tree.numEdges + 1),
      ¬ IsAlphaLabeling prop1MinimalTree.toRootedH3Tree.numEdges prop1MinimalTree.toRootedH3Tree.toGraph f) ∧
    HasZeroCenteredGraceful prop1MinimalTree.toRootedH3Tree.numEdges prop1MinimalTree.toRootedH3Tree.toGraph .center := by
  have h := corollary2C2_non_alpha_deg2 prop1MinimalTree rfl rfl rfl
    (fun A hA => by simp [prop1MinimalTree] at hA; rcases hA with rfl | rfl <;> rfl)
    (fun A hA => by simp [prop1MinimalTree] at hA; rcases hA with rfl | rfl <;> rfl)
    (fun A hA s hs => by simp [prop1MinimalTree] at hA; rcases hA with rfl | rfl <;> (simp at hs; omega))
    rfl
  exact ⟨prop1MinimalTree.toRootedH3Tree.isTree, prop1MinimalTree.hasDiameter6, h.1, h.2⟩

-- 7. Witness for Theorem 2C (mixed-parity Mirror-Split with p1 = 1)
def w2C_A1 : BranchA := mkA 1 [1, 2, 4]
def w2C_A2 : BranchA := mkA 0 [1, 2]
def w2C : RootedH3Tree where
  branchesA := [w2C_A1, w2C_A2]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 2

theorem witness_2C_mixed :
    HasZeroCenteredGraceful w2C.numEdges w2C.toGraph .center :=
  theorem2C_mirror_split w2C w2C_A1 w2C_A2 rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

-- 8. Witness for Corollary 2D (mixed-parity, sibling L2-leaves diameter-6 lobster)
def w2D_A1 : BranchA := mkA 2 [1, 2, 4]
def w2D_A2 : BranchA := mkA 3 [4]
def w2D : RootedH3Tree where
  branchesA := [w2D_A1, w2D_A2]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 2

theorem witness_2D_lobster :
    HasGracefulLabeling w2D.numEdges w2D.toGraph :=
  corollary2D_mixed_lobster w2D w2D_A1 w2D_A2 rfl rfl rfl (by decide)

-- 9. Witness for Theorem 2D (wrapping a height-2 star B0 onto a Theorem 1A core)
def w2D_B : RootedH3Tree where
  branchesA := w1A.branchesA
  starsB := [4]
  starsB_pos := by decide
  centerLeaves := 2

theorem witness_2D_wrapB :
    HasGracefulLabeling w2D_B.numEdges w2D_B.toGraph :=
  theorem2D_alpha_wrap_starB w2D_B ⟨0, by decide⟩
    (theorem1A_odd_m_all_even_s
      { branchesA := w1A.branchesA, starsB := [], starsB_pos := by decide, centerLeaves := 0 }
      rfl
      (fun b hb => by simp [w1A, mkA] at hb; rcases hb with rfl | rfl | rfl <;> rfl)
      (fun b hb s hs => by simp [w1A, mkA] at hb; rcases hb with rfl | rfl | rfl <;> (simp at hs; omega))
      (by decide) (by decide))

#print axioms witness_1A
#print axioms witness_1B
#print axioms witness_1C
#print axioms witness_2A
#print axioms witness_2B
#print axioms witness_prop1_and_2C2
#print axioms witness_2C_mixed
#print axioms witness_2D_lobster
#print axioms witness_2D_wrapB
