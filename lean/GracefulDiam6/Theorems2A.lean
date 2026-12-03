import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Stage2
import GracefulDiam6.Theorems1
import GracefulDiam6.Theorems1B
import GracefulDiam6.Automaton

namespace GracefulDiam6

/-!
# Theorem 2A (Even-Pair All-Odd-`s(w)` Theorem with Height-2 Stars)

Covers all three cases of Section 4 (`k = 0`, odd `k ≥ 1`, even `k ≥ 1`) with arbitrary `r ≥ 0`
center leaves, concluding genuine `HasZeroCenteredGraceful` on `RootedH3Tree`.
-/

private theorem list_drop_append_cons2A {α : Type} (xs ys : List α) (a : α) :
    (xs ++ a :: ys).drop (xs.length + 1) = ys := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp [List.length_cons, Nat.add_assoc, ih]

private theorem list_getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

/-- Theorem 2A Case 1 (`E_A % 4 = 0`): `T1` already has `evA ++ odA`. -/
private theorem theorem2A_k0_E0 (T1 : RootedH3Tree) (evA odA : List BranchA)
    (hk : T1.starsB = []) (hr : T1.centerLeaves = 0)
    (hA1_eq : T1.branchesA = evA ++ odA)
    (hp1 : ∀ a ∈ T1.branchesA, a.p = 0)
    (hs1 : ∀ a ∈ T1.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1)
    (hm_ge3 : 3 ≤ T1.branchesA.length) (hm_odd : T1.branchesA.length % 2 = 1)
    (hE0 : evA.length % 4 = 0)
    (hev_p : ∀ a ∈ evA, 2 ≤ a.stars.length ∧ a.stars.length % 2 = 0)
    (hod_p : ∀ a ∈ odA, 1 ≤ a.stars.length ∧ a.stars.length % 2 = 1) :
    HasZeroCenteredGraceful T1.numEdges T1.toGraph .center := by
  have hEO_len : evA.length + odA.length = T1.branchesA.length := by rw [hA1_eq, List.length_append]
  have hMA_le_SA : (T1.branchesA.map (fun a => a.stars.length)).sum ≤ (T1.branchesA.map (fun a => a.stars.sum)).sum := by
    have h : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    exact h T1.branchesA
  let q := T1.branchesA.length / 2
  let odPre := odA.take (odA.length - 1); let oLast := odA[odA.length - 1]'(by omega)
  have hod_sp : odPre ++ [oLast] = odA := by
    have h1' := List.take_append_drop (odA.length - 1) odA
    have h2' : odA.drop (odA.length - 1) = [oLast] := by
      rw [List.drop_eq_getElem_cons (by omega)]; congr 1
      apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
    rw [h2'] at h1'; exact h1'
  have hMA_ge : 3 ≤ (T1.branchesA.map (fun a => a.stars.length)).sum := by
    have h := list_sum_ge_mul 1 (T1.branchesA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact list_length_pos_of_ne_nil a.stars_ne)
    rw [List.length_map] at h; omega
  have hSA_ge : 3 ≤ (T1.branchesA.map (fun a => a.stars.sum)).sum := by omega
  have hn_eq : T1.numEdges = 2 * q + 1 + (T1.branchesA.map (fun a => a.stars.length)).sum +
      (T1.branchesA.map (fun a => a.stars.sum)).sum := by
    have h := T1.numEdges_pure_eq hr hp1; rw [hk] at h; simp at h; dsimp [q]; omega
  let st0 := BagState.initStar T1.numEdges ⟨T1.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst0 := BagState.initStar_props T1.numEdges ⟨T1.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hL0 : st0.L = q + 1 := by have := hst0.2.2.1; change st0.L = 1 + q at this; omega
  have hR0 : st0.R = T1.numEdges - q - 1 := by have := hst0.2.2.2.1; change st0.R = T1.numEdges - (q + 1) at this; omega
  have hcur0 : st0.cur.val = T1.numEdges := by have := hst0.2.1; change st0.cur = ⟨T1.numEdges, _⟩ at this; rw [this]
  have hmap_sp : (evA.map (fun a => a.stars.length)) ++ (odPre.map (fun a => a.stars.length)) ++ [oLast.stars.length] =
      T1.branchesA.map (fun a => a.stars.length) := by rw [hA1_eq, ← hod_sp]; simp [List.append_assoc]
  have hsum_sp : (evA.map (fun a => a.stars.length)).sum + (odPre.map (fun a => a.stars.length)).sum + oLast.stars.length =
      (T1.branchesA.map (fun a => a.stars.length)).sum := by have := congrArg List.sum hmap_sp; simp at this; omega
  have hdsE_ev : (evA.map (fun a => a.stars.length)).sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum (evA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).2); omega
  have hodP_len : odPre.length = odA.length - 1 := by
    dsimp [odPre]; rw [List.length_take]; omega
  have hdsO_ev : (odPre.map (fun a => a.stars.length)).sum % 2 = 0 := by
    have h := list_sum_map_mod2_const (odPre.map (fun a => a.stars.length)) 1 (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hod_p a (hod_sp ▸ List.mem_append_left _ ha)).2)
    rw [List.length_map, hodP_len] at h; omega
  have hoL_p := hod_p oLast (List.getElem_mem _)
  obtain ⟨stA, hcurA, hLA, hRA, hsumA, hslA0⟩ :=
    stage1_oddBlock_E0 st0 (q + 1) (T1.numEdges - q - 1) 1 T1.numEdges q (evA.length / 4) (odPre.length / 2)
      (evA.map (fun a => a.stars.length)) (odPre.map (fun a => a.stars.length)) oLast.stars.length
      (by rw [List.length_map]; omega)
      (by rw [List.length_map]; dsimp [odPre]; rw [List.length_take]; omega)
      (by dsimp [odPre, q]; rw [List.length_take]; omega)
      (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hev_p a ha)
      (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hod_p a (hod_sp ▸ List.mem_append_left _ ha))
      hoL_p (by omega) (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) hcur0
  rw [hmap_sp] at hslA0
  have hslB : AssignedSlice stA stA T1.starsB (fun _ => False) := by
    rw [hk]; exact AssignedSlice.nil stA (fun _ => False)
  exact pureAB_finish_altL T1 q hr hp1 (Or.inl hs1) st0 stA stA
    (fun x => (1 ≤ x.val ∧ x.val < q + 1) ∨ (T1.numEdges - q - 1 + 1 ≤ x.val ∧ x.val ≤ T1.numEdges)) (fun _ => False)
    hst0.1 hL0 hR0 (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2) (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
    (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun _ h => False.elim h) (fun _ _ h => h) hslA0 hslB (by omega) (by omega) (by omega) hcurA (by omega) (by omega)

/-- Theorem 2A Case 1 (`E_A % 4 = 2`): `T2` already has `o0 :: (evA ++ odRest)`. -/
private theorem theorem2A_k0_E2 (T2 : RootedH3Tree) (o0 : BranchA) (evA odRest : List BranchA)
    (hk : T2.starsB = []) (hr : T2.centerLeaves = 0)
    (hA2_eq : T2.branchesA = o0 :: (evA ++ odRest))
    (hp2 : ∀ a ∈ T2.branchesA, a.p = 0)
    (hs2 : ∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1)
    (hm_ge3 : 3 ≤ T2.branchesA.length) (hm_odd : T2.branchesA.length % 2 = 1)
    (hE2 : evA.length % 4 = 2)
    (ho0_p : 1 ≤ o0.stars.length ∧ o0.stars.length % 2 = 1)
    (hev_p : ∀ a ∈ evA, 2 ≤ a.stars.length ∧ a.stars.length % 2 = 0)
    (hodR_p : ∀ a ∈ odRest, 1 ≤ a.stars.length ∧ a.stars.length % 2 = 1) :
    HasZeroCenteredGraceful T2.numEdges T2.toGraph .center := by
  have hlen_sp : 1 + evA.length + odRest.length = T2.branchesA.length := by rw [hA2_eq]; simp; omega
  have hMA_le_SA : (T2.branchesA.map (fun a => a.stars.length)).sum ≤ (T2.branchesA.map (fun a => a.stars.sum)).sum := by
    have h : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    exact h T2.branchesA
  let q := T2.branchesA.length / 2
  have hMA_ge : 3 ≤ (T2.branchesA.map (fun a => a.stars.length)).sum := by
    have h := list_sum_ge_mul 1 (T2.branchesA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact list_length_pos_of_ne_nil a.stars_ne)
    rw [List.length_map] at h; omega
  have hSA_ge : 3 ≤ (T2.branchesA.map (fun a => a.stars.sum)).sum := by omega
  have hn_eq : T2.numEdges = 2 * q + 1 + (T2.branchesA.map (fun a => a.stars.length)).sum +
      (T2.branchesA.map (fun a => a.stars.sum)).sum := by
    have h := T2.numEdges_pure_eq hr hp2; rw [hk] at h; simp at h; dsimp [q]; omega
  let st0 := BagState.initStar T2.numEdges ⟨T2.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst0 := BagState.initStar_props T2.numEdges ⟨T2.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hL0 : st0.L = q + 1 := by have := hst0.2.2.1; change st0.L = 1 + q at this; omega
  have hR0 : st0.R = T2.numEdges - q - 1 := by have := hst0.2.2.2.1; change st0.R = T2.numEdges - (q + 1) at this; omega
  have hcur0 : st0.cur.val = T2.numEdges := by have := hst0.2.1; change st0.cur = ⟨T2.numEdges, _⟩ at this; rw [this]
  have hmap_sp : o0.stars.length :: ((evA.map (fun a => a.stars.length)) ++ (odRest.map (fun a => a.stars.length))) =
      T2.branchesA.map (fun a => a.stars.length) := by rw [hA2_eq]; simp
  have hsum_sp : o0.stars.length + (evA.map (fun a => a.stars.length)).sum + (odRest.map (fun a => a.stars.length)).sum =
      (T2.branchesA.map (fun a => a.stars.length)).sum := by have := congrArg List.sum hmap_sp; simp at this; omega
  have hdsE_ev : (evA.map (fun a => a.stars.length)).sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum (evA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).2); omega
  have hdsO_ev : (odRest.map (fun a => a.stars.length)).sum % 2 = 0 := by
    have h := list_sum_map_mod2_const (odRest.map (fun a => a.stars.length)) 1 (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hodR_p a ha).2)
    rw [List.length_map] at h; omega
  obtain ⟨stA, hcurA, hLA, hRA, hsumA, hslA0⟩ :=
    stage1_oddBlock_E2 st0 (q + 1) (T2.numEdges - q - 1) 1 T2.numEdges q (evA.length / 4) (odRest.length / 2)
      o0.stars.length (evA.map (fun a => a.stars.length)) (odRest.map (fun a => a.stars.length))
      (by rw [List.length_map]; omega)
      (by rw [List.length_map]; omega)
      (by dsimp [q]; omega)
      ho0_p (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hev_p a ha)
      (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hodR_p a ha)
      (by omega) (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) hcur0
  rw [hmap_sp] at hslA0
  have hslB : AssignedSlice stA stA T2.starsB (fun _ => False) := by
    rw [hk]; exact AssignedSlice.nil stA (fun _ => False)
  exact pureAB_finish_altR T2 q hr hp2 (Or.inl hs2) st0 stA stA
    (fun x => (1 ≤ x.val ∧ x.val < q + 1) ∨ (T2.numEdges - q - 1 + 1 ≤ x.val ∧ x.val ≤ T2.numEdges)) (fun _ => False)
    hst0.1 hL0 hR0 (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2) (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
    (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun _ h => False.elim h) (fun _ _ h => h) hslA0 hslB (by omega) (by omega) (by omega) hcurA (by omega) (by omega)

/-- Theorem 2A Case 1 Core (`r = 0, k = 0`): odd `m ≥ 3`, even `E_A`, all odd `s(w) ≥ 1`. -/
private theorem theorem2A_k0_core (T : RootedH3Tree)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_odd : ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1)
    (hm_ge3 : 3 ≤ T.branchesA.length) (hm_odd : T.branchesA.length % 2 = 1)
    (hEA_even : (T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 2 = 0) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let isEvenA : BranchA → Bool := fun a => a.stars.length % 2 == 0
  let evA := T.branchesA.filter isEvenA
  let odA := T.branchesA.filter (fun a => !isEvenA a)
  have hEO_len : evA.length + odA.length = T.branchesA.length := by
    have h := listFilterPartition_length T.branchesA isEvenA
    dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hev_p : ∀ a ∈ evA, 2 ≤ a.stars.length ∧ a.stars.length % 2 = 0 := fun a ha => by
    rw [List.mem_filter] at ha; have hpos := list_length_pos_of_ne_nil a.stars_ne
    exact ⟨by have := beq_iff_eq.mp ha.2; omega, beq_iff_eq.mp ha.2⟩
  have hod_p : ∀ a ∈ odA, 1 ≤ a.stars.length ∧ a.stars.length % 2 = 1 := fun a ha => by
    rw [List.mem_filter] at ha; have hpos := list_length_pos_of_ne_nil a.stars_ne
    have hm := ha.2; dsimp [isEvenA] at hm; simp at hm; exact ⟨hpos, hm⟩
  apply T.zeroCentered_of_partitionA isEvenA
  let T1 : RootedH3Tree := { branchesA := listFilterPartition T.branchesA isEvenA, starsB := T.starsB,
                             starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
  have hA1_eq : T1.branchesA = evA ++ odA := rfl
  have hmem1 : ∀ a ∈ T1.branchesA, a ∈ T.branchesA := fun a ha => by
    rw [hA1_eq, List.mem_append] at ha; rcases ha with h | h <;> exact (List.mem_filter.mp h).1
  have hp1 : ∀ a ∈ T1.branchesA, a.p = 0 := fun a ha => hp a (hmem1 a ha)
  have hs1 : ∀ a ∈ T1.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1 := fun a ha => hs_odd a (hmem1 a ha)
  have hlen1 : T1.branchesA.length = T.branchesA.length := listFilterPartition_length T.branchesA isEvenA
  have hmod4 : evA.length % 4 = 0 ∨ evA.length % 4 = 2 := by dsimp [evA, isEvenA] at hEA_even ⊢; omega
  rcases hmod4 with hE0 | hE2
  · exact theorem2A_k0_E0 T1 evA odA hk hr hA1_eq hp1 hs1 (by omega) (by omega) hE0 hev_p hod_p
  · rcases ho_eq : odA with _ | ⟨o0, odRest⟩
    · rw [ho_eq] at hEO_len; simp at hEO_len; omega
    · let idxO0 : Fin T1.branchesA.length := ⟨evA.length, by rw [hA1_eq, ho_eq]; simp⟩
      apply T1.zeroCentered_of_moveToFrontA idxO0
      let T2 : RootedH3Tree := { branchesA := listMoveToFront T1.branchesA idxO0, starsB := T1.starsB,
                                 starsB_pos := T1.starsB_pos, centerLeaves := T1.centerLeaves }
      have hA2_eq : T2.branchesA = o0 :: (evA ++ odRest) := by
        dsimp [T2, listMoveToFront, idxO0]
        have hget : T1.branchesA[evA.length]'(by rw [hA1_eq, ho_eq]; simp) = o0 := by
          have h1 := list_getElem_eq_of_eq (show T1.branchesA = evA ++ o0 :: odRest by rw [hA1_eq, ho_eq])
            evA.length (by rw [hA1_eq, ho_eq]; simp) (by simp)
          rw [h1, List.getElem_append_right (Nat.le_refl _)]; simp
        have htk : T1.branchesA.take evA.length = evA := by rw [hA1_eq]; exact List.take_left
        have hdr : T1.branchesA.drop (evA.length + 1) = odRest := by
          rw [hA1_eq, ho_eq]; exact list_drop_append_cons2A evA odRest o0
        rw [hget, htk, hdr]
      have hmem2 : ∀ a ∈ T2.branchesA, a ∈ T.branchesA := fun a ha => by
        rw [hA2_eq] at ha; simp only [List.mem_cons, List.mem_append] at ha
        rcases ha with rfl | h | h
        · exact hmem1 a (by rw [hA1_eq, ho_eq]; simp)
        · exact hmem1 a (by rw [hA1_eq]; exact List.mem_append_left _ h)
        · exact hmem1 a (by rw [hA1_eq, ho_eq]; simp [h])
      have hlen2 : T2.branchesA.length = T.branchesA.length := by dsimp [T2]; rw [listMoveToFront_length, hlen1]
      exact theorem2A_k0_E2 T2 o0 evA odRest hk hr hA2_eq (fun a ha => hp a (hmem2 a ha))
        (fun a ha => hs_odd a (hmem2 a ha)) (by omega) (by omega) hE2
        (hod_p o0 (by rw [ho_eq]; simp)) hev_p (fun a ha => hod_p a (by rw [ho_eq]; simp [ha]))

/-- **Theorem 2A (Even-Pair All-Odd-`s(w)` Theorem with Height-2 Stars)**:
    Covers all three cases of Section 4 (`k = 0`, odd `k ≥ 1`, even `k ≥ 1`) with arbitrary `r ≥ 0`. -/
theorem theorem2A_odd_s_even_pair (T : RootedH3Tree)
    (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_odd : ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1)
    (hm_pos : 1 ≤ T.branchesA.length)
    (hD_ge3 : 3 ≤ T.branchesA.length + T.starsB.length)
    (hD_odd : (T.branchesA.length + T.starsB.length) % 2 = 1)
    (hEA_even : (T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 2 = 0)
    (hcase :
      -- Case 1: k = 0
      T.starsB = [] ∨
      -- Case 2: k ≥ 1 odd, E_B even, and either E_A % 4 = 0 or O_A ≥ 2
      (1 ≤ T.starsB.length ∧ T.starsB.length % 2 = 1 ∧
       (T.starsB.filter (fun t => t % 2 == 0)).length % 2 = 0 ∧
       ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 0 ∨
        2 ≤ (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length)) ∨
      -- Case 3: k ≥ 1 even and E_B % 4 = 0
      (1 ≤ T.starsB.length ∧ T.starsB.length % 2 = 0 ∧
       (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0)) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply lemma2_free_leaf_peeling T
  have hEO_len : (T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length +
      (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length = T.branchesA.length := by
    have h := listFilterPartition_length T.branchesA (fun a => a.stars.length % 2 == 0)
    dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  rcases hcase with hk0 | ⟨hk1, hk_odd, hEB_ev, hEA_or⟩ | ⟨hk1, hk_ev, hEB0⟩
  · have hlenB : T.starsB.length = 0 := by rw [hk0]; rfl
    exact theorem2A_k0_core { T with centerLeaves := 0 } hk0 rfl hp hs_odd (by dsimp only; omega) (by dsimp only; omega) hEA_even
  · apply pureAB_fourCases_core { T with centerLeaves := 0 } rfl hp (Or.inl hs_odd) hm_pos hk1 hD_odd
    dsimp only
    rcases hEA_or with hEA0 | hOA2
    · exact Or.inl ⟨hEA0, by omega, fun hodd => by omega⟩
    · by_cases hEA0 : (T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 0
      · exact Or.inl ⟨hEA0, by omega, fun hodd => by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, hOA2, fun hodd => by omega⟩)
  · apply pureAB_fourCases_core { T with centerLeaves := 0 } rfl hp (Or.inl hs_odd) hm_pos hk1 hD_odd
    dsimp only
    by_cases hEA0 : (T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 0
    · exact Or.inr (Or.inr (Or.inl ⟨hEA0, by omega, Or.inl hEB0⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl hEB0⟩))

end GracefulDiam6
