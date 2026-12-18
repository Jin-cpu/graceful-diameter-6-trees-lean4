import GracefulDiam6.ShiftReflectCore

/-!
# Shift-Reflect Mod-2 Embeddings, Headline Diameter-6 Families, & Corollaries E1–E5

Builds directly on `GracefulDiam6.ShiftReflectCore` (`SRPart`, 7 elementary `O(1)` transition
rules, 3 macro-steps, 7 outer shells, and closed-form partition constructors) to formalize:
1. **Even-Shift & Odd-Shift Mod-2 Embeddings on `RootedH3Tree`**:
   `sr_even_shift_graceful`, `sr_odd_shift_graceful`, and `sr_odd_shallow_graceful` (embedding
   an odd shallow star `[0]^{2h+1}` at `a_0 = 0` via `δ = +1` while keeping `f(.center) = 0`).
2. **Headline Pure-`s=1` & `uniform_11` Diameter-6 Theorems**:
   `sr_even_diam6_graceful`, `uniform11_graceful` (`[[1,1]] * D` for all `D ≥ 2`),
   `pure_s1_even_graceful`, `pure_s1_Ege1_b1_graceful`..`pure_s1_Ege1_b4_graceful` (all `E ≥ 1`
   pure-`s=1` parity branches), and `pure_s1_D4t_graceful` (all-odd `D = 4t`).
3. **Boundary & Rewrite Corollaries E1–E5**:
   - **E1 (`sr_e1_b0_isKCut`, `sr_e1_b0_kcut_graceful`)**: exact `(1, 2M + 1)`-cut at `b_0 = 2M + 1`
     attaching arbitrary `p_0` `L_2`-leaves while keeping `f(.center) = 0` and max label;
   - **E2 (`sr_e2_wrap_starB`, `sr_e2_wrap_caterpillar`, `sr_e2_max_arm_leaves`,
     `sr_e2_max_arm_lift_even`, `sr_e2_max_arm_lift_odd`, `sr_mix_evenD_graceful`)**: free center
     leaves, shallow/caterpillar `α`-wrapping on `c = 0`, max-arm `L_2`-leaf attachment, and
     `r = 0` `EndpointLift` single-star `[s_extra]` attachment at the maximum-label arm (covering
     `F_mix_evenD`);
   - **E3 (`sr_e3_transfer_graceful`, `sr_e3_family_graceful`)**: `(1,1) → (2,0)` Type-1 leaf
     transfer under `u_1 + 3 u_2 = 2M + 3`, proving `[[2, 1^{c_0 - 1}, 0^{2h + 2}]] + [even]^{2k - 1}`;
   - **E4 (`sr_e4_twin_pump_graceful`, `sr_e4_family_graceful`)**: `t = 2(M + h)` even-cut
     twin-star pumping `[1,1] → [1 + q, 1 + q]` when `{1, M} ⊆ B_0`, proving
     `[[1 + q, 1 + q, 0^{2h}]] + [[1,1]]^{2k - 1}`;
   - **E5 (`sr_e5_uniform_isKCut`, `sr_e5_uniform_kcut_graceful`)**: exact interior
     `(6q, 4q - 1)`-cut at `L_2`-star `w = 2q + 1` on `[[1,1]] * (2q)` (`q ≥ 2`), proving
     `[[1 + t, 1]] + [[1,1]]^{2q - 1}` with `f(.center) = 0`.
-/

namespace GracefulDiam6
namespace ShiftReflect

open IntervalCover KCutClosure DoubledForest

/-! ## 3. Even-Shift & Odd-Shift Mod-2 Embeddings on `RootedH3Tree` -/

/-- Height-3 pure-`s=1` branch `(p_leaves, [1]^{\max m 1})`. When `1 ≤ m`, has `m` unit `L_2`-stars. -/
def mkSRBranch (p_leaves m : Nat) : BranchA where
  p := p_leaves
  stars := repOnes (max m 1)
  stars_ne := sr_repOnes_ne_nil (by omega)
  stars_pos := sr_repOnes_pos (max m 1)

private theorem mkSRBranch_numEdges (p_leaves m : Nat) (hm : 1 ≤ m) :
    (mkSRBranch p_leaves m).numEdges = 1 + p_leaves + 2 * m := by
  dsimp [mkSRBranch, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
  rw [sr_repOnes_length, sr_repOnes_sum]; omega

private theorem map_mkSRBranch0_sum :
    ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x) →
      ((xs.map (mkSRBranch 0)).map BranchA.numEdges).sum = xs.length + 2 * xs.sum
  | [], _ => rfl
  | x :: xs, hpos => by
    have hx := hpos x List.mem_cons_self
    have hxs := map_mkSRBranch0_sum xs (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [mkSRBranch_numEdges 0 x hx, hxs]; omega

/-- Tail tree of `bs` (`b`-arms `1..`) followed by `a` (`a`-arms `0..`). -/
def srEvenTailTree (a bs : List Nat) : RootedH3Tree where
  branchesA := bs.map (mkSRBranch 0) ++ a.map (mkSRBranch 0)
  starsB := []
  starsB_pos := by simp
  centerLeaves := 0

/-- Even-shift Mod-2 `RootedH3Tree` for `a` and `b = b0 :: bs` with `2h` `L_2`-leaves on `b_0`
    (placed at head `.aRoot 0` via `EndpointLift.prepend` so `KCutClosure.extAtARootHead` applies
    definitionally when `h = 0`). -/
def srEvenTree (a : List Nat) (b0 : Nat) (bs : List Nat) (h : Nat) : RootedH3Tree :=
  EndpointLift.prepend (mkSRBranch (2 * h) b0) (srEvenTailTree a bs)

private theorem srEvenTree_branches_len (a : List Nat) (b0 : Nat) (bs : List Nat) (h : Nat) :
    (srEvenTree a b0 bs h).branchesA.length = 1 + bs.length + a.length := by
  simp [srEvenTree, EndpointLift.prepend, srEvenTailTree]; omega

private theorem srEvenTree_numEdges (a : List Nat) (b0 : Nat) (bs : List Nat) (h : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y) :
    (srEvenTree a b0 bs h).numEdges =
      2 * (a.sum + (b0 :: bs).sum) + (1 + bs.length + a.length) + 2 * h := by
  dsimp [srEvenTree, EndpointLift.prepend, srEvenTailTree, RootedH3Tree.numEdges]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil]
  rw [mkSRBranch_numEdges (2 * h) b0 hb0, map_mkSRBranch0_sum bs hbs, map_mkSRBranch0_sum a ha]
  omega

private theorem srEvenTree_getElem (a : List Nat) (b0 : Nat) (bs : List Nat) (h i : Nat)
    (hi : i < (srEvenTree a b0 bs h).branchesA.length) :
    (srEvenTree a b0 bs h).branchesA[i]'hi =
      if h0 : i = 0 then mkSRBranch (2 * h) b0
      else if hb : i - 1 < bs.length then mkSRBranch 0 (bs[i - 1]'hb)
      else mkSRBranch 0 (a[i - (1 + bs.length)]'(by rw [srEvenTree_branches_len] at hi; omega)) := by
  cases i with
  | zero => rfl
  | succ i' =>
    have hi' : i' < (bs.map (mkSRBranch 0) ++ a.map (mkSRBranch 0)).length := by
      rw [srEvenTree_branches_len] at hi; simp; omega
    have hcons : ((srEvenTree a b0 bs h).branchesA[i' + 1]'hi) =
        (bs.map (mkSRBranch 0) ++ a.map (mkSRBranch 0))[i']'hi' := rfl
    rw [hcons]
    simp only [Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
    by_cases hb : i' < bs.length
    · rw [dite_true_sr hb, List.getElem_append_left (by simp; exact hb)]
      simp
    · rw [dite_false_sr hb, List.getElem_append_right (by simp; omega)]
      simp; congr 2; omega

private theorem srEvenTree_stars_len (a : List Nat) (b0 : Nat) (bs : List Nat) (h : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (i : Nat) (hi : i < (srEvenTree a b0 bs h).branchesA.length) :
    ((srEvenTree a b0 bs h).branchesA[i]'hi).stars.length =
      if hr : i < (b0 :: bs).length then (b0 :: bs)[i]'hr
      else a[i - (1 + bs.length)]'(by simp only [List.length_cons] at hr; rw [srEvenTree_branches_len] at hi; omega) := by
  rw [srEvenTree_getElem]
  cases i with
  | zero =>
    simp only [dite_true, List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero]
    dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega
  | succ i' =>
    simp only [Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, List.length_cons]
    by_cases hb : i' < bs.length
    · have hh : i' + 1 < bs.length + 1 := by omega
      rw [dite_true_sr hb, dite_true_sr hh]
      have hy : 1 ≤ bs[i']'hb := hbs _ (List.getElem_mem hb)
      dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega
    · have hh : ¬(i' + 1 < bs.length + 1) := by omega
      rw [dite_false_sr hb, dite_false_sr hh]
      have ha_idx : i' + 1 - (1 + bs.length) < a.length := by
        rw [srEvenTree_branches_len] at hi; omega
      have hx : 1 ≤ a[i' + 1 - (1 + bs.length)]'ha_idx := ha _ (List.getElem_mem ha_idx)
      dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega

private theorem srEvenTree_star_pos (a : List Nat) (b0 : Nat) (bs : List Nat) (h : Nat)
    (i : Fin (srEvenTree a b0 bs h).branchesA.length)
    (j : Fin ((srEvenTree a b0 bs h).branchesA[i]).stars.length) :
    0 < ((srEvenTree a b0 bs h).branchesA[i]).stars[j] :=
  ((srEvenTree a b0 bs h).branchesA[i]).stars_pos _ (List.getElem_mem j.isLt)

private theorem sr_diag_even_odd_hit (M h w : Nat) (hw : w < M) :
    ∃ u, 1 ≤ u ∧ u ≤ M ∧ natDist (2 * (u + h)) (2 * (M + h - u) + 1) = 2 * w + 1 := by
  by_cases hpar : (M + w) % 2 = 1
  · refine ⟨(M + w + 1) / 2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega
  · refine ⟨(M - w) / 2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega

private theorem sr_diag_odd_shift_hit (M h w : Nat) (hw : w < M) :
    ∃ u, 1 ≤ u ∧ u ≤ M ∧ natDist (2 * (u + h)) (2 * (M + h + 1 - u) + 1) = 2 * w + 1 := by
  by_cases hpar : (M + w) % 2 = 1
  · refine ⟨(M + 1 - w) / 2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega
  · refine ⟨(M + 2 + w) / 2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega

/-- Raw `Nat` vertex labeling for the Even-Shift Mod-2 embedding on `srEvenTree a b0 bs h`. -/
def srEvenRaw (a : List Nat) (b0 : Nat) (bs : List Nat) (h : Nat)
    (S : SRPart a (b0 :: bs) 0) : H3Vertex (srEvenTree a b0 bs h) → Nat :=
  let M := a.sum + (b0 :: bs).sum
  let nb := 1 + bs.length
  fun
  | .center => 0
  | .l1Leaf _ => 0
  | .bRoot _ => 0
  | .bLeaf _ _ => 0
  | .aRoot i =>
      if i.val < nb then 2 * (M + h + i.val) + 1
      else 2 * (M + h + 1 + (i.val - nb))
  | .aL2Leaf _ k => k.val + 1
  | .aL2Star i j =>
      if i.val < nb then 2 * (M + h - S.uB i.val j.val) + 1
      else 2 * (S.uA (i.val - nb) j.val + h)
  | .aL3Leaf i j _ =>
      if i.val < nb then 2 * (S.uB i.val j.val + h)
      else 2 * (M + h - S.uA (i.val - nb) j.val) + 1

/-- **Theorem SR-Even (`sr_even_shift_graceful`)**:
    Given `S : SRPart a (b0 :: bs) 0` with `(b0 :: bs).length = a.length` or `a.length + 1`,
    `srEvenTree a b0 bs h` admits an explicit graceful labeling `f` with:
    - `(f .center).val = 0`,
    - `(f (.aRoot 0)).val = 2 * (M + h) + 1`,
    - `(f i_max).val = T.numEdges`. -/
theorem sr_even_shift_graceful (a : List Nat) (b0 : Nat) (bs : List Nat) (h : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (S : SRPart a (b0 :: bs) 0) :
    let T := srEvenTree a b0 bs h
    let M := a.sum + (b0 :: bs).sum
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (∀ v, (f v).val = srEvenRaw a b0 bs h S v) ∧
      (f .center).val = 0 ∧
      (f (.aRoot ⟨0, by rw [srEvenTree_branches_len]; omega⟩)).val = 2 * (M + h) + 1 ∧
      (∃ i_max : Fin T.branchesA.length, (f (.aRoot i_max)).val = T.numEdges) := by
  let T := srEvenTree a b0 bs h
  let M := a.sum + (b0 :: bs).sum
  let nb := 1 + bs.length
  let D := nb + a.length
  let fRaw := srEvenRaw a b0 bs h S
  have hsum_b : (b0 :: bs).sum = b0 + bs.sum := List.sum_cons
  have hM_def : M = a.sum + (b0 :: bs).sum := rfl
  have hnb_def : nb = 1 + bs.length := rfl
  have hD_def : D = nb + a.length := rfl
  have hn : T.numEdges = 2 * M + D + 2 * h := srEvenTree_numEdges a b0 bs h ha hb0 hbs
  let iB (r : Nat) (hr : r < (b0 :: bs).length) : Fin T.branchesA.length :=
    ⟨r, by rw [srEvenTree_branches_len]; simp at hr; omega⟩
  let jB (r j : Nat) (hr : r < (b0 :: bs).length) (hj : j < (b0 :: bs)[r]'hr) :
      Fin (T.branchesA[iB r hr]).stars.length :=
    ⟨j, by
      have hsl := srEvenTree_stars_len a b0 bs h ha hb0 hbs r (iB r hr).isLt
      rw [dite_true_sr hr] at hsl
      change j < (T.branchesA[r]'(iB r hr).isLt).stars.length
      rw [hsl]; exact hj⟩
  let iA (p : Nat) (hp : p < a.length) : Fin T.branchesA.length :=
    ⟨nb + p, by rw [srEvenTree_branches_len]; omega⟩
  let jA (p j : Nat) (hp : p < a.length) (hj : j < a[p]'hp) :
      Fin (T.branchesA[iA p hp]).stars.length :=
    ⟨j, by
      have hsl := srEvenTree_stars_len a b0 bs h ha hb0 hbs (nb + p) (iA p hp).isLt
      have hnr : ¬(nb + p < (b0 :: bs).length) := by simp; omega
      rw [dite_false_sr hnr] at hsl
      have hp_eq : nb + p - (1 + bs.length) = p := by omega
      change j < (T.branchesA[nb + p]'(iA p hp).isLt).stars.length
      rw [hsl]; simpa [hp_eq] using hj⟩
  have hf : ∀ x, x ≤ T.numEdges → Hit fRaw x := by
    intro x hx; rw [hn] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨.center, rfl⟩
    · by_cases hxl : x ≤ 2 * h
      · have hi0 : 0 < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
        have hp0 : x - 1 < (T.branchesA[0]'hi0).p := by
          change x - 1 < 2 * h; omega
        refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨x - 1, hp0⟩, ?_⟩
        dsimp [fRaw, srEvenRaw]; omega
      · by_cases hxm : x ≤ 2 * (M + h)
        · by_cases hpar : x % 2 = 0
          · let u := x / 2 - h
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
              dsimp [fRaw, srEvenRaw, iA, jA]
              rw [ite_false_sr (by omega)]
              have hsub : nb + p - nb = p := by omega
              rw [hsub, heq]; dsimp [u]; omega
            · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
                ⟨0, srEvenTree_star_pos a b0 bs h (iB r hr) (jB r j hr hj)⟩, ?_⟩
              have hlt : r < nb := by simp at hr; omega
              dsimp [fRaw, srEvenRaw, iB, jB]
              rw [ite_true_sr hlt, heq]; dsimp [u]; omega
          · let u := M + h - (x - 1) / 2
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
                ⟨0, srEvenTree_star_pos a b0 bs h (iA p hp) (jA p j hp hj)⟩, ?_⟩
              dsimp [fRaw, srEvenRaw, iA, jA]
              rw [ite_false_sr (by omega)]
              have hsub : nb + p - nb = p := by omega
              rw [hsub, heq]; dsimp [u]; omega
            · refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
              have hlt : r < nb := by simp at hr; omega
              dsimp [fRaw, srEvenRaw, iB, jB]
              rw [ite_true_sr hlt, heq]; dsimp [u]; omega
        · by_cases hpar : x % 2 = 1
          · let r := (x - 1) / 2 - (M + h)
            have hr_nb : r < nb := by dsimp [r]; omega
            have hi : r < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
            refine ⟨.aRoot ⟨r, hi⟩, ?_⟩
            dsimp [fRaw, srEvenRaw]
            rw [ite_true_sr hr_nb]; dsimp [r]; omega
          · let p := x / 2 - (M + h + 1)
            have hp_a : p < a.length := by dsimp [p]; omega
            have hi : nb + p < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
            refine ⟨.aRoot ⟨nb + p, hi⟩, ?_⟩
            dsimp [fRaw, srEvenRaw]
            rw [ite_false_sr (by omega)]; dsimp [p]; omega
  have hw : ∀ d, d ≤ T.numEdges → Hit (weight fRaw) d := by
    intro d hd; rw [hn] at hd
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self]⟩
    · by_cases hdm : d ≤ 2 * M
      · by_cases hpar : d % 2 = 0
        · let d0 := d / 2
          rcases S.d_hit d0 (by dsimp [d0]; omega) (by dsimp [d0]; omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · have hbnd := S.a_bound p hp j hj
            refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srEvenRaw, iA, jA]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : nb + p - nb = p := by omega
            rw [hsub]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
          · have hbnd := S.b_bound r hr j hj
            have hlt : r < nb := by simp at hr; omega
            refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srEvenRaw, iB, jB]
            rw [ite_true_sr hlt, ite_true_sr hlt]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
        · obtain ⟨u, hu1, hu2, hdist⟩ := sr_diag_even_odd_hit M h ((d - 1) / 2) (by omega)
          dsimp [M] at hdist
          rcases S.u_hit u hu1 (by omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
              ⟨0, srEvenTree_star_pos a b0 bs h (iA p hp) (jA p j hp hj)⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srEvenRaw, iA, jA]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : nb + p - nb = p := by omega
            rw [hsub, heq, natDist_symm, hdist]; omega
          · have hlt : r < nb := by simp at hr; omega
            refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
              ⟨0, srEvenTree_star_pos a b0 bs h (iB r hr) (jB r j hr hj)⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srEvenRaw, iB, jB]
            rw [ite_true_sr hlt, ite_true_sr hlt, heq, hdist]; omega
      · by_cases hdh : d ≤ 2 * (M + h)
        · have hi0 : 0 < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
          have hp0 : 2 * (M + h) - d < (T.branchesA[0]'hi0).p := by
            change 2 * (M + h) - d < 2 * h; omega
          refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨2 * (M + h) - d, hp0⟩, ?_⟩
          unfold weight; dsimp [H3Vertex.parent, fRaw, srEvenRaw]
          rw [ite_true_sr (by omega)]
          unfold natDist; split <;> omega
        · by_cases hpar : d % 2 = 1
          · let r := (d - 1) / 2 - (M + h)
            have hr_nb : r < nb := by dsimp [r]; omega
            have hi : r < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
            refine ⟨.aRoot ⟨r, hi⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srEvenRaw]
            rw [ite_true_sr hr_nb]; unfold natDist; split <;> (dsimp [r]; omega)
          · let p := d / 2 - (M + h + 1)
            have hp_a : p < a.length := by dsimp [p]; omega
            have hi : nb + p < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
            refine ⟨.aRoot ⟨nb + p, hi⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srEvenRaw]
            rw [ite_false_sr (by omega)]; unfold natDist; split <;> (dsimp [p]; omega)
  refine ⟨mkGracefulFin fRaw hf, isGraceful_of_hits hf hw, fun _ => rfl, rfl, ?_, ?_⟩
  · dsimp [mkGracefulFin, fRaw, srEvenRaw]
    rw [ite_true_sr (by omega)]
  · rcases hlen with heq | hsucc
    · have ha_pos : 1 ≤ a.length := by omega
      have hi : nb + (a.length - 1) < T.branchesA.length := by
        rw [srEvenTree_branches_len]; omega
      refine ⟨⟨nb + (a.length - 1), hi⟩, ?_⟩
      dsimp [mkGracefulFin, fRaw, srEvenRaw]
      rw [ite_false_sr (by omega), hn]; omega
    · have hi : nb - 1 < T.branchesA.length := by
        rw [srEvenTree_branches_len]; omega
      refine ⟨⟨nb - 1, hi⟩, ?_⟩
      dsimp [mkGracefulFin, fRaw, srEvenRaw]
      rw [ite_true_sr (by omega), hn]; omega

/-- Odd-shift deep `RootedH3Tree` for `a = a0 :: as` (`1 ≤ a0`, `2h + 1` `L_2`-leaves on `a_0`)
    and `b`, where `|a| = |b|` or `|a| = |b| + 1`. -/
def srOddDeepTree (a0 : Nat) (as b : List Nat) (h : Nat) : RootedH3Tree :=
  EndpointLift.prepend (mkSRBranch (2 * h + 1) a0) (srEvenTailTree b as)

private theorem srOddDeepTree_branches_len (a0 : Nat) (as b : List Nat) (h : Nat) :
    (srOddDeepTree a0 as b h).branchesA.length = 1 + as.length + b.length := by
  simp [srOddDeepTree, EndpointLift.prepend, srEvenTailTree]; omega

private theorem srOddDeepTree_numEdges (a0 : Nat) (as b : List Nat) (h : Nat)
    (ha0 : 1 ≤ a0) (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y) :
    (srOddDeepTree a0 as b h).numEdges =
      2 * ((a0 :: as).sum + b.sum) + (1 + as.length + b.length) + (2 * h + 1) := by
  dsimp [srOddDeepTree, EndpointLift.prepend, srEvenTailTree, RootedH3Tree.numEdges]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil]
  rw [mkSRBranch_numEdges (2 * h + 1) a0 ha0, map_mkSRBranch0_sum as has, map_mkSRBranch0_sum b hb]
  omega

private theorem srOddDeepTree_stars_len (a0 : Nat) (as b : List Nat) (h : Nat)
    (ha0 : 1 ≤ a0) (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y)
    (i : Nat) (hi : i < (srOddDeepTree a0 as b h).branchesA.length) :
    ((srOddDeepTree a0 as b h).branchesA[i]'hi).stars.length =
      if hp : i < (a0 :: as).length then (a0 :: as)[i]'hp
      else b[i - (1 + as.length)]'(by simp only [List.length_cons] at hp; rw [srOddDeepTree_branches_len] at hi; omega) := by
  cases i with
  | zero =>
    have h0 : ((srOddDeepTree a0 as b h).branchesA[0]'hi) = mkSRBranch (2 * h + 1) a0 := rfl
    rw [h0]
    simp only [List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
    dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega
  | succ i' =>
    have hi' : i' < (as.map (mkSRBranch 0) ++ b.map (mkSRBranch 0)).length := by
      rw [srOddDeepTree_branches_len] at hi; simp; omega
    have hcons : ((srOddDeepTree a0 as b h).branchesA[i' + 1]'hi) =
        (as.map (mkSRBranch 0) ++ b.map (mkSRBranch 0))[i']'hi' := rfl
    rw [hcons]
    simp only [List.length_cons]
    by_cases hp : i' < as.length
    · have hh : i' + 1 < as.length + 1 := by omega
      rw [dite_true_sr hh, List.getElem_append_left (by simp; exact hp)]
      simp only [List.getElem_cons_succ, List.getElem_map]
      have hx : 1 ≤ as[i']'hp := has _ (List.getElem_mem hp)
      dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega
    · have hh : ¬(i' + 1 < as.length + 1) := by omega
      rw [dite_false_sr hh, List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map]
      have hr_lt : i' + 1 - (1 + as.length) < b.length := by
        rw [srOddDeepTree_branches_len] at hi; omega
      have hy : 1 ≤ b[i' + 1 - (1 + as.length)]'hr_lt := hb _ (List.getElem_mem hr_lt)
      have heq_idx : i' - as.length = i' + 1 - (1 + as.length) := by omega
      dsimp [mkSRBranch]; rw [sr_repOnes_length]; simp only [heq_idx]; omega

/-- Raw `Nat` vertex labeling for the Odd-Shift Deep Mod-2 embedding (`p_0 = 2h + 1` on `a_0`). -/
def srOddDeepRaw (a0 : Nat) (as b : List Nat) (h : Nat)
    (S : SRPart (a0 :: as) b 0) : H3Vertex (srOddDeepTree a0 as b h) → Nat :=
  let M := (a0 :: as).sum + b.sum
  let na := 1 + as.length
  fun
  | .center => 0
  | .l1Leaf _ => 0
  | .bRoot _ => 0
  | .bLeaf _ _ => 0
  | .aRoot i =>
      if i.val < na then 2 * (M + h + 1 + i.val)
      else 2 * (M + h + 1 + (i.val - na)) + 1
  | .aL2Leaf _ k => k.val + 1
  | .aL2Star i j =>
      if i.val < na then 2 * (S.uA i.val j.val + h)
      else 2 * (M + h + 1 - S.uB (i.val - na) j.val) + 1
  | .aL3Leaf i j _ =>
      if i.val < na then 2 * (M + h + 1 - S.uA i.val j.val) + 1
      else 2 * (S.uB (i.val - na) j.val + h)

/-- **Theorem SR-OddDeep (`sr_odd_shift_graceful`)**:
    Given `S : SRPart (a0 :: as) b 0` with `(a0 :: as).length = b.length` or `b.length + 1`,
    `srOddDeepTree a0 as b h` (`p_0 = 2h + 1` `L_2`-leaves on `a_0`) admits a 0-centered graceful
    labeling `f` (`(f .center).val = 0`). -/
theorem sr_odd_shift_graceful (a0 : Nat) (as b : List Nat) (h : Nat)
    (ha0 : 1 ≤ a0) (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y)
    (hlen : 1 + as.length = b.length ∨ 1 + as.length = b.length + 1)
    (S : SRPart (a0 :: as) b 0) :
    let T := srOddDeepTree a0 as b h
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (∀ v, (f v).val = srOddDeepRaw a0 as b h S v) ∧
      (f .center).val = 0 := by
  let T := srOddDeepTree a0 as b h
  let M := (a0 :: as).sum + b.sum
  let na := 1 + as.length
  let D := na + b.length
  let fRaw := srOddDeepRaw a0 as b h S
  have hsum_a : (a0 :: as).sum = a0 + as.sum := List.sum_cons
  have hM_def : M = (a0 :: as).sum + b.sum := rfl
  have hna_def : na = 1 + as.length := rfl
  have hD_def : D = na + b.length := rfl
  have hn : T.numEdges = 2 * M + D + (2 * h + 1) := srOddDeepTree_numEdges a0 as b h ha0 has hb
  let iA (p : Nat) (hp : p < (a0 :: as).length) : Fin T.branchesA.length :=
    ⟨p, by rw [srOddDeepTree_branches_len]; simp at hp; omega⟩
  let jA (p j : Nat) (hp : p < (a0 :: as).length) (hj : j < (a0 :: as)[p]'hp) :
      Fin (T.branchesA[iA p hp]).stars.length :=
    ⟨j, by
      have hsl := srOddDeepTree_stars_len a0 as b h ha0 has hb p (iA p hp).isLt
      rw [dite_true_sr hp] at hsl
      change j < (T.branchesA[p]'(iA p hp).isLt).stars.length
      rw [hsl]; exact hj⟩
  let iB (r : Nat) (hr : r < b.length) : Fin T.branchesA.length :=
    ⟨na + r, by rw [srOddDeepTree_branches_len]; omega⟩
  let jB (r j : Nat) (hr : r < b.length) (hj : j < b[r]'hr) :
      Fin (T.branchesA[iB r hr]).stars.length :=
    ⟨j, by
      have hsl := srOddDeepTree_stars_len a0 as b h ha0 has hb (na + r) (iB r hr).isLt
      have hnp : ¬(na + r < (a0 :: as).length) := by simp; omega
      rw [dite_false_sr hnp] at hsl
      have hr_eq : na + r - (1 + as.length) = r := by omega
      change j < (T.branchesA[na + r]'(iB r hr).isLt).stars.length
      rw [hsl]; simpa [hr_eq] using hj⟩
  have hf : ∀ x, x ≤ T.numEdges → Hit fRaw x := by
    intro x hx; rw [hn] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨.center, rfl⟩
    · by_cases hxl : x ≤ 2 * h + 1
      · have hi0 : 0 < T.branchesA.length := by rw [srOddDeepTree_branches_len]; omega
        have hp0 : x - 1 < (T.branchesA[0]'hi0).p := by
          change x - 1 < 2 * h + 1; omega
        refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨x - 1, hp0⟩, ?_⟩
        dsimp [fRaw, srOddDeepRaw]; omega
      · by_cases hxm : x ≤ 2 * (M + h) + 1
        · by_cases hpar : x % 2 = 0
          · let u := x / 2 - h
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · have hlt : p < na := by simp at hp; omega
              refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
              dsimp [fRaw, srOddDeepRaw, iA, jA]
              rw [ite_true_sr hlt, heq]; dsimp [u]; omega
            · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
                ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
              dsimp [fRaw, srOddDeepRaw, iB, jB]
              rw [ite_false_sr (by omega)]
              have hsub : na + r - na = r := by omega
              rw [hsub, heq]; dsimp [u]; omega
          · let u := M + h + 1 - (x - 1) / 2
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · have hlt : p < na := by simp at hp; omega
              refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
                ⟨0, (T.branchesA[iA p hp]).stars_pos _ (List.getElem_mem (jA p j hp hj).isLt)⟩, ?_⟩
              dsimp [fRaw, srOddDeepRaw, iA, jA]
              rw [ite_true_sr hlt, heq]; dsimp [u]; omega
            · refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
              dsimp [fRaw, srOddDeepRaw, iB, jB]
              rw [ite_false_sr (by omega)]
              have hsub : na + r - na = r := by omega
              rw [hsub, heq]; dsimp [u]; omega
        · by_cases hpar : x % 2 = 0
          · let p := x / 2 - (M + h + 1)
            have hp_na : p < na := by dsimp [p]; omega
            have hi : p < T.branchesA.length := by rw [srOddDeepTree_branches_len]; omega
            refine ⟨.aRoot ⟨p, hi⟩, ?_⟩
            dsimp [fRaw, srOddDeepRaw]
            rw [ite_true_sr hp_na]; dsimp [p]; omega
          · let r := (x - 1) / 2 - (M + h + 1)
            have hr_b : r < b.length := by dsimp [r]; omega
            have hi : na + r < T.branchesA.length := by rw [srOddDeepTree_branches_len]; omega
            refine ⟨.aRoot ⟨na + r, hi⟩, ?_⟩
            dsimp [fRaw, srOddDeepRaw]
            rw [ite_false_sr (by omega)]; dsimp [r]; omega
  have hw : ∀ d, d ≤ T.numEdges → Hit (weight fRaw) d := by
    intro d hd; rw [hn] at hd
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self]⟩
    · by_cases hdm : d ≤ 2 * M
      · by_cases hpar : d % 2 = 0
        · let d0 := d / 2
          rcases S.d_hit d0 (by dsimp [d0]; omega) (by dsimp [d0]; omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · have hbnd := S.a_bound p hp j hj
            have hlt : p < na := by simp at hp; omega
            refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srOddDeepRaw, iA, jA]
            rw [ite_true_sr hlt, ite_true_sr hlt]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
          · have hbnd := S.b_bound r hr j hj
            refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srOddDeepRaw, iB, jB]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : na + r - na = r := by omega
            rw [hsub]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
        · obtain ⟨u, hu1, hu2, hdist⟩ := sr_diag_odd_shift_hit M h ((d - 1) / 2) (by omega)
          dsimp [M] at hdist
          rcases S.u_hit u hu1 (by omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · have hlt : p < na := by simp at hp; omega
            refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
              ⟨0, (T.branchesA[iA p hp]).stars_pos _ (List.getElem_mem (jA p j hp hj).isLt)⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srOddDeepRaw, iA, jA]
            rw [ite_true_sr hlt, ite_true_sr hlt, heq, natDist_symm, hdist]; omega
          · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
              ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srOddDeepRaw, iB, jB]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : na + r - na = r := by omega
            rw [hsub, heq, hdist]; omega
      · by_cases hdh : d ≤ 2 * (M + h) + 1
        · have hi0 : 0 < T.branchesA.length := by rw [srOddDeepTree_branches_len]; omega
          have hp0 : 2 * (M + h) + 1 - d < (T.branchesA[0]'hi0).p := by
            change 2 * (M + h) + 1 - d < 2 * h + 1; omega
          refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨2 * (M + h) + 1 - d, hp0⟩, ?_⟩
          unfold weight; dsimp [H3Vertex.parent, fRaw, srOddDeepRaw]
          rw [ite_true_sr (by omega)]
          unfold natDist; split <;> omega
        · by_cases hpar : d % 2 = 0
          · let p := d / 2 - (M + h + 1)
            have hp_na : p < na := by dsimp [p]; omega
            have hi : p < T.branchesA.length := by rw [srOddDeepTree_branches_len]; omega
            refine ⟨.aRoot ⟨p, hi⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srOddDeepRaw]
            rw [ite_true_sr hp_na]; unfold natDist; split <;> (dsimp [p]; omega)
          · let r := (d - 1) / 2 - (M + h + 1)
            have hr_b : r < b.length := by dsimp [r]; omega
            have hi : na + r < T.branchesA.length := by rw [srOddDeepTree_branches_len]; omega
            refine ⟨.aRoot ⟨na + r, hi⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srOddDeepRaw]
            rw [ite_false_sr (by omega)]; unfold natDist; split <;> (dsimp [r]; omega)
  exact ⟨mkGracefulFin fRaw hf, isGraceful_of_hits hf hw, fun _ => rfl, rfl⟩

/-- Odd-shift shallow-star `RootedH3Tree` (`a_0 = 0` with `2h + 1` leaves placed in `starsB = [2h + 1]`),
    paired with `S : SRPart as b 1` (`δ = +1`, `b.length = as.length` or `as.length + 1`). -/
def srOddShallowTree (as b : List Nat) (h : Nat) : RootedH3Tree where
  branchesA := as.map (mkSRBranch 0) ++ b.map (mkSRBranch 0)
  starsB := [2 * h + 1]
  starsB_pos := fun _ ht => by simp at ht; omega
  centerLeaves := 0

private theorem srOddShallowTree_numEdges (as b : List Nat) (h : Nat)
    (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y) :
    (srOddShallowTree as b h).numEdges =
      2 * (as.sum + b.sum) + (1 + as.length + b.length) + (2 * h + 1) := by
  dsimp [srOddShallowTree, RootedH3Tree.numEdges]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [map_mkSRBranch0_sum as has, map_mkSRBranch0_sum b hb]
  omega

private theorem srOddShallowTree_stars_len (as b : List Nat) (h : Nat)
    (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y)
    (i : Nat) (hi : i < (srOddShallowTree as b h).branchesA.length) :
    ((srOddShallowTree as b h).branchesA[i]'hi).stars.length =
      if hp : i < as.length then as[i]'hp
      else b[i - as.length]'(by simp [srOddShallowTree] at hi; omega) := by
  have hi' : i < (as.map (mkSRBranch 0) ++ b.map (mkSRBranch 0)).length := hi
  have heq : ((srOddShallowTree as b h).branchesA[i]'hi) =
      (as.map (mkSRBranch 0) ++ b.map (mkSRBranch 0))[i]'hi' := rfl
  rw [heq]
  by_cases hp : i < as.length
  · rw [dite_true_sr hp, List.getElem_append_left (by simp; exact hp)]
    simp only [List.getElem_map]
    have hx : 1 ≤ as[i]'hp := has _ (List.getElem_mem hp)
    dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega
  · rw [dite_false_sr hp, List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_map, List.length_map]
    have hr_lt : i - as.length < b.length := by simp at hi'; omega
    have hy : 1 ≤ b[i - as.length]'hr_lt := hb _ (List.getElem_mem hr_lt)
    dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega

/-- **Theorem SR-OddShallow (`sr_odd_shallow_graceful`)**:
    Given `S : SRPart as b 1` (`δ = +1`) with `b.length = as.length` or `as.length + 1`,
    embedding an odd shallow star `B_{2h + 1}` at `a_0 = 0` (`2(M + h + 1)`) yields an explicit
    0-centered graceful labeling of `srOddShallowTree as b h` (`(f .center).val = 0`)! -/
theorem sr_odd_shallow_graceful (as b : List Nat) (h : Nat)
    (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y)
    (hlen : b.length = as.length ∨ b.length = as.length + 1)
    (S : SRPart as b 1) :
    let T := srOddShallowTree as b h
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (f .center).val = 0 := by
  let T := srOddShallowTree as b h
  let M := as.sum + b.sum
  let D := 1 + as.length + b.length
  have hM_def : M = as.sum + b.sum := rfl
  have hD_def : D = 1 + as.length + b.length := rfl
  have hn : T.numEdges = 2 * M + D + (2 * h + 1) := srOddShallowTree_numEdges as b h has hb
  let fRaw : H3Vertex T → Nat
    | .center => 0
    | .l1Leaf _ => 0
    | .bRoot _ => 2 * (M + h + 1)
    | .bLeaf _ k => k.val + 1
    | .aRoot i =>
        if i.val < as.length then 2 * (M + h + 2 + i.val)
        else 2 * (M + h + 1 + (i.val - as.length)) + 1
    | .aL2Leaf _ _ => 0
    | .aL2Star i j =>
        if i.val < as.length then 2 * (S.uA i.val j.val + h)
        else 2 * (M + h + 1 - S.uB (i.val - as.length) j.val) + 1
    | .aL3Leaf i j _ =>
        if i.val < as.length then 2 * (M + h + 1 - S.uA i.val j.val) + 1
        else 2 * (S.uB (i.val - as.length) j.val + h)
  let iA (p : Nat) (hp : p < as.length) : Fin T.branchesA.length :=
    ⟨p, by simp [T, srOddShallowTree]; omega⟩
  let jA (p j : Nat) (hp : p < as.length) (hj : j < as[p]'hp) :
      Fin (T.branchesA[iA p hp]).stars.length :=
    ⟨j, by
      have hsl := srOddShallowTree_stars_len as b h has hb p (iA p hp).isLt
      rw [dite_true_sr hp] at hsl
      change j < (T.branchesA[p]'(iA p hp).isLt).stars.length
      rw [hsl]; exact hj⟩
  let iB (r : Nat) (hr : r < b.length) : Fin T.branchesA.length :=
    ⟨as.length + r, by simp [T, srOddShallowTree]; omega⟩
  let jB (r j : Nat) (hr : r < b.length) (hj : j < b[r]'hr) :
      Fin (T.branchesA[iB r hr]).stars.length :=
    ⟨j, by
      have hsl := srOddShallowTree_stars_len as b h has hb (as.length + r) (iB r hr).isLt
      rw [dite_false_sr (by omega)] at hsl
      have hr_eq : as.length + r - as.length = r := by omega
      change j < (T.branchesA[as.length + r]'(iB r hr).isLt).stars.length
      rw [hsl]; simpa [hr_eq] using hj⟩
  have hf : ∀ x, x ≤ T.numEdges → Hit fRaw x := by
    intro x hx; rw [hn] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨.center, rfl⟩
    · by_cases hxl : x ≤ 2 * h + 1
      · refine ⟨.bLeaf ⟨0, Nat.zero_lt_one⟩ ⟨x - 1, by change x - 1 < 2 * h + 1; omega⟩, ?_⟩
        dsimp [fRaw]; omega
      · by_cases hxm : x ≤ 2 * (M + h) + 1
        · by_cases hpar : x % 2 = 0
          · let u := x / 2 - h
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
              dsimp [fRaw, iA, jA]; rw [ite_true_sr hp, heq]; dsimp [u]; omega
            · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
                ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
              dsimp [fRaw, iB, jB]; rw [ite_false_sr (by omega)]
              have hsub : as.length + r - as.length = r := by omega
              rw [hsub, heq]; dsimp [u]; omega
          · let u := M + h + 1 - (x - 1) / 2
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
                ⟨0, (T.branchesA[iA p hp]).stars_pos _ (List.getElem_mem (jA p j hp hj).isLt)⟩, ?_⟩
              dsimp [fRaw, iA, jA]; rw [ite_true_sr hp, heq]; dsimp [u]; omega
            · refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
              dsimp [fRaw, iB, jB]; rw [ite_false_sr (by omega)]
              have hsub : as.length + r - as.length = r := by omega
              rw [hsub, heq]; dsimp [u]; omega
        · by_cases hxb : x = 2 * (M + h + 1)
          · subst hxb; exact ⟨.bRoot ⟨0, Nat.zero_lt_one⟩, rfl⟩
          · by_cases hpar : x % 2 = 0
            · let p := x / 2 - (M + h + 2)
              have hp_as : p < as.length := by dsimp [p]; omega
              have hi : p < T.branchesA.length := by simp [T, srOddShallowTree]; omega
              refine ⟨.aRoot ⟨p, hi⟩, ?_⟩
              dsimp [fRaw]; rw [ite_true_sr hp_as]; dsimp [p]; omega
            · let r := (x - 1) / 2 - (M + h + 1)
              have hr_b : r < b.length := by dsimp [r]; omega
              have hi : as.length + r < T.branchesA.length := by simp [T, srOddShallowTree]; omega
              refine ⟨.aRoot ⟨as.length + r, hi⟩, ?_⟩
              dsimp [fRaw]; rw [ite_false_sr (by omega)]; dsimp [r]; omega
  have hw : ∀ d, d ≤ T.numEdges → Hit (weight fRaw) d := by
    intro d hd; rw [hn] at hd
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self]⟩
    · by_cases hdm : d ≤ 2 * M
      · by_cases hpar : d % 2 = 0
        · let d0 := d / 2
          rcases S.d_hit d0 (by dsimp [d0]; omega) (by dsimp [d0]; omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · have hbnd := S.a_bound p hp j hj
            refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, iA, jA]
            rw [ite_true_sr hp, ite_true_sr hp]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
          · have hbnd := S.b_bound r hr j hj
            refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, iB, jB]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : as.length + r - as.length = r := by omega
            rw [hsub]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
        · obtain ⟨u, hu1, hu2, hdist⟩ := sr_diag_odd_shift_hit M h ((d - 1) / 2) (by omega)
          rcases S.u_hit u hu1 (by omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
              ⟨0, (T.branchesA[iA p hp]).stars_pos _ (List.getElem_mem (jA p j hp hj).isLt)⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, iA, jA]
            rw [ite_true_sr hp, ite_true_sr hp, heq, natDist_symm]; omega
          · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
              ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, iB, jB]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : as.length + r - as.length = r := by omega
            rw [hsub, heq]; omega
      · by_cases hdh : d ≤ 2 * (M + h) + 1
        · refine ⟨.bLeaf ⟨0, Nat.zero_lt_one⟩
            ⟨2 * (M + h) + 1 - d, by change 2 * (M + h) + 1 - d < 2 * h + 1; omega⟩, ?_⟩
          unfold weight; dsimp [H3Vertex.parent, fRaw]
          unfold natDist; split <;> omega
        · by_cases hdb : d = 2 * (M + h + 1)
          · subst hdb
            refine ⟨.bRoot ⟨0, Nat.zero_lt_one⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, natDist]
          · by_cases hpar : d % 2 = 0
            · let p := d / 2 - (M + h + 2)
              have hp_as : p < as.length := by dsimp [p]; omega
              have hi : p < T.branchesA.length := by simp [T, srOddShallowTree]; omega
              refine ⟨.aRoot ⟨p, hi⟩, ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw]
              rw [ite_true_sr hp_as]; unfold natDist; split <;> (dsimp [p]; omega)
            · let r := (d - 1) / 2 - (M + h + 1)
              have hr_b : r < b.length := by dsimp [r]; omega
              have hi : as.length + r < T.branchesA.length := by simp [T, srOddShallowTree]; omega
              refine ⟨.aRoot ⟨as.length + r, hi⟩, ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw]
              rw [ite_false_sr (by omega)]; unfold natDist; split <;> (dsimp [r]; omega)
  exact ⟨mkGracefulFin fRaw hf, isGraceful_of_hits hf hw, rfl⟩

/-! ## 4. Headline Pure-`s=1` & `uniform_11` Diameter-6 Theorems -/

/-- Attach `r ≥ 0` center leaves onto any 0-centered graceful `RootedH3Tree` while preserving
    `f(.center) = 0`. -/
private theorem zeroCentered_addCenterLeaves (T₀ : RootedH3Tree) (r : Nat)
    (hzc : HasZeroCenteredGraceful T₀.numEdges T₀.toGraph .center) :
    HasZeroCenteredGraceful (addCenterLeaves T₀ r).numEdges
      (addCenterLeaves T₀ r).toGraph .center := by
  obtain ⟨f₀, hf₀, hc₀⟩ := hzc
  let E := extAtCenter T₀ r
  obtain ⟨f₁, hf₁, hemb, _⟩ := E.kCut_graceful hf₀ (isKCut_top T₀ f₀) (Or.inl (by omega))
  refine ⟨f₁, hf₁, ?_⟩
  have h1 : E.embed .center = .center := rfl
  rw [← h1, hemb .center, hc₀, shiftAt_lt (by omega)]

/-- Canonical diameter-6 tree for `(a, b0 :: bs)` with `2h` `L_2`-leaves on `b_0` and `r` center leaves. -/
def srEvenDiam6 (a : List Nat) (b0 : Nat) (bs : List Nat) (h r : Nat)
    (hD : 1 ≤ bs.length + a.length) : Diam6Tree where
  toRootedH3Tree := addCenterLeaves (srEvenTree a b0 bs h) r
  m_ge_two := by
    dsimp [addCenterLeaves]
    rw [srEvenTree_branches_len]; omega

/-- Master 0-centered diameter-6 wrapper for any `SRPart a (b0 :: bs) 0` (`D ≥ 2`). -/
theorem sr_even_diam6_graceful (a : List Nat) (b0 : Nat) (bs : List Nat) (h r : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hD : 1 ≤ bs.length + a.length)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (S : SRPart a (b0 :: bs) 0) :
    let T := srEvenDiam6 a b0 bs h r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  let T := srEvenDiam6 a b0 bs h r hD
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨f₀, hf₀, _, hc₀, _, _⟩ := sr_even_shift_graceful a b0 bs h ha hb0 hbs hlen S
  exact zeroCentered_addCenterLeaves (srEvenTree a b0 bs h) r ⟨f₀, hf₀, hc₀⟩

/-- Canonical `[[1, 1]] * D` + `r` center-leaves diameter-6 tree (`D ≥ 2`). -/
def uniform11Diam6 (D r : Nat) (hD : 2 ≤ D) : Diam6Tree :=
  srEvenDiam6 (repTwos (D / 2)) 2 (repTwos ((D + 1) / 2 - 1)) 0 r
    (by rw [repTwos_length, repTwos_length]; omega)

/-- **Headline Theorem (`uniform11_graceful`)**:
    Every `[[1, 1]] * D` (`D ≥ 2`, even or odd!) with `r ≥ 0` center leaves has exact diameter 6
    and admits a 0-centered graceful labeling. -/
theorem uniform11_graceful (D r : Nat) (hD : 2 ≤ D) :
    let T := uniform11Diam6 D r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  have hb_eq : 2 :: repTwos ((D + 1) / 2 - 1) = repTwos ((D + 1) / 2) := by
    have hpos : 1 ≤ (D + 1) / 2 := by omega
    cases hsub : (D + 1) / 2 with
    | zero => omega
    | succ _ => simp [repTwos]
  have S := (sr_uniform11_part D hD).cast rfl hb_eq.symm rfl
  exact sr_even_diam6_graceful (repTwos (D / 2)) 2 (repTwos ((D + 1) / 2 - 1)) 0 r
    (repTwos_pos (D / 2)) (by omega)
    (repTwos_pos ((D + 1) / 2 - 1))
    (by rw [repTwos_length, repTwos_length]; omega)
    (by rw [repTwos_length, repTwos_length]; omega)
    S

/-- **Headline Theorem (`pure_s1_even_graceful`)**:
    All-even (`O = 0, E ≥ 2`) pure-`s=1` diameter-6 family (`peel_even_d0`), with `r ≥ 0` center leaves. -/
theorem pure_s1_even_graceful (b0 r : Nat) (a bs : List Nat)
    (ha_pos : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs_pos : ∀ y ∈ bs, 1 ≤ y)
    (hD : 1 ≤ bs.length + a.length)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (hint : InterleavedEven (b0 :: bs) a) :
    let T := srEvenDiam6 a b0 bs 0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  sr_even_diam6_graceful a b0 bs 0 r ha_pos hb0 hbs_pos hD hlen (peel_even_d0 a (b0 :: bs) hint)

/-- **Headline Theorem (`pure_s1_Ege1_b1_graceful`)**:
    Universal `E ≥ 1, O = 2t + 1` pure-`s=1` branch 1 (with arbitrary `r ≥ 0` center leaves). -/
theorem pure_s1_Ege1_b1_graceful (ka0 kb0 r : Nat) (kas kbs remA remB : List Nat)
    (hkb0 : 1 ≤ kb0) (hlen_o : kas.length = kbs.length)
    (ha_rem : ∀ x ∈ remA, 1 ≤ x) (hb_rem : ∀ y ∈ remB, 1 ≤ y)
    (hlen_e : remB.length = remA.length ∨ remB.length = remA.length + 1)
    (hint : InterleavedEven remB remA) :
    let a : List Nat := (2 * ka0 + 1) :: (kas.map (fun k => 2 * k + 1) ++ remA)
    let bs : List Nat := kbs.map (fun k => 2 * k + 1) ++ remB
    have hD : 1 ≤ bs.length + a.length := by dsimp [a, bs]; simp; omega
    let T := srEvenDiam6 a (2 * kb0) bs 0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  intro a bs hD T
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · omega
    · rcases List.mem_append.mp hrest with h1 | h2
      · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; omega
      · exact ha_rem x h2
  have hbs_pos : ∀ y ∈ bs, 1 ≤ y := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; omega
    · exact hb_rem y h2
  have hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1 := by
    dsimp [a, bs]; simp; omega
  exact sr_even_diam6_graceful a (2 * kb0) bs 0 r ha_pos (by omega) hbs_pos hD hlen
    (sr_Ege1_branch1 ka0 kb0 kas kbs remA remB hlen_o hint)

/-- **Headline Theorem (`pure_s1_Ege1_b2_graceful`)**:
    Universal `E = 1, O = 2t + 2` pure-`s=1` branch 2 (with arbitrary `r ≥ 0` center leaves). -/
theorem pure_s1_Ege1_b2_graceful (ka0 kb0 klast r : Nat) (kas kbs : List Nat)
    (hlen_o : kas.length = kbs.length) :
    let a : List Nat := (2 * ka0 + 1) :: kas.map (fun k => 2 * k + 1)
    let bs : List Nat := kbs.map (fun k => 2 * k + 1) ++ [2 * klast + 1]
    have hD : 1 ≤ bs.length + a.length := by dsimp [a, bs]; simp; omega
    let T := srEvenDiam6 a (2 * kb0 + 2) bs 0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  intro a bs hD T
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h1
    · omega
    · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; omega
  have hbs_pos : ∀ y ∈ bs, 1 ≤ y := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; omega
    · simp at h2; omega
  have hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1 := by
    dsimp [a, bs]; simp; omega
  exact sr_even_diam6_graceful a (2 * kb0 + 2) bs 0 r ha_pos (by omega) hbs_pos hD hlen
    (sr_Ege1_branch2 ka0 kb0 klast kas kbs hlen_o)

/-- **Headline Theorem (`pure_s1_Ege1_b3_graceful`)**:
    Universal `E ≥ 2` even, `O = 2t + 2` pure-`s=1` branch 3 (with arbitrary `r ≥ 0` center leaves). -/
theorem pure_s1_Ege1_b3_graceful (ke0 b0 r : Nat) (kas kbs remA remB bs_tail : List Nat)
    (hke0 : 1 ≤ ke0) (hb0 : 1 ≤ b0) (hlen_o : kas.length = kbs.length)
    (ha_rem : ∀ x ∈ remA, 1 ≤ x) (hbs_pos : ∀ y ∈ bs_tail, 1 ≤ y)
    (hremB_eq : b0 :: bs_tail = kbs.map (fun k => 2 * k + 1) ++ remB)
    (hlen_e : remB.length = remA.length + 1 ∨ remB.length = remA.length + 2)
    (hint : InterleavedEven remB remA) :
    let a : List Nat := (2 * ke0) :: (kas.map (fun k => 2 * k + 1) ++ remA)
    have hD : 1 ≤ bs_tail.length + a.length := by dsimp [a]; simp; omega
    let T := srEvenDiam6 a b0 bs_tail 0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  intro a hD T
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · omega
    · rcases List.mem_append.mp hrest with h1 | h2
      · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; omega
      · exact ha_rem x h2
  have hlen_b : 1 + bs_tail.length = kbs.length + remB.length := by
    have := congrArg List.length hremB_eq; simp at this; omega
  have hlen : 1 + bs_tail.length = a.length ∨ 1 + bs_tail.length = a.length + 1 := by
    dsimp [a]; simp; omega
  have S := (sr_Ege1_branch3 ke0 kas kbs remA remB hlen_o hint).cast rfl hremB_eq.symm rfl
  exact sr_even_diam6_graceful a b0 bs_tail 0 r ha_pos hb0 hbs_pos hD hlen S

/-- **Headline Theorem (`pure_s1_Ege1_b4_graceful`)**:
    Universal `E = 2s + 1 ≥ 3`, `O = 2t + 2` pure-`s=1` branch 4 (with arbitrary `r ≥ 0` center leaves). -/
theorem pure_s1_Ege1_b4_graceful (ka0 ke0 ke1 ke2 klast r : Nat) (kas kbs remA remB : List Nat)
    (hke0 : 1 ≤ ke0) (hke2 : 1 ≤ ke2) (hlen_o : kas.length = kbs.length)
    (ha_rem : ∀ x ∈ remA, 1 ≤ x) (hb_rem : ∀ y ∈ remB, 1 ≤ y)
    (hlen_e : remB.length = remA.length ∨ remA.length = remB.length + 1)
    (hint : InterleavedEven remB remA) :
    let a : List Nat := (2 * ka0 + 1) :: (kas.map (fun k => 2 * k + 1) ++ ((2 * ke1 + 2) :: remA))
    let bs : List Nat := kbs.map (fun k => 2 * k + 1) ++ ((2 * klast + 1) :: (2 * ke2) :: remB)
    have hD : 1 ≤ bs.length + a.length := by dsimp [a, bs]; simp; omega
    let T := srEvenDiam6 a (2 * ke0) bs 0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  intro a bs hD T
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · omega
    · rcases List.mem_append.mp hrest with h1 | h2
      · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; omega
      · rcases List.mem_cons.mp h2 with rfl | h3
        · omega
        · exact ha_rem x h3
  have hbs_pos : ∀ y ∈ bs, 1 ≤ y := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; omega
    · rcases List.mem_cons.mp h2 with rfl | h3
      · omega
      · rcases List.mem_cons.mp h3 with rfl | h4
        · omega
        · exact hb_rem y h4
  have hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1 := by
    dsimp [a, bs]; simp; omega
  exact sr_even_diam6_graceful a (2 * ke0) bs 0 r ha_pos (by omega) hbs_pos hD hlen
    (sr_Ege1_branch4 ka0 ke0 ke1 ke2 klast kas kbs remA remB hlen_o hint)

/-- **Headline Theorem (`pure_s1_D4t_graceful`)**:
    Every all-odd pure-`s=1` diameter-6 tree with `D = 4t` (`t ≥ 1`) arms and `r ≥ 0` center leaves
    has exact diameter 6 and admits a 0-centered graceful labeling. -/
theorem pure_s1_D4t_graceful (t r : Nat) (ht : 1 ≤ t)
    (a_ev : List Nat) (b0_ev : Nat) (bs_ev : List Nat)
    (ha_len : a_ev.length = 2 * t) (hb_len : (b0_ev :: bs_ev).length = 2 * t)
    (hint : InterleavedEven (b0_ev :: bs_ev) a_ev) :
    let a : List Nat := a_ev.map (· + 1)
    let b0 := b0_ev + 1
    let bs : List Nat := bs_ev.map (· + 1)
    have hD : 1 ≤ bs.length + a.length := by
      dsimp [a, bs]; simp only [List.length_map]; simp only [List.length_cons] at hb_len; omega
    let T := srEvenDiam6 a b0 bs 0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  intro a b0 bs hD T
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; omega
  have hbs_pos : ∀ y ∈ bs, 1 ≤ y := by
    intro y hy; rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega
  have hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1 := by
    dsimp [a, bs]; simp only [List.length_map]; simp only [List.length_cons] at hb_len; omega
  have S : SRPart a (b0 :: bs) 0 :=
    sr_all_odd_D4t_part t ht a_ev (b0_ev :: bs_ev) ha_len hb_len hint
  exact sr_even_diam6_graceful a b0 bs 0 r ha_pos (by omega) hbs_pos hD hlen S

/-! ## 5. Boundary & Rewrite Corollaries E1–E5 -/

/-- General `(g = 1, k)`-cut criterion on any 0-centered graceful `RootedH3Tree` whose center
    neighbors occupy `{k, ..., numEdges}`: uniqueness of edge differences in `IsGraceful` forces
    every non-center edge to have difference `< k` and both endpoints `≥ 1`! -/
private theorem isKCut_one_of_center_neighbors (T : RootedH3Tree)
    (f : H3Vertex T → Fin (T.numEdges + 1))
    (hf : IsGraceful T.numEdges T.toGraph f)
    (hc : (f .center).val = 0)
    (k : Nat) (hk1 : 1 ≤ k) (hkle : k ≤ T.numEdges + 1)
    (hge : ∀ v : H3Vertex T, v ≠ .center → v.parent = .center → k ≤ (f v).val)
    (hhit : ∀ d : Nat, k ≤ d → d ≤ T.numEdges →
      ∃ w : H3Vertex T, w ≠ .center ∧ w.parent = .center ∧ (f w).val = d) :
    IsKCut T f 1 k := by
  refine ⟨by omega, hk1, hkle, ?_⟩
  intro u v hadj hlt
  constructor
  · rintro ⟨hu1, _⟩
    have hu0 : (f u).val = 0 := by omega
    have hu_eq : u = .center := hf.1.1 (Fin.ext (hu0.trans hc.symm))
    subst hu_eq
    change ((.center : H3Vertex T) ≠ .center ∧ _) ∨ (v ≠ .center ∧ v.parent = .center) at hadj
    rcases hadj with ⟨hne, _⟩ | ⟨hv_ne, hv_par⟩
    · exact absurd rfl hne
    · have hkv := hge v hv_ne hv_par
      omega
  · intro hk_diff
    let d := (f v).val - (f u).val
    have hd_le : d ≤ T.numEdges := by have := (f v).isLt; dsimp [d]; omega
    obtain ⟨w, hw_ne, hw_par, hfw⟩ := hhit d hk_diff hd_le
    obtain ⟨x₀, y₀, _, _, _, huniq⟩ := hf.2 d (by omega) hd_le
    have huv := huniq u v hadj hlt rfl
    have hcw_adj : T.toGraph.adj .center w := Or.inr ⟨hw_ne, hw_par⟩
    have hcw_lt : (f .center).val < (f w).val := by rw [hc, hfw]; omega
    have hcw_diff : (f w).val - (f .center).val = d := by rw [hfw, hc]; omega
    have hcw := huniq .center w hcw_adj hcw_lt hcw_diff
    have hu_c : u = .center := huv.1.trans hcw.1.symm
    subst hu_c
    rw [hc] at hlt ⊢
    omega

/-- **Corollary E1a (`sr_e1_b0_isKCut`)**:
    In `srEvenTree a b0 bs 0`, `(g = 1, k = 2M + 1)` is an exact interior `IsKCut` anchored at
    `b_0 = .aRoot 0` (`f(.aRoot 0) = 2M + 1 = g + k - 1`)! -/
theorem sr_e1_b0_isKCut (a : List Nat) (b0 : Nat) (bs : List Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (S : SRPart a (b0 :: bs) 0)
    (f : H3Vertex (srEvenTree a b0 bs 0) → Fin ((srEvenTree a b0 bs 0).numEdges + 1))
    (hf : IsGraceful (srEvenTree a b0 bs 0).numEdges (srEvenTree a b0 bs 0).toGraph f)
    (hval : ∀ v, (f v).val = srEvenRaw a b0 bs 0 S v) :
    let M := a.sum + (b0 :: bs).sum
    IsKCut (srEvenTree a b0 bs 0) f 1 (2 * M + 1) := by
  let T := srEvenTree a b0 bs 0
  let M := a.sum + (b0 :: bs).sum
  let nb := 1 + bs.length
  have hsum_b : (b0 :: bs).sum = b0 + bs.sum := List.sum_cons
  have hM_def : M = a.sum + (b0 :: bs).sum := rfl
  have hnb_def : nb = 1 + bs.length := rfl
  have hn : T.numEdges = 2 * M + (nb + a.length) + 0 :=
    srEvenTree_numEdges a b0 bs 0 ha hb0 hbs
  refine isKCut_one_of_center_neighbors T f hf (hval .center) (2 * M + 1) (by omega) (by omega) ?_ ?_
  · intro v hv_ne hv_par
    cases v with
    | center => exact absurd rfl hv_ne
    | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bRoot j => exact absurd j.isLt (Nat.not_lt_zero _)
    | bLeaf j _ => exact absurd j.isLt (Nat.not_lt_zero _)
    | aRoot i =>
      rw [hval (.aRoot i)]; dsimp [srEvenRaw]; split <;> omega
    | aL2Leaf _ _ => cases hv_par
    | aL2Star _ _ => cases hv_par
    | aL3Leaf _ _ _ => cases hv_par
  · intro d hd_lo hd_hi
    rw [hn] at hd_hi
    by_cases hpar : d % 2 = 1
    · let r := (d - 1) / 2 - M
      have hr_nb : r < nb := by dsimp [r]; omega
      have hi : r < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
      refine ⟨.aRoot ⟨r, hi⟩, by simp, rfl, ?_⟩
      rw [hval (.aRoot ⟨r, hi⟩)]; dsimp [srEvenRaw]
      rw [ite_true_sr hr_nb]; dsimp [r]; omega
    · let p := d / 2 - (M + 1)
      have hp_a : p < a.length := by dsimp [p]; omega
      have hi : nb + p < T.branchesA.length := by rw [srEvenTree_branches_len]; omega
      refine ⟨.aRoot ⟨nb + p, hi⟩, by simp, rfl, ?_⟩
      rw [hval (.aRoot ⟨nb + p, hi⟩)]; dsimp [srEvenRaw]
      rw [ite_false_sr (by omega)]; dsimp [p]; omega

/-- **Corollary E1b (`sr_e1_b0_kcut_graceful`)**:
    Attaching arbitrary `p_0` `L_2`-leaves (odd or even!) to `b_0` via the `(1, 2M + 1)`-cut on
    `srEvenTree a b0 bs 0` yields a 0-centered graceful labeling while preserving BOTH `f(.center) = 0`
    and the maximum-label arm at `numEdges` (plus arbitrary `r ≥ 0` center leaves). -/
theorem sr_e1_b0_kcut_graceful (a : List Nat) (b0 : Nat) (bs : List Nat) (p0 r : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (S : SRPart a (b0 :: bs) 0) :
    let T₁ := EndpointLift.prepend (addBranchLeaves (mkSRBranch 0 b0) p0) (srEvenTailTree a bs)
    HasZeroCenteredGraceful (addCenterLeaves T₁ r).numEdges
      (addCenterLeaves T₁ r).toGraph .center := by
  let T₀ := srEvenTree a b0 bs 0
  let M := a.sum + (b0 :: bs).sum
  have hsum_b : (b0 :: bs).sum = b0 + bs.sum := List.sum_cons
  have hM_def : M = a.sum + (b0 :: bs).sum := rfl
  obtain ⟨f₀, hf₀, hval, hc₀, hb0_val, _⟩ := sr_even_shift_graceful a b0 bs 0 ha hb0 hbs hlen S
  have hcut := sr_e1_b0_isKCut a b0 bs ha hb0 hbs hlen S f₀ hf₀ hval
  have hn₀ : T₀.numEdges = 2 * M + (1 + bs.length + a.length) + 0 :=
    srEvenTree_numEdges a b0 bs 0 ha hb0 hbs
  let E := extAtARootHead (mkSRBranch 0 b0) (srEvenTailTree a bs) p0
  have hg_le : 1 ≤ (EndpointLift.prepend (mkSRBranch 0 b0) (srEvenTailTree a bs)).numEdges := by
    change 1 ≤ T₀.numEdges; omega
  have hanc : 1 ≤ (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val ∧
      (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val = 1 + (2 * M + 1) - 1 := by
    have hb0' : (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val = 2 * (M + 0) + 1 := hb0_val
    omega
  obtain ⟨f₁, hf₁, h0, _⟩ := E.kCut_preserves_ends hf₀ (by omega) hg_le hcut (Or.inr hanc)
  exact zeroCentered_addCenterLeaves _ r ⟨f₁, hf₁, h0 .center hc₀⟩

/-- **Corollary E2a (`sr_e2_wrap_starB`)**:
    Wrap a shallow height-2 star `t ≥ 1` and `r ≥ 0` center leaves onto any Shift-Reflect core
    `srEvenTree a b0 bs h` (Covers `n23_013` and `n23_018`). -/
theorem sr_e2_wrap_starB (a : List Nat) (b0 : Nat) (bs : List Nat) (h t r : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y) (ht : 1 ≤ t)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (S : SRPart a (b0 :: bs) 0) :
    let T' := srEvenTree a b0 bs h
    HasGracefulLabeling (T'.wrapStarB t ht r).numEdges (T'.wrapStarB t ht r).toGraph := by
  obtain ⟨f₀, hf₀, _, hc₀, _, _⟩ := sr_even_shift_graceful a b0 bs h ha hb0 hbs hlen S
  exact alphaWrap_starB_at_endpoint (srEvenTree a b0 bs h) t ht r hf₀ (Or.inl hc₀)

/-- **Corollary E2b (`sr_e2_wrap_caterpillar`)**:
    Wrap a single-star caterpillar branch `(ℓ, [s])` (`s ≥ 1`) and `r ≥ 0` center leaves onto any
    Shift-Reflect core `srEvenTree a b0 bs h` (Covers `n23_142`; composing with `sr_odd_shallow_graceful`
    covers `n24_059`). -/
theorem sr_e2_wrap_caterpillar (a : List Nat) (b0 : Nat) (bs : List Nat) (h ℓ s r : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y) (hs : 1 ≤ s)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (S : SRPart a (b0 :: bs) 0) :
    let T' := srEvenTree a b0 bs h
    let A₀ : BranchA := { p := ℓ, stars := [s], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (T'.wrapBranchA A₀ r).numEdges (T'.wrapBranchA A₀ r).toGraph := by
  obtain ⟨f₀, hf₀, _, hc₀, _, _⟩ := sr_even_shift_graceful a b0 bs h ha hb0 hbs hlen S
  exact alphaWrap_caterpillar_at_endpoint (srEvenTree a b0 bs h) ℓ s r hs hf₀ (Or.inl hc₀)

/-- **Corollary E2c (`sr_e2_max_arm_leaves`)**:
    Attach `p_leaves` `L_2`-leaves directly onto an extremally labeled head branch `.aRoot 0`
    (`0` or `numEdges`). -/
theorem sr_e2_max_arm_leaves (b : BranchA) (T_rest : RootedH3Tree) (p_leaves : Nat)
    {f₀ : H3Vertex (EndpointLift.prepend b T_rest) → Fin ((EndpointLift.prepend b T_rest).numEdges + 1)}
    (hf₀ : IsGraceful (EndpointLift.prepend b T_rest).numEdges (EndpointLift.prepend b T_rest).toGraph f₀)
    (hend : (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val = 0 ∨
            (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val = (EndpointLift.prepend b T_rest).numEdges) :
    HasGracefulLabeling (EndpointLift.prepend (addBranchLeaves b p_leaves) T_rest).numEdges
      (EndpointLift.prepend (addBranchLeaves b p_leaves) T_rest).toGraph :=
  (extAtARootHead b T_rest p_leaves).endpoint_graceful hf₀ hend

private theorem sr_attach_star_at_max_cast {b : BranchA} {T_rest : RootedH3Tree} {p s n : Nat}
    (hn : (EndpointLift.prepend b T_rest).numEdges = n)
    (g : H3Vertex (EndpointLift.prepend b T_rest) → Fin (n + 1))
    (hg : IsGraceful n (EndpointLift.prepend b T_rest).toGraph g)
    (hmax : (g (EndpointLift.hub b T_rest)).val = n) :
    HasGracefulLabeling (EndpointLift.big b T_rest p s).numEdges
      (EndpointLift.big b T_rest p s).toGraph := by
  subst hn
  exact EndpointLift.attach_star_at_max b T_rest p s g hg hmax

/-- **Corollary E2d-even (`sr_e2_max_arm_lift_even`)**:
    At `r = 0`, for any even-`D` Shift-Reflect partition `SR(a_init ++ [a_last], b0 :: bs; 0)`,
    the final `a`-arm carries the maximum label `T₀.numEdges`. Applying `EndpointLift` attaches
    `p` `L_2`-leaves and one arbitrary `(s + 1)`-star onto that maximum-label arm (shifting
    `c` from `0` to `p + 1`, so `r = 0` is kept). -/
theorem sr_e2_max_arm_lift_even
    (a_init : List Nat) (a_last b0 : Nat) (bs : List Nat) (h p s : Nat)
    (ha_init : ∀ x ∈ a_init, 1 ≤ x) (ha_last : 1 ≤ a_last)
    (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hlen : 1 + bs.length = a_init.length + 1)
    (S : SRPart (a_init ++ [a_last]) (b0 :: bs) 0) :
    let T₁ := EndpointLift.big (mkSRBranch 0 a_last) (srEvenTree a_init b0 bs h) p s
    HasGracefulLabeling T₁.numEdges T₁.toGraph := by
  have ha : ∀ x ∈ a_init ++ [a_last], 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact ha_init x h1
    · simp at h2; omega
  have hlen₀ : 1 + bs.length = (a_init ++ [a_last]).length ∨
      1 + bs.length = (a_init ++ [a_last]).length + 1 := by
    left; simp; omega
  let T₀ := srEvenTree (a_init ++ [a_last]) b0 bs h
  let T_rest := srEvenTree a_init b0 bs h
  let b_last := mkSRBranch 0 a_last
  let T₁' := EndpointLift.prepend b_last T_rest
  let L := 1 + bs.length + a_init.length
  obtain ⟨f₀, hf₀, hf_raw, _, _, _⟩ :=
    sr_even_shift_graceful (a_init ++ [a_last]) b0 bs h ha hb0 hbs hlen₀ S
  have hlenT₀ : T₀.branchesA.length = L + 1 := by
    dsimp [T₀, L]; rw [srEvenTree_branches_len]; simp; omega
  have hlenT₁ : T₁'.branchesA.length = L + 1 := by
    have hr := srEvenTree_branches_len a_init b0 bs h
    change (srEvenTree a_init b0 bs h).branchesA.length + 1 = L + 1
    dsimp [L]; omega
  let eA : Equiv (Fin T₀.branchesA.length) (Fin T₁'.branchesA.length) :=
    { toFun := fun i => ⟨if i.val = L then 0 else i.val + 1, by have := i.isLt; split <;> omega⟩
      invFun := fun j => ⟨if j.val = 0 then L else j.val - 1, by have := j.isLt; split <;> omega⟩
      left_inv := fun i => by apply Fin.ext; dsimp; have := i.isLt; split <;> simp <;> omega
      right_inv := fun j => by
        apply Fin.ext; dsimp; have := j.isLt
        by_cases hj : j.val = 0
        · simp [hj]
        · simp [hj, show ¬(j.val - 1 = L) by omega]; omega }
  have hA : ∀ i, T₁'.branchesA[eA.toFun i] = T₀.branchesA[i] := by
    intro i
    have hi := i.isLt
    by_cases heq : i.val = L
    · have h0 : (eA.toFun i).val = 0 := by dsimp [eA]; simp [heq]
      change T₁'.branchesA[(eA.toFun i).val]'(eA.toFun i).isLt = T₀.branchesA[i.val]'hi
      simp only [h0, heq]
      rw [srEvenTree_getElem]
      have hnb : ¬(L = 0) := by dsimp [L]; omega
      have hbs' : ¬(L - 1 < bs.length) := by dsimp [L]; omega
      rw [dite_false_sr hnb, dite_false_sr hbs']
      have hidx : L - (1 + bs.length) = a_init.length := by dsimp [L]; omega
      simp [T₁', EndpointLift.prepend, b_last, hidx]
    · have hlt : i.val < L := by omega
      have hsuc : (eA.toFun i).val = i.val + 1 := by dsimp [eA]; simp [heq]
      change T₁'.branchesA[(eA.toFun i).val]'(eA.toFun i).isLt = T₀.branchesA[i.val]'hi
      simp only [hsuc]
      have hi_rest : i.val < T_rest.branchesA.length := by
        have hr := srEvenTree_branches_len a_init b0 bs h
        dsimp [T_rest]; dsimp [L] at hlt; omega
      change T_rest.branchesA[i.val]'hi_rest = T₀.branchesA[i.val]'hi
      dsimp [T_rest, T₀]
      rw [srEvenTree_getElem, srEvenTree_getElem]
      by_cases h0 : i.val = 0
      · simp [h0]
      · rw [dite_false_sr h0, dite_false_sr h0]
        by_cases hb : i.val - 1 < bs.length
        · rw [dite_true_sr hb, dite_true_sr hb]
        · rw [dite_false_sr hb, dite_false_sr hb, List.getElem_append_left (by dsimp [L] at hlt; omega)]
  have hn_eq : T₁'.numEdges = T₀.numEdges := by
    have h1 : T₁'.numEdges = b_last.numEdges + T_rest.numEdges := by
      simp [T₁', EndpointLift.prepend, RootedH3Tree.numEdges]; omega
    rw [h1]
    dsimp [b_last, T_rest, T₀]
    rw [mkSRBranch_numEdges 0 a_last ha_last,
      srEvenTree_numEdges a_init b0 bs h ha_init hb0 hbs,
      srEvenTree_numEdges (a_init ++ [a_last]) b0 bs h ha hb0 hbs]
    simp only [List.sum_append, List.length_append, List.sum_cons, List.sum_nil,
      List.length_singleton]
    omega
  let iso := (RootedH3Tree.isoOfReindexA T₀ T₁' eA hA rfl rfl).val
  let f₁ : H3Vertex T₁' → Fin (T₀.numEdges + 1) := fun v => f₀ (iso.equiv.invFun v)
  have hf₁ : IsGraceful T₀.numEdges T₁'.toGraph f₁ := iso.symm.preserves_isGraceful hf₀
  have hmax : (f₁ (EndpointLift.hub b_last T_rest)).val = T₀.numEdges := by
    have hinv : iso.equiv.invFun (EndpointLift.hub b_last T_rest) =
        .aRoot ⟨L, by omega⟩ := by
      rfl
    dsimp [f₁]; rw [hinv, hf_raw]
    dsimp [srEvenRaw]
    rw [ite_false_sr (by dsimp [L]; omega),
      srEvenTree_numEdges (a_init ++ [a_last]) b0 bs h ha hb0 hbs]
    simp only [List.length_append, List.length_singleton]
    dsimp [L]; omega
  exact sr_attach_star_at_max_cast hn_eq f₁ hf₁ hmax

/-- **Corollary E2d-odd (`sr_e2_max_arm_lift_odd`)**:
    At `r = 0`, for any odd-`D` Shift-Reflect partition `SR(a, b0 :: (bs_init ++ [b_last]); 0)`
    with `bs_init.length + 1 = a.length`, the final `b`-arm carries the maximum label `T₀.numEdges`.
    Applying `EndpointLift` attaches `p` `L_2`-leaves and one arbitrary `(s + 1)`-star onto that
    maximum-label arm. -/
theorem sr_e2_max_arm_lift_odd
    (a : List Nat) (b0 : Nat) (bs_init : List Nat) (b_last h p s : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0)
    (hbs_init : ∀ y ∈ bs_init, 1 ≤ y) (hb_last : 1 ≤ b_last)
    (hlen : bs_init.length + 1 = a.length)
    (S : SRPart a (b0 :: (bs_init ++ [b_last])) 0) :
    let T₁ := EndpointLift.big (mkSRBranch 0 b_last) (srEvenTree a b0 bs_init h) p s
    HasGracefulLabeling T₁.numEdges T₁.toGraph := by
  have hbs : ∀ y ∈ bs_init ++ [b_last], 1 ≤ y := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact hbs_init y h1
    · simp at h2; omega
  have hlen₀ : 1 + (bs_init ++ [b_last]).length = a.length ∨
      1 + (bs_init ++ [b_last]).length = a.length + 1 := by
    right; simp; omega
  let T₀ := srEvenTree a b0 (bs_init ++ [b_last]) h
  let T_rest := srEvenTree a b0 bs_init h
  let b_last' := mkSRBranch 0 b_last
  let T₁' := EndpointLift.prepend b_last' T_rest
  let L := 1 + bs_init.length
  obtain ⟨f₀, hf₀, hf_raw, _, _, _⟩ :=
    sr_even_shift_graceful a b0 (bs_init ++ [b_last]) h ha hb0 hbs hlen₀ S
  have hlenT₀ : T₀.branchesA.length = L + 1 + a.length := by
    dsimp [T₀, L]; rw [srEvenTree_branches_len]; simp; omega
  have hlenT₁ : T₁'.branchesA.length = L + 1 + a.length := by
    have hr := srEvenTree_branches_len a b0 bs_init h
    change (srEvenTree a b0 bs_init h).branchesA.length + 1 = L + 1 + a.length
    dsimp [L]; omega
  let eA : Equiv (Fin T₀.branchesA.length) (Fin T₁'.branchesA.length) :=
    { toFun := fun i =>
        ⟨if i.val = L then 0 else if i.val < L then i.val + 1 else i.val,
         by have := i.isLt; split <;> (try split) <;> omega⟩
      invFun := fun j =>
        ⟨if j.val = 0 then L else if j.val ≤ L then j.val - 1 else j.val,
         by have := j.isLt; split <;> (try split) <;> omega⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp; have := i.isLt
        by_cases h1 : i.val = L
        · simp [h1]
        · by_cases h2 : i.val < L
          · simp [h1, h2, show i.val + 1 ≤ L by omega]
          · have h0 : i.val ≠ 0 := by dsimp [L] at h1 h2; omega
            simp [h1, h2, h0, show ¬(i.val ≤ L) by omega]
      right_inv := fun j => by
        apply Fin.ext; dsimp; have := j.isLt
        by_cases h1 : j.val = 0
        · simp [h1]
        · by_cases h2 : j.val ≤ L
          · simp [h1, h2, show ¬(j.val - 1 = L) by omega, show j.val - 1 < L by omega]; omega
          · simp [h1, h2, show ¬(j.val = L) by omega, show ¬(j.val < L) by omega] }
  have hA : ∀ i, T₁'.branchesA[eA.toFun i] = T₀.branchesA[i] := by
    intro i
    have hi := i.isLt
    by_cases h1 : i.val = L
    · have h0 : (eA.toFun i).val = 0 := by dsimp [eA]; simp [h1]
      change T₁'.branchesA[(eA.toFun i).val]'(eA.toFun i).isLt = T₀.branchesA[i.val]'hi
      simp only [h0, h1]
      rw [srEvenTree_getElem]
      have hnb : ¬(L = 0) := by dsimp [L]; omega
      have hbs' : L - 1 < (bs_init ++ [b_last]).length := by dsimp [L]; simp
      rw [dite_false_sr hnb, dite_true_sr hbs']
      have hidx : L - 1 = bs_init.length := by dsimp [L]; omega
      simp [T₁', EndpointLift.prepend, b_last', hidx]
    · by_cases h2 : i.val < L
      · have hsuc : (eA.toFun i).val = i.val + 1 := by dsimp [eA]; simp [h1, h2]
        change T₁'.branchesA[(eA.toFun i).val]'(eA.toFun i).isLt = T₀.branchesA[i.val]'hi
        simp only [hsuc]
        have hi_rest : i.val < T_rest.branchesA.length := by
          have hr := srEvenTree_branches_len a b0 bs_init h
          dsimp [T_rest]; dsimp [L] at h2; omega
        change T_rest.branchesA[i.val]'hi_rest = T₀.branchesA[i.val]'hi
        dsimp [T_rest, T₀]
        rw [srEvenTree_getElem, srEvenTree_getElem]
        by_cases h0 : i.val = 0
        · simp [h0]
        · have hb1 : i.val - 1 < bs_init.length := by dsimp [L] at h2; omega
          have hb2 : i.val - 1 < (bs_init ++ [b_last]).length := by simp; omega
          rw [dite_false_sr h0, dite_false_sr h0, dite_true_sr hb1, dite_true_sr hb2,
            List.getElem_append_left hb1]
      · have hsame : (eA.toFun i).val = i.val := by dsimp [eA]; simp [h1, h2]
        change T₁'.branchesA[(eA.toFun i).val]'(eA.toFun i).isLt = T₀.branchesA[i.val]'hi
        simp only [hsame]
        have hi_pos : 1 ≤ i.val := by dsimp [L] at h2; omega
        have hi1 : i.val < T₁'.branchesA.length := by omega
        have hi_rest : i.val - 1 < T_rest.branchesA.length := by
          have hr := srEvenTree_branches_len a b0 bs_init h
          dsimp [T_rest]; dsimp [L] at hlenT₀; omega
        have hlhs : T₁'.branchesA[i.val]'hi1 = T_rest.branchesA[i.val - 1]'hi_rest := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : i.val ≠ 0) with ⟨k, hk⟩
          simp [T₁', EndpointLift.prepend, hk]
        rw [hlhs]
        dsimp [T_rest, T₀]
        rw [srEvenTree_getElem, srEvenTree_getElem]
        have h0a : ¬(i.val - 1 = 0) := by dsimp [L] at h1 h2; omega
        have h0b : ¬(i.val = 0) := by omega
        have hba : ¬(i.val - 1 - 1 < bs_init.length) := by dsimp [L] at h1 h2; omega
        have hbb : ¬(i.val - 1 < (bs_init ++ [b_last]).length) := by dsimp [L] at h1 h2; simp; omega
        rw [dite_false_sr h0a, dite_false_sr hba, dite_false_sr h0b, dite_false_sr hbb]
        have hidx : i.val - 1 - (1 + bs_init.length) = i.val - (1 + (bs_init ++ [b_last]).length) := by
          simp; omega
        simp [hidx]
  have hn_eq : T₁'.numEdges = T₀.numEdges := by
    have h1 : T₁'.numEdges = b_last'.numEdges + T_rest.numEdges := by
      simp [T₁', EndpointLift.prepend, RootedH3Tree.numEdges]; omega
    rw [h1]
    dsimp [b_last', T_rest, T₀]
    rw [mkSRBranch_numEdges 0 b_last hb_last,
      srEvenTree_numEdges a b0 bs_init h ha hb0 hbs_init,
      srEvenTree_numEdges a b0 (bs_init ++ [b_last]) h ha hb0 hbs]
    simp only [List.sum_append, List.length_append, List.sum_cons, List.sum_nil,
      List.length_singleton]
    omega
  let iso := (RootedH3Tree.isoOfReindexA T₀ T₁' eA hA rfl rfl).val
  let f₁ : H3Vertex T₁' → Fin (T₀.numEdges + 1) := fun v => f₀ (iso.equiv.invFun v)
  have hf₁ : IsGraceful T₀.numEdges T₁'.toGraph f₁ := iso.symm.preserves_isGraceful hf₀
  have hmax : (f₁ (EndpointLift.hub b_last' T_rest)).val = T₀.numEdges := by
    have hinv : iso.equiv.invFun (EndpointLift.hub b_last' T_rest) =
        .aRoot ⟨L, by omega⟩ := by
      rfl
    dsimp [f₁]; rw [hinv, hf_raw]
    dsimp [srEvenRaw]
    rw [ite_true_sr (by dsimp [L]; simp),
      srEvenTree_numEdges a b0 (bs_init ++ [b_last]) h ha hb0 hbs]
    simp only [List.length_append, List.length_singleton]
    dsimp [L]; omega
  exact sr_attach_star_at_max_cast hn_eq f₁ hf₁ hmax

private theorem repTwos_append_two : ∀ q : Nat, repTwos q ++ [2] = repTwos (q + 1)
  | 0 => rfl
  | q + 1 => by simp [repTwos, repTwos_append_two q]

private theorem cons_repTwos_getElem_pos (k m i : Nat) (hi : i < (k :: repTwos m).length)
    (hpos : 1 ≤ i) : (k :: repTwos m)[i]'hi = 2 := by
  cases i with
  | zero => omega
  | succ i' => exact repTwos_getElem m i' (by simp only [List.length_cons] at hi; omega)

/-- Closed-form Shift-Reflect partition for `F_evenD`: `a = [2]^t`, `b = k :: [2]^{t - 1}`
    (`t ≥ 2, k ≥ 0`, `M = k + 4t - 2`). -/
def sr_evenD_part (t k : Nat) (ht : 2 ≤ t) :
    SRPart (repTwos t) (k :: repTwos (t - 1)) 0 := by
  let M := k + 4 * t - 2
  have hsum : (repTwos t).sum + (k :: repTwos (t - 1)).sum = M := by
    simp only [List.sum_cons, repTwos_sum]; dsimp [M]; omega
  refine
    { uA := fun p j => if j = 0 then 2 * t - 1 - p else M - p
      uB := fun r j => if r = 0 then 2 * t + j else if j = 0 then r else M + 1 + r - 2 * t
      a_bound := ?_
      b_bound := ?_
      u_hit := ?_
      d_hit := ?_ }
  · intro p hp j hj
    rw [repTwos_length] at hp
    rw [repTwos_getElem] at hj
    rw [hsum]; dsimp [M]; split <;> omega
  · intro r hr j hj
    simp only [List.length_cons, repTwos_length] at hr
    rw [hsum]
    cases r with
    | zero =>
      simp only [List.getElem_cons_zero] at hj
      dsimp [M]; omega
    | succ r' =>
      simp only [List.getElem_cons_succ, repTwos_getElem] at hj
      dsimp [M]; split <;> omega
  · intro u hu1 hu2
    rw [hsum] at hu2
    by_cases h1 : u ≤ t - 1
    · right
      refine ⟨u, by simp [repTwos_length]; omega, 0,
        by rw [cons_repTwos_getElem_pos _ _ _ _ (by omega)]; omega, ?_⟩
      simp [show ¬(u = 0) by omega]
    · by_cases h2 : u ≤ 2 * t - 1
      · left
        refine ⟨2 * t - 1 - u, by rw [repTwos_length]; omega, 0,
          by rw [repTwos_getElem]; omega, ?_⟩
        simp; omega
      · by_cases h3 : u ≤ M - 2 * t + 1
        · right
          refine ⟨0, by simp, u - 2 * t, by simp; dsimp [M] at h3; omega, ?_⟩
          simp; omega
        · by_cases h4 : u ≤ M - t
          · right
            refine ⟨u + 2 * t - M - 1, by simp [repTwos_length]; omega, 1,
              by rw [cons_repTwos_getElem_pos _ _ _ _ (by omega)]; omega, ?_⟩
            simp [show ¬(u + 2 * t - M - 1 = 0) by omega]; omega
          · left
            refine ⟨M - u, by rw [repTwos_length]; omega, 1,
              by rw [repTwos_getElem]; omega, ?_⟩
            simp; omega
  · intro d hd1 hd2
    rw [hsum] at hd2 ⊢
    by_cases h1 : d ≤ 2 * t - 1
    · by_cases hpar : d % 2 = 1
      · left
        refine ⟨(d - 1) / 2, by rw [repTwos_length]; omega, 1,
          by rw [repTwos_getElem]; omega, ?_⟩
        simp; dsimp [M]; omega
      · right
        refine ⟨d / 2, by simp [repTwos_length]; omega, 0,
          by rw [cons_repTwos_getElem_pos _ _ _ _ (by omega)]; omega, ?_⟩
        simp [show ¬(d / 2 = 0) by omega]; omega
    · by_cases h2 : d ≤ M - 2 * t + 1
      · right
        refine ⟨0, by simp, d - 2 * t, by simp; dsimp [M] at h2; omega, ?_⟩
        simp; omega
      · by_cases hpar : (d - (M - 2 * t + 2)) % 2 = 0
        · left
          refine ⟨(d - (M - 2 * t + 2)) / 2, by rw [repTwos_length]; omega, 0,
            by rw [repTwos_getElem]; omega, ?_⟩
          simp; dsimp [M]; omega
        · right
          let r := (d - (M - 2 * t + 1)) / 2
          refine ⟨r, by simp [repTwos_length]; dsimp [r]; omega, 1,
            by rw [cons_repTwos_getElem_pos _ _ _ _ (by dsimp [r]; omega)]; omega, ?_⟩
          simp [show ¬(r = 0) by dsimp [r]; omega]; dsimp [r, M]; omega

/-- Canonical `F_mix_evenD` diameter-6 tree `T(0; [1, 1, s_extra], [1, 1]^{2t - 2}, [1]^k)`
    (`t ≥ 2, k ≥ 1, s_extra ≥ 1`, `D = 2t`, optional `p` `L_2`-leaves on the lifted arm and
    `2h` `L_2`-leaves on the `[1]^k` arm, `r = 0`). -/
def srMixEvenDDiam6 (t k p s_extra h : Nat) (_ht : 2 ≤ t) : Diam6Tree where
  toRootedH3Tree :=
    EndpointLift.big (mkSRBranch 0 2)
      (srEvenTree (repTwos (t - 1)) k (repTwos (t - 1)) h) p (s_extra - 1)
  m_ge_two := by
    simp [EndpointLift.big, EndpointLift.prepend, srEvenTree, srEvenTailTree, repTwos_length]

/-- **Corollary E2d (`sr_mix_evenD_graceful`)**:
    Covers the entire `F_mix_evenD` family `T(0; [1, 1, s_extra], [1, 1]^{2t - 2}, [1]^k)` for all
    `t ≥ 2, k ≥ 1, s_extra ≥ 1` (plus optional `p` `L_2`-leaves on the lifted arm and `2h`
    `L_2`-leaves on the `[1]^k` arm), with `r = 0`. -/
theorem sr_mix_evenD_graceful (t k p s_extra h : Nat) (ht : 2 ≤ t) (hk : 1 ≤ k) :
    let T := srMixEvenDDiam6 t k p s_extra h ht
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasGracefulLabeling T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph := by
  refine ⟨(srMixEvenDDiam6 t k p s_extra h ht).hasDiameter6, ?_⟩
  have ha_eq : repTwos t = repTwos (t - 1) ++ [2] := by
    rw [repTwos_append_two]; congr 1; omega
  have S : SRPart (repTwos (t - 1) ++ [2]) (k :: repTwos (t - 1)) 0 :=
    SRPart.cast ha_eq rfl rfl (sr_evenD_part t k ht)
  exact sr_e2_max_arm_lift_even (repTwos (t - 1)) 2 k (repTwos (t - 1)) h p (s_extra - 1)
    (repTwos_pos (t - 1)) (by omega) hk (repTwos_pos (t - 1))
    (by simp [repTwos_length]; omega) S

/-! ### Corollary E3: `(1, 1) → (2, 0)` Type-1 Leaf Transfer under `u_1 + 3 u_2 = 2M + 3` -/

private def skipTwo (lo hi t : Nat) : Nat :=
  if t < lo then t
  else if t + 1 < hi then t + 1
  else t + 2

private theorem skipTwo_inv (lo hi a0 s : Nat) (_hlo : lo < hi) (_hhi : hi < a0)
    (hs : s < a0) (hne1 : s ≠ lo) (hne2 : s ≠ hi) :
    ∃ t, t < a0 - 2 ∧ skipTwo lo hi t = s := by
  by_cases h1 : s < lo
  · refine ⟨s, by omega, ?_⟩
    unfold skipTwo; split <;> omega
  · by_cases h2 : s < hi
    · refine ⟨s - 1, by omega, ?_⟩
      unfold skipTwo; split; · omega
      split <;> omega
    · refine ⟨s - 2, by omega, ?_⟩
      unfold skipTwo; split; · omega
      split <;> omega

/-- Head branch `(p = 2h + 2, stars = 2 :: [1]^{a_0 - 2})` produced by the `(1, 1) → (2, 0)`
    Type-1 leaf transfer on `a_0` (`2 ≤ a_0`). -/
def mkE3HeadBranch (h a0 : Nat) : BranchA where
  p := 2 * h + 2
  stars := 2 :: repOnes (a0 - 2)
  stars_ne := by simp
  stars_pos := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | h'
    · omega
    · exact sr_repOnes_pos (a0 - 2) s h'

/-- `RootedH3Tree` after applying the `(1, 1) → (2, 0)` transfer on `a_0` of `srOddDeepTree`. -/
def srE3Tree (a0 : Nat) (as b : List Nat) (h : Nat) : RootedH3Tree :=
  EndpointLift.prepend (mkE3HeadBranch h a0) (srEvenTailTree b as)

private theorem srE3Tree_branches_len (a0 : Nat) (as b : List Nat) (h : Nat) :
    (srE3Tree a0 as b h).branchesA.length = 1 + as.length + b.length := by
  simp [srE3Tree, EndpointLift.prepend, srEvenTailTree]; omega

private theorem srE3Tree_numEdges (a0 : Nat) (as b : List Nat) (h : Nat)
    (ha0 : 2 ≤ a0) (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y) :
    (srE3Tree a0 as b h).numEdges =
      2 * ((a0 :: as).sum + b.sum) + (1 + as.length + b.length) + (2 * h + 1) := by
  dsimp [srE3Tree, EndpointLift.prepend, srEvenTailTree, RootedH3Tree.numEdges]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil]
  dsimp [mkE3HeadBranch, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
  rw [sr_repOnes_length, sr_repOnes_sum, map_mkSRBranch0_sum as has, map_mkSRBranch0_sum b hb]
  omega

/-- **Corollary E3a (`sr_e3_transfer_graceful`)**:
    Whenever `S : SRPart (a0 :: as) b 0` (`2 ≤ a0`) has two distinct slots `j1 ≠ j2 < a0` on `A_0`
    satisfying `uA 0 j1 + 3 * uA 0 j2 = 2M + 3`, detaching `z(j2)` from `w(j2)` and attaching it to
    `w(j1)` preserves the exact edge difference (`|w1 - z2| = |w2 - z2|`) and yields an explicit
    0-centered graceful labeling of `srE3Tree a0 as b h` (`p_0 = 2h + 2`, `stars = [2, 1^{a0 - 2}]`)! -/
theorem sr_e3_transfer_graceful (a0 : Nat) (as b : List Nat) (h : Nat)
    (ha0 : 2 ≤ a0) (has : ∀ x ∈ as, 1 ≤ x) (hb : ∀ y ∈ b, 1 ≤ y)
    (hlen : 1 + as.length = b.length ∨ 1 + as.length = b.length + 1)
    (S : SRPart (a0 :: as) b 0)
    (j1 j2 : Nat) (hj1 : j1 < a0) (hj2 : j2 < a0) (hne_j : j1 ≠ j2)
    (htrans : S.uA 0 j1 + 3 * S.uA 0 j2 = 2 * ((a0 :: as).sum + b.sum) + 3) :
    let T := srE3Tree a0 as b h
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (f .center).val = 0 := by
  let T := srE3Tree a0 as b h
  let M := (a0 :: as).sum + b.sum
  let na := 1 + as.length
  let D := na + b.length
  let lo := min j1 j2
  let hi := max j1 j2
  have hsum_a : (a0 :: as).sum = a0 + as.sum := List.sum_cons
  have hM_def : M = (a0 :: as).sum + b.sum := rfl
  have hna_def : na = 1 + as.length := rfl
  have hD_def : D = na + b.length := rfl
  have hlo_hi : lo < hi := by dsimp [lo, hi]; omega
  have hhi_a0 : hi < a0 := by dsimp [hi]; omega
  have hn : T.numEdges = 2 * M + D + (2 * h + 1) := srE3Tree_numEdges a0 as b h ha0 has hb
  let slot0 : Nat → Nat := fun jv =>
    if jv = 0 then j1 else skipTwo lo hi (jv - 1)
  let fRaw : H3Vertex T → Nat
    | .center => 0
    | .l1Leaf _ => 0
    | .bRoot _ => 0
    | .bLeaf _ _ => 0
    | .aRoot i =>
        if i.val < na then 2 * (M + h + 1 + i.val)
        else 2 * (M + h + 1 + (i.val - na)) + 1
    | .aL2Leaf _ k =>
        if k.val < 2 * h + 1 then k.val + 1 else 2 * (S.uA 0 j2 + h)
    | .aL2Star i j =>
        if i.val = 0 then 2 * (S.uA 0 (slot0 j.val) + h)
        else if i.val < na then 2 * (S.uA i.val j.val + h)
        else 2 * (M + h + 1 - S.uB (i.val - na) j.val) + 1
    | .aL3Leaf i j k =>
        if i.val = 0 then
          if j.val = 0 ∧ k.val = 1 then 2 * (M + h + 1 - S.uA 0 j2) + 1
          else 2 * (M + h + 1 - S.uA 0 (slot0 j.val)) + 1
        else if i.val < na then 2 * (M + h + 1 - S.uA i.val j.val) + 1
        else 2 * (S.uB (i.val - na) j.val + h)
  have h0_stars_len : (T.branchesA[0]'(by rw [srE3Tree_branches_len]; omega)).stars.length = a0 - 1 := by
    change (2 :: repOnes (a0 - 2)).length = a0 - 1
    simp [sr_repOnes_length]; omega
  have htail_stars_len : ∀ (i : Nat) (hi1 : 1 ≤ i) (hi_lt : i < T.branchesA.length),
      (T.branchesA[i]'hi_lt).stars.length =
        if hp : i < (a0 :: as).length then (a0 :: as)[i]'hp
        else b[i - (1 + as.length)]'(by rw [srE3Tree_branches_len] at hi_lt; omega) := by
    intro i hi1 hi_lt
    cases i with
    | zero => omega
    | succ i' =>
      have hi_odd : i' + 1 < (srOddDeepTree a0 as b h).branchesA.length := by
        rw [srOddDeepTree_branches_len]; rw [srE3Tree_branches_len] at hi_lt; exact hi_lt
      have heq_br : (T.branchesA[i' + 1]'hi_lt) = (srOddDeepTree a0 as b h).branchesA[i' + 1]'hi_odd := rfl
      rw [heq_br]
      exact srOddDeepTree_stars_len a0 as b h (by omega) has hb (i' + 1) hi_odd
  let iA_pos (p : Nat) (hp : p < (a0 :: as).length) : Fin T.branchesA.length :=
    ⟨p, by rw [srE3Tree_branches_len]; simp at hp; omega⟩
  let jA_pos (p j : Nat) (hp0 : 1 ≤ p) (hp : p < (a0 :: as).length) (hj : j < (a0 :: as)[p]'hp) :
      Fin (T.branchesA[iA_pos p hp]).stars.length :=
    ⟨j, by
      have hsl := htail_stars_len p hp0 (iA_pos p hp).isLt
      rw [dite_true_sr hp] at hsl
      change j < (T.branchesA[p]'(iA_pos p hp).isLt).stars.length
      rw [hsl]; exact hj⟩
  let iB (r : Nat) (hr : r < b.length) : Fin T.branchesA.length :=
    ⟨na + r, by rw [srE3Tree_branches_len]; omega⟩
  let jB (r j : Nat) (hr : r < b.length) (hj : j < b[r]'hr) :
      Fin (T.branchesA[iB r hr]).stars.length :=
    ⟨j, by
      have hsl := htail_stars_len (na + r) (by omega) (iB r hr).isLt
      have hnp : ¬(na + r < (a0 :: as).length) := by simp; omega
      rw [dite_false_sr hnp] at hsl
      have hr_eq : na + r - (1 + as.length) = r := by omega
      change j < (T.branchesA[na + r]'(iB r hr).isLt).stars.length
      rw [hsl]; simpa [hr_eq] using hj⟩
  have hit_wA0 : ∀ (j : Nat) (hj : j < a0),
      (∃ v : H3Vertex T, fRaw v = 2 * (S.uA 0 j + h)) ∧
      (∃ v : H3Vertex T, fRaw v = 2 * (M + h + 1 - S.uA 0 j) + 1 ∧
        weight fRaw v = natDist (2 * (S.uA 0 j + h)) (2 * (M + h + 1 - S.uA 0 j) + 1)) ∧
      (∃ v : H3Vertex T, weight fRaw v = 2 * (M + 1 - S.uA 0 j)) := by
    intro j hj
    have hi0 : 0 < T.branchesA.length := by rw [srE3Tree_branches_len]; omega
    have hjb := S.a_bound 0 (by simp) j (by simpa using hj)
    by_cases heq1 : j = j1
    · subst heq1
      have hjf0 : 0 < (T.branchesA[0]'hi0).stars.length := by rw [h0_stars_len]; omega
      let wv : H3Vertex T := .aL2Star ⟨0, hi0⟩ ⟨0, hjf0⟩
      have hk0 : 0 < ((T.branchesA[0]'hi0).stars[0]'hjf0) := by
        change 0 < 2; omega
      let zv : H3Vertex T := .aL3Leaf ⟨0, hi0⟩ ⟨0, hjf0⟩ ⟨0, hk0⟩
      refine ⟨⟨wv, by dsimp [fRaw, wv, slot0]⟩, ⟨zv, ?_, ?_⟩, ⟨wv, ?_⟩⟩
      · dsimp [fRaw, zv, slot0]
      · unfold weight; dsimp [H3Vertex.parent, fRaw, zv, slot0]; rw [natDist_symm]
      · unfold weight; dsimp [H3Vertex.parent, fRaw, wv, slot0]
        rw [ite_true_sr (by omega)]
        unfold natDist; split <;> omega
    · by_cases heq2 : j = j2
      · subst heq2
        have hp_last : 2 * h + 1 < (T.branchesA[0]'hi0).p := by
          change 2 * h + 1 < 2 * h + 2; omega
        let lv : H3Vertex T := .aL2Leaf ⟨0, hi0⟩ ⟨2 * h + 1, hp_last⟩
        have hjf0 : 0 < (T.branchesA[0]'hi0).stars.length := by rw [h0_stars_len]; omega
        have hk1 : 1 < ((T.branchesA[0]'hi0).stars[0]'hjf0) := by
          change 1 < 2; omega
        let zv : H3Vertex T := .aL3Leaf ⟨0, hi0⟩ ⟨0, hjf0⟩ ⟨1, hk1⟩
        have hj1b := S.a_bound 0 (by simp) j1 (by simpa using hj1)
        refine ⟨⟨lv, by dsimp [fRaw, lv]; rw [ite_false_sr (by omega)]⟩, ⟨zv, ?_, ?_⟩, ⟨lv, ?_⟩⟩
        · dsimp [fRaw, zv]
        · unfold weight; dsimp [H3Vertex.parent, fRaw, zv, slot0]
          unfold natDist; split <;> split <;> omega
        · unfold weight; dsimp [H3Vertex.parent, fRaw, lv]
          rw [ite_false_sr (by omega), ite_true_sr (by omega)]
          unfold natDist; split <;> omega
      · have hne_lo : j ≠ lo := by dsimp [lo]; omega
        have hne_hi : j ≠ hi := by dsimp [hi]; omega
        obtain ⟨t, ht_lt, hskip⟩ := skipTwo_inv lo hi a0 j hlo_hi hhi_a0 hj hne_lo hne_hi
        have hjft : t + 1 < (T.branchesA[0]'hi0).stars.length := by rw [h0_stars_len]; omega
        let wv : H3Vertex T := .aL2Star ⟨0, hi0⟩ ⟨t + 1, hjft⟩
        have hk0 : 0 < ((T.branchesA[0]'hi0).stars[t + 1]'hjft) :=
          (T.branchesA[0]'hi0).stars_pos _ (List.getElem_mem hjft)
        let zv : H3Vertex T := .aL3Leaf ⟨0, hi0⟩ ⟨t + 1, hjft⟩ ⟨0, hk0⟩
        have hslot : slot0 (t + 1) = j := by dsimp [slot0]; simp [hskip]
        refine ⟨⟨wv, by dsimp [fRaw, wv]; rw [hslot]⟩, ⟨zv, ?_, ?_⟩, ⟨wv, ?_⟩⟩
        · dsimp [fRaw, zv]; simp [hslot]
        · unfold weight; dsimp [H3Vertex.parent, fRaw, zv]; simp [hslot]; rw [natDist_symm]
        · unfold weight; dsimp [H3Vertex.parent, fRaw, wv]; rw [hslot, ite_true_sr (by omega)]
          unfold natDist; split <;> omega
  have hf : ∀ x, x ≤ T.numEdges → Hit fRaw x := by
    intro x hx; rw [hn] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨.center, rfl⟩
    · by_cases hxl : x ≤ 2 * h + 1
      · have hi0 : 0 < T.branchesA.length := by rw [srE3Tree_branches_len]; omega
        have hp0 : x - 1 < (T.branchesA[0]'hi0).p := by
          change x - 1 < 2 * h + 2; omega
        refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨x - 1, hp0⟩, ?_⟩
        dsimp [fRaw]; rw [ite_true_sr (by omega)]; omega
      · by_cases hxm : x ≤ 2 * (M + h) + 1
        · by_cases hpar : x % 2 = 0
          · let u := x / 2 - h
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · cases p with
              | zero =>
                obtain ⟨⟨v, hv⟩, _, _⟩ := hit_wA0 j (by simpa using hj)
                exact ⟨v, by rw [hv, heq]; dsimp [u]; omega⟩
              | succ p' =>
                have hlt : p' + 1 < na := by simp at hp; omega
                refine ⟨.aL2Star (iA_pos (p' + 1) hp) (jA_pos (p' + 1) j (by omega) hp hj), ?_⟩
                dsimp [fRaw, iA_pos, jA_pos]
                rw [ite_true_sr hlt, heq]; dsimp [u]; omega
            · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
                ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
              dsimp [fRaw, iB, jB]
              rw [ite_false_sr (by omega), ite_false_sr (by omega)]
              have hsub : na + r - na = r := by omega
              rw [hsub, heq]; dsimp [u]; omega
          · let u := M + h + 1 - (x - 1) / 2
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · cases p with
              | zero =>
                obtain ⟨_, ⟨v, hv, _⟩, _⟩ := hit_wA0 j (by simpa using hj)
                exact ⟨v, by rw [hv, heq]; dsimp [u]; omega⟩
              | succ p' =>
                have hlt : p' + 1 < na := by simp at hp; omega
                refine ⟨.aL3Leaf (iA_pos (p' + 1) hp) (jA_pos (p' + 1) j (by omega) hp hj)
                  ⟨0, (T.branchesA[iA_pos (p' + 1) hp]).stars_pos _
                    (List.getElem_mem (jA_pos (p' + 1) j (by omega) hp hj).isLt)⟩, ?_⟩
                dsimp [fRaw, iA_pos, jA_pos]
                rw [ite_true_sr hlt, heq]; dsimp [u]; omega
            · refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
              dsimp [fRaw, iB, jB]
              rw [ite_false_sr (by omega), ite_false_sr (by omega)]
              have hsub : na + r - na = r := by omega
              rw [hsub, heq]; dsimp [u]; omega
        · by_cases hpar : x % 2 = 0
          · let p := x / 2 - (M + h + 1)
            have hp_na : p < na := by dsimp [p]; omega
            have hi_lt : p < T.branchesA.length := by rw [srE3Tree_branches_len]; omega
            refine ⟨.aRoot ⟨p, hi_lt⟩, ?_⟩
            dsimp [fRaw]; rw [ite_true_sr hp_na]; dsimp [p]; omega
          · let r := (x - 1) / 2 - (M + h + 1)
            have hr_b : r < b.length := by dsimp [r]; omega
            have hi_lt : na + r < T.branchesA.length := by rw [srE3Tree_branches_len]; omega
            refine ⟨.aRoot ⟨na + r, hi_lt⟩, ?_⟩
            dsimp [fRaw]; rw [ite_false_sr (by omega)]; dsimp [r]; omega
  have hw : ∀ d, d ≤ T.numEdges → Hit (weight fRaw) d := by
    intro d hd; rw [hn] at hd
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self]⟩
    · by_cases hdm : d ≤ 2 * M
      · by_cases hpar : d % 2 = 0
        · let d0 := d / 2
          rcases S.d_hit d0 (by dsimp [d0]; omega) (by dsimp [d0]; omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · cases p with
            | zero =>
              have hbnd := S.a_bound 0 hp j hj
              obtain ⟨_, _, ⟨v, hv⟩⟩ := hit_wA0 j (by simpa using hj)
              exact ⟨v, by rw [hv]; dsimp [d0] at *; omega⟩
            | succ p' =>
              have hbnd := S.a_bound (p' + 1) hp j hj
              have hlt : p' + 1 < na := by simp at hp; omega
              refine ⟨.aL2Star (iA_pos (p' + 1) hp) (jA_pos (p' + 1) j (by omega) hp hj), ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw, iA_pos, jA_pos]
              rw [ite_true_sr hlt, ite_true_sr hlt]
              unfold natDist; split <;> (dsimp [d0] at *; omega)
          · have hbnd := S.b_bound r hr j hj
            refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, iB, jB]
            rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : na + r - na = r := by omega
            rw [hsub]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
        · obtain ⟨u, hu1, hu2, hdist⟩ := sr_diag_odd_shift_hit M h ((d - 1) / 2) (by omega)
          rcases S.u_hit u hu1 (by omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · cases p with
            | zero =>
              obtain ⟨_, ⟨v, _, hwv⟩, _⟩ := hit_wA0 j (by simpa using hj)
              exact ⟨v, by rw [hwv, heq]; omega⟩
            | succ p' =>
              have hlt : p' + 1 < na := by simp at hp; omega
              refine ⟨.aL3Leaf (iA_pos (p' + 1) hp) (jA_pos (p' + 1) j (by omega) hp hj)
                ⟨0, (T.branchesA[iA_pos (p' + 1) hp]).stars_pos _
                  (List.getElem_mem (jA_pos (p' + 1) j (by omega) hp hj).isLt)⟩, ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw, iA_pos, jA_pos]
              rw [ite_true_sr hlt, ite_true_sr hlt, heq, natDist_symm]
              omega
          · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
              ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, iB, jB]
            rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_false_sr (by omega),
                ite_false_sr (by omega)]
            have hsub : na + r - na = r := by omega
            rw [hsub, heq]; omega
      · by_cases hdh : d ≤ 2 * (M + h) + 1
        · have hi0 : 0 < T.branchesA.length := by rw [srE3Tree_branches_len]; omega
          have hp0 : 2 * (M + h) + 1 - d < (T.branchesA[0]'hi0).p := by
            change 2 * (M + h) + 1 - d < 2 * h + 2; omega
          refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨2 * (M + h) + 1 - d, hp0⟩, ?_⟩
          unfold weight; dsimp [H3Vertex.parent, fRaw]
          rw [ite_true_sr (by omega), ite_true_sr (by omega)]
          unfold natDist; split <;> omega
        · by_cases hpar : d % 2 = 0
          · let p := d / 2 - (M + h + 1)
            have hp_na : p < na := by dsimp [p]; omega
            have hi_lt : p < T.branchesA.length := by rw [srE3Tree_branches_len]; omega
            refine ⟨.aRoot ⟨p, hi_lt⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw]
            rw [ite_true_sr hp_na]; unfold natDist; split <;> (dsimp [p]; omega)
          · let r := (d - 1) / 2 - (M + h + 1)
            have hr_b : r < b.length := by dsimp [r]; omega
            have hi_lt : na + r < T.branchesA.length := by rw [srE3Tree_branches_len]; omega
            refine ⟨.aRoot ⟨na + r, hi_lt⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw]
            rw [ite_false_sr (by omega)]; unfold natDist; split <;> (dsimp [r]; omega)
  exact ⟨mkGracefulFin fRaw hf, isGraceful_of_hits hf hw, rfl⟩

/-- Canonical diameter-6 tree for the E3 closed-form family `[[2, 1^{c_0 - 1}, 0^{2h + 2}]] + [even]^{2k - 1}`
    + `r` center leaves (Covers `n23_146` at `c_0 = 2, cs = [2], cur_b = [2, 2], h = 0, r = 0`). -/
def srE3FamilyDiam6 (c0 : Nat) (cs cur_b : List Nat) (h r : Nat)
    (hD : 1 ≤ cs.length + cur_b.length) : Diam6Tree where
  toRootedH3Tree := addCenterLeaves (srE3Tree (c0 + 1) cs cur_b h) r
  m_ge_two := by
    dsimp [addCenterLeaves]; rw [srE3Tree_branches_len]; omega

/-- **Corollary E3b (`sr_e3_family_graceful`)**:
    Infinite closed-form family `[[2, 1^{c_0 - 1}, 0^{2h + 2}]] + [even]^{2k - 1}` (`c_0 ≥ 2` even,
    `InterleavedEven (c_0 :: cs) cur_b`, `(1 + cs.length) = cur_b.length`) with `r ≥ 0` center leaves:
    has exact diameter 6 and admits a 0-centered graceful labeling! -/
theorem sr_e3_family_graceful (c0 : Nat) (cs cur_b : List Nat) (h r : Nat)
    (hc0 : 2 ≤ c0) (hcs_pos : ∀ x ∈ cs, 2 ≤ x) (hb_pos : ∀ y ∈ cur_b, 2 ≤ y)
    (hlen : 1 + cs.length = cur_b.length)
    (hint : InterleavedEven (c0 :: cs) cur_b) :
    let T := srE3FamilyDiam6 c0 cs cur_b h r (by omega)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  let T := srE3FamilyDiam6 c0 cs cur_b h r (by omega)
  refine ⟨T.hasDiameter6, ?_⟩
  let pkg := sr_odd_center_A0_part (c0 :: cs) cur_b (by simp) (by simpa using hc0) hint
  obtain ⟨j1, j2, hj1, hj2, hne_j, hmid, hnext⟩ := pkg.2
  simp [incHead] at hj1 hj2 hmid
  have htrans : pkg.1.uA 0 j1 + 3 * pkg.1.uA 0 j2 = 2 * (((c0 + 1) :: cs).sum + cur_b.sum) + 3 := by
    simp [List.sum_cons] at *; omega
  obtain ⟨f₀, hf₀, hc_zero⟩ := sr_e3_transfer_graceful (c0 + 1) cs cur_b h
    (by omega) (fun x hx => by have := hcs_pos x hx; omega) (fun y hy => by have := hb_pos y hy; omega)
    (Or.inl hlen) pkg.1 j1 j2 hj1 hj2 hne_j htrans
  exact zeroCentered_addCenterLeaves _ r ⟨f₀, hf₀, hc_zero⟩

/-! ### Corollary E4: `t = 2(M + h)` Even-Cut Twin-Star Pumping `[1, 1] → [1 + q, 1 + q]` -/

/-- Head branch `(p = 2h, stars = (1 + q) :: (1 + q) :: [1]^{b_0 - 2})` produced by twin-star pumping
    on `B_0` (`2 ≤ b_0`). -/
def mkE4HeadBranch (h q b0 : Nat) : BranchA where
  p := 2 * h
  stars := (1 + q) :: (1 + q) :: repOnes (b0 - 2)
  stars_ne := by simp
  stars_pos := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | hs'
    · omega
    · rcases List.mem_cons.mp hs' with rfl | h''
      · omega
      · exact sr_repOnes_pos (b0 - 2) s h''

/-- `RootedH3Tree` after twin-star pumping `[1, 1] → [1 + q, 1 + q]` on `B_0` of `srEvenTree`. -/
def srE4Tree (a : List Nat) (b0 : Nat) (bs : List Nat) (h q : Nat) : RootedH3Tree :=
  EndpointLift.prepend (mkE4HeadBranch h q b0) (srEvenTailTree a bs)

private theorem srE4Tree_branches_len (a : List Nat) (b0 : Nat) (bs : List Nat) (h q : Nat) :
    (srE4Tree a b0 bs h q).branchesA.length = 1 + bs.length + a.length := by
  simp [srE4Tree, EndpointLift.prepend, srEvenTailTree]; omega

private theorem srE4Tree_numEdges (a : List Nat) (b0 : Nat) (bs : List Nat) (h q : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 2 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y) :
    (srE4Tree a b0 bs h q).numEdges =
      2 * (a.sum + (b0 :: bs).sum + h + q) + (1 + bs.length + a.length) := by
  dsimp [srE4Tree, EndpointLift.prepend, srEvenTailTree, RootedH3Tree.numEdges]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil]
  dsimp [mkE4HeadBranch, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
  rw [sr_repOnes_length, sr_repOnes_sum, map_mkSRBranch0_sum bs hbs, map_mkSRBranch0_sum a ha]
  omega

/-- **Corollary E4a (`sr_e4_twin_pump_graceful`)**:
    Whenever `S : SRPart a (b0 :: bs) 0` (`2 ≤ b0`) satisfies `S.uB 0 0 = 1` and `S.uB 0 1 = M`,
    stretching above `t = 2(M + h)` by `+ 2q` and attaching `q` new `L_3`-leaves to `w(1) = 2(M + h) - 1`
    and `q` new `L_3`-leaves to `w(M) = 2h + 1` yields an explicit 0-centered graceful labeling of
    `srE4Tree a b0 bs h q` (`(f .center).val = 0`)! -/
theorem sr_e4_twin_pump_graceful (a : List Nat) (b0 : Nat) (bs : List Nat) (h q : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 2 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (S : SRPart a (b0 :: bs) 0)
    (hu0 : S.uB 0 0 = 1) (hu1 : S.uB 0 1 = a.sum + (b0 :: bs).sum) :
    let T := srE4Tree a b0 bs h q
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (f .center).val = 0 := by
  let T := srE4Tree a b0 bs h q
  let M := a.sum + (b0 :: bs).sum
  let nb := 1 + bs.length
  let D := nb + a.length
  have hsum_b : (b0 :: bs).sum = b0 + bs.sum := List.sum_cons
  have hM_def : M = a.sum + (b0 :: bs).sum := rfl
  have hnb_def : nb = 1 + bs.length := rfl
  have hD_def : D = nb + a.length := rfl
  have hM2 : 2 ≤ M := by omega
  have hn : T.numEdges = 2 * (M + h + q) + D := srE4Tree_numEdges a b0 bs h q ha hb0 hbs
  let fRaw : H3Vertex T → Nat
    | .center => 0
    | .l1Leaf _ => 0
    | .bRoot _ => 0
    | .bLeaf _ _ => 0
    | .aRoot i =>
        if i.val < nb then 2 * (M + h + q + i.val) + 1
        else 2 * (M + h + q + 1 + (i.val - nb))
    | .aL2Leaf _ k => k.val + 1
    | .aL2Star i j =>
        if i.val < nb then 2 * (M + h - S.uB i.val j.val) + 1
        else 2 * (S.uA (i.val - nb) j.val + h)
    | .aL3Leaf i j k =>
        if i.val = 0 ∧ j.val = 0 ∧ 1 ≤ k.val then 2 * (M + h) + 2 * (k.val - 1) + 1
        else if i.val = 0 ∧ j.val = 1 ∧ 1 ≤ k.val then 2 * (M + h) + 2 * (k.val - 1) + 2
        else if i.val < nb then 2 * (S.uB i.val j.val + h)
        else 2 * (M + h - S.uA (i.val - nb) j.val) + 1
  have hsl_all : ∀ (i : Nat) (hi : i < T.branchesA.length),
      (T.branchesA[i]'hi).stars.length =
        if hr : i < (b0 :: bs).length then (b0 :: bs)[i]'hr
        else a[i - (1 + bs.length)]'(by simp only [List.length_cons] at hr; rw [srE4Tree_branches_len] at hi; omega) := by
    intro i hi
    cases i with
    | zero =>
      have h0 : (T.branchesA[0]'hi) = mkE4HeadBranch h q b0 := rfl
      rw [h0]
      simp only [List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      dsimp [mkE4HeadBranch]
      simp [sr_repOnes_length]; omega
    | succ i' =>
      have hi_ev : i' + 1 < (srEvenTree a b0 bs h).branchesA.length := by
        rw [srEvenTree_branches_len]; rw [srE4Tree_branches_len] at hi; exact hi
      have heq_br : (T.branchesA[i' + 1]'hi) = (srEvenTree a b0 bs h).branchesA[i' + 1]'hi_ev := rfl
      rw [heq_br]
      exact srEvenTree_stars_len a b0 bs h ha (by omega) hbs (i' + 1) hi_ev
  let iB (r : Nat) (hr : r < (b0 :: bs).length) : Fin T.branchesA.length :=
    ⟨r, by rw [srE4Tree_branches_len]; simp at hr; omega⟩
  let jB (r j : Nat) (hr : r < (b0 :: bs).length) (hj : j < (b0 :: bs)[r]'hr) :
      Fin (T.branchesA[iB r hr]).stars.length :=
    ⟨j, by
      have hsl := hsl_all r (iB r hr).isLt
      rw [dite_true_sr hr] at hsl
      change j < (T.branchesA[r]'(iB r hr).isLt).stars.length
      rw [hsl]; exact hj⟩
  let iA (p : Nat) (hp : p < a.length) : Fin T.branchesA.length :=
    ⟨nb + p, by rw [srE4Tree_branches_len]; omega⟩
  let jA (p j : Nat) (hp : p < a.length) (hj : j < a[p]'hp) :
      Fin (T.branchesA[iA p hp]).stars.length :=
    ⟨j, by
      have hsl := hsl_all (nb + p) (iA p hp).isLt
      have hnr : ¬(nb + p < (b0 :: bs).length) := by simp; omega
      rw [dite_false_sr hnr] at hsl
      have hp_eq : nb + p - (1 + bs.length) = p := by omega
      change j < (T.branchesA[nb + p]'(iA p hp).isLt).stars.length
      rw [hsl]; simpa [hp_eq] using hj⟩
  have hf : ∀ x, x ≤ T.numEdges → Hit fRaw x := by
    intro x hx; rw [hn] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨.center, rfl⟩
    · by_cases hxl : x ≤ 2 * h
      · have hi0 : 0 < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
        have hp0 : x - 1 < (T.branchesA[0]'hi0).p := by
          change x - 1 < 2 * h; omega
        refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨x - 1, hp0⟩, ?_⟩
        dsimp [fRaw]; omega
      · by_cases hxm : x ≤ 2 * (M + h)
        · by_cases hpar : x % 2 = 0
          · let u := x / 2 - h
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
              dsimp [fRaw, iA, jA]; rw [ite_false_sr (by omega)]
              have hsub : nb + p - nb = p := by omega
              rw [hsub, heq]; dsimp [u]; omega
            · have hlt : r < nb := by simp at hr; omega
              refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
                ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
              dsimp [fRaw, iB, jB]
              rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_true_sr hlt, heq]
              dsimp [u]; omega
          · let u := M + h - (x - 1) / 2
            rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
                ⟨0, (T.branchesA[iA p hp]).stars_pos _ (List.getElem_mem (jA p j hp hj).isLt)⟩, ?_⟩
              dsimp [fRaw, iA, jA]
              rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_false_sr (by omega)]
              have hsub : nb + p - nb = p := by omega
              rw [hsub, heq]; dsimp [u]; omega
            · have hlt : r < nb := by simp at hr; omega
              refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
              dsimp [fRaw, iB, jB]; rw [ite_true_sr hlt, heq]; dsimp [u]; omega
        · by_cases hxq : x ≤ 2 * (M + h + q)
          · have hi0 : 0 < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
            by_cases hpar : x % 2 = 1
            · let m := (x - 1) / 2 - (M + h)
              have hj0 : 0 < (T.branchesA[0]'hi0).stars.length := by
                change 0 < ((1 + q) :: (1 + q) :: repOnes (b0 - 2)).length; simp
              have hk : m + 1 < ((T.branchesA[0]'hi0).stars[0]'hj0) := by
                change m + 1 < 1 + q; dsimp [m]; omega
              refine ⟨.aL3Leaf ⟨0, hi0⟩ ⟨0, hj0⟩ ⟨m + 1, hk⟩, ?_⟩
              dsimp [fRaw, m]; omega
            · let m := x / 2 - (M + h) - 1
              have hj1 : 1 < (T.branchesA[0]'hi0).stars.length := by
                change 1 < ((1 + q) :: (1 + q) :: repOnes (b0 - 2)).length; simp
              have hk : m + 1 < ((T.branchesA[0]'hi0).stars[1]'hj1) := by
                change m + 1 < 1 + q; dsimp [m]; omega
              refine ⟨.aL3Leaf ⟨0, hi0⟩ ⟨1, hj1⟩ ⟨m + 1, hk⟩, ?_⟩
              dsimp [fRaw, m]; omega
          · by_cases hpar : x % 2 = 1
            · let r := (x - 1) / 2 - (M + h + q)
              have hr_nb : r < nb := by dsimp [r]; omega
              have hi : r < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
              refine ⟨.aRoot ⟨r, hi⟩, ?_⟩
              dsimp [fRaw]; rw [ite_true_sr hr_nb]; dsimp [r]; omega
            · let p := x / 2 - (M + h + q + 1)
              have hp_a : p < a.length := by dsimp [p]; omega
              have hi : nb + p < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
              refine ⟨.aRoot ⟨nb + p, hi⟩, ?_⟩
              dsimp [fRaw]; rw [ite_false_sr (by omega)]; dsimp [p]; omega
  have hw : ∀ d, d ≤ T.numEdges → Hit (weight fRaw) d := by
    intro d hd; rw [hn] at hd
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self]⟩
    · by_cases hdmq : d ≤ 2 * (M + q)
      · by_cases hpar : d % 2 = 0
        · by_cases hdq : d ≤ 2 * q
          · have hi0 : 0 < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
            let m := d / 2 - 1
            have hj0 : 0 < (T.branchesA[0]'hi0).stars.length := by
              change 0 < ((1 + q) :: (1 + q) :: repOnes (b0 - 2)).length; simp
            have hk : m + 1 < ((T.branchesA[0]'hi0).stars[0]'hj0) := by
              change m + 1 < 1 + q; dsimp [m]; omega
            refine ⟨.aL3Leaf ⟨0, hi0⟩ ⟨0, hj0⟩ ⟨m + 1, hk⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, m]
            rw [ite_true_sr (by omega), hu0]
            unfold natDist; split <;> omega
          · let d0 := (d - 2 * q) / 2
            rcases S.d_hit d0 (by dsimp [d0]; omega) (by dsimp [d0]; omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · have hbnd := S.a_bound p hp j hj
              refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw, iA, jA]
              rw [ite_false_sr (by omega), ite_false_sr (by omega)]
              have hsub : nb + p - nb = p := by omega
              rw [hsub]
              unfold natDist; split <;> (dsimp [d0] at *; omega)
            · have hbnd := S.b_bound r hr j hj
              have hlt : r < nb := by simp at hr; omega
              refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw, iB, jB]
              rw [ite_true_sr hlt, ite_true_sr hlt]
              unfold natDist; split <;> (dsimp [d0] at *; omega)
        · by_cases hdm : d ≤ 2 * M - 1
          · obtain ⟨u, hu_lo, hu_hi, hdist⟩ := sr_diag_even_odd_hit M h ((d - 1) / 2) (by omega)
            rcases S.u_hit u hu_lo (by omega) with
              ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
            · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj)
                ⟨0, (T.branchesA[iA p hp]).stars_pos _ (List.getElem_mem (jA p j hp hj).isLt)⟩, ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw, iA, jA]
              rw [ite_false_sr (by omega), ite_false_sr (by omega),
                  ite_false_sr (by omega), ite_false_sr (by omega)]
              have hsub : nb + p - nb = p := by omega
              rw [hsub, heq, natDist_symm]; omega
            · have hlt : r < nb := by simp at hr; omega
              refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj)
                ⟨0, (T.branchesA[iB r hr]).stars_pos _ (List.getElem_mem (jB r j hr hj).isLt)⟩, ?_⟩
              unfold weight; dsimp [H3Vertex.parent, fRaw, iB, jB]
              rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_true_sr hlt, ite_true_sr hlt,
                  heq]
              omega
          · have hi0 : 0 < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
            let m := (d - 1) / 2 - M
            have hj1 : 1 < (T.branchesA[0]'hi0).stars.length := by
              change 1 < ((1 + q) :: (1 + q) :: repOnes (b0 - 2)).length; simp
            have hk : m + 1 < ((T.branchesA[0]'hi0).stars[1]'hj1) := by
              change m + 1 < 1 + q; dsimp [m]; omega
            refine ⟨.aL3Leaf ⟨0, hi0⟩ ⟨1, hj1⟩ ⟨m + 1, hk⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, m]
            rw [ite_true_sr (by omega), hu1]
            unfold natDist; split <;> omega
      · by_cases hdh : d ≤ 2 * (M + h + q)
        · have hi0 : 0 < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
          have hp0 : 2 * (M + h + q) - d < (T.branchesA[0]'hi0).p := by
            change 2 * (M + h + q) - d < 2 * h; omega
          refine ⟨.aL2Leaf ⟨0, hi0⟩ ⟨2 * (M + h + q) - d, hp0⟩, ?_⟩
          unfold weight; dsimp [H3Vertex.parent, fRaw]
          rw [ite_true_sr (by omega)]
          unfold natDist; split <;> omega
        · by_cases hpar : d % 2 = 1
          · let r := (d - 1) / 2 - (M + h + q)
            have hr_nb : r < nb := by dsimp [r]; omega
            have hi : r < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
            refine ⟨.aRoot ⟨r, hi⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw]
            rw [ite_true_sr hr_nb]; unfold natDist; split <;> (dsimp [r]; omega)
          · let p := d / 2 - (M + h + q + 1)
            have hp_a : p < a.length := by dsimp [p]; omega
            have hi : nb + p < T.branchesA.length := by rw [srE4Tree_branches_len]; omega
            refine ⟨.aRoot ⟨nb + p, hi⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw]
            rw [ite_false_sr (by omega)]; unfold natDist; split <;> (dsimp [p]; omega)
  exact ⟨mkGracefulFin fRaw hf, isGraceful_of_hits hf hw, rfl⟩

/-- Canonical diameter-6 tree for the E4 closed-form family `[[1 + q, 1 + q, 0^{2h}]] + [[1, 1]]^{2k - 1}`
    + `r` center leaves (`k ≥ 2`; covers `n24_325` at `k = 2, h = 1, q = 1, r = 0`). -/
def srE4FamilyDiam6 (k h q r : Nat) (hk : 2 ≤ k) : Diam6Tree where
  toRootedH3Tree := addCenterLeaves (srE4Tree (repTwos k) 2 (repTwos (k - 1)) h q) r
  m_ge_two := by
    dsimp [addCenterLeaves]; rw [srE4Tree_branches_len, repTwos_length, repTwos_length]; omega

/-- **Corollary E4b (`sr_e4_family_graceful`)**:
    Infinite closed-form family `[[1 + q, 1 + q, 0^{2h}]] + [[1, 1]]^{2k - 1}` (`k ≥ 2`) with `r ≥ 0`
    center leaves: has exact diameter 6 and admits a 0-centered graceful labeling! -/
theorem sr_e4_family_graceful (k h q r : Nat) (hk : 2 ≤ k) :
    let T := srE4FamilyDiam6 k h q r hk
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  let T := srE4FamilyDiam6 k h q r hk
  refine ⟨T.hasDiameter6, ?_⟩
  have hb_eq : 2 :: repTwos (k - 1) = repTwos k := by
    cases k with
    | zero => omega
    | succ _ => simp [repTwos]
  let S := (sr_pinned_2k_part k hk).cast rfl hb_eq.symm rfl
  have hu0 : S.uB 0 0 = 1 := by
    dsimp [S]; rw [SRPart_cast_uB]; rfl
  have hu1 : S.uB 0 1 = (repTwos k).sum + (2 :: repTwos (k - 1)).sum := by
    dsimp [S]; rw [SRPart_cast_uB, repTwos_sum, repTwos_sum]; dsimp [sr_pinned_2k_part]; omega
  obtain ⟨f₀, hf₀, hc₀⟩ := sr_e4_twin_pump_graceful (repTwos k) 2 (repTwos (k - 1)) h q
    (repTwos_pos k) (by omega)
    (repTwos_pos (k - 1))
    (by rw [repTwos_length, repTwos_length]; omega)
    S hu0 hu1
  exact zeroCentered_addCenterLeaves _ r ⟨f₀, hf₀, hc₀⟩

/-! ### Corollary E5: Exact Interior `(6q, 4q - 1)`-Cut on `[[1, 1]] * (2q)` (`q ≥ 2`) -/

private theorem add2Pre_repZeros_eq_repTwos :
    ∀ q : Nat, add2Pre q (repZeros q) = repTwos q
  | 0 => rfl
  | q + 1 => by
    simp only [repZeros, add2Pre, Nat.zero_add, repTwos]
    exact congrArg (2 :: ·) (add2Pre_repZeros_eq_repTwos q)

/-- Explicit 1-layer `(q, q)` SR partition for `a = [2]^q, b = [2]^q` (`q ≥ 1`). -/
def sr_uniform_2q_part (q : Nat) (hq : 1 ≤ q) : SRPart (repTwos q) (repTwos q) 0 :=
  (shell_qq_d0 (q := q) hq (by rw [repZeros_length]; exact Nat.le_refl q)
      (by rw [repZeros_length]; exact Nat.le_refl q)
    (srPart_all_zero (repZeros q) (repZeros q) 0
      (repZeros_all_zero q) (repZeros_all_zero q))).cast
    (add2Pre_repZeros_eq_repTwos q) (add2Pre_repZeros_eq_repTwos q) rfl

/-- **Corollary E5a (`sr_e5_uniform_isKCut`)**:
    For every `q ≥ 2`, `(g = 6q, k = 4q - 1)` is an exact interior `IsKCut` on `[[1, 1]] * (2q)`
    (`T₀ = srEvenTree (repTwos q) 2 (repTwos (q - 1)) 0`, `m₀ = 10q`), anchored on the left at
    `L_2`-star `.aL2Star ⟨q - 2, _⟩ ⟨1, _⟩` (`2q + 1`, satisfying `(2q + 1) + (4q - 1) = 6q`)
    and on the right at `L_1`-root `.aRoot ⟨2q - 2, _⟩` (`10q - 2 = 6q + 4q - 2`)! -/
theorem sr_e5_uniform_isKCut (q : Nat) (hq : 2 ≤ q) :
    let hb_eq : 2 :: repTwos (q - 1) = repTwos q := by
      cases q with | zero => omega | succ _ => simp [repTwos]
    let T₀ := srEvenTree (repTwos q) 2 (repTwos (q - 1)) 0
    ∃ f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1),
      IsGraceful T₀.numEdges T₀.toGraph f₀ ∧
      (f₀ .center).val = 0 ∧
      IsKCut T₀ f₀ (6 * q) (4 * q - 1) ∧
      (f₀ (.aL2Star ⟨q - 2, by dsimp [T₀]; rw [srEvenTree_branches_len, repTwos_length, repTwos_length]; omega⟩
        ⟨1, by
          dsimp [T₀]
          rw [srEvenTree_stars_len _ _ _ _ (repTwos_pos q) (by omega) (repTwos_pos (q - 1))]
          have hr_lt : q - 2 < (2 :: repTwos (q - 1)).length := by simp [repTwos_length]; omega
          rw [dite_true_sr hr_lt]
          have hget : (2 :: repTwos (q - 1))[q - 2]'hr_lt = 2 := by
            have hlt' : q - 2 < (repTwos q).length := by rw [repTwos_length]; omega
            have hcongr : (2 :: repTwos (q - 1))[q - 2]'hr_lt = (repTwos q)[q - 2]'hlt' := by
              simp [hb_eq]
            rw [hcongr, repTwos_getElem]
          omega⟩)).val = 2 * q + 1 := by
  intro hb_eq T₀
  let S := (sr_uniform_2q_part q (by omega)).cast rfl hb_eq.symm rfl
  have ha_pos : ∀ x ∈ repTwos q, 1 ≤ x := repTwos_pos q
  have hbs_pos : ∀ y ∈ repTwos (q - 1), 1 ≤ y := repTwos_pos (q - 1)
  have hlen : 1 + (repTwos (q - 1)).length = (repTwos q).length ∨
      1 + (repTwos (q - 1)).length = (repTwos q).length + 1 := by
    rw [repTwos_length, repTwos_length]; omega
  obtain ⟨f₀, hf₀, hval, hc₀, _, _⟩ := sr_even_shift_graceful (repTwos q) 2 (repTwos (q - 1)) 0
    ha_pos (by omega) hbs_pos hlen S
  have hM : (repTwos q).sum + (2 :: repTwos (q - 1)).sum = 4 * q := by
    rw [hb_eq, repTwos_sum]; omega
  have hM_exp : (repTwos q).sum + (2 + (repTwos (q - 1)).sum) = 4 * q := by
    simpa [List.sum_cons] using hM
  have hn₀ : T₀.numEdges = 10 * q := by
    dsimp [T₀]
    rw [srEvenTree_numEdges _ _ _ _ ha_pos (by omega) hbs_pos, hM, repTwos_length, repTwos_length]
    omega
  have huB_val : ∀ (r j : Nat) (hr : r < q) (hj : j < 2),
      S.uB r j = if j = 0 then 1 + r else 2 * q + 2 + r := by
    intro r j hr hj
    dsimp [S, sr_uniform_2q_part]
    rw [SRPart_cast_uB, SRPart_cast_uB]
    dsimp [shell_qq_d0, srPart_lift_shell]
    rw [ite_true_sr hr, repZeros_sum]
    match j with
    | 0 => simp
    | 1 => simp; omega
    | _ + 2 => omega
  have huA_val : ∀ (p j : Nat) (hp : p < q) (hj : j < 2),
      S.uA p j = if j = 0 then 2 * q - p else (if p = 0 then 2 * q + 1 else 4 * q + 1 - p) := by
    intro p j hp hj
    dsimp [S, sr_uniform_2q_part]
    rw [SRPart_cast_uA, SRPart_cast_uA]
    dsimp [shell_qq_d0, srPart_lift_shell]
    rw [ite_true_sr hp, repZeros_sum]
    match j with
    | 0 => simp
    | 1 => simp; split <;> omega
    | _ + 2 => omega
  have hj_lt2 : ∀ (i : Fin T₀.branchesA.length) (j : Fin (T₀.branchesA[i]).stars.length), j.val < 2 := by
    intro ⟨iv, hiv⟩ ⟨jv, hjv⟩
    dsimp [T₀] at hiv hjv ⊢
    rw [srEvenTree_stars_len _ _ _ _ ha_pos (by omega) hbs_pos] at hjv
    by_cases hr : iv < (2 :: repTwos (q - 1)).length
    · rw [dite_true_sr hr] at hjv
      have hlt' : iv < (repTwos q).length := by simp [repTwos_length] at hr ⊢; omega
      have hcongr : (2 :: repTwos (q - 1))[iv]'hr = (repTwos q)[iv]'hlt' := by
        simp [hb_eq]
      rw [hcongr, repTwos_getElem] at hjv
      exact hjv
    · rw [dite_false_sr hr] at hjv
      rw [repTwos_getElem] at hjv
      exact hjv
  have hnb : 1 + (repTwos (q - 1)).length = q := by rw [repTwos_length]; omega
  have hlen_T₀ : T₀.branchesA.length = 2 * q := by
    dsimp [T₀]; rw [srEvenTree_branches_len, repTwos_length, repTwos_length]; omega
  have hparent_iff : ∀ w : H3Vertex T₀, w ≠ .center →
      (((f₀ w).val < 6 * q ∧ 6 * q ≤ (f₀ w.parent).val) ∨
       ((f₀ w.parent).val < 6 * q ∧ 6 * q ≤ (f₀ w).val) ↔
       4 * q - 1 ≤ natDist (f₀ w).val (f₀ w.parent).val) := by
    intro w hw
    cases w with
    | center => exact absurd rfl hw
    | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bRoot j => exact absurd j.isLt (Nat.not_lt_zero _)
    | bLeaf j _ => exact absurd j.isLt (Nat.not_lt_zero _)
    | aRoot i =>
      dsimp [H3Vertex.parent]
      rw [hval (.aRoot i), hval .center]
      dsimp [srEvenRaw]
      rw [hM_exp, hnb]
      unfold natDist; split <;> split <;> (constructor <;> (intro _; omega))
    | aL2Leaf i k =>
      rcases i with ⟨iv, hiv⟩
      have hk : k.val < ((srEvenTree (repTwos q) 2 (repTwos (q - 1)) 0).branchesA[iv]'hiv).p := k.isLt
      rw [srEvenTree_getElem] at hk
      by_cases h0 : iv = 0
      · simp [h0, mkSRBranch] at hk
      · by_cases hb : iv - 1 < (repTwos (q - 1)).length <;> simp [h0, hb, mkSRBranch] at hk
    | aL2Star i j =>
      have hj2 := hj_lt2 i j
      have hi_len : i.val < 2 * q := by have := i.isLt; omega
      dsimp [H3Vertex.parent]
      rw [hval (.aL2Star i j), hval (.aRoot i)]
      dsimp [srEvenRaw]
      rw [hM_exp, hnb]
      by_cases hlt_i : i.val < q
      · rw [ite_true_sr hlt_i, ite_true_sr hlt_i, huB_val i.val j.val hlt_i hj2]
        by_cases hj0 : j.val = 0
        · rw [ite_true_sr hj0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
        · rw [ite_false_sr hj0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
      · rw [ite_false_sr hlt_i, ite_false_sr hlt_i, huA_val (i.val - q) j.val (by omega) hj2]
        by_cases hj0 : j.val = 0
        · rw [ite_true_sr hj0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
        · rw [ite_false_sr hj0]
          by_cases hp0 : i.val - q = 0
          · rw [ite_true_sr hp0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
          · rw [ite_false_sr hp0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
    | aL3Leaf i j k =>
      have hj2 := hj_lt2 i j
      have hi_len : i.val < 2 * q := by have := i.isLt; omega
      dsimp [H3Vertex.parent]
      rw [hval (.aL3Leaf i j k), hval (.aL2Star i j)]
      dsimp [srEvenRaw]
      rw [hM_exp, hnb]
      by_cases hlt_i : i.val < q
      · rw [ite_true_sr hlt_i, ite_true_sr hlt_i, huB_val i.val j.val hlt_i hj2]
        by_cases hj0 : j.val = 0
        · rw [ite_true_sr hj0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
        · rw [ite_false_sr hj0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
      · rw [ite_false_sr hlt_i, ite_false_sr hlt_i, huA_val (i.val - q) j.val (by omega) hj2]
        by_cases hj0 : j.val = 0
        · rw [ite_true_sr hj0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
        · rw [ite_false_sr hj0]
          by_cases hp0 : i.val - q = 0
          · rw [ite_true_sr hp0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
          · rw [ite_false_sr hp0]; unfold natDist; split <;> (constructor <;> (intro _; omega))
  refine ⟨f₀, hf₀, hc₀, ⟨by omega, by omega, by omega, ?_⟩, ?_⟩
  · intro u v hadj hlt
    change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at hadj
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · have hiff := hparent_iff u hu
      rw [natDist_of_lt hlt] at hiff
      constructor
      · intro hcr; exact hiff.mp (Or.inl hcr)
      · intro hge; rcases hiff.mpr hge with h1 | h2; exact h1; omega
    · have hiff := hparent_iff v hv
      rw [natDist_symm, natDist_of_lt hlt] at hiff
      constructor
      · intro hcr; exact hiff.mp (Or.inr hcr)
      · intro hge; rcases hiff.mpr hge with h1 | h2; omega; exact h2
  · rw [hval]; dsimp [srEvenRaw]
    have hlt_q2 : q - 2 < 1 + (repTwos (q - 1)).length := by rw [repTwos_length]; omega
    rw [hM_exp, ite_true_sr hlt_q2, huB_val (q - 2) 1 (by omega) (by omega)]
    simp; omega

/-- Canonical diameter-6 tree `[[1 + t, 1]] + [[1, 1]]^{2q - 1}` + `r` center leaves (`q ≥ 2`). -/
def srE5FamilyDiam6 (q t r : Nat) (hq : 2 ≤ q) : Diam6Tree where
  toRootedH3Tree :=
    addCenterLeaves
      (EndpointLift.prepend
        (mkBranchWithHeadStar 0 (1 + t) (by omega) [1] (fun s hs => by simp at hs; omega))
        (srEvenTailTree (repTwos q) (repTwos (q - 1))))
      r
  m_ge_two := by
    dsimp [addCenterLeaves, EndpointLift.prepend, srEvenTailTree]
    simp [repTwos_length]; omega

/-- **Corollary E5b (`sr_e5_uniform_kcut_graceful`)**:
    For every `q ≥ 2`, `t ≥ 0`, and `r ≥ 0`, `[[1 + t, 1]] + [[1, 1]]^{2q - 1}` + `r` center leaves
    has exact diameter 6 and admits a 0-centered graceful labeling via the `(6q, 4q - 1)` interior
    `k`-cut! -/
theorem sr_e5_uniform_kcut_graceful (q t r : Nat) (hq : 2 ≤ q) :
    let T := srE5FamilyDiam6 q t r hq
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  let T := srE5FamilyDiam6 q t r hq
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨f₀, hf₀, hc₀, hcut₀, hanc₀⟩ := sr_e5_uniform_isKCut q hq
  let T₀ := srEvenTree (repTwos q) 2 (repTwos (q - 1)) 0
  have hbr_all : ∀ (i : Fin T₀.branchesA.length),
      T₀.branchesA[i] = mkSRBranch 0 2 := by
    intro ⟨iv, hiv⟩
    dsimp [T₀]
    rw [srEvenTree_getElem]
    by_cases h0 : iv = 0
    · simp [h0]
    · rw [dite_false_sr h0]
      by_cases hb : iv - 1 < (repTwos (q - 1)).length
      · rw [dite_true_sr hb, repTwos_getElem]
      · rw [dite_false_sr hb, repTwos_getElem]
  have hlen₀ : T₀.branchesA.length = 2 * q := by
    dsimp [T₀]; rw [srEvenTree_branches_len, repTwos_length, repTwos_length]; omega
  have hp_zero : ∀ i : Fin T₀.branchesA.length, (T₀.branchesA[i]).p = 0 := fun i => by
    rw [hbr_all i]; rfl
  have hsl_two : ∀ i : Fin T₀.branchesA.length, (T₀.branchesA[i]).stars.length = 2 := fun i => by
    rw [hbr_all i]; rfl
  have hst_one : ∀ (i : Fin T₀.branchesA.length) (j : Fin (T₀.branchesA[i]).stars.length),
      (T₀.branchesA[i]).stars[j] = 1 := by
    intro i j
    have hall : ∀ x ∈ (T₀.branchesA[i]).stars, x = 1 := by
      rw [hbr_all i]
      intro x hx
      simp [mkSRBranch, repOnes] at hx
      exact hx
    exact hall _ (List.getElem_mem j.isLt)
  let swI : Fin T₀.branchesA.length → Fin T₀.branchesA.length := fun i =>
    if i.val = 0 then ⟨q - 2, by rw [hlen₀]; omega⟩
    else if i.val = q - 2 then ⟨0, by rw [hlen₀]; omega⟩
    else i
  have hswI_inv : ∀ i, swI (swI i) = i := by
    intro ⟨iv, hiv⟩; apply Fin.ext; dsimp [swI]
    by_cases h1 : iv = 0
    · subst h1
      by_cases hq2 : q - 2 = 0 <;> simp [hq2]
    · by_cases h2 : iv = q - 2
      · subst h2; simp [h1]
      · simp [h1, h2]
  let φ : H3Vertex T₀ → H3Vertex T₀
    | .center => .center
    | .l1Leaf idx => .l1Leaf idx
    | .bRoot j => .bRoot j
    | .bLeaf j k => .bLeaf j k
    | .aRoot i => .aRoot (swI i)
    | .aL2Leaf i k => False.elim (by have := k.isLt; have := hp_zero i; omega)
    | .aL2Star i j =>
        .aL2Star (swI i) ⟨1 - j.val, by have := j.isLt; have := hsl_two (swI i); omega⟩
    | .aL3Leaf i j _ =>
        let j' : Fin (T₀.branchesA[swI i]).stars.length :=
          ⟨1 - j.val, by have := j.isLt; have := hsl_two (swI i); omega⟩
        .aL3Leaf (swI i) j' ⟨0, by have := hst_one (swI i) j'; omega⟩
  have mkStar_eq : ∀ {i₁ i₂ : Fin T₀.branchesA.length}
      {j₁ : Fin (T₀.branchesA[i₁]).stars.length} {j₂ : Fin (T₀.branchesA[i₂]).stars.length},
      i₁ = i₂ → j₁.val = j₂.val →
      (H3Vertex.aL2Star i₁ j₁ : H3Vertex T₀) = .aL2Star i₂ j₂ := by
    intro i₁ i₂ j₁ j₂ hi hj; subst hi; congr; exact Fin.ext hj
  have mkLeaf_eq : ∀ {i₁ i₂ : Fin T₀.branchesA.length}
      {j₁ : Fin (T₀.branchesA[i₁]).stars.length} {j₂ : Fin (T₀.branchesA[i₂]).stars.length}
      {k₁ : Fin ((T₀.branchesA[i₁]).stars[j₁])} {k₂ : Fin ((T₀.branchesA[i₂]).stars[j₂])},
      i₁ = i₂ → j₁.val = j₂.val → k₁.val = k₂.val →
      (H3Vertex.aL3Leaf i₁ j₁ k₁ : H3Vertex T₀) = .aL3Leaf i₂ j₂ k₂ := by
    intro i₁ i₂ j₁ j₂ k₁ k₂ hi hj hk
    subst hi; have hj' : j₁ = j₂ := Fin.ext hj; subst hj'; congr; exact Fin.ext hk
  have hφ_inv : ∀ v : H3Vertex T₀, φ (φ v) = v := by
    intro v
    cases v with
    | aRoot i => dsimp [φ]; rw [hswI_inv]
    | aL2Leaf i k => exact False.elim (by have := k.isLt; have := hp_zero i; omega)
    | aL2Star i j =>
      dsimp [φ]
      apply mkStar_eq (hswI_inv i)
      dsimp; have := j.isLt; have := hsl_two i; omega
    | aL3Leaf i j k =>
      dsimp [φ]
      apply mkLeaf_eq (hswI_inv i)
      · dsimp; have := j.isLt; have := hsl_two i; omega
      · dsimp; have := k.isLt; have := hst_one i j; omega
    | _ => rfl
  have hφ_par : ∀ v : H3Vertex T₀, (φ v).parent = φ v.parent := by
    intro v
    cases v with
    | aL2Leaf i k => exact False.elim (by have := k.isLt; have := hp_zero i; omega)
    | _ => rfl
  have hφ_center : ∀ v : H3Vertex T₀, φ v = .center ↔ v = .center := by
    intro v
    cases v with
    | aL2Leaf i k => exact False.elim (by have := k.isLt; have := hp_zero i; omega)
    | _ => simp [φ]
  let iso : GraphIso T₀.toGraph T₀.toGraph :=
    { equiv := { toFun := φ, invFun := φ, left_inv := hφ_inv, right_inv := hφ_inv }
      map_adj := fun u v => by
        change ((u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u)) ↔
               ((φ u ≠ .center ∧ (φ u).parent = φ v) ∨ (φ v ≠ .center ∧ (φ v).parent = φ u))
        rw [hφ_par u, hφ_par v]
        constructor
        · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
          · exact Or.inl ⟨fun hc => hu ((hφ_center u).mp hc), rfl⟩
          · exact Or.inr ⟨fun hc => hv ((hφ_center v).mp hc), rfl⟩
        · rintro (⟨hu, hp⟩ | ⟨hv, hp⟩)
          · have hp' := congrArg φ hp; rw [hφ_inv, hφ_inv] at hp'
            exact Or.inl ⟨fun hc => hu ((hφ_center u).mpr hc), hp'⟩
          · have hp' := congrArg φ hp; rw [hφ_inv, hφ_inv] at hp'
            exact Or.inr ⟨fun hc => hv ((hφ_center v).mpr hc), hp'⟩ }
  let f₀' : H3Vertex T₀ → Fin (T₀.numEdges + 1) := fun v => f₀ (φ v)
  have hf₀' : IsGraceful T₀.numEdges T₀.toGraph f₀' := iso.symm.preserves_isGraceful hf₀
  have hcut' : IsKCut T₀ f₀' (6 * q) (4 * q - 1) := by
    refine ⟨hcut₀.1, hcut₀.2.1, hcut₀.2.2.1, ?_⟩
    intro u v hadj hlt
    exact hcut₀.2.2.2 (φ u) (φ v) ((iso.map_adj u v).mp hadj) hlt
  let E := extAtAL2StarHead 0 1 (by omega) [1] (fun s hs => by simp at hs; omega)
    (srEvenTailTree (repTwos q) (repTwos (q - 1))) t
  have hn₀ : T₀.numEdges = 10 * q := by
    dsimp [T₀]
    rw [srEvenTree_numEdges _ _ _ _ (repTwos_pos q) (by omega) (repTwos_pos (q - 1)),
      repTwos_sum, repTwos_length, repTwos_length]
    have hsum2 : (2 :: repTwos (q - 1)).sum = 2 * q := by
      simp only [List.sum_cons, repTwos_sum]; omega
    rw [hsum2]; omega
  have hg_le' : 6 * q ≤
      (EndpointLift.prepend
        (mkBranchWithHeadStar 0 1 (by omega) [1] (fun s hs => by simp at hs; omega))
        (srEvenTailTree (repTwos q) (repTwos (q - 1)))).numEdges := by
    change 6 * q ≤ T₀.numEdges; omega
  have hanc' : (f₀' (.aL2Star ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩)).val + (4 * q - 1) = 6 * q := by
    have hv : φ (.aL2Star ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩) =
        .aL2Star ⟨q - 2, by dsimp [T₀]; rw [srEvenTree_branches_len, repTwos_length, repTwos_length]; omega⟩
          ⟨1, by have := hsl_two ⟨q - 2, by dsimp [T₀]; rw [srEvenTree_branches_len, repTwos_length, repTwos_length]; omega⟩; omega⟩ := by
      dsimp [φ, swI]
    have hval' : (f₀' (.aL2Star ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩)).val = 2 * q + 1 := by
      dsimp [f₀']; rw [hv]; exact hanc₀
    omega
  obtain ⟨f₁, hf₁, h0, _⟩ := E.kCut_preserves_ends hf₀' (by omega) hg_le' hcut' (Or.inl hanc')
  exact zeroCentered_addCenterLeaves _ r ⟨f₁, hf₁, h0 .center hc₀⟩

end ShiftReflect
end GracefulDiam6
