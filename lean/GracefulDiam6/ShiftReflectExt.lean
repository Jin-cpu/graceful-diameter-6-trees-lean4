import GracefulDiam6.ShiftReflectCore
import GracefulDiam6.ShiftReflect
import GracefulDiam6.KCutClosure
import GracefulDiam6.EndpointLift

/-!
# Shift-Reflect Extensions: Theorems S3, S5.1, and S2.1 (`ShiftReflectExt`)

Zero-Mathlib Lean 4 formalization of three clean extensions to `GracefulDiam6.ShiftReflect`
(zero lookup tables, zero new certificates):

1. **Theorem S3 (`sr_delta1_shift_graceful`, `sr_S3_all_odd_D4t2_p0_graceful`,
   `sr_S3_all_odd_D4t2_graceful`, `sr_S3_all_odd_D4t2_wrap_starB`,
   `sr_S3_all_odd_D4t2_wrap_cat`)**:
   Embeds any `SRPart a (b0 :: bs) 1` with `|b| = |a|` onto `c = 0`, `b_r = 2(M + r) + 1`,
   `a_p = 2(M + 2 + p)`, filling the two unoccupied top labels `{2M + 2, 2M + D + 1}` with
   two gap center leaves on `c = 0`. Combining with `iter_odd_odd_d1`, the `(1, 2M + 1)`-cut
   at `b_0`, and `extAtCenter` proves that every all-odd pure-`s=1` diameter-6 tree with
   `D = 4t + 2` (`t ≥ 0`) arms, arbitrary odd arm sizes `2k_i + 1 ≥ 1`, arbitrary `p_0 ≥ 0`
   `L_2`-leaves on `b_0`, and arbitrary `r ≥ 2` center leaves has exact diameter 6 and admits
   a 0-centered graceful labeling.
2. **Theorem S5.1 (`sr_S5_parity_wall`)**:
   Exact non-existence `¬ Nonempty (SRPart a b 0)` whenever `a.length = b.length` is odd and
   every entry of `a` and `b` is odd (the mod-2 sum obstruction forcing `δ = 1` in Theorem S3).
3. **Lemma S2.1 (`sr_S2_adjacent_cut_graceful`)**:
   Simultaneous Adjacent-Cut Lemma: given adjacent interior `k`-cuts `(g, k)` and
   `(g + 1, k + 1)` on a graceful `RootedH3Tree` `(T₀, f₀)` with anchors labeled `g + k - 1`
   and `g + k + 1`, shifting `x < g` by `0`, `x = g` by `+2q`, and `x ≥ g + 1` by `+4q` and
   attaching `2q` leaves to each anchor yields a graceful labeling preserving `0` and
   `numEdges ↦ numEdges + 4q` for every `q : Nat`.
-/

namespace GracefulDiam6
namespace ShiftReflect

open IntervalCover KCutClosure DoubledForest

/-! ## Local Helpers -/

private theorem srExt_mkSRBranch_numEdges (p_leaves m : Nat) (hm : 1 ≤ m) :
    (mkSRBranch p_leaves m).numEdges = 1 + p_leaves + 2 * m := by
  dsimp [mkSRBranch, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
  rw [sr_repOnes_length, sr_repOnes_sum]; omega

private theorem srExt_map_mkSRBranch0_sum :
    ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x) →
      ((xs.map (mkSRBranch 0)).map BranchA.numEdges).sum = xs.length + 2 * xs.sum
  | [], _ => rfl
  | x :: xs, hpos => by
    have hx := hpos x List.mem_cons_self
    have hxs := srExt_map_mkSRBranch0_sum xs (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [srExt_mkSRBranch_numEdges 0 x hx, hxs]; omega

private theorem srExt_diag_even_odd_hit (M w : Nat) (hw : w < M) :
    ∃ u, 1 ≤ u ∧ u ≤ M ∧ natDist (2 * u) (2 * (M - u) + 1) = 2 * w + 1 := by
  by_cases hpar : (M + w) % 2 = 1
  · refine ⟨(M + w + 1) / 2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega
  · refine ⟨(M - w) / 2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega

private theorem srExt_isKCut_one_of_center_neighbors (T : RootedH3Tree)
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
    · have hkv := hge v hv_ne hv_par; omega
  · intro hk_diff
    let d := (f v).val - (f u).val
    have hd_le : d ≤ T.numEdges := by have := (f v).isLt; dsimp [d]; omega
    obtain ⟨w, hw_ne, hw_par, hfw⟩ := hhit d hk_diff hd_le
    obtain ⟨_, _, _, _, _, huniq⟩ := hf.2 d (by omega) hd_le
    have huv := huniq u v hadj hlt rfl
    have hcw := huniq .center w (Or.inr ⟨hw_ne, hw_par⟩) (by rw [hc, hfw]; omega)
      (by rw [hfw, hc]; omega)
    have hu_c : u = .center := huv.1.trans hcw.1.symm
    subst hu_c
    rw [hc] at hlt ⊢; omega

private theorem srExt_zeroCentered_addCenterLeaves (T₀ : RootedH3Tree) (r : Nat)
    (hzc : HasZeroCenteredGraceful T₀.numEdges T₀.toGraph .center) :
    HasZeroCenteredGraceful (addCenterLeaves T₀ r).numEdges
      (addCenterLeaves T₀ r).toGraph .center := by
  obtain ⟨f₀, hf₀, hc₀⟩ := hzc
  let E := extAtCenter T₀ r
  obtain ⟨f₁, hf₁, hemb, _⟩ := E.kCut_graceful hf₀ (isKCut_top T₀ f₀) (Or.inl (by omega))
  refine ⟨f₁, hf₁, ?_⟩
  have h1 : E.embed .center = .center := rfl
  rw [← h1, hemb .center, hc₀, shiftAt_lt (by omega)]

private theorem srExt_addBranchLeaves_zero (b0 p0 : Nat) :
    addBranchLeaves (mkSRBranch 0 b0) p0 = mkSRBranch p0 b0 := by
  simp [addBranchLeaves, mkSRBranch]

private theorem srExt_addCenterLeaves_add (T : RootedH3Tree) (r1 r2 : Nat) :
    addCenterLeaves (addCenterLeaves T r1) r2 = addCenterLeaves T (r1 + r2) := by
  simp [addCenterLeaves, Nat.add_assoc]

private theorem srExt_prepend_addCenterLeaves (b : BranchA) (T : RootedH3Tree) (r : Nat) :
    EndpointLift.prepend b (addCenterLeaves T r) = addCenterLeaves (EndpointLift.prepend b T) r := by
  rfl

/-! ## 1. Theorem S3: `δ = 1` Mod-2 Embedding & All-Odd `D = 4t + 2, r ≥ 2` -/

/-- Tail tree with the 2 mandatory gap center leaves `{2M + 2, 2M + D + 1}` for `δ = 1`. -/
def srDelta1TailTree (a bs : List Nat) : RootedH3Tree :=
  addCenterLeaves (srEvenTailTree a bs) 2

/-- Core `δ = 1` `RootedH3Tree` with head arm `b_0` (`0` `L_2`-leaves) and `2` gap center leaves. -/
def srDelta1CoreTree (a : List Nat) (b0 : Nat) (bs : List Nat) : RootedH3Tree :=
  EndpointLift.prepend (mkSRBranch 0 b0) (srDelta1TailTree a bs)

/-- General `δ = 1` `RootedH3Tree` with arbitrary `p0` `L_2`-leaves on `b_0` and `r` center leaves. -/
def srDelta1Tree (a : List Nat) (b0 : Nat) (bs : List Nat) (p0 r : Nat) : RootedH3Tree :=
  addCenterLeaves (EndpointLift.prepend (mkSRBranch p0 b0) (srEvenTailTree a bs)) r

/-- Canonical `δ = 1` diameter-6 tree (`p0` `L_2`-leaves on `b_0`, `r` center leaves). -/
def srDelta1Diam6 (a : List Nat) (b0 : Nat) (bs : List Nat) (p0 r : Nat)
    (hD : 1 ≤ bs.length + a.length) : Diam6Tree where
  toRootedH3Tree := srDelta1Tree a b0 bs p0 r
  m_ge_two := by
    simp [srDelta1Tree, addCenterLeaves, EndpointLift.prepend, srEvenTailTree]; omega

private theorem srDelta1CoreTree_branches_len (a : List Nat) (b0 : Nat) (bs : List Nat) :
    (srDelta1CoreTree a b0 bs).branchesA.length = 1 + bs.length + a.length := by
  simp [srDelta1CoreTree, srDelta1TailTree, addCenterLeaves, EndpointLift.prepend, srEvenTailTree]
  omega

private theorem srDelta1CoreTree_numEdges (a : List Nat) (b0 : Nat) (bs : List Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y) :
    (srDelta1CoreTree a b0 bs).numEdges =
      2 * (a.sum + (b0 :: bs).sum) + (1 + bs.length + a.length) + 2 := by
  dsimp [srDelta1CoreTree, srDelta1TailTree, addCenterLeaves, EndpointLift.prepend,
    srEvenTailTree, RootedH3Tree.numEdges]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil]
  rw [srExt_mkSRBranch_numEdges 0 b0 hb0, srExt_map_mkSRBranch0_sum bs hbs,
    srExt_map_mkSRBranch0_sum a ha]
  omega

private theorem srDelta1CoreTree_stars_len (a : List Nat) (b0 : Nat) (bs : List Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (i : Nat) (hi : i < (srDelta1CoreTree a b0 bs).branchesA.length) :
    ((srDelta1CoreTree a b0 bs).branchesA[i]'hi).stars.length =
      if hr : i < (b0 :: bs).length then (b0 :: bs)[i]'hr
      else a[i - (1 + bs.length)]'(by
        simp only [List.length_cons] at hr; rw [srDelta1CoreTree_branches_len] at hi; omega) := by
  cases i with
  | zero =>
    have h0 : (srDelta1CoreTree a b0 bs).branchesA[0]'hi = mkSRBranch 0 b0 := rfl
    rw [h0]
    simp only [List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
    dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega
  | succ i' =>
    have hi' : i' < (bs.map (mkSRBranch 0) ++ a.map (mkSRBranch 0)).length := by
      rw [srDelta1CoreTree_branches_len] at hi; simp; omega
    have hcons : (srDelta1CoreTree a b0 bs).branchesA[i' + 1]'hi =
        (bs.map (mkSRBranch 0) ++ a.map (mkSRBranch 0))[i']'hi' := rfl
    rw [hcons]
    simp only [List.length_cons]
    by_cases hb : i' < bs.length
    · have hh : i' + 1 < bs.length + 1 := by omega
      rw [dite_true_sr hh, List.getElem_append_left (by simp; exact hb)]
      simp only [List.getElem_cons_succ, List.getElem_map]
      have hy : 1 ≤ bs[i']'hb := hbs _ (List.getElem_mem hb)
      dsimp [mkSRBranch]; rw [sr_repOnes_length]; omega
    · have hh : ¬(i' + 1 < bs.length + 1) := by omega
      rw [dite_false_sr hh, List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map]
      have ha_idx : i' + 1 - (1 + bs.length) < a.length := by
        rw [srDelta1CoreTree_branches_len] at hi; omega
      have hx : 1 ≤ a[i' + 1 - (1 + bs.length)]'ha_idx := ha _ (List.getElem_mem ha_idx)
      have heq_get : a[i' - bs.length]'(by omega) = a[i' + 1 - (1 + bs.length)]'ha_idx := by
        congr 1; omega
      dsimp [mkSRBranch]; rw [sr_repOnes_length, heq_get]; omega

/-- Raw `Nat` vertex labeling for the `δ = 1` Mod-2 embedding on `srDelta1CoreTree a b0 bs`. -/
def srDelta1Raw (a : List Nat) (b0 : Nat) (bs : List Nat)
    (S : SRPart a (b0 :: bs) 1) : H3Vertex (srDelta1CoreTree a b0 bs) → Nat :=
  let M := a.sum + (b0 :: bs).sum
  let nb := 1 + bs.length
  let D := nb + a.length
  fun
  | .center => 0
  | .l1Leaf idx => if idx.val = 0 then 2 * M + 2 else 2 * M + D + 1
  | .bRoot _ => 0
  | .bLeaf _ _ => 0
  | .aRoot i =>
      if i.val < nb then 2 * (M + i.val) + 1
      else 2 * (M + 2 + (i.val - nb))
  | .aL2Leaf _ _ => 0
  | .aL2Star i j =>
      if i.val < nb then 2 * (M - S.uB i.val j.val) + 1
      else 2 * S.uA (i.val - nb) j.val
  | .aL3Leaf i j _ =>
      if i.val < nb then 2 * S.uB i.val j.val
      else 2 * (M - S.uA (i.val - nb) j.val) + 1

private theorem srDelta1_center_child_hit (a : List Nat) (b0 : Nat) (bs : List Nat)
    (hlen : 1 + bs.length = a.length)
    (S : SRPart a (b0 :: bs) 1) :
    let T := srDelta1CoreTree a b0 bs
    let M := a.sum + (b0 :: bs).sum
    let D := (1 + bs.length) + a.length
    ∀ x, 2 * M + 1 ≤ x → x ≤ 2 * M + D + 2 →
      ∃ w : H3Vertex T, w ≠ .center ∧ w.parent = .center ∧ srDelta1Raw a b0 bs S w = x := by
  intro T M D x hx_lo hx_hi
  let nb := 1 + bs.length
  have hsum_b : (b0 :: bs).sum = b0 + bs.sum := List.sum_cons
  have hM_def : M = a.sum + (b0 :: bs).sum := rfl
  have hnb_def : nb = 1 + bs.length := rfl
  have hD_def : D = nb + a.length := rfl
  by_cases hpar : x % 2 = 1
  · by_cases htop : x = 2 * M + D + 1
    · refine ⟨.l1Leaf ⟨1, by change 1 < 0 + 2; decide⟩, by simp, rfl, ?_⟩
      dsimp [srDelta1Raw]; omega
    · let r := (x - 1) / 2 - M
      have hr_nb : r < nb := by dsimp [r]; omega
      have hi : r < T.branchesA.length := by rw [srDelta1CoreTree_branches_len]; omega
      refine ⟨.aRoot ⟨r, hi⟩, by simp, rfl, ?_⟩
      dsimp [srDelta1Raw]
      rw [ite_true_sr hr_nb]; dsimp [r]; omega
  · by_cases hbot : x = 2 * M + 2
    · refine ⟨.l1Leaf ⟨0, by change 0 < 0 + 2; decide⟩, by simp, rfl, ?_⟩
      dsimp [srDelta1Raw]; omega
    · let p := x / 2 - (M + 2)
      have hp_a : p < a.length := by dsimp [p]; omega
      have hi : nb + p < T.branchesA.length := by rw [srDelta1CoreTree_branches_len]; omega
      refine ⟨.aRoot ⟨nb + p, hi⟩, by simp, rfl, ?_⟩
      dsimp [srDelta1Raw]
      rw [ite_false_sr (by omega)]; dsimp [p]; omega

/-- **Theorem SR-Delta1 (`sr_delta1_shift_graceful`)**:
    Given `S : SRPart a (b0 :: bs) 1` with `(b0 :: bs).length = a.length`, `srDelta1CoreTree a b0 bs`
    (containing `2` gap center leaves) admits a 0-centered graceful labeling with
    `f(.aRoot 0) = 2M + 1` and exact interior `(1, 2M + 1)`-cut at `b_0`. -/
theorem sr_delta1_shift_graceful (a : List Nat) (b0 : Nat) (bs : List Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hlen : 1 + bs.length = a.length)
    (S : SRPart a (b0 :: bs) 1) :
    let T := srDelta1CoreTree a b0 bs
    let M := a.sum + (b0 :: bs).sum
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (∀ v, (f v).val = srDelta1Raw a b0 bs S v) ∧
      (f .center).val = 0 ∧
      (f (.aRoot ⟨0, by rw [srDelta1CoreTree_branches_len]; omega⟩)).val = 2 * M + 1 ∧
      IsKCut T f 1 (2 * M + 1) := by
  let T := srDelta1CoreTree a b0 bs
  let M := a.sum + (b0 :: bs).sum
  let nb := 1 + bs.length
  let D := nb + a.length
  let fRaw := srDelta1Raw a b0 bs S
  have hsum_b : (b0 :: bs).sum = b0 + bs.sum := List.sum_cons
  have hM_def : M = a.sum + (b0 :: bs).sum := rfl
  have hnb_def : nb = 1 + bs.length := rfl
  have hD_def : D = nb + a.length := rfl
  have hn : T.numEdges = 2 * M + D + 2 := srDelta1CoreTree_numEdges a b0 bs ha hb0 hbs
  let iB (r : Nat) (hr : r < (b0 :: bs).length) : Fin T.branchesA.length :=
    ⟨r, by rw [srDelta1CoreTree_branches_len]; simp at hr; omega⟩
  let jB (r j : Nat) (hr : r < (b0 :: bs).length) (hj : j < (b0 :: bs)[r]'hr) :
      Fin (T.branchesA[iB r hr]).stars.length :=
    ⟨j, by
      have hsl := srDelta1CoreTree_stars_len a b0 bs ha hb0 hbs r (iB r hr).isLt
      rw [dite_true_sr hr] at hsl
      change j < (T.branchesA[r]'(iB r hr).isLt).stars.length
      rw [hsl]; exact hj⟩
  let iA (p : Nat) (hp : p < a.length) : Fin T.branchesA.length :=
    ⟨nb + p, by rw [srDelta1CoreTree_branches_len]; omega⟩
  let jA (p j : Nat) (hp : p < a.length) (hj : j < a[p]'hp) :
      Fin (T.branchesA[iA p hp]).stars.length :=
    ⟨j, by
      have hsl := srDelta1CoreTree_stars_len a b0 bs ha hb0 hbs (nb + p) (iA p hp).isLt
      have hnr : ¬(nb + p < (b0 :: bs).length) := by simp; omega
      rw [dite_false_sr hnr] at hsl
      have hp_eq : nb + p - (1 + bs.length) = p := by omega
      change j < (T.branchesA[nb + p]'(iA p hp).isLt).stars.length
      rw [hsl]; simpa [hp_eq] using hj⟩
  have hstar_pos : ∀ (i : Fin T.branchesA.length) (j : Fin (T.branchesA[i]).stars.length),
      0 < (T.branchesA[i]).stars[j] :=
    fun i j => (T.branchesA[i]).stars_pos _ (List.getElem_mem j.isLt)
  have hf : ∀ x, x ≤ T.numEdges → Hit fRaw x := by
    intro x hx; rw [hn] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨.center, rfl⟩
    · by_cases hxm : x ≤ 2 * M
      · by_cases hpar : x % 2 = 0
        · let u := x / 2
          rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
            dsimp [fRaw, srDelta1Raw, iA, jA]
            rw [ite_false_sr (by omega)]
            have hsub : nb + p - nb = p := by omega
            rw [hsub, heq]; dsimp [u]; omega
          · refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj) ⟨0, hstar_pos _ _⟩, ?_⟩
            have hlt : r < nb := by simp at hr; omega
            dsimp [fRaw, srDelta1Raw, iB, jB]
            rw [ite_true_sr hlt, heq]; dsimp [u]; omega
        · let u := M - (x - 1) / 2
          rcases S.u_hit u (by dsimp [u]; omega) (by dsimp [u]; omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj) ⟨0, hstar_pos _ _⟩, ?_⟩
            dsimp [fRaw, srDelta1Raw, iA, jA]
            rw [ite_false_sr (by omega)]
            have hsub : nb + p - nb = p := by omega
            rw [hsub, heq]; dsimp [u]; omega
          · refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
            have hlt : r < nb := by simp at hr; omega
            dsimp [fRaw, srDelta1Raw, iB, jB]
            rw [ite_true_sr hlt, heq]; dsimp [u]; omega
      · obtain ⟨w, _, _, hw_eq⟩ := srDelta1_center_child_hit a b0 bs hlen S x (by omega) hx
        exact ⟨w, hw_eq⟩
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
            unfold weight; dsimp [H3Vertex.parent, fRaw, srDelta1Raw, iA, jA]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : nb + p - nb = p := by omega
            rw [hsub]; unfold natDist; split <;> (dsimp [d0] at *; omega)
          · have hbnd := S.b_bound r hr j hj
            have hlt : r < nb := by simp at hr; omega
            refine ⟨.aL2Star (iB r hr) (jB r j hr hj), ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srDelta1Raw, iB, jB]
            rw [ite_true_sr hlt, ite_true_sr hlt]
            unfold natDist; split <;> (dsimp [d0] at *; omega)
        · obtain ⟨u, hu1, hu2, hdist⟩ := srExt_diag_even_odd_hit M ((d - 1) / 2) (by omega)
          dsimp [M] at hdist
          rcases S.u_hit u hu1 (by omega) with
            ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
          · refine ⟨.aL3Leaf (iA p hp) (jA p j hp hj) ⟨0, hstar_pos _ _⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srDelta1Raw, iA, jA]
            rw [ite_false_sr (by omega), ite_false_sr (by omega)]
            have hsub : nb + p - nb = p := by omega
            rw [hsub, heq, natDist_symm, hdist]; omega
          · have hlt : r < nb := by simp at hr; omega
            refine ⟨.aL3Leaf (iB r hr) (jB r j hr hj) ⟨0, hstar_pos _ _⟩, ?_⟩
            unfold weight; dsimp [H3Vertex.parent, fRaw, srDelta1Raw, iB, jB]
            rw [ite_true_sr hlt, ite_true_sr hlt, heq, hdist]; omega
      · obtain ⟨w, _, hw_par, hw_eq⟩ := srDelta1_center_child_hit a b0 bs hlen S d (by omega) hd
        refine ⟨w, ?_⟩
        unfold weight; rw [hw_par]
        change natDist (srDelta1Raw a b0 bs S w) 0 = d
        rw [hw_eq]; unfold natDist; split <;> omega
  let f := mkGracefulFin fRaw hf
  have hgf : IsGraceful T.numEdges T.toGraph f := isGraceful_of_hits hf hw
  have hcut : IsKCut T f 1 (2 * M + 1) := by
    refine srExt_isKCut_one_of_center_neighbors T f hgf rfl (2 * M + 1) (by omega) (by omega) ?_ ?_
    · intro v hv_ne hv_par
      cases v with
      | center => exact absurd rfl hv_ne
      | l1Leaf idx => dsimp [f, mkGracefulFin, fRaw, srDelta1Raw]; split <;> omega
      | bRoot j => exact absurd j.isLt (Nat.not_lt_zero _)
      | bLeaf j _ => exact absurd j.isLt (Nat.not_lt_zero _)
      | aRoot i => dsimp [f, mkGracefulFin, fRaw, srDelta1Raw]; split <;> omega
      | aL2Leaf _ _ => cases hv_par
      | aL2Star _ _ => cases hv_par
      | aL3Leaf _ _ _ => cases hv_par
    · intro d hd_lo hd_hi
      rw [hn] at hd_hi
      exact srDelta1_center_child_hit a b0 bs hlen S d hd_lo hd_hi
  refine ⟨f, hgf, fun _ => rfl, rfl, ?_, hcut⟩
  dsimp [f, mkGracefulFin, fRaw, srDelta1Raw]
  rw [ite_true_sr (by omega)]

/-- Closed-form `SRPart` at `δ = 1` for equal-length all-odd arm lists (any ordering). -/
def sr_all_odd_delta1_part (kas kbs : List Nat) (hlen : kas.length = kbs.length) :
    SRPart (kas.map (fun k => 2 * k + 1)) (kbs.map (fun k => 2 * k + 1)) 1 :=
  (iter_odd_odd_d1 kas kbs hlen (srPart_all_zero [] [] 1 (by simp) (by simp))).cast
    (List.append_nil _) (List.append_nil _) rfl

/-- **Headline Theorem S3 with `p_0` (`sr_S3_all_odd_D4t2_p0_graceful`)**:
    Every all-odd pure-`s=1` diameter-6 tree with `D = 4t + 2` (`t ≥ 0`) arms (arbitrary odd
    sizes `2k_i + 1 ≥ 1` in any order), arbitrary `p_0 ≥ 0` `L_2`-leaves on `b_0`, and
    arbitrary `r ≥ 2` center leaves has exact diameter 6 and admits a 0-centered graceful labeling. -/
theorem sr_S3_all_odd_D4t2_p0_graceful (t p0 r : Nat) (hr : 2 ≤ r)
    (ka0 kb0 : Nat) (kas kbs : List Nat)
    (ha_len : kas.length = 2 * t) (hb_len : kbs.length = 2 * t) :
    let a : List Nat := (2 * ka0 + 1) :: kas.map (fun k => 2 * k + 1)
    let b0 := 2 * kb0 + 1
    let bs : List Nat := kbs.map (fun k => 2 * k + 1)
    have hD : 1 ≤ bs.length + a.length := by dsimp [a, bs]; simp; omega
    let T := srDelta1Diam6 a b0 bs p0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  intro a b0 bs hD T
  refine ⟨T.hasDiameter6, ?_⟩
  have ha_pos : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · rw [List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; omega
  have hbs_pos : ∀ y ∈ bs, 1 ≤ y := by
    intro y hy; rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega
  have hlen : 1 + bs.length = a.length := by dsimp [a, bs]; simp; omega
  have S : SRPart a (b0 :: bs) 1 :=
    (sr_all_odd_delta1_part (ka0 :: kas) (kb0 :: kbs) (by simp [ha_len, hb_len])).cast
      (by simp [a]) (by simp [b0, bs]) rfl
  let M := a.sum + (b0 :: bs).sum
  obtain ⟨f₀, hf₀, _, hc₀, hb0_val, hcut⟩ :=
    sr_delta1_shift_graceful a b0 bs ha_pos (by omega) hbs_pos hlen S
  have hn₀ := srDelta1CoreTree_numEdges a b0 bs ha_pos (by omega) hbs_pos
  let E := extAtARootHead (mkSRBranch 0 b0) (srDelta1TailTree a bs) p0
  have hanc : 1 ≤ (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val ∧
      (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val = 1 + (2 * M + 1) - 1 := by
    have hb0' : (f₀ (.aRoot ⟨0, Nat.zero_lt_succ _⟩)).val = 2 * M + 1 := hb0_val
    omega
  obtain ⟨f₁, hf₁, h0, _⟩ := E.kCut_preserves_ends hf₀ (by omega) (by change 1 ≤ (srDelta1CoreTree a b0 bs).numEdges; omega) hcut (Or.inr hanc)
  have hzc_p0 := srExt_zeroCentered_addCenterLeaves
    (EndpointLift.prepend (addBranchLeaves (mkSRBranch 0 b0) p0) (srDelta1TailTree a bs))
    (r - 2) ⟨f₁, hf₁, h0 .center hc₀⟩
  have hTeq : addCenterLeaves (EndpointLift.prepend (addBranchLeaves (mkSRBranch 0 b0) p0) (srDelta1TailTree a bs)) (r - 2) =
      srDelta1Tree a b0 bs p0 r := by
    rw [srExt_addBranchLeaves_zero, srDelta1TailTree, srExt_prepend_addCenterLeaves,
      srExt_addCenterLeaves_add, srDelta1Tree]
    congr 1; omega
  dsimp only [T, srDelta1Diam6]
  rw [← hTeq]
  exact hzc_p0

/-- **Headline Theorem S3 (`sr_S3_all_odd_D4t2_graceful`)**:
    Every all-odd pure-`s=1` diameter-6 tree `srEvenDiam6 a b0 bs 0 r hD` with `D = 4t + 2`
    (`t ≥ 0`) arms and `r ≥ 2` center leaves has exact diameter 6 and admits a 0-centered
    graceful labeling. -/
theorem sr_S3_all_odd_D4t2_graceful (t r : Nat) (hr : 2 ≤ r)
    (ka0 kb0 : Nat) (kas kbs : List Nat)
    (ha_len : kas.length = 2 * t) (hb_len : kbs.length = 2 * t) :
    let a : List Nat := (2 * ka0 + 1) :: kas.map (fun k => 2 * k + 1)
    let b0 := 2 * kb0 + 1
    let bs : List Nat := kbs.map (fun k => 2 * k + 1)
    have hD : 1 ≤ bs.length + a.length := by dsimp [a, bs]; simp; omega
    let T := srEvenDiam6 a b0 bs 0 r hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  sr_S3_all_odd_D4t2_p0_graceful t 0 r hr ka0 kb0 kas kbs ha_len hb_len

/-- **Corollary S3-wrapStarB (`sr_S3_all_odd_D4t2_wrap_starB`)**:
    Wrap an arbitrary shallow height-2 star `t_sh ≥ 1` (even or odd) plus `r_extra ≥ 0` extra
    center leaves onto any `srDelta1Tree a b0 bs p0 2` all-odd `D = 4t + 2` core. -/
theorem sr_S3_all_odd_D4t2_wrap_starB (t p0 t_sh r_extra : Nat) (ht_sh : 1 ≤ t_sh)
    (ka0 kb0 : Nat) (kas kbs : List Nat)
    (ha_len : kas.length = 2 * t) (hb_len : kbs.length = 2 * t) :
    let a : List Nat := (2 * ka0 + 1) :: kas.map (fun k => 2 * k + 1)
    let b0 := 2 * kb0 + 1
    let bs : List Nat := kbs.map (fun k => 2 * k + 1)
    let T₀ := srDelta1Tree a b0 bs p0 2
    HasGracefulLabeling (T₀.wrapStarB t_sh ht_sh r_extra).numEdges
      (T₀.wrapStarB t_sh ht_sh r_extra).toGraph := by
  intro a b0 bs T₀
  have ⟨_, ⟨f₀, hf₀, hc₀⟩⟩ :=
    sr_S3_all_odd_D4t2_p0_graceful t p0 2 (by omega) ka0 kb0 kas kbs ha_len hb_len
  exact alphaWrap_starB_at_endpoint T₀ t_sh ht_sh r_extra hf₀ (Or.inl hc₀)

/-- **Corollary S3-wrapCat (`sr_S3_all_odd_D4t2_wrap_cat`)**:
    Wrap an arbitrary single-star caterpillar branch `(ℓ, [s])` (`s ≥ 1`) plus `r_extra ≥ 0`
    extra center leaves onto any `srDelta1Tree a b0 bs p0 2` all-odd `D = 4t + 2` core. -/
theorem sr_S3_all_odd_D4t2_wrap_cat (t p0 ℓ s r_extra : Nat) (hs : 1 ≤ s)
    (ka0 kb0 : Nat) (kas kbs : List Nat)
    (ha_len : kas.length = 2 * t) (hb_len : kbs.length = 2 * t) :
    let a : List Nat := (2 * ka0 + 1) :: kas.map (fun k => 2 * k + 1)
    let b0 := 2 * kb0 + 1
    let bs : List Nat := kbs.map (fun k => 2 * k + 1)
    let T₀ := srDelta1Tree a b0 bs p0 2
    let A₀ : BranchA := { p := ℓ, stars := [s], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (T₀.wrapBranchA A₀ r_extra).numEdges
      (T₀.wrapBranchA A₀ r_extra).toGraph := by
  intro a b0 bs T₀ A₀
  have ⟨_, ⟨f₀, hf₀, hc₀⟩⟩ :=
    sr_S3_all_odd_D4t2_p0_graceful t p0 2 (by omega) ka0 kb0 kas kbs ha_len hb_len
  exact alphaWrap_caterpillar_at_endpoint T₀ ℓ s r_extra hs hf₀ (Or.inl hc₀)

/-! ## 2. Theorem S5.1: Exact Mod-2 Parity Wall for `SRPart a b 0` -/

private def srTri : Nat → Nat
  | 0 => 0
  | n + 1 => srTri n + (n + 1)

private theorem srExt_erase_sum : ∀ (l : List Nat) (x : Nat), x ∈ l → (l.erase x).sum + x = l.sum
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    by_cases hxy : y = x
    · subst hxy; simp [List.erase_cons_head]; omega
    · have hne : ¬(y == x) = true := by simp [hxy]
      rw [List.erase_cons_tail hne]
      have hy : x ∈ ys := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hxy
        · exact hm
      have ih := srExt_erase_sum ys x hy
      simp only [List.sum_cons]; omega

private theorem srExt_sum_eq_tri :
    ∀ (M : Nat) (l : List Nat), l.length = M → (∀ x, 1 ≤ x → x ≤ M → x ∈ l) → l.sum = srTri M
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | M + 1, l, hlen, hcov => by
    have hmem : M + 1 ∈ l := hcov (M + 1) (by omega) (Nat.le_refl _)
    have hlen' : (l.erase (M + 1)).length = M := by
      rw [List.length_erase_of_mem hmem, hlen]; omega
    have hcov' : ∀ x, 1 ≤ x → x ≤ M → x ∈ l.erase (M + 1) := by
      intro x hx1 hx2
      exact (List.mem_erase_of_ne (by omega)).mpr (hcov x hx1 (by omega))
    have ih := srExt_sum_eq_tri M (l.erase (M + 1)) hlen' hcov'
    have hsum := srExt_erase_sum l (M + 1) hmem
    dsimp [srTri]; omega

private def srFlat (f : Nat → Nat → Nat) (base : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => (List.range c).map (f base) ++ srFlat f (base + 1) cs

private def srWeightedSum (base : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => base * c + srWeightedSum (base + 1) cs

private theorem srFlat_length (f : Nat → Nat → Nat) :
    ∀ (base : Nat) (cs : List Nat), (srFlat f base cs).length = cs.sum
  | _, [] => rfl
  | base, c :: cs => by simp [srFlat, srFlat_length f (base + 1) cs]

private theorem srFlat_mem (f : Nat → Nat → Nat) :
    ∀ (base : Nat) (cs : List Nat) (i : Nat) (hi : i < cs.length) (j : Nat) (_ : j < cs[i]'hi),
      f (base + i) j ∈ srFlat f base cs
  | _, [], _, hi, _, _ => by simp at hi
  | base, c :: cs, 0, _, j, hj => by
    simp only [Nat.add_zero, srFlat, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨j, by simpa using hj, rfl⟩
  | base, _ :: cs, i + 1, hi, j, hj => by
    simp only [srFlat, List.mem_append]
    have h := srFlat_mem f (base + 1) cs i (by simp at hi; omega) j (by simpa using hj)
    have heq : base + 1 + i = base + (i + 1) := by omega
    rw [heq] at h
    exact Or.inr h

private theorem srRange_sum_const (g : Nat → Nat) (K : Nat) :
    ∀ (c : Nat), (∀ j, j < c → g j ≤ K) →
      ((List.range c).map g).sum + ((List.range c).map (fun j => K - g j)).sum = K * c
  | 0, _ => by simp
  | c + 1, hle => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have ih := srRange_sum_const g K c (fun j hj => hle j (by omega))
    have hc := hle c (Nat.lt_succ_self c)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Nat.mul_succ]; omega

private theorem srRange_sum_shift (g : Nat → Nat) (s : Nat) :
    ∀ (c : Nat), ((List.range c).map (fun j => s + g j)).sum = s * c + ((List.range c).map g).sum
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have ih := srRange_sum_shift g s c
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Nat.mul_succ]; omega

private theorem srFlat_sum_A (uA : Nat → Nat → Nat) (M : Nat) :
    ∀ (base : Nat) (cs : List Nat),
      (∀ i (hi : i < cs.length) j, j < cs[i]'hi → uA (base + i) j ≤ M + 1 + (base + i)) →
      (srFlat uA base cs).sum + (srFlat (fun p j => M + 1 + p - uA p j) base cs).sum =
        (M + 1) * cs.sum + srWeightedSum base cs
  | _, [], _ => by simp [srFlat, srWeightedSum]
  | base, c :: cs, hle => by
    simp only [srFlat, List.sum_append, List.sum_cons, srWeightedSum]
    have hhead := srRange_sum_const (uA base) (M + 1 + base) c (fun j hj =>
      hle 0 (by simp) j (by simpa using hj))
    have htail := srFlat_sum_A uA M (base + 1) cs (fun i hi j hj => by
      have h := hle (i + 1) (by simp; omega) j (by simpa using hj)
      have heq : base + 1 + i = base + (i + 1) := by omega
      rwa [heq])
    rw [Nat.add_mul] at hhead
    rw [Nat.mul_add]
    omega

private theorem srFlat_sum_B (uB : Nat → Nat → Nat) :
    ∀ (base : Nat) (cs : List Nat),
      (srFlat (fun r j => r + uB r j) base cs).sum =
        (srFlat uB base cs).sum + srWeightedSum base cs
  | _, [] => by simp [srFlat, srWeightedSum]
  | base, c :: cs => by
    simp only [srFlat, List.sum_append, srWeightedSum]
    have hhead := srRange_sum_shift (uB base) base c
    have htail := srFlat_sum_B uB (base + 1) cs
    omega

private theorem srOdd_sum_mod2 :
    ∀ (xs : List Nat), (∀ x ∈ xs, x % 2 = 1) → xs.sum % 2 = xs.length % 2
  | [], _ => rfl
  | x :: xs, hodd => by
    have hx := hodd x List.mem_cons_self
    have hxs := srOdd_sum_mod2 xs (fun y hy => hodd y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons]; omega

private theorem srOdd_wsum_mod2 :
    ∀ (base : Nat) (xs ys : List Nat), xs.length = ys.length →
      (∀ x ∈ xs, x % 2 = 1) → (∀ y ∈ ys, y % 2 = 1) →
      srWeightedSum base xs % 2 = srWeightedSum base ys % 2
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | base, x :: xs, y :: ys, hlen, hx, hy => by
    have hx0 := hx x List.mem_cons_self
    have hy0 := hy y List.mem_cons_self
    have hxb : (base * x) % 2 = base % 2 := by
      rw [Nat.mul_mod, hx0, Nat.mul_one, Nat.mod_mod]
    have hyb : (base * y) % 2 = base % 2 := by
      rw [Nat.mul_mod, hy0, Nat.mul_one, Nat.mod_mod]
    have ih := srOdd_wsum_mod2 (base + 1) xs ys (by simp at hlen; omega)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    simp only [srWeightedSum]; omega

/-- **Theorem S5.1 (`sr_S5_parity_wall`)**:
    No `SRPart a b 0` exists when `a.length = b.length` is odd (i.e. `D = 4t + 2`) and every
    entry of `a` and `b` is odd. -/
theorem sr_S5_parity_wall (a b : List Nat)
    (hlen : a.length = b.length) (hlen_odd : a.length % 2 = 1)
    (ha_odd : ∀ x ∈ a, x % 2 = 1) (hb_odd : ∀ y ∈ b, y % 2 = 1) :
    ¬ Nonempty (SRPart a b 0) := by
  rintro ⟨S⟩
  let M := a.sum + b.sum
  let fD_A := fun p j => M + 1 + p - S.uA p j
  let fD_B := fun r j => r + S.uB r j
  let valsU := srFlat S.uA 0 a ++ srFlat S.uB 0 b
  let valsD := srFlat fD_A 0 a ++ srFlat fD_B 0 b
  have hsumU : valsU.sum = srTri M := by
    refine srExt_sum_eq_tri M valsU ?_ ?_
    · simp [valsU, srFlat_length, M]
    · intro u hu1 hu2
      simp only [valsU, List.mem_append]
      rcases S.u_hit u hu1 hu2 with ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · left; rw [← heq]; simpa using srFlat_mem S.uA 0 a p hp j hj
      · right; rw [← heq]; simpa using srFlat_mem S.uB 0 b r hr j hj
  have hsumD : valsD.sum = srTri M := by
    refine srExt_sum_eq_tri M valsD ?_ ?_
    · simp [valsD, srFlat_length, M]
    · intro d hd1 hd2
      simp only [valsD, List.mem_append]
      rcases S.d_hit d hd1 hd2 with ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · left; rw [← heq]; simpa [fD_A, M] using srFlat_mem fD_A 0 a p hp j hj
      · right; rw [← heq]; simpa [fD_B] using srFlat_mem fD_B 0 b r hr j hj
  have hA := srFlat_sum_A S.uA M 0 a (fun i hi j hj => by
    have hb := S.a_bound i hi j hj; simp [M]; omega)
  have hB := srFlat_sum_B S.uB 0 b
  have hEq : valsU.sum = valsD.sum := hsumU.trans hsumD.symm
  simp only [valsU, valsD, List.sum_append, fD_A, fD_B] at hEq hA hB
  have h2u : 2 * (srFlat S.uA 0 a).sum =
      (M + 1) * a.sum + srWeightedSum 0 a + srWeightedSum 0 b := by omega
  have ha_sum_odd : a.sum % 2 = 1 := by rw [srOdd_sum_mod2 a ha_odd, hlen_odd]
  have hb_sum_odd : b.sum % 2 = 1 := by rw [srOdd_sum_mod2 b hb_odd, ← hlen, hlen_odd]
  have hM_even : M % 2 = 0 := by dsimp [M]; omega
  have hprod_odd : ((M + 1) * a.sum) % 2 = 1 := by
    rw [Nat.mul_mod, ha_sum_odd]; omega
  have hw_eq := srOdd_wsum_mod2 0 a b hlen ha_odd hb_odd
  omega

/-! ## 3. Lemma S2.1: Simultaneous Adjacent-Cut Lemma -/

/-- Three-piece label shift for simultaneous adjacent-cut insertion at `(g, k)` and `(g + 1, k + 1)`. -/
def shiftTwin (g q x : Nat) : Nat :=
  if x < g then x else if x = g then g + 2 * q else x + 4 * q

private theorem shiftTwin_lt {g q x : Nat} (h : x < g) : shiftTwin g q x = x := by
  unfold shiftTwin; rw [ite_true_sr h]

private theorem shiftTwin_eq {g q : Nat} : shiftTwin g q g = g + 2 * q := by
  unfold shiftTwin; rw [ite_false_sr (by omega), ite_true_sr rfl]

private theorem shiftTwin_gt {g q x : Nat} (h : g < x) : shiftTwin g q x = x + 4 * q := by
  unfold shiftTwin; rw [ite_false_sr (by omega), ite_false_sr (by omega)]

/-- **Lemma S2.1 (`sr_S2_adjacent_cut_graceful`)**:
    Given adjacent interior cuts `(g, k)` and `(g + 1, k + 1)` on a graceful `RootedH3Tree`
    `(T₀, f₀)` with `f₀ anc₁ = g + k - 1` and `f₀ anc₂ = g + k + 1` (`1 ≤ g`, `2 ≤ k`),
    attaching `2q` leaves to `anc₁` and `2q` leaves to `anc₂` yields a graceful labeling
    mapping every old vertex `v` to `shiftTwin g q (f₀ v).val` (preserving `0` and
    `T₀.numEdges ↦ T₂.numEdges`). -/
theorem sr_S2_adjacent_cut_graceful
    {T₀ T₁ T₂ : RootedH3Tree} {anc₁ anc₂ : H3Vertex T₀} {q : Nat}
    (E₁ : LeafBatchExt T₀ T₁ anc₁ (2 * q))
    (E₂ : LeafBatchExt T₁ T₂ (E₁.embed anc₂) (2 * q))
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg1 : 1 ≤ g) (hk : 2 ≤ k)
    (hcut1 : IsKCut T₀ f₀ g k) (hcut2 : IsKCut T₀ f₀ (g + 1) (k + 1))
    (hanc1 : (f₀ anc₁).val = g + k - 1) (hanc2 : (f₀ anc₂).val = g + k + 1) :
    ∃ f₂ : H3Vertex T₂ → Fin (T₂.numEdges + 1),
      IsGraceful T₂.numEdges T₂.toGraph f₂ ∧
      (∀ v : H3Vertex T₀, (f₂ (E₂.embed (E₁.embed v))).val = shiftTwin g q (f₀ v).val) ∧
      (∀ v : H3Vertex T₀, (f₀ v).val = 0 → (f₂ (E₂.embed (E₁.embed v))).val = 0) ∧
      (∀ v : H3Vertex T₀, (f₀ v).val = T₀.numEdges →
        (f₂ (E₂.embed (E₁.embed v))).val = T₂.numEdges) := by
  have hm0 : g + k + 1 ≤ T₀.numEdges := by have := (f₀ anc₂).isLt; omega
  have hsurj : Function.Surjective f₀ := hf₀.1.2
  have hn2 : T₂.numEdges = T₀.numEdges + 4 * q := by rw [E₂.edges_eq, E₁.edges_eq]; omega
  let fn1 : Fin (2 * q) → Nat :=
    fun j => if j.val < q then g + 2 * j.val else g + 2 * q + 1 + 2 * (j.val - q)
  let fn2 : Fin (2 * q) → Nat :=
    fun j => if j.val < q then g + 1 + 2 * j.val else g + 2 * q + 2 + 2 * (j.val - q)
  let fRaw : H3Vertex T₂ → Nat :=
    E₂.labelMap (E₁.labelMap (fun v => shiftTwin g q (f₀ v).val) fn1) fn2
  have hEmb : ∀ v, fRaw (E₂.embed (E₁.embed v)) = shiftTwin g q (f₀ v).val := fun v => by
    dsimp [fRaw]; rw [E₂.labelMap_embed, E₁.labelMap_embed]
  have hN1 : ∀ j, fRaw (E₂.embed (E₁.newLeaf j)) = fn1 j := fun j => by
    dsimp [fRaw]; rw [E₂.labelMap_embed, E₁.labelMap_new]
  have hN2 : ∀ j, fRaw (E₂.newLeaf j) = fn2 j := fun j => by
    dsimp [fRaw]; rw [E₂.labelMap_new]
  have hA1 : fRaw (E₂.embed (E₁.embed anc₁)) = g + k + 4 * q - 1 := by
    rw [hEmb, hanc1, shiftTwin_gt (by omega)]; omega
  have hA2 : fRaw (E₂.embed (E₁.embed anc₂)) = g + k + 4 * q + 1 := by
    rw [hEmb, hanc2, shiftTwin_gt (by omega)]; omega
  have hf : ∀ x, x ≤ T₂.numEdges → Hit fRaw x := by
    intro x hx; rw [hn2] at hx
    by_cases h1 : x < g
    · obtain ⟨v, hv⟩ := hsurj ⟨x, by omega⟩
      have hval : (f₀ v).val = x := congrArg Fin.val hv
      refine ⟨E₂.embed (E₁.embed v), ?_⟩
      rw [hEmb, hval, shiftTwin_lt h1]
    · by_cases h2 : x < g + 2 * q
      · by_cases hp : (x - g) % 2 = 0
        · refine ⟨E₂.embed (E₁.newLeaf ⟨(x - g) / 2, by omega⟩), ?_⟩
          rw [hN1]; dsimp [fn1]; split <;> omega
        · refine ⟨E₂.newLeaf ⟨(x - g - 1) / 2, by omega⟩, ?_⟩
          rw [hN2]; dsimp [fn2]; split <;> omega
      · by_cases h3 : x = g + 2 * q
        · obtain ⟨v, hv⟩ := hsurj ⟨g, by omega⟩
          have hval : (f₀ v).val = g := congrArg Fin.val hv
          refine ⟨E₂.embed (E₁.embed v), ?_⟩
          rw [hEmb, hval, shiftTwin_eq]; omega
        · by_cases h4 : x ≤ g + 4 * q
          · by_cases hp : (x - (g + 2 * q + 1)) % 2 = 0
            · refine ⟨E₂.embed (E₁.newLeaf ⟨q + (x - (g + 2 * q + 1)) / 2, by omega⟩), ?_⟩
              rw [hN1]; dsimp [fn1]; split <;> omega
            · refine ⟨E₂.newLeaf ⟨q + (x - (g + 2 * q + 2)) / 2, by omega⟩, ?_⟩
              rw [hN2]; dsimp [fn2]; split <;> omega
          · obtain ⟨v, hv⟩ := hsurj ⟨x - 4 * q, by omega⟩
            have hval : (f₀ v).val = x - 4 * q := congrArg Fin.val hv
            refine ⟨E₂.embed (E₁.embed v), ?_⟩
            rw [hEmb, hval, shiftTwin_gt (by omega)]; omega
  have hEdge : ∀ d₀ d : Nat, 1 ≤ d₀ → d₀ ≤ T₀.numEdges →
      (∀ u v, T₀.toGraph.adj u v → (f₀ u).val < (f₀ v).val → (f₀ v).val - (f₀ u).val = d₀ →
        natDist (shiftTwin g q (f₀ u).val) (shiftTwin g q (f₀ v).val) = d) →
      Hit (weight fRaw) d := by
    intro d₀ d hd1 hd2 hfn
    obtain ⟨u, v, hadj, hlt, hdiff, _⟩ := hf₀.2 d₀ hd1 hd2
    have hd_eq : natDist (fRaw (E₂.embed (E₁.embed u))) (fRaw (E₂.embed (E₁.embed v))) = d := by
      rw [hEmb, hEmb]; exact hfn u v hadj hlt hdiff
    change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨E₂.embed (E₁.embed u), by unfold weight; rw [E₂.embed_parent, E₁.embed_parent, hd_eq]⟩
    · exact ⟨E₂.embed (E₁.embed v), by
        unfold weight; rw [E₂.embed_parent, E₁.embed_parent, natDist_symm, hd_eq]⟩
  have hw : ∀ d, d ≤ T₂.numEdges → Hit (weight fRaw) d := by
    intro d hd; rw [hn2] at hd
    by_cases h0 : d = 0
    · subst h0
      exact ⟨E₂.embed (E₁.embed .center), by
        unfold weight; rw [E₂.embed_parent, E₁.embed_parent]; exact natDist_self _⟩
    · by_cases h1 : d < k
      · refine hEdge d d (by omega) (by omega) (fun u v hadj hlt hdiff => ?_)
        have nc1 : ¬((f₀ u).val < g ∧ g ≤ (f₀ v).val) := fun hc => by
          have := (hcut1.2.2.2 u v hadj hlt).mp hc; omega
        have nc2 : ¬((f₀ u).val < g + 1 ∧ g + 1 ≤ (f₀ v).val) := fun hc => by
          have := (hcut2.2.2.2 u v hadj hlt).mp hc; omega
        by_cases hvg : (f₀ v).val < g
        · rw [shiftTwin_lt (by omega), shiftTwin_lt hvg]; unfold natDist; split <;> omega
        · rw [shiftTwin_gt (by omega), shiftTwin_gt (by omega)]; unfold natDist; split <;> omega
      · by_cases h2 : d < k + 2 * q
        · by_cases hp : (d - k) % 2 = 0
          · refine ⟨E₂.embed (E₁.newLeaf ⟨q + (q - 1 - (d - k) / 2), by omega⟩), ?_⟩
            unfold weight; rw [E₂.embed_parent, E₁.newLeaf_parent, hN1, hA1]
            dsimp [fn1]; split <;> (unfold natDist; split <;> omega)
          · refine ⟨E₂.newLeaf ⟨q + (q - 1 - (d - k - 1) / 2), by omega⟩, ?_⟩
            unfold weight; rw [E₂.newLeaf_parent, hN2, hA2]
            dsimp [fn2]; split <;> (unfold natDist; split <;> omega)
        · by_cases h3 : d = k + 2 * q
          · refine hEdge k d (by omega) (by omega) (fun u v hadj hlt hdiff => ?_)
            have c1 := (hcut1.2.2.2 u v hadj hlt).mpr (by omega)
            have nc2 : ¬((f₀ u).val < g + 1 ∧ g + 1 ≤ (f₀ v).val) := fun hc => by
              have := (hcut2.2.2.2 u v hadj hlt).mp hc; omega
            have hveq : (f₀ v).val = g := by omega
            rw [shiftTwin_lt c1.1, hveq, shiftTwin_eq]; unfold natDist; split <;> omega
          · by_cases h4 : d ≤ k + 4 * q
            · by_cases hp : (k + 4 * q - d) % 2 = 0
              · refine ⟨E₂.newLeaf ⟨(k + 4 * q - d) / 2, by omega⟩, ?_⟩
                unfold weight; rw [E₂.newLeaf_parent, hN2, hA2]
                dsimp [fn2]; split <;> (unfold natDist; split <;> omega)
              · refine ⟨E₂.embed (E₁.newLeaf ⟨(k + 4 * q - 1 - d) / 2, by omega⟩), ?_⟩
                unfold weight; rw [E₂.embed_parent, E₁.newLeaf_parent, hN1, hA1]
                dsimp [fn1]; split <;> (unfold natDist; split <;> omega)
            · refine hEdge (d - 4 * q) d (by omega) (by omega) (fun u v hadj hlt hdiff => ?_)
              have c1 := (hcut1.2.2.2 u v hadj hlt).mpr (by omega)
              have c2 := (hcut2.2.2.2 u v hadj hlt).mpr (by omega)
              rw [shiftTwin_lt c1.1, shiftTwin_gt (by omega)]; unfold natDist; split <;> omega
  refine ⟨mkGracefulFin fRaw hf, isGraceful_of_hits hf hw, hEmb, ?_, ?_⟩
  · intro v hv0; rw [mkGracefulFin_val, hEmb, hv0, shiftTwin_lt (by omega)]
  · intro v hvm; rw [mkGracefulFin_val, hEmb, hvm, shiftTwin_gt (by omega), hn2]

end ShiftReflect
end GracefulDiam6
