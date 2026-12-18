import GracefulDiam6.TwoCursorStage2

/-!
# Master PartialGPT Bridge & Main Diam6Tree Theorems (T1–T5) (TwoCursor)

Continues GracefulDiam6.TwoCursorStage2 with:
- **Section 4**: Master PartialGPT -> RootedH3Tree bridge (	wocursor_core_props,
  BranchesStarPerm, 	wocursor_lift_even_starsB, 	wocursor_lift_odd_starsB).
- **Section 5**: Adjacent-sibling parity-flip lemma (	wocursor_adj_swap_exists) and
  exported Diam6Tree theorems (	wocursor_T1b_graceful, 	wocursor_T1_syntactic,
  	wocursor_T3_shallow, 	wocursor_T3_syntactic, 	wocursor_T2_graceful,
  	wocursor_T2_syntactic, 	wocursor_T4_shallow, 	wocursor_T4_syntactic,
  	wocursor_T5_prefix).
-/

namespace GracefulDiam6
namespace TwoCursor

open KCutClosure

private theorem ite_true_tc2 {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_tc2 {α : Type} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-! ## 4. Master `PartialGPT` -> `RootedH3Tree` Bridge (`twocursor_core_graceful`) -/

private theorem shiftAt_inj_tc {g0 L x y : Nat} (h : shiftAt g0 L x = shiftAt g0 L y) : x = y := by
  unfold shiftAt at h; split at h <;> split at h <;> omega

private theorem shiftAt_pos_tc {g0 L x : Nat} (hx : 1 ≤ x) : 1 ≤ shiftAt g0 L x := by
  unfold shiftAt; split <;> omega

private theorem shiftAt_le_tc {g0 L m x : Nat} (hx : x ≤ m) : shiftAt g0 L x ≤ m + L := by
  unfold shiftAt; split <;> omega

private theorem shiftAt_out_tc (g0 L x : Nat) : shiftAt g0 L x < g0 ∨ g0 + L ≤ shiftAt g0 L x := by
  unfold shiftAt; split <;> omega

private theorem range'_split_tc (a m1 m2 : Nat) :
    List.range' a (m1 + m2) = List.range' a m1 ++ List.range' (a + m1) m2 := by
  induction m1 generalizing a with
  | zero => simp
  | succ m1 ih =>
      rw [Nat.succ_add]
      change a :: List.range' (a + 1) (m1 + m2) =
             a :: (List.range' (a + 1) m1 ++ List.range' (a + (m1 + 1)) m2)
      rw [ih (a + 1)]
      have heq : a + 1 + m1 = a + (m1 + 1) := by omega
      rw [heq]

private theorem range'_snoc_tc (a r : Nat) :
    List.range' a (r + 1) = List.range' a r ++ [a + r] := by
  simpa using range'_split_tc a r 1

private def revRange (hi : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => hi :: revRange (hi - 1) r

private theorem revRange_length (hi : Nat) : (k : Nat) → (revRange hi k).length = k
  | 0 => rfl
  | r + 1 => by simp [revRange, revRange_length (hi - 1) r]

private theorem revRange_getD :
    (k hi idx d : Nat) → idx < k → (revRange hi k).getD idx d = hi - idx
  | 0, _, _, _, h => by omega
  | _ + 1, hi, 0, _, _ => by simp [revRange]
  | r + 1, hi, idx + 1, d, h => by
      dsimp [revRange]
      change (revRange (hi - 1) r).getD idx d = hi - (idx + 1)
      rw [revRange_getD r (hi - 1) idx d (Nat.lt_of_succ_lt_succ h)]
      omega

private theorem revRange_mem {k hi z : Nat} (hz : z ∈ revRange hi k) (hk : k ≤ hi + 1) :
    hi + 1 - k ≤ z ∧ z ≤ hi := by
  induction k generalizing hi with
  | zero => simp [revRange] at hz
  | succ r ih =>
      simp only [revRange, List.mem_cons] at hz
      rcases hz with rfl | hrest
      · omega
      · cases r with
        | zero => simp [revRange] at hrest
        | succ r' =>
            have h1 := ih hrest (by omega)
            omega

private theorem revRange_split_tc :
    (k1 hi k2 : Nat) → k1 ≤ hi →
    revRange hi (k1 + k2) = revRange hi k1 ++ revRange (hi - k1) k2
  | 0, hi, k2, _ => by simp [revRange]
  | r + 1, hi, k2, hle => by
      rw [Nat.succ_add]
      have hunf1 : revRange hi ((r + k2) + 1) = hi :: revRange (hi - 1) (r + k2) := rfl
      have hunf2 : revRange hi (r + 1) = hi :: revRange (hi - 1) r := rfl
      rw [hunf1, hunf2, List.cons_append, revRange_split_tc r (hi - 1) k2 (by omega)]
      have he : hi - 1 - r = hi - (r + 1) := by omega
      rw [he]

private theorem sum_map_revRange (f : Nat → Nat) :
    (k hi : Nat) → k ≤ hi + 1 →
    ((revRange hi k).map f).sum = ((List.range' (hi + 1 - k) k).map f).sum
  | 0, _, _ => rfl
  | r + 1, hi, hle => by
      cases r with
      | zero =>
          have hsub : hi + 1 - 1 = hi := by omega
          simp [revRange, hsub]
      | succ r' =>
          have hunf : revRange hi (r' + 1 + 1) = hi :: revRange (hi - 1) (r' + 1) := rfl
          rw [hunf, List.map_cons, List.sum_cons,
              sum_map_revRange f (r' + 1) (hi - 1) (by omega)]
          have hlo : (hi - 1) + 1 - (r' + 1) = hi + 1 - (r' + 2) := by omega
          have hhi : (hi + 1 - (r' + 2)) + (r' + 1) = hi := by omega
          rw [hlo, range'_snoc_tc (hi + 1 - (r' + 2)) (r' + 1)]
          rw [List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, hhi]
          omega

private theorem sum_add_list_tc :
    (xs ys : List Nat) → xs.length = ys.length →
    (List.zipWith (· + ·) xs ys).sum = xs.sum + ys.sum
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [sum_add_list_tc xs ys (Nat.succ.inj h)]
      omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem indicator_sum_nodup :
    {hs : List Nat} → hs.Nodup → (v w : Nat) →
    (hs.map (fun h => if v == h then w else 0)).sum = if v ∈ hs then w else 0
  | [], _, _, _ => rfl
  | h :: hs', hn, v, w => by
      rw [List.nodup_cons] at hn
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hv : v = h
      · subst hv
        have hnot : v ∉ hs' := hn.1
        rw [indicator_sum_nodup hn.2 v w, ite_false_tc2 hnot]
        simp
      · rw [beq_eq_false_iff_ne.mpr hv, indicator_sum_nodup hn.2 v w]
        by_cases hm : v ∈ hs' <;> simp [hv, hm]

private theorem sum_map_zero_tc {α : Type} : (xs : List α) → (xs.map (fun _ => 0)).sum = 0
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, List.sum_cons, sum_map_zero_tc xs]

private theorem bucket_step_sum (hs : List Nat) (par : Nat → Nat) (x : Nat) (xs : List Nat) :
    (hs.map (fun h => ((x :: xs).filter (fun z => par z == h)).length)).sum =
    (hs.map (fun h => if par x == h then 1 else 0)).sum +
    (hs.map (fun h => (xs.filter (fun z => par z == h)).length)).sum := by
  induction hs with
  | nil => rfl
  | cons h hs' ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, ih, List.filter_cons]
      by_cases hp : (par x == h) = true
      · rw [hp]; simp only [↓reduceIte, List.length_cons]; omega
      · have hf : (par x == h) = false := Bool.eq_false_iff.mpr hp
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem bucket_count_le {hs : List Nat} (hn : hs.Nodup) (par : Nat → Nat) :
    (xs : List Nat) →
    (hs.map (fun h => (xs.filter (fun z => par z == h)).length)).sum ≤ xs.length
  | [] => by
      change (hs.map (fun _ => 0)).sum ≤ 0
      rw [sum_map_zero_tc]
      exact Nat.le_refl 0
  | x :: xs => by
      rw [bucket_step_sum, indicator_sum_nodup hn (par x) 1]
      have ih := bucket_count_le hn par xs
      simp only [List.length_cons]
      split <;> omega

private theorem bucket_mem_of_count_eq {hs : List Nat} (hn : hs.Nodup) (par : Nat → Nat) :
    (xs : List Nat) →
    (hs.map (fun h => (xs.filter (fun z => par z == h)).length)).sum = xs.length →
    ∀ z ∈ xs, par z ∈ hs
  | [], _ => fun _ hz => by cases hz
  | x :: xs, heq => by
      rw [bucket_step_sum, indicator_sum_nodup hn (par x) 1] at heq
      have hle := bucket_count_le hn par xs
      simp only [List.length_cons] at heq
      have hx_in : par x ∈ hs := by
        by_cases hm : par x ∈ hs
        · exact hm
        · rw [ite_false_tc2 hm] at heq; omega
      rw [ite_true_tc2 hx_in] at heq
      have hxs_eq : (hs.map (fun h => (xs.filter (fun z => par z == h)).length)).sum = xs.length := by omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact hx_in
      · exact bucket_mem_of_count_eq hn par xs hxs_eq z hrest

private theorem bucket_step_fsum (hs : List Nat) (par : Nat → Nat) (f : Nat → Nat)
    (x : Nat) (xs : List Nat) :
    (hs.map (fun h => (((x :: xs).filter (fun z => par z == h)).map f).sum)).sum =
    (hs.map (fun h => if par x == h then f x else 0)).sum +
    (hs.map (fun h => ((xs.filter (fun z => par z == h)).map f).sum)).sum := by
  induction hs with
  | nil => rfl
  | cons h hs' ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, ih, List.filter_cons]
      by_cases hp : (par x == h) = true
      · rw [hp]; simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega
      · have hf : (par x == h) = false := Bool.eq_false_iff.mpr hp
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem bucket_fsum_eq {hs : List Nat} (hn : hs.Nodup) (par : Nat → Nat) (f : Nat → Nat) :
    (xs : List Nat) → (∀ z ∈ xs, par z ∈ hs) →
    (xs.map f).sum = (hs.map (fun h => ((xs.filter (fun z => par z == h)).map f).sum)).sum
  | [], _ => by
      change 0 = (hs.map (fun _ => 0)).sum
      exact (sum_map_zero_tc hs).symm
  | x :: xs, hmem => by
      rw [bucket_step_fsum, indicator_sum_nodup hn (par x) (f x),
          ite_true_tc2 (hmem x List.mem_cons_self)]
      simp only [List.map_cons, List.sum_cons]
      rw [bucket_fsum_eq hn par f xs (fun z hz => hmem z (List.mem_cons_of_mem _ hz))]

/-- Computable Stage-2 `SimParState` after running `path_s2` on `(brL, brR, s_pairs)`. -/
def coreSimS2 (brL brR : List BranchA) (s_pairs : Nat) (path_s2 : List CMove) : SimParState :=
  let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
  simParWalk (PartialGPT.initStarBag (brL.length + s_pairs) (brR.length + s_pairs) M).toSimPar path_s2

/-- Computable quota lookup `qbx z` for `z ∈ [a2, b2]` determined by `(brL, brR, shL, shR, path_s2)`. -/
def coreQbx (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (path_s2 : List CMove) (z : Nat) : Nat :=
  let nL_d := brL.length
  let nR_d := brR.length
  let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
  let m := (nL_d + s_pairs) + M + (nR_d + s_pairs)
  let a2 := nL_d + 1
  let b2 := m - nR_d
  let a2_bag := a2 + s_pairs
  let s_s2 := coreSimS2 brL brR s_pairs path_s2
  if z < a2_bag then
    shL.getD (z - a2) 0
  else if a2_bag + M ≤ z then
    shR.getD (b2 - z) 0
  else
    let h := s_s2.par z
    let k := indexOfNat z (childrenIn s_s2.par a2_bag M h)
    if h ≤ nL_d then
      match brL[h - 1]? with
      | some B => B.stars.getD k 0
      | none => 0
    else
      match brR[m - h]? with
      | some B => B.stars.getD k 0
      | none => 0

def coreQL (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (path_s2 : List CMove) : List Nat :=
  let a2 := brL.length + 1
  let g0 := (coreSimS2 brL brR s_pairs path_s2).A
  (List.range' a2 (g0 - a2)).map (coreQbx brL brR shL shR s_pairs path_s2)

def coreQR (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (path_s2 : List CMove) : List Nat :=
  let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
  let m := (brL.length + s_pairs) + M + (brR.length + s_pairs)
  let b2 := m - brR.length
  let g0 := (coreSimS2 brL brR s_pairs path_s2).A
  (revRange b2 (b2 + 1 - g0)).map (coreQbx brL brR shL shR s_pairs path_s2)

private theorem getD_eq_getElem_gen {α : Type} :
    (xs : List α) → (i : Nat) → (d : α) → (hi : i < xs.length) →
    xs.getD i d = xs[i]'hi
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, hi => getD_eq_getElem_gen xs i d (Nat.lt_of_succ_lt_succ hi)

private theorem map_shL_range'_eq (shL : List Nat) (a2 : Nat) :
    (List.range' a2 shL.length).map (fun z => shL.getD (z - a2) 0) = shL := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
  have hsub : a2 + i - a2 = i := by omega
  rw [hsub, getD_eq_getElem_gen shL i 0 hi2]

private theorem map_shR_revRange_eq (shR : List Nat) (b2 : Nat) (hle : shR.length ≤ b2 + 1) :
    (revRange b2 shR.length).map (fun z => shR.getD (b2 - z) 0) = shR := by
  apply List.ext_getElem (by simp [revRange_length])
  intro j hj1 hj2
  have hget : (revRange b2 shR.length)[j]'(by rw [revRange_length]; exact hj2) = b2 - j := by
    rw [← getD_eq_getElem_gen (revRange b2 shR.length) j 0 (by rw [revRange_length]; exact hj2),
        revRange_getD shR.length b2 j 0 hj2]
  simp only [List.getElem_map, hget]
  have hsub : b2 - (b2 - j) = j := by omega
  rw [hsub, getD_eq_getElem_gen shR j 0 hj2]

private theorem twocursor_parentTree_bridge
    (brL brR : List BranchA) (shL shR : List Nat)
    (s_pairs M m a2 b2 a2_bag g0 L : Nat)
    (par_s2 par_fin qbx : Nat → Nat)
    (G0 : GracefulParentTree (m + L))
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hm_eq : m = (brL.length + s_pairs) + M + (brR.length + s_pairs))
    (ha2_eq : a2 = brL.length + 1)
    (hb2_eq0 : b2 = m - brR.length)
    (ha2b_eq : a2_bag = a2 + s_pairs)
    (ha2_g0 : a2 ≤ g0) (hg0_b2 : g0 ≤ b2 + 1)
    (hp0 : ∀ B ∈ brL ++ brR, B.p = 0)
    (hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t)
    (hG0_root : G0.root.val = 0)
    (hG0_par : ∀ v : Fin (m + L + 1), v.val ≠ 0 → (G0.par v).val = par_fin v.val)
    (hpar_out0 : ∀ x : Nat, (x < a2_bag ∨ a2_bag + M ≤ x) → par_s2 x = 0)
    (hpar_str : ∀ x : Nat, 1 ≤ x → x ≤ m → par_fin (shiftAt g0 L x) = shiftAt g0 L (par_s2 x))
    (hcnt_L : ∀ (i : Nat) (hi : i < brL.length),
      (childrenIn par_s2 a2_bag M (1 + i)).length = (brL[i]'hi).stars.length)
    (hcnt_R : ∀ (j : Nat) (hj : j < brR.length),
      (childrenIn par_s2 a2_bag M (m - j)).length = (brR[j]'hj).stars.length)
    (hcs_qbx_L : ∀ (i : Nat) (hi : i < brL.length),
      (childrenIn par_s2 a2_bag M (1 + i)).map qbx = (brL[i]'hi).stars)
    (hcs_qbx_R : ∀ (j : Nat) (hj : j < brR.length),
      (childrenIn par_s2 a2_bag M (m - j)).map qbx = (brR[j]'hj).stars)
    (hshL_qbx : ∀ (j : Nat) (hj : j < shL.length), shL[j]'hj = qbx (a2 + j))
    (hshR_qbx : ∀ (j : Nat) (hj : j < shR.length), shR[j]'hj = qbx (b2 - j))
    (hcnt_s3 : ∀ z : Nat, a2 ≤ z → z ≤ b2 →
      (childrenIn par_fin g0 L (shiftAt g0 L z)).length = qbx z)
    (hnumEdges :
      ({ branchesA := brL ++ brR, starsB := shL ++ shR,
         starsB_pos := hsh_pos, centerLeaves := 0 } : RootedH3Tree).numEdges = m + L) :
    let T_core : RootedH3Tree :=
      { branchesA := brL ++ brR, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
    HasZeroCenteredGraceful T_core.numEdges T_core.toGraph .center := by
  let T_core : RootedH3Tree :=
    { branchesA := brL ++ brR, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
  have hp_core_zero : ∀ (i : Fin T_core.branchesA.length), (T_core.branchesA[i]).p = 0 := by
    intro i
    change ((brL ++ brR)[i.val]'i.isLt).p = 0
    exact hp0 _ (List.getElem_mem i.isLt)
  have hb2_eq : b2 + 1 = a2_bag + M + s_pairs := by omega
  let bUnstr : Fin T_core.starsB.length → Nat := fun j =>
    if j.val < s_pairs then a2 + j.val else b2 - (j.val - s_pairs)
  let aUnstr : Fin T_core.branchesA.length → Nat := fun i =>
    if i.val < brL.length then 1 + i.val else m - (i.val - brL.length)
  have hbUnstr_rng : ∀ j : Fin T_core.starsB.length,
      a2 ≤ bUnstr j ∧ bUnstr j ≤ b2 ∧ (bUnstr j < a2_bag ∨ a2_bag + M ≤ bUnstr j) ∧
      T_core.starsB[j] = qbx (bUnstr j) := by
    intro ⟨jv, hjv⟩
    have hj_tot : jv < s_pairs + s_pairs := by
      dsimp [T_core] at hjv; simp [hshL_len, hshR_len] at hjv; exact hjv
    dsimp [bUnstr]
    by_cases hlt : jv < s_pairs
    · rw [ite_true_tc2 hlt]
      have hlt_bag : a2 + jv < a2_bag := by omega
      refine ⟨by omega, by omega, Or.inl hlt_bag, ?_⟩
      have hjL : jv < shL.length := by omega
      dsimp [T_core]
      rw [List.getElem_append_left hjL]
      exact hshL_qbx jv hjL
    · rw [ite_false_tc2 hlt]
      have hge_bag : a2_bag + M ≤ b2 - (jv - s_pairs) := by omega
      refine ⟨by omega, by omega, Or.inr hge_bag, ?_⟩
      have hjR : jv - shL.length < shR.length := by omega
      dsimp [T_core]
      rw [List.getElem_append_right (by omega)]
      have hsub : jv - shL.length = jv - s_pairs := by omega
      have hget : shR[jv - shL.length]'hjR = shR[jv - s_pairs]'(by omega) := by congr 1
      rw [hget]
      exact hshR_qbx (jv - s_pairs) (by omega)
  have haUnstr_rng : ∀ i : Fin T_core.branchesA.length,
      1 ≤ aUnstr i ∧ aUnstr i ≤ m ∧ (aUnstr i < a2_bag ∨ a2_bag + M ≤ aUnstr i) ∧
      (childrenIn par_s2 a2_bag M (aUnstr i)).length = (T_core.branchesA[i]).stars.length ∧
      (childrenIn par_s2 a2_bag M (aUnstr i)).map qbx = (T_core.branchesA[i]).stars := by
    intro ⟨iv, hiv⟩
    have hi_tot : iv < brL.length + brR.length := by dsimp [T_core] at hiv; simp at hiv; exact hiv
    dsimp [aUnstr]
    by_cases hlt : iv < brL.length
    · rw [ite_true_tc2 hlt]
      dsimp [T_core]
      rw [List.getElem_append_left hlt]
      exact ⟨by omega, by omega, Or.inl (by omega), hcnt_L iv hlt, hcs_qbx_L iv hlt⟩
    · rw [ite_false_tc2 hlt]
      have hj : iv - brL.length < brR.length := by omega
      dsimp [T_core]
      rw [List.getElem_append_right (by omega)]
      exact ⟨by omega, by omega, Or.inr (by omega), hcnt_R (iv - brL.length) hj, hcs_qbx_R (iv - brL.length) hj⟩
  let φ0 : H3Vertex T_core → Fin (m + L + 1)
    | .center => ⟨0, Nat.zero_lt_succ _⟩
    | .l1Leaf idx => False.elim (Nat.not_lt_zero _ idx.isLt)
    | .bRoot j =>
        ⟨shiftAt g0 L (bUnstr j),
         Nat.lt_succ_of_le (shiftAt_le_tc (by have := (hbUnstr_rng j).2.1; omega))⟩
    | .bLeaf j k =>
        let cs := childrenIn par_fin g0 L (shiftAt g0 L (bUnstr j))
        have hk : k.val < cs.length := by
          rw [hcnt_s3 (bUnstr j) (hbUnstr_rng j).1 (hbUnstr_rng j).2.1, ← (hbUnstr_rng j).2.2.2]
          exact k.isLt
        have hmem := childrenIn_mem (List.getElem_mem hk)
        ⟨cs[k.val]'hk, Nat.lt_succ_of_le (by omega)⟩
    | .aRoot i =>
        ⟨shiftAt g0 L (aUnstr i),
         Nat.lt_succ_of_le (shiftAt_le_tc (haUnstr_rng i).2.1)⟩
    | .aL2Leaf i k =>
        False.elim (by have := hp_core_zero i; have := k.isLt; omega)
    | .aL2Star i j =>
        let cs2 := childrenIn par_s2 a2_bag M (aUnstr i)
        have hj : j.val < cs2.length := by rw [(haUnstr_rng i).2.2.2.1]; exact j.isLt
        have hmem2 := childrenIn_mem (List.getElem_mem hj)
        ⟨shiftAt g0 L (cs2[j.val]'hj),
         Nat.lt_succ_of_le (shiftAt_le_tc (by omega))⟩
    | .aL3Leaf i j k =>
        have hj : j.val < (childrenIn par_s2 a2_bag M (aUnstr i)).length := by
          rw [(haUnstr_rng i).2.2.2.1]; exact j.isLt
        let xw := (childrenIn par_s2 a2_bag M (aUnstr i))[j.val]'hj
        have hmem2 := childrenIn_mem (List.getElem_mem hj)
        have hxw_rng : a2 ≤ xw ∧ xw ≤ b2 := by dsimp [xw] at *; omega
        have hqbx_xw : qbx xw = (T_core.branchesA[i]).stars[j] := by
          have h1 : ((childrenIn par_s2 a2_bag M (aUnstr i)).map qbx).getD j.val 0 =
              (T_core.branchesA[i]).stars.getD j.val 0 :=
            congrArg (fun xs => xs.getD j.val 0) (haUnstr_rng i).2.2.2.2
          rw [getD_eq_getElem_gen _ j.val 0 (by rw [List.length_map]; exact hj),
              getD_eq_getElem_gen _ j.val 0 j.isLt, List.getElem_map] at h1
          exact h1
        let cs3 := childrenIn par_fin g0 L (shiftAt g0 L xw)
        have hk : k.val < cs3.length := by
          rw [hcnt_s3 xw hxw_rng.1 hxw_rng.2, hqbx_xw]; exact k.isLt
        have hmem3 := childrenIn_mem (List.getElem_mem hk)
        ⟨cs3[k.val]'hk, Nat.lt_succ_of_le (by omega)⟩
  have hφ0_pos : ∀ v : H3Vertex T_core, v ≠ .center → 1 ≤ (φ0 v).val := by
    intro v hv
    cases v with
    | center => exact absurd rfl hv
    | l1Leaf idx => exact False.elim (Nat.not_lt_zero _ idx.isLt)
    | bRoot j =>
        dsimp [φ0]; exact shiftAt_pos_tc (by have := (hbUnstr_rng j).1; omega)
    | bLeaf j k =>
        dsimp [φ0]
        have hk : k.val < (childrenIn par_fin g0 L (shiftAt g0 L (bUnstr j))).length := by
          rw [hcnt_s3 (bUnstr j) (hbUnstr_rng j).1 (hbUnstr_rng j).2.1, ← (hbUnstr_rng j).2.2.2]
          exact k.isLt
        have hmem := childrenIn_mem (List.getElem_mem hk)
        omega
    | aRoot i =>
        dsimp [φ0]; exact shiftAt_pos_tc (haUnstr_rng i).1
    | aL2Leaf i k =>
        exact False.elim (by have := hp_core_zero i; have := k.isLt; omega)
    | aL2Star i j =>
        dsimp [φ0]
        have hj : j.val < (childrenIn par_s2 a2_bag M (aUnstr i)).length := by
          rw [(haUnstr_rng i).2.2.2.1]; exact j.isLt
        have hmem := childrenIn_mem (List.getElem_mem hj)
        exact shiftAt_pos_tc (by omega)
    | aL3Leaf i j k =>
        dsimp [φ0]
        have hj : j.val < (childrenIn par_s2 a2_bag M (aUnstr i)).length := by
          rw [(haUnstr_rng i).2.2.2.1]; exact j.isLt
        let xw := (childrenIn par_s2 a2_bag M (aUnstr i))[j.val]'hj
        have hmem2 := childrenIn_mem (List.getElem_mem hj)
        have hxw_rng : a2 ≤ xw ∧ xw ≤ b2 := by dsimp [xw] at *; omega
        have hqbx_xw : qbx xw = (T_core.branchesA[i]).stars[j] := by
          have h1 : ((childrenIn par_s2 a2_bag M (aUnstr i)).map qbx).getD j.val 0 =
              (T_core.branchesA[i]).stars.getD j.val 0 :=
            congrArg (fun xs => xs.getD j.val 0) (haUnstr_rng i).2.2.2.2
          rw [getD_eq_getElem_gen _ j.val 0 (by rw [List.length_map]; exact hj),
              getD_eq_getElem_gen _ j.val 0 j.isLt, List.getElem_map] at h1
          exact h1
        have hk : k.val < (childrenIn par_fin g0 L (shiftAt g0 L xw)).length := by
          rw [hcnt_s3 xw hxw_rng.1 hxw_rng.2, hqbx_xw]; exact k.isLt
        have hmem3 := childrenIn_mem (List.getElem_mem hk)
        dsimp only [xw] at hmem3
        omega
  have hφ0_par : ∀ v : H3Vertex T_core, v ≠ .center → G0.par (φ0 v) = φ0 v.parent := by
    intro v hv
    have hpos := hφ0_pos v hv
    have hv_ne0 : (φ0 v).val ≠ 0 := by omega
    apply Fin.ext
    rw [hG0_par (φ0 v) hv_ne0]
    cases v with
    | center => exact absurd rfl hv
    | l1Leaf idx => exact False.elim (Nat.not_lt_zero _ idx.isLt)
    | bRoot j =>
        dsimp [φ0, H3Vertex.parent]
        have hrng := hbUnstr_rng j
        rw [hpar_str (bUnstr j) (by omega) (by omega), hpar_out0 (bUnstr j) hrng.2.2.1]
        exact shiftAt_lt (by omega)
    | bLeaf j k =>
        dsimp [φ0, H3Vertex.parent]
        have hk : k.val < (childrenIn par_fin g0 L (shiftAt g0 L (bUnstr j))).length := by
          rw [hcnt_s3 (bUnstr j) (hbUnstr_rng j).1 (hbUnstr_rng j).2.1, ← (hbUnstr_rng j).2.2.2]
          exact k.isLt
        exact (childrenIn_mem (List.getElem_mem hk)).2.2
    | aRoot i =>
        dsimp [φ0, H3Vertex.parent]
        have hrng := haUnstr_rng i
        rw [hpar_str (aUnstr i) hrng.1 hrng.2.1, hpar_out0 (aUnstr i) hrng.2.2.1]
        exact shiftAt_lt (by omega)
    | aL2Leaf i k =>
        exact False.elim (by have := hp_core_zero i; have := k.isLt; omega)
    | aL2Star i j =>
        dsimp [φ0, H3Vertex.parent]
        have hj : j.val < (childrenIn par_s2 a2_bag M (aUnstr i)).length := by
          rw [(haUnstr_rng i).2.2.2.1]; exact j.isLt
        have hmem := childrenIn_mem (List.getElem_mem hj)
        rw [hpar_str _ (by omega) (by omega), hmem.2.2]
    | aL3Leaf i j k =>
        dsimp [φ0, H3Vertex.parent]
        have hj : j.val < (childrenIn par_s2 a2_bag M (aUnstr i)).length := by
          rw [(haUnstr_rng i).2.2.2.1]; exact j.isLt
        let xw := (childrenIn par_s2 a2_bag M (aUnstr i))[j.val]'hj
        have hmem2 := childrenIn_mem (List.getElem_mem hj)
        have hxw_rng : a2 ≤ xw ∧ xw ≤ b2 := by dsimp [xw] at *; omega
        have hqbx_xw : qbx xw = (T_core.branchesA[i]).stars[j] := by
          have h1 : ((childrenIn par_s2 a2_bag M (aUnstr i)).map qbx).getD j.val 0 =
              (T_core.branchesA[i]).stars.getD j.val 0 :=
            congrArg (fun xs => xs.getD j.val 0) (haUnstr_rng i).2.2.2.2
          rw [getD_eq_getElem_gen _ j.val 0 (by rw [List.length_map]; exact hj),
              getD_eq_getElem_gen _ j.val 0 j.isLt, List.getElem_map] at h1
          exact h1
        have hk : k.val < (childrenIn par_fin g0 L (shiftAt g0 L xw)).length := by
          rw [hcnt_s3 xw hxw_rng.1 hxw_rng.2, hqbx_xw]; exact k.isLt
        exact (childrenIn_mem (List.getElem_mem hk)).2.2
  have hφ0_sib : ∀ u v : H3Vertex T_core, u ≠ .center → v ≠ .center →
      u.parent = v.parent → φ0 u = φ0 v → u = v := by
    intro u v hu hv hpar_eq hφ_eq
    have hval_eq : (φ0 u).val = (φ0 v).val := congrArg Fin.val hφ_eq
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => exact False.elim (Nat.not_lt_zero _ idx.isLt)
    | aL2Leaf i k => exact False.elim (by have := hp_core_zero i; have := k.isLt; omega)
    | bRoot j1 =>
        cases v with
        | center => exact absurd rfl hv
        | l1Leaf idx => exact False.elim (Nat.not_lt_zero _ idx.isLt)
        | bLeaf _ _ | aL2Leaf _ _ | aL2Star _ _ | aL3Leaf _ _ _ =>
            dsimp [H3Vertex.parent] at hpar_eq; cases hpar_eq
        | bRoot j2 =>
            have hun := shiftAt_inj_tc hval_eq
            have hj1_lt : j1.val < s_pairs + s_pairs := by
              have := j1.isLt; dsimp [T_core] at this; simp [hshL_len, hshR_len] at this; exact this
            have hj2_lt : j2.val < s_pairs + s_pairs := by
              have := j2.isLt; dsimp [T_core] at this; simp [hshL_len, hshR_len] at this; exact this
            dsimp [bUnstr] at hun
            have hj_eq : j1.val = j2.val := by
              split at hun <;> split at hun <;> omega
            exact congrArg H3Vertex.bRoot (Fin.ext hj_eq)
        | aRoot i2 =>
            have hun := shiftAt_inj_tc hval_eq
            have hr1 := hbUnstr_rng j1
            have hi2_lt : i2.val < brL.length + brR.length := by
              have := i2.isLt; dsimp [T_core] at this; simp at this; exact this
            dsimp [aUnstr] at hun
            exfalso
            split at hun <;> omega
    | aRoot i1 =>
        cases v with
        | center => exact absurd rfl hv
        | l1Leaf idx => exact False.elim (Nat.not_lt_zero _ idx.isLt)
        | bLeaf _ _ | aL2Leaf _ _ | aL2Star _ _ | aL3Leaf _ _ _ =>
            dsimp [H3Vertex.parent] at hpar_eq; cases hpar_eq
        | bRoot j2 =>
            have hun := shiftAt_inj_tc hval_eq
            have hr2 := hbUnstr_rng j2
            have hi1_lt : i1.val < brL.length + brR.length := by
              have := i1.isLt; dsimp [T_core] at this; simp at this; exact this
            dsimp [aUnstr] at hun
            exfalso
            split at hun <;> omega
        | aRoot i2 =>
            have hun := shiftAt_inj_tc hval_eq
            have hi1_lt : i1.val < brL.length + brR.length := by
              have := i1.isLt; dsimp [T_core] at this; simp at this; exact this
            have hi2_lt : i2.val < brL.length + brR.length := by
              have := i2.isLt; dsimp [T_core] at this; simp at this; exact this
            dsimp [aUnstr] at hun
            have hi_eq : i1.val = i2.val := by
              split at hun <;> split at hun <;> omega
            exact congrArg H3Vertex.aRoot (Fin.ext hi_eq)
    | bLeaf j1 k1 =>
        cases v with
        | bLeaf j2 k2 =>
            dsimp [H3Vertex.parent] at hpar_eq
            injection hpar_eq with hj
            subst hj
            dsimp [φ0] at hval_eq
            have hk_eq := list_nodup_getElem_inj (childrenIn_nodup _ _ _ _) _ _ hval_eq
            exact congrArg (H3Vertex.bLeaf j1) (Fin.ext hk_eq)
        | _ => dsimp [H3Vertex.parent] at hpar_eq; cases hpar_eq
    | aL2Star i1 j1 =>
        cases v with
        | aL2Leaf i2 k2 => exact False.elim (by have := hp_core_zero i2; have := k2.isLt; omega)
        | aL2Star i2 j2 =>
            dsimp [H3Vertex.parent] at hpar_eq
            injection hpar_eq with hi
            subst hi
            dsimp [φ0] at hval_eq
            have hun := shiftAt_inj_tc hval_eq
            have hj_eq := list_nodup_getElem_inj (childrenIn_nodup _ _ _ _) _ _ hun
            exact congrArg (H3Vertex.aL2Star i1) (Fin.ext hj_eq)
        | _ => dsimp [H3Vertex.parent] at hpar_eq; cases hpar_eq
    | aL3Leaf i1 j1 k1 =>
        cases v with
        | aL3Leaf i2 j2 k2 =>
            dsimp [H3Vertex.parent] at hpar_eq
            injection hpar_eq with hi hj_heq
            subst hi
            have hj_eq : j1 = j2 := eq_of_heq hj_heq
            subst hj_eq
            dsimp [φ0] at hval_eq
            have hk_eq := list_nodup_getElem_inj (childrenIn_nodup _ _ _ _) _ _ hval_eq
            exact congrArg (H3Vertex.aL3Leaf i1 j1) (Fin.ext hk_eq)
        | _ => dsimp [H3Vertex.parent] at hpar_eq; cases hpar_eq
  have hgoal : ∀ (N : Nat) (hN : N = m + L),
      ∃ (GN : GracefulParentTree N) (φN : H3Vertex T_core → Fin (N + 1)),
        GN.root.val = 0 ∧
        φN .center = GN.root ∧
        (∀ v, v ≠ .center → φN v ≠ GN.root) ∧
        (∀ v, v ≠ .center → GN.par (φN v) = φN v.parent) ∧
        (∀ u v, u ≠ .center → v ≠ .center → u.parent = v.parent → φN u = φN v → u = v) := by
    intro N hN; subst hN
    refine ⟨G0, φ0, hG0_root, Fin.ext hG0_root.symm, ?_, hφ0_par, hφ0_sib⟩
    intro v hv heq
    have hpos := hφ0_pos v hv
    have h0 : (φ0 v).val = 0 := (congrArg Fin.val heq).trans hG0_root
    omega
  obtain ⟨GN, φN, hr0, hrc, hner, hparN, hsibN⟩ := hgoal T_core.numEdges hnumEdges
  exact T_core.zeroCentered_of_parentTree GN φN (Or.inl hr0) hrc hner hparN hsibN

private theorem twocursor_stage3_exec
    (m a2 b2 g0 L0 : Nat)
    (qL0 qR0 zL3 zR3 : List Nat)
    (qbx : Nat → Nat)
    (u3 v3 : Int) (ek : EntryKind) (path_s3 : List CMove)
    (P_s2 : PartialGPT m)
    (hrem_s2 : P_s2.rem = 0) (hs2_A : P_s2.A = g0)
    (hP_hL : P_s2.hL = (a2 : Int) + ek.cu)
    (hP_hR : P_s2.hR + (L0 : Int) = ((b2 + L0 : Nat) : Int) - ek.cv)
    (hw_s3 : simWalk ek.cu ek.cv qL0 qR0 path_s3 = some (u3, v3, zL3, zR3))
    (hzL3 : allZeroList zL3 = true) (hzR3 : allZeroList zR3 = true)
    (hqL0_sum : qL0.sum + qR0.sum = L0)
    (hqL0_len : qL0.length = g0 - a2) (hqR0_len : qR0.length = b2 + 1 - g0)
    (hqL0_get : ∀ z, a2 ≤ z → z < g0 → qL0.getD (z - a2) 0 = qbx z)
    (hqR0_get : ∀ z, g0 ≤ z → z ≤ b2 → qR0.getD (b2 - z) 0 = qbx z)
    (ha2_pos : 1 ≤ a2) (ha2_g0 : a2 ≤ g0) (hg0_b2 : g0 ≤ b2 + 1) (hb2_m : b2 ≤ m) :
    ∃ G0 : GracefulParentTree (m + L0),
      G0.root.val = 0 ∧
      ∃ par_fin : Nat → Nat,
        (∀ v : Fin (m + L0 + 1), v.val ≠ 0 → (G0.par v).val = par_fin v.val) ∧
        (∀ x : Nat, 1 ≤ x → x ≤ m → par_fin (shiftAt g0 L0 x) = shiftAt g0 L0 (P_s2.par x)) ∧
        (∀ z : Nat, a2 ≤ z → z ≤ b2 →
          (childrenIn par_fin g0 L0 (shiftAt g0 L0 z)).length = qbx z) := by
  let P_st := P_s2.stretch hrem_s2 L0
  obtain ⟨P_fin, _, hrem_fin_raw, _, _, _, _, hpar_out_fin, hcnt_fin⟩ :=
    PartialGPT.execWalk path_s3 P_st a2 (b2 + L0) hw_s3 hqL0_sum
      ha2_pos
      (by dsimp [P_st, PartialGPT.stretch]; rw [hqL0_len, hs2_A]; omega)
      (by rw [hqR0_len]; omega)
      (by dsimp [P_st, PartialGPT.stretch]; rw [hqR0_len, hs2_A]; omega)
      (by omega)
      (by dsimp [P_st, PartialGPT.stretch]; exact hP_hL)
      (by dsimp [P_st, PartialGPT.stretch]; exact hP_hR)
  have hrem_fin : P_fin.rem = 0 := by
    rw [hrem_fin_raw, allZeroList_sum_zero hzL3, allZeroList_sum_zero hzR3]
  have hPst_A : P_st.A = g0 := hs2_A
  have hPst_rem : P_st.rem = L0 := rfl
  have hget_zero : ∀ (xs : List Nat) (k : Nat), xs.length ≤ k → xs.getD k 0 = 0 := by
    intro xs; induction xs with
    | nil => intro k _; cases k <;> rfl
    | cons _ xs' ih =>
        intro k hk; cases k with
        | zero => simp at hk
        | succ k' => exact ih k' (by simp at hk; omega)
  have hcnt_s3 : ∀ z, a2 ≤ z → z ≤ b2 →
      (childrenIn P_fin.par g0 L0 (shiftAt g0 L0 z)).length = qbx z := by
    intro z hz1 hz2
    have hsh_pos1 : 1 ≤ shiftAt g0 L0 z := shiftAt_pos_tc (by omega)
    have hc := hcnt_fin (shiftAt g0 L0 z) hsh_pos1
    rw [hPst_A, hPst_rem] at hc
    by_cases hlt : z < g0
    · rw [shiftAt_lt hlt] at hc ⊢
      rw [ite_true_tc2 hlt, ite_true_tc2 (by rw [hqL0_len]; omega)] at hc
      have hz0 : zL3.getD (z - a2) 0 = 0 := by
        by_cases hiz : z - a2 < zL3.length
        · rw [getD_eq_getElem_gen zL3 (z - a2) 0 hiz]
          exact allZeroList_iff.mp hzL3 _ (List.getElem_mem hiz)
        · exact hget_zero zL3 (z - a2) (by omega)
      rw [hz0, hqL0_get z hz1 hlt] at hc; omega
    · have hge : g0 ≤ z := by omega
      rw [shiftAt_ge hge] at hc ⊢
      rw [ite_false_tc2 (by omega), ite_true_tc2 (by rw [hqR0_len]; omega)] at hc
      have hsub : b2 + L0 - (z + L0) = b2 - z := by omega
      rw [hsub] at hc
      have hz0 : zR3.getD (b2 - z) 0 = 0 := by
        by_cases hjz : b2 - z < zR3.length
        · rw [getD_eq_getElem_gen zR3 (b2 - z) 0 hjz]
          exact allZeroList_iff.mp hzR3 _ (List.getElem_mem hjz)
        · exact hget_zero zR3 (b2 - z) (by omega)
      rw [hz0, hqR0_get z hge hz2] at hc; omega
  have hpar_stretched : ∀ x : Nat, 1 ≤ x → x ≤ m →
      P_fin.par (shiftAt g0 L0 x) = shiftAt g0 L0 (P_s2.par x) := by
    intro x _ _
    have hout : shiftAt g0 L0 x < g0 ∨ g0 + L0 ≤ shiftAt g0 L0 x := shiftAt_out_tc g0 L0 x
    have hout' : shiftAt g0 L0 x < P_st.A ∨ P_st.A + P_st.rem ≤ shiftAt g0 L0 x := by
      rw [hPst_A, hPst_rem]; exact hout
    rw [hpar_out_fin (shiftAt g0 L0 x) hout']
    dsimp [P_st, PartialGPT.stretch]
    rw [ite_false_tc2 (by rw [hs2_A]; omega)]
    by_cases hlt : x < g0
    · rw [shiftAt_lt hlt]
      have hu : (if x < P_s2.A then x else x - L0) = x := ite_true_tc2 (by rw [hs2_A]; exact hlt) _ _
      change shiftAt P_s2.A L0 (P_s2.par (if x < P_s2.A then x else x - L0)) = _
      rw [hu, hs2_A]
    · have hge : g0 ≤ x := by omega
      rw [shiftAt_ge hge]
      have hu : (if x + L0 < P_s2.A then x + L0 else x + L0 - L0) = x := by
        rw [ite_false_tc2 (by rw [hs2_A]; omega)]; omega
      change shiftAt P_s2.A L0 (P_s2.par (if x + L0 < P_s2.A then x + L0 else x + L0 - L0)) = _
      rw [hu, hs2_A]
  let G0 : GracefulParentTree (m + L0) := P_fin.toGracefulParentTree hrem_fin
  have hG0_par : ∀ v : Fin (m + L0 + 1), v.val ≠ 0 → (G0.par v).val = P_fin.par v.val := by
    intro v hv
    dsimp [G0, PartialGPT.toGracefulParentTree]
    simp [hv]
  exact ⟨G0, rfl, P_fin.par, hG0_par, hpar_stretched, hcnt_s3⟩

/-- Reusable Stage-2 bucket partition, `coreQbx` child-list recovery, and bounds (shared by
    `twocursor_core_props` and Section 5's `twocursor_adj_swap_exists`). -/
private theorem twocursor_s2_buckets
    (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (v_start u_f v_f : Int) (ek : EntryKind) (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv) :
    let nL_d := brL.length
    let nR_d := brR.length
    let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
    let m := (nL_d + s_pairs) + M + (nR_d + s_pairs)
    let a2 := nL_d + 1
    let b2 := m - nR_d
    let a2_bag := a2 + s_pairs
    let s_s2 := coreSimS2 brL brR s_pairs path_s2
    let g0 := s_s2.A
    let qbx := coreQbx brL brR shL shR s_pairs path_s2
    let qL := coreQL brL brR shL shR s_pairs path_s2
    let qR := coreQR brL brR shL shR s_pairs path_s2
    a2_bag ≤ g0 ∧ g0 ≤ a2_bag + M ∧ b2 + 1 = a2_bag + M + s_pairs ∧
    qL.length = g0 - a2 ∧ qR.length = b2 + 1 - g0 ∧
    qL.length + qR.length = M + 2 * s_pairs ∧
    ek.lenOk qL.length qR.length ∧
    (∀ (i : Nat) (hi : i < nL_d),
      (childrenIn s_s2.par a2_bag M (1 + i)).length = (brL[i]'hi).stars.length) ∧
    (∀ (j : Nat) (hj : j < nR_d),
      (childrenIn s_s2.par a2_bag M (m - j)).length = (brR[j]'hj).stars.length) ∧
    (List.range' 1 nL_d ++ revRange m nR_d).Nodup ∧
    (∀ z, a2_bag ≤ z → z < a2_bag + M →
      s_s2.par z ∈ List.range' 1 nL_d ++ revRange m nR_d) ∧
    (∀ (i : Nat) (hi : i < nL_d),
      (childrenIn s_s2.par a2_bag M (1 + i)).map qbx = (brL[i]'hi).stars) ∧
    (∀ (j : Nat) (hj : j < nR_d),
      (childrenIn s_s2.par a2_bag M (m - j)).map qbx = (brR[j]'hj).stars) ∧
    (∀ (qm z : Nat), (∀ t ∈ shL ++ shR, qm ≤ t) →
      (∀ B ∈ brL ++ brR, ∀ s ∈ B.stars, qm ≤ s) → a2 ≤ z → z ≤ b2 → qm ≤ qbx z) ∧
    (∀ x : Nat, (x < a2_bag ∨ a2_bag + M ≤ x) → s_s2.par x = 0) ∧
    (∀ (j : Nat) (hj : j < shL.length), shL[j]'hj = qbx (a2 + j)) ∧
    (∀ (j : Nat) (hj : j < shR.length), shR[j]'hj = qbx (b2 - j)) ∧
    (∀ z, a2 ≤ z → z < g0 → qL.getD (z - a2) 0 = qbx z) ∧
    (∀ z, g0 ≤ z → z ≤ b2 → qR.getD (b2 - z) 0 = qbx z) ∧
    (∃ P_s2 : PartialGPT m,
      P_s2.rem = 0 ∧ P_s2.A = g0 ∧ P_s2.par = s_s2.par ∧
      P_s2.hL = (a2 : Int) + ek.cu ∧
      (∀ L0 : Nat, P_s2.hR + (L0 : Int) = ((b2 + L0 : Nat) : Int) - ek.cv)) := by
  let nL_d := brL.length
  let nR_d := brR.length
  let qL_d := brL.map (·.stars.length)
  let qR_d := brR.map (·.stars.length)
  let M := qL_d.sum + qR_d.sum
  let m := (nL_d + s_pairs) + M + (nR_d + s_pairs)
  let a2 := nL_d + 1
  let b2 := m - nR_d
  let a2_bag := a2 + s_pairs
  have hnL_def : nL_d = brL.length := rfl
  have hnR_def : nR_d = brR.length := rfl
  have hM_def : M = (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum := rfl
  have hm_def : m = (brL.length + s_pairs) + M + (brR.length + s_pairs) := rfl
  have ha2_def : a2 = brL.length + 1 := rfl
  have hb2_def : b2 = m - brR.length := rfl
  have ha2b_def : a2_bag = brL.length + 1 + s_pairs := rfl
  let P0 := PartialGPT.initStarBag (nL_d + s_pairs) (nR_d + s_pairs) M
  have hM_pos : 1 ≤ M := by
    have hbrR_pos : 1 ≤ nR_d := by rcases hshape with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    cases hbrR : brR with
    | nil => rw [hbrR] at hnR_def; simp at hnR_def; omega
    | cons B0 bs =>
        have hp : 1 ≤ B0.stars.length := list_length_pos_of_ne_nil B0.stars_ne
        have hle : B0.stars.length ≤ qR_d.sum := by dsimp [qR_d]; rw [hbrR]; simp
        dsimp [M]; omega
  have hP0_hR : P0.hR = (m : Int) - v_start := by
    dsimp [P0, PartialGPT.initStarBag]
    rcases hshape with ⟨h, hv⟩ | ⟨h, hv⟩ <;> omega
  obtain ⟨P_s2, hsim_s2, hrem_s2_raw, hA_le_s2, hB_le_s2, hhL_s2, hhR_s2, hpar_out_s2, hcnt_s2⟩ :=
    PartialGPT.execWalk path_s2 P0 1 m hw_s2 rfl (by omega)
      (by dsimp [P0, PartialGPT.initStarBag]; rw [List.length_map]; omega)
      (by rw [List.length_map]; omega)
      (by dsimp [P0, PartialGPT.initStarBag]; rw [List.length_map]; omega)
      (Nat.le_refl m) rfl hP0_hR
  have hz2_sum : zL2.sum + zR2.sum = 0 := by
    rw [allZeroList_sum_zero hzL2, allZeroList_sum_zero hzR2]
  have hrem_s2 : P_s2.rem = 0 := hrem_s2_raw.trans hz2_sum
  have hs2_A : P_s2.A = (coreSimS2 brL brR s_pairs path_s2).A := by
    change P_s2.toSimPar.A = _; rw [hsim_s2]; rfl
  have hs2_par : P_s2.par = (coreSimS2 brL brR s_pairs path_s2).par := by
    change P_s2.toSimPar.par = _; rw [hsim_s2]; rfl
  let g0 := (coreSimS2 brL brR s_pairs path_s2).A
  have hg0_def : g0 = (coreSimS2 brL brR s_pairs path_s2).A := rfl
  have hP0A : P0.A = a2_bag := by dsimp [P0, PartialGPT.initStarBag, a2_bag, a2]; omega
  have hg0_lo : a2_bag ≤ g0 := by rw [hg0_def, ← hs2_A, ← hP0A]; exact hA_le_s2
  have hg0_hi : g0 ≤ a2_bag + M := by
    have := hB_le_s2; rw [hrem_s2, hs2_A, hP0A] at this; dsimp [P0, PartialGPT.initStarBag] at this; omega
  have hb2_eq : b2 + 1 = a2_bag + M + s_pairs := by dsimp [b2, m, a2_bag, a2]; omega
  have ha2_g0 : a2 ≤ g0 := by dsimp [a2_bag] at hg0_lo; omega
  have hg0_b2 : g0 ≤ b2 + 1 := by omega
  let qbx := coreQbx brL brR shL shR s_pairs path_s2
  let qL := coreQL brL brR shL shR s_pairs path_s2
  let qR := coreQR brL brR shL shR s_pairs path_s2
  have hqL_len : qL.length = g0 - a2 := by dsimp [qL, coreQL]; simp; omega
  have hqR_len : qR.length = b2 + 1 - g0 := by dsimp [qR, coreQR]; simp [revRange_length]; omega
  have hlen_tot_q : qL.length + qR.length = M + 2 * s_pairs := by
    rw [hqL_len, hqR_len]; dsimp [a2_bag] at hb2_eq; omega
  have h2g0 : 2 * (g0 : Int) = P_s2.hL + P_s2.hR + 1 := by
    have hcL := P_s2.hcurL; have hcR := P_s2.hcurR
    rw [hrem_s2, hs2_A] at hcR; rw [hs2_A] at hcL; omega
  have hlenOk : ek.lenOk qL.length qR.length := by
    apply EntryKind.lenOk_of_cv_sub_cu
    rw [hqL_len, hqR_len]
    have h1 : ((b2 + 1 - g0 : Nat) : Int) = (b2 : Int) + 1 - (g0 : Int) := by omega
    have h2 : ((g0 - a2 : Nat) : Int) = (g0 : Int) - (a2 : Int) := by omega
    rw [h1, h2]; dsimp [a2, b2] at *
    have hmn : nR_d ≤ m := by dsimp [m]; omega
    omega
  have hget_z : ∀ (xs : List Nat) (k : Nat), xs.length ≤ k → xs.getD k 0 = 0 := by
    intro xs; induction xs with
    | nil => intro k _; cases k <;> rfl
    | cons _ xs' ih => intro k hk; cases k with | zero => simp at hk | succ k' => exact ih k' (by simp at hk; omega)
  have hcnt_L : ∀ (i : Nat) (hi : i < nL_d),
      (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (1 + i)).length =
      (brL[i]'hi).stars.length := by
    intro i hi
    have hc := hcnt_s2 (1 + i) (by omega)
    rw [hs2_par, hP0A] at hc
    dsimp [P0, PartialGPT.initStarBag] at hc
    have hltA : 1 + i < a2_bag := by dsimp [a2_bag, a2]; omega
    have hin : 1 ≤ 1 + i ∧ 1 + i < 1 + qL_d.length := by dsimp [qL_d]; simp; omega
    rw [ite_true_tc2 hltA, ite_true_tc2 hin] at hc
    have hsub : 1 + i - 1 = i := by omega
    rw [hsub] at hc
    have hz0 : zL2.getD i 0 = 0 := by
      by_cases hiz : i < zL2.length
      · rw [getD_eq_getElem_gen zL2 i 0 hiz]; exact allZeroList_iff.mp hzL2 _ (List.getElem_mem hiz)
      · exact hget_z zL2 i (by omega)
    have hqd : qL_d.getD i 0 = (brL[i]'hi).stars.length := by
      rw [getD_eq_getElem_gen qL_d i 0 (by dsimp [qL_d]; simp; exact hi)]; simp [qL_d]
    rw [hz0, hqd] at hc; omega
  have hcnt_R : ∀ (j : Nat) (hj : j < nR_d),
      (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (m - j)).length =
      (brR[j]'hj).stars.length := by
    intro j hj
    have hc := hcnt_s2 (m - j) (by dsimp [m]; omega)
    rw [hs2_par, hP0A] at hc
    dsimp [P0, PartialGPT.initStarBag] at hc
    have hnltA : ¬(m - j < a2_bag) := by dsimp [m, a2_bag, a2]; omega
    have hin : m + 1 - qR_d.length ≤ m - j ∧ m - j ≤ m := by
      dsimp [qR_d, nR_d] at hj ⊢; simp; omega
    rw [ite_false_tc2 hnltA, ite_true_tc2 hin] at hc
    have hsub : m - (m - j) = j := by dsimp [m]; omega
    rw [hsub] at hc
    have hz0 : zR2.getD j 0 = 0 := by
      by_cases hjz : j < zR2.length
      · rw [getD_eq_getElem_gen zR2 j 0 hjz]; exact allZeroList_iff.mp hzR2 _ (List.getElem_mem hjz)
      · exact hget_z zR2 j (by omega)
    have hqd : qR_d.getD j 0 = (brR[j]'hj).stars.length := by
      rw [getD_eq_getElem_gen qR_d j 0 (by dsimp [qR_d]; simp; exact hj)]; simp [qR_d]
    rw [hz0, hqd] at hc; omega
  let armHosts := List.range' 1 nL_d ++ revRange m nR_d
  have harm_nodup : armHosts.Nodup := by
    have hrev_nd : ∀ (k hi : Nat), k ≤ hi + 1 → (revRange hi k).Nodup := by
      intro k; induction k with
      | zero => intro _ _; simp [revRange]
      | succ r ih =>
          intro hi hle; dsimp [revRange]; rw [List.nodup_cons]
          refine ⟨?_, ih (hi - 1) (by omega)⟩
          intro hm; cases r with
          | zero => simp [revRange] at hm
          | succ r' => have := revRange_mem hm (by omega); omega
    rw [List.nodup_append]
    refine ⟨List.nodup_range', hrev_nd nR_d m (by dsimp [m]; omega), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_range'] at hx; simp only [Nat.one_mul] at hx
    obtain ⟨i, hi, heq_x⟩ := hx
    have hyb := revRange_mem hy (by omega)
    omega
  have hmap_L_cnt :
      ((List.range' 1 nL_d).map (fun h =>
        (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M h).length)).sum = qL_d.sum := by
    suffices h1 : ((List.range' 1 nL_d).map (fun h =>
        (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M h).length)) = qL_d by rw [h1]
    apply List.ext_getElem (by simp [qL_d, nL_d])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    have hi_lt : i < nL_d := by simp at hi1; exact hi1
    rw [hcnt_L i hi_lt]; simp [qL_d]
  have hmap_R_cnt :
      ((revRange m nR_d).map (fun h =>
        (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M h).length)).sum = qR_d.sum := by
    suffices h1 : ((revRange m nR_d).map (fun h =>
        (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M h).length)) = qR_d by rw [h1]
    apply List.ext_getElem (by simp [revRange_length, qR_d, nR_d])
    intro j hj1 hj2
    have hj_lt : j < nR_d := by simp [revRange_length] at hj1; exact hj1
    have hget : (revRange m nR_d)[j]'(by rw [revRange_length]; exact hj_lt) = m - j := by
      rw [← getD_eq_getElem_gen (revRange m nR_d) j 0 (by rw [revRange_length]; exact hj_lt),
          revRange_getD nR_d m j 0 hj_lt]
    simp only [List.getElem_map, hget]; rw [hcnt_R j hj_lt]; simp [qR_d]
  have hbag_par_in : ∀ z, a2_bag ≤ z → z < a2_bag + M →
      (coreSimS2 brL brR s_pairs path_s2).par z ∈ armHosts := by
    have hsum_eq : (armHosts.map (fun h =>
        ((List.range' a2_bag M).filter (fun z => (coreSimS2 brL brR s_pairs path_s2).par z == h)).length)).sum =
        (List.range' a2_bag M).length := by
      dsimp [armHosts]; rw [List.map_append, List.sum_append]
      change ((List.range' 1 nL_d).map (fun h => (childrenIn _ a2_bag M h).length)).sum +
             ((revRange m nR_d).map (fun h => (childrenIn _ a2_bag M h).length)).sum = _
      rw [hmap_L_cnt, hmap_R_cnt, List.length_range']
    have hall := bucket_mem_of_count_eq harm_nodup (coreSimS2 brL brR s_pairs path_s2).par
      (List.range' a2_bag M) hsum_eq
    intro z hz1 hz2
    exact hall z (List.mem_range'.mpr ⟨z - a2_bag, by omega, by simp only [Nat.one_mul]; omega⟩)
  have hcs_qbx_L : ∀ (i : Nat) (hi : i < nL_d),
      (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (1 + i)).map qbx = (brL[i]'hi).stars := by
    intro i hi
    apply List.ext_getElem (by rw [List.length_map]; exact hcnt_L i hi)
    intro k hk1 hk2
    simp only [List.getElem_map]
    have hk_cs : k < (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (1 + i)).length := by
      rw [List.length_map] at hk1; exact hk1
    obtain ⟨hz1, hz2, hpar_z⟩ := childrenIn_mem (List.getElem_mem hk_cs)
    have hidx := indexOfNat_getElem (childrenIn_nodup _ _ _ _) k hk_cs
    dsimp [qbx, coreQbx]
    rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega), hpar_z, ite_true_tc2 (by omega)]
    have hsub : 1 + i - 1 = i := by omega
    rw [hsub, List.getElem?_eq_getElem hi]; dsimp only
    rw [hidx, getD_eq_getElem_gen (brL[i]'hi).stars k 0 hk2]
  have hcs_qbx_R : ∀ (j : Nat) (hj : j < nR_d),
      (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (m - j)).map qbx = (brR[j]'hj).stars := by
    intro j hj
    apply List.ext_getElem (by rw [List.length_map]; exact hcnt_R j hj)
    intro k hk1 hk2
    simp only [List.getElem_map]
    have hk_cs : k < (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (m - j)).length := by
      rw [List.length_map] at hk1; exact hk1
    obtain ⟨hz1, hz2, hpar_z⟩ := childrenIn_mem (List.getElem_mem hk_cs)
    have hidx := indexOfNat_getElem (childrenIn_nodup _ _ _ _) k hk_cs
    dsimp [qbx, coreQbx]
    rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega), hpar_z, ite_false_tc2 (by omega)]
    have hsub : m - (m - j) = j := by omega
    rw [hsub, List.getElem?_eq_getElem hj]; dsimp only
    rw [hidx, getD_eq_getElem_gen (brR[j]'hj).stars k 0 hk2]
  have hqbx_valid : ∀ (qm z : Nat),
      (∀ t ∈ shL ++ shR, qm ≤ t) →
      (∀ B ∈ brL ++ brR, ∀ s ∈ B.stars, qm ≤ s) →
      a2 ≤ z → z ≤ b2 → qm ≤ qbx z := by
    intro qm z hsh hbr hz1 hz2
    by_cases hlt1 : z < a2_bag
    · dsimp [qbx, coreQbx]; rw [ite_true_tc2 hlt1]
      have hidx : z - a2 < shL.length := by rw [hshL_len]; dsimp [a2_bag] at hlt1; omega
      rw [getD_eq_getElem_gen shL (z - a2) 0 hidx]
      exact hsh _ (List.mem_append_left _ (List.getElem_mem hidx))
    · by_cases hge2 : a2_bag + M ≤ z
      · dsimp [qbx, coreQbx]; rw [ite_false_tc2 hlt1, ite_true_tc2 hge2]
        have hidx : b2 - z < shR.length := by rw [hshR_len]; omega
        rw [getD_eq_getElem_gen shR (b2 - z) 0 hidx]
        exact hsh _ (List.mem_append_right _ (List.getElem_mem hidx))
      · have hpar_in := hbag_par_in z (by omega) (by omega)
        have hz_in_cs : z ∈ childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M
            ((coreSimS2 brL brR s_pairs path_s2).par z) := by
          unfold childrenIn
          exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨z - a2_bag, by omega, by simp only [Nat.one_mul]; omega⟩, beq_self_eq_true _⟩
        rcases List.mem_append.mp hpar_in with hL | hR
        · rw [List.mem_range'] at hL; simp only [Nat.one_mul] at hL
          obtain ⟨i, hi, _⟩ := hL
          have heq_h' : (coreSimS2 brL brR s_pairs path_s2).par z = 1 + i := by omega
          rw [heq_h'] at hz_in_cs
          have hq_mem : qbx z ∈ (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (1 + i)).map qbx :=
            List.mem_map.mpr ⟨z, hz_in_cs, rfl⟩
          rw [hcs_qbx_L i hi] at hq_mem
          exact hbr (brL[i]'hi) (List.mem_append_left _ (List.getElem_mem hi)) (qbx z) hq_mem
        · obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.getElem_of_mem hR
          have hj_lt : k_idx < nR_d := by rw [revRange_length] at hk_lt; exact hk_lt
          have hget : (revRange m nR_d)[k_idx]'hk_lt = m - k_idx := by
            rw [← getD_eq_getElem_gen (revRange m nR_d) k_idx 0 hk_lt, revRange_getD nR_d m k_idx 0 hj_lt]
          have heq_h : (coreSimS2 brL brR s_pairs path_s2).par z = m - k_idx := hk_eq.symm.trans hget
          rw [heq_h] at hz_in_cs
          have hq_mem : qbx z ∈ (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (m - k_idx)).map qbx :=
            List.mem_map.mpr ⟨z, hz_in_cs, rfl⟩
          rw [hcs_qbx_R k_idx hj_lt] at hq_mem
          exact hbr (brR[k_idx]'hj_lt) (List.mem_append_right _ (List.getElem_mem hj_lt)) (qbx z) hq_mem
  have hpar_out0 : ∀ x : Nat, (x < a2_bag ∨ a2_bag + M ≤ x) →
      (coreSimS2 brL brR s_pairs path_s2).par x = 0 := by
    intro x hx; rw [← hs2_par]
    have hx' : x < P0.A ∨ P0.A + P0.rem ≤ x := by rw [hP0A]; dsimp [P0, PartialGPT.initStarBag]; exact hx
    rw [hpar_out_s2 x hx']; rfl
  have hshL_qbx : ∀ (j : Nat) (hj : j < shL.length), shL[j]'hj = qbx (a2 + j) := by
    intro j hj; dsimp [qbx, coreQbx]; rw [ite_true_tc2 (by omega)]
    have hsub : a2 + j - a2 = j := by omega
    rw [hsub, getD_eq_getElem_gen shL j 0 hj]
  have hshR_qbx : ∀ (j : Nat) (hj : j < shR.length), shR[j]'hj = qbx (b2 - j) := by
    intro j hj; dsimp [qbx, coreQbx]; rw [ite_false_tc2 (by omega), ite_true_tc2 (by omega)]
    have hsub : b2 - (b2 - j) = j := by omega
    rw [hsub, getD_eq_getElem_gen shR j 0 hj]
  have hqL_get : ∀ z, a2 ≤ z → z < g0 → qL.getD (z - a2) 0 = qbx z := by
    intro z hz1 hlt
    change ((List.range' (brL.length + 1)
        ((coreSimS2 brL brR s_pairs path_s2).A - (brL.length + 1))).map qbx).getD (z - a2) 0 = qbx z
    rw [getD_eq_getElem_gen _ (z - a2) 0 (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]; congr 1; omega
  have hqR_get : ∀ z, g0 ≤ z → z ≤ b2 → qR.getD (b2 - z) 0 = qbx z := by
    intro z hge hz2
    let b2_raw := (brL.length + s_pairs) +
      ((brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum) +
      (brR.length + s_pairs) - brR.length
    have hb2_raw : b2_raw = b2 := rfl
    change ((revRange b2_raw (b2_raw + 1 - (coreSimS2 brL brR s_pairs path_s2).A)).map qbx).getD
      (b2 - z) 0 = qbx z
    rw [getD_eq_getElem_gen _ (b2 - z) 0 (by simp [revRange_length]; omega)]
    simp only [List.getElem_map]; congr 1
    rw [← getD_eq_getElem_gen (revRange b2_raw (b2_raw + 1 - (coreSimS2 brL brR s_pairs path_s2).A))
        (b2 - z) 0 (by rw [revRange_length]; omega),
        revRange_getD (b2_raw + 1 - (coreSimS2 brL brR s_pairs path_s2).A) b2_raw (b2 - z) 0 (by omega)]
    omega
  have hP_hL : P_s2.hL = (a2 : Int) + ek.cu := by omega
  have hP_hR : ∀ L0 : Nat, P_s2.hR + (L0 : Int) = ((b2 + L0 : Nat) : Int) - ek.cv := by
    intro L0
    have hb2_int : (b2 : Int) = (m : Int) - (brR.length : Int) := by dsimp [b2, nR_d]; omega
    have hb2L_int : ((b2 + L0 : Nat) : Int) = (b2 : Int) + (L0 : Int) := by omega
    rw [hhR_s2, hb2L_int, hb2_int]; omega
  exact ⟨hg0_lo, hg0_hi, hb2_eq, hqL_len, hqR_len, hlen_tot_q, hlenOk,
    hcnt_L, hcnt_R, harm_nodup, hbag_par_in, hcs_qbx_L, hcs_qbx_R, hqbx_valid,
    hpar_out0, hshL_qbx, hshR_qbx, hqL_get, hqR_get,
    ⟨P_s2, hrem_s2, hs2_A, hs2_par, hP_hL, hP_hR⟩⟩

/-- Standalone edge-count & quota-sum identity (completely isolated from `PartialGPT` & `coreSimS2`). -/
private theorem twocursor_core_sum_eq
    (brL brR : List BranchA) (shL shR : List Nat)
    (s_pairs M m a2 b2 a2_bag g0 L0 : Nat)
    (par_s2 qbx : Nat → Nat)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hM_eq : M = (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum)
    (hm_eq : m = (brL.length + s_pairs) + M + (brR.length + s_pairs))
    (ha2_eq : a2 = brL.length + 1)
    (hb2_eq0 : b2 = m - brR.length)
    (ha2b_eq : a2_bag = a2 + s_pairs)
    (ha2_g0 : a2 ≤ g0) (hg0_b2 : g0 ≤ b2 + 1)
    (hp0 : ∀ B ∈ brL ++ brR, B.p = 0)
    (hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t)
    (harm_nodup : (List.range' 1 brL.length ++ revRange m brR.length).Nodup)
    (hbag_par_in : ∀ z, a2_bag ≤ z → z < a2_bag + M →
      par_s2 z ∈ List.range' 1 brL.length ++ revRange m brR.length)
    (hcs_qbx_L : ∀ (i : Nat) (hi : i < brL.length),
      (childrenIn par_s2 a2_bag M (1 + i)).map qbx = (brL[i]'hi).stars)
    (hcs_qbx_R : ∀ (j : Nat) (hj : j < brR.length),
      (childrenIn par_s2 a2_bag M (m - j)).map qbx = (brR[j]'hj).stars)
    (hshL_qbx : ∀ (j : Nat) (hj : j < shL.length), shL[j]'hj = qbx (a2 + j))
    (hshR_qbx : ∀ (j : Nat) (hj : j < shR.length), shR[j]'hj = qbx (b2 - j))
    (hL0_eq : ((List.range' a2 (g0 - a2)).map qbx).sum +
              ((revRange b2 (b2 + 1 - g0)).map qbx).sum = L0) :
    ({ branchesA := brL ++ brR, starsB := shL ++ shR,
       starsB_pos := hsh_pos, centerLeaves := 0 } : RootedH3Tree).numEdges = m + L0 := by
  have hb2_1 : b2 + 1 = a2_bag + M + s_pairs := by omega
  have hL_sum_eq : L0 = shL.sum + shR.sum +
      (brL.map (fun B => B.stars.sum)).sum + (brR.map (fun B => B.stars.sum)).sum := by
    have hqR_sum : ((revRange b2 (b2 + 1 - g0)).map qbx).sum =
        ((List.range' g0 (b2 + 1 - g0)).map qbx).sum := by
      rw [sum_map_revRange qbx (b2 + 1 - g0) b2 (by omega)]
      have hsub : b2 + 1 - (b2 + 1 - g0) = g0 := by omega
      rw [hsub]
    have htot_range : L0 = ((List.range' a2 (s_pairs + M + s_pairs)).map qbx).sum := by
      rw [← hL0_eq, hqR_sum, ← List.sum_append, ← List.map_append]
      have hr_eq : List.range' a2 (g0 - a2) ++ List.range' g0 (b2 + 1 - g0) =
          List.range' a2 (s_pairs + M + s_pairs) := by
        have h1 := range'_split_tc a2 (g0 - a2) (b2 + 1 - g0)
        have ha : a2 + (g0 - a2) = g0 := by omega
        have hb : (g0 - a2) + (b2 + 1 - g0) = s_pairs + M + s_pairs := by omega
        rw [ha, hb] at h1
        exact h1.symm
      rw [hr_eq]
    rw [htot_range, range'_split_tc a2 (s_pairs + M) s_pairs, range'_split_tc a2 s_pairs M]
    simp only [List.map_append, List.sum_append]
    have hsum_shL : ((List.range' a2 s_pairs).map qbx).sum = shL.sum := by
      suffices h1 : (List.range' a2 s_pairs).map qbx = shL by rw [h1]
      apply List.ext_getElem (by simp [hshL_len])
      intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
      exact (hshL_qbx j hj2).symm
    have hsum_shR : ((List.range' (a2 + (s_pairs + M)) s_pairs).map qbx).sum = shR.sum := by
      by_cases hs0 : s_pairs = 0
      · have hn : shR = [] := List.eq_nil_of_length_eq_zero (hshR_len.trans hs0)
        subst hs0; subst hn; rfl
      · have hlo_eq : a2 + (s_pairs + M) = b2 + 1 - s_pairs := by omega
        rw [hlo_eq, ← sum_map_revRange qbx s_pairs b2 (by omega)]
        suffices h1 : (revRange b2 s_pairs).map qbx = shR by rw [h1]
        apply List.ext_getElem (by simp [revRange_length, hshR_len])
        intro j hj1 hj2
        have hj_s : j < s_pairs := by omega
        have hget : (revRange b2 s_pairs)[j]'(by rw [revRange_length]; exact hj_s) = b2 - j := by
          rw [← getD_eq_getElem_gen (revRange b2 s_pairs) j 0 (by rw [revRange_length]; exact hj_s),
              revRange_getD s_pairs b2 j 0 hj_s]
        simp only [List.getElem_map, hget]
        exact (hshR_qbx j hj2).symm
    have hsum_bag : ((List.range' (a2 + s_pairs) M).map qbx).sum =
        (brL.map (fun B => B.stars.sum)).sum + (brR.map (fun B => B.stars.sum)).sum := by
      have ha2s : a2 + s_pairs = a2_bag := ha2b_eq.symm
      rw [ha2s, bucket_fsum_eq harm_nodup par_s2 qbx (List.range' a2_bag M)
        (fun z hz => by
          rw [List.mem_range'] at hz; simp only [Nat.one_mul] at hz
          obtain ⟨idx, hidx, heq_z⟩ := hz
          exact hbag_par_in z (by omega) (by omega))]
      rw [List.map_append, List.sum_append]
      have hbL : ((List.range' 1 brL.length).map (fun h =>
          (((List.range' a2_bag M).filter (fun z => par_s2 z == h)).map qbx).sum)) =
          brL.map (fun B => B.stars.sum) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hi_lt : i < brL.length := by rw [List.length_map] at hi2; exact hi2
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
        change ((childrenIn par_s2 a2_bag M (1 + i)).map qbx).sum = _
        rw [hcs_qbx_L i hi_lt]
      have hbR : ((revRange m brR.length).map (fun h =>
          (((List.range' a2_bag M).filter (fun z => par_s2 z == h)).map qbx).sum)) =
          brR.map (fun B => B.stars.sum) := by
        apply List.ext_getElem (by simp [revRange_length])
        intro j hj1 hj2
        have hj_lt : j < brR.length := by rw [List.length_map] at hj2; exact hj2
        have hget : (revRange m brR.length)[j]'(by rw [revRange_length]; exact hj_lt) = m - j := by
          rw [← getD_eq_getElem_gen (revRange m brR.length) j 0 (by rw [revRange_length]; exact hj_lt),
              revRange_getD brR.length m j 0 hj_lt]
        simp only [List.getElem_map, hget]
        change ((childrenIn par_s2 a2_bag M (m - j)).map qbx).sum = _
        rw [hcs_qbx_R j hj_lt]
      rw [hbL, hbR]
    rw [hsum_shL, hsum_shR, hsum_bag]; omega
  have hsh_sum : ∀ xs : List Nat, (xs.map (fun t => 1 + t)).sum = xs.length + xs.sum := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs' ih => simp [List.sum_cons, ih]; omega
  have hbr_sum : ∀ bs : List BranchA, (∀ B ∈ bs, B.p = 0) →
      (bs.map BranchA.numEdges).sum =
      bs.length + (bs.map (·.stars.length)).sum + (bs.map (·.stars.sum)).sum := by
    intro bs; induction bs with
    | nil => intro _; rfl
    | cons B bs' ih =>
        intro hp_bs
        have hpB : B.p = 0 := hp_bs B List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          BranchA.numEdges, BranchA.numL2, BranchA.numL3, hpB]
        rw [ih (fun B' hB' => hp_bs B' (List.mem_cons_of_mem _ hB'))]
        omega
  dsimp [RootedH3Tree.numEdges]
  rw [hsh_sum (shL ++ shR), hbr_sum (brL ++ brR) hp0]
  simp only [List.length_append, List.sum_append, List.map_append, hshL_len, hshR_len]
  omega

/-- Core Stage-2 + `k`-Cut Stretch + Stage-3 structural properties & 0-centered graceful theorem. -/
theorem twocursor_core_props
    (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (v_start u_f v_f : Int) (ek : EntryKind) (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv) :
    let qL := coreQL brL brR shL shR s_pairs path_s2
    let qR := coreQR brL brR shL shR s_pairs path_s2
    let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
    qL.length + qR.length = M + 2 * s_pairs ∧
    ek.lenOk qL.length qR.length ∧
    (∀ qm : Nat, (∀ t ∈ shL ++ shR, qm ≤ t) →
      (∀ B ∈ brL ++ brR, ∀ s ∈ B.stars, qm ≤ s) →
      ValidQuotas qm qL ∧ ValidQuotas qm qR) ∧
    (∀ (_ : ∀ B ∈ brL ++ brR, B.p = 0)
       (hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t)
       {u3 v3 : Int} {zL3 zR3 : List Nat} {path_s3 : List CMove},
      simWalk ek.cu ek.cv qL qR path_s3 = some (u3, v3, zL3, zR3) →
      allZeroList zL3 = true → allZeroList zR3 = true →
      let T_core : RootedH3Tree :=
        { branchesA := brL ++ brR, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
      HasZeroCenteredGraceful T_core.numEdges T_core.toGraph .center) := by
  obtain ⟨hg0_lo, hg0_hi, hb2_eq, hqL_len, hqR_len, hlen_tot_q, hlenOk,
    hcnt_L, hcnt_R, harm_nodup, hbag_par_in, hcs_qbx_L, hcs_qbx_R, hqbx_valid,
    hpar_out0, hshL_qbx, hshR_qbx, hqL_get, hqR_get,
    ⟨P_s2, hrem_s2, hs2_A, hs2_par, hP_hL, hP_hR⟩⟩ :=
    twocursor_s2_buckets brL brR shL shR s_pairs v_start u_f v_f ek zL2 zR2 path_s2
      hshL_len hshR_len hshape hw_s2 hzL2 hzR2 hcu hcv
  let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
  let m := (brL.length + s_pairs) + M + (brR.length + s_pairs)
  let a2 := brL.length + 1
  let b2 := m - brR.length
  let a2_bag := a2 + s_pairs
  let g0 := (coreSimS2 brL brR s_pairs path_s2).A
  let qbx := coreQbx brL brR shL shR s_pairs path_s2
  let qL := coreQL brL brR shL shR s_pairs path_s2
  let qR := coreQR brL brR shL shR s_pairs path_s2
  have ha2_g0 : a2 ≤ g0 := Nat.le_trans (Nat.le_add_right a2 s_pairs) hg0_lo
  have hg0_b2 : g0 ≤ b2 + 1 := by
    have : a2_bag + M ≤ b2 + 1 := by rw [hb2_eq]; exact Nat.le_add_right _ _
    exact Nat.le_trans hg0_hi this
  have ha2_pos : 1 ≤ a2 := Nat.le_add_left 1 brL.length
  have hb2_m : b2 ≤ m := Nat.sub_le m brR.length
  refine ⟨hlen_tot_q, hlenOk, ?_, ?_⟩
  · intro qm hsh hbr
    constructor
    · intro q hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
      rw [List.mem_range'] at hz; simp only [Nat.one_mul] at hz
      obtain ⟨idx, hidx, heq_z⟩ := hz
      have hz1 : a2 ≤ z := by rw [heq_z]; exact Nat.le_add_right a2 idx
      have hz2 : z ≤ b2 := by
        have hlt : z < g0 := by
          have : a2 + idx < a2 + (g0 - a2) := Nat.add_lt_add_left hidx a2
          have hga : a2 + (g0 - a2) = g0 := Nat.add_sub_of_le ha2_g0
          rw [heq_z]; rw [hga] at this; exact this
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hg0_b2)
      exact hqbx_valid qm z hsh hbr hz1 hz2
    · intro q hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
      have hsub_le : b2 + 1 - g0 ≤ b2 + 1 := Nat.sub_le (b2 + 1) g0
      obtain ⟨hz_lo, hz_hi⟩ := revRange_mem hz hsub_le
      have hz1 : a2 ≤ z := by
        have hga : b2 + 1 - (b2 + 1 - g0) = g0 := by
          have : g0 ≤ b2 + 1 := hg0_b2
          omega
        exact Nat.le_trans ha2_g0 (hga ▸ hz_lo)
      exact hqbx_valid qm z hsh hbr hz1 hz_hi
  · intro hp0 hsh_pos u3 v3 zL3 zR3 path_s3 hw_s3 hzL3 hzR3
    have hfinish : ∀ (L0 : Nat), qL.sum + qR.sum = L0 →
        HasZeroCenteredGraceful
          ({ branchesA := brL ++ brR, starsB := shL ++ shR,
             starsB_pos := hsh_pos, centerLeaves := 0 } : RootedH3Tree).numEdges
          ({ branchesA := brL ++ brR, starsB := shL ++ shR,
             starsB_pos := hsh_pos, centerLeaves := 0 } : RootedH3Tree).toGraph .center := by
      intro L0 hL0
      have hnumEdges0 :=
        twocursor_core_sum_eq brL brR shL shR s_pairs M m a2 b2 a2_bag g0 L0
          (coreSimS2 brL brR s_pairs path_s2).par qbx
          hshL_len hshR_len rfl rfl rfl rfl rfl ha2_g0 hg0_b2 hp0 hsh_pos
          harm_nodup hbag_par_in hcs_qbx_L hcs_qbx_R hshL_qbx hshR_qbx hL0
      obtain ⟨G0, hG0_root, par_fin, hG0_par, hpar_str0, hcnt_s3⟩ :=
        twocursor_stage3_exec m a2 b2 g0 L0 qL qR zL3 zR3 qbx u3 v3 ek path_s3
          P_s2 hrem_s2 hs2_A hP_hL (hP_hR L0) hw_s3 hzL3 hzR3 hL0 hqL_len hqR_len
          hqL_get hqR_get ha2_pos ha2_g0 hg0_b2 hb2_m
      have hpar_stretched : ∀ x : Nat, 1 ≤ x → x ≤ m →
          par_fin (shiftAt g0 L0 x) = shiftAt g0 L0 ((coreSimS2 brL brR s_pairs path_s2).par x) := by
        intro x hx1 hxm; rw [← hs2_par]; exact hpar_str0 x hx1 hxm
      exact twocursor_parentTree_bridge brL brR shL shR s_pairs M m a2 b2 a2_bag g0 L0
        (coreSimS2 brL brR s_pairs path_s2).par par_fin qbx G0
        hshL_len hshR_len rfl rfl rfl rfl ha2_g0 hg0_b2 hp0 hsh_pos
        hG0_root hG0_par hpar_out0 hpar_stretched hcnt_L hcnt_R hcs_qbx_L hcs_qbx_R
        hshL_qbx hshR_qbx hcnt_s3 hnumEdges0
    exact hfinish (qL.sum + qR.sum) rfl

private theorem fin_not_lt_of_equiv {a b : Nat} (e : Equiv (Fin a) (Fin b)) : ¬(a < b) := by
  intro hab
  let g : Fin b → Fin b := fun y => ⟨(e.invFun y).val, Nat.lt_trans (e.invFun y).isLt hab⟩
  have hginj : Function.Injective g := by
    intro y1 y2 hgy
    have hv : (g y1).val = (g y2).val := congrArg Fin.val hgy
    dsimp [g] at hv
    have heq : e.invFun y1 = e.invFun y2 := Fin.ext hv
    have := congrArg e.toFun heq
    simpa [e.right_inv] using this
  obtain ⟨y, hy⟩ := fin_surjective_of_injective g hginj ⟨a, hab⟩
  have hval : (e.invFun y).val = a := congrArg Fin.val hy
  have hlt := (e.invFun y).isLt
  omega

private theorem fin_eq_of_equiv {a b : Nat} (e : Equiv (Fin a) (Fin b)) : a = b := by
  have h1 := fin_not_lt_of_equiv e
  have h2 := fin_not_lt_of_equiv e.symm
  omega

private theorem iso_numEdges_eq {T₁ T₂ : RootedH3Tree} (iso : GraphIso T₁.toGraph T₂.toGraph) :
    T₁.numEdges = T₂.numEdges := by
  have heqv : Equiv (Fin (T₁.numEdges + 1)) (Fin (T₂.numEdges + 1)) :=
    (T₁.vertexEquiv.symm.trans iso.equiv).trans T₂.vertexEquiv
  have h1 := fin_eq_of_equiv heqv
  omega

/-- Componentwise `BranchA` star-permutation predicate (`p` unchanged, `ListPerm B1.stars B2.stars`). -/
def BranchStarPerm (B1 B2 : BranchA) : Prop :=
  B1.p = B2.p ∧ ListPerm B1.stars B2.stars

/-- List-level `BranchA` star-permutation predicate preserving branch order and `p`. -/
def BranchesStarPerm (bs1 bs2 : List BranchA) : Prop :=
  bs1.length = bs2.length ∧
  ∀ (i : Nat) (hi1 : i < bs1.length) (hi2 : i < bs2.length),
    BranchStarPerm (bs1[i]'hi1) (bs2[i]'hi2)

theorem BranchesStarPerm.refl (bs : List BranchA) : BranchesStarPerm bs bs :=
  ⟨rfl, fun i hi _ => ⟨rfl, ListPerm.refl (bs[i]'hi).stars⟩⟩

theorem BranchesStarPerm.append {a1 a2 b1 b2 : List BranchA}
    (ha : BranchesStarPerm a1 a2) (hb : BranchesStarPerm b1 b2) :
    BranchesStarPerm (a1 ++ b1) (a2 ++ b2) := by
  rcases ha with ⟨hla, hia⟩
  rcases hb with ⟨hlb, hib⟩
  refine ⟨by simp [hla, hlb], ?_⟩
  intro i hi1 hi2
  by_cases hlt : i < a1.length
  · have hlt2 : i < a2.length := by omega
    rw [List.getElem_append_left hlt, List.getElem_append_left hlt2]
    exact hia i hlt hlt2
  · have hge1 : a1.length ≤ i := by omega
    have hge2 : a2.length ≤ i := by omega
    rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
    have hsub : i - a2.length = i - a1.length := by omega
    have hb1 : i - a1.length < b1.length := by simp at hi1; omega
    have hb2 : i - a2.length < b2.length := by simp at hi2; omega
    have hget : b2[i - a2.length]'hb2 = b2[i - a1.length]'(by omega) := by congr 1
    rw [hget]
    exact hib (i - a1.length) hb1 (by omega)

theorem BranchesStarPerm.map_deg_eq {bs1 bs2 : List BranchA}
    (h : BranchesStarPerm bs1 bs2) :
    bs1.map (·.stars.length) = bs2.map (·.stars.length) := by
  apply List.ext_getElem (by simp [h.1])
  intro i hi1 hi2
  simp only [List.getElem_map]
  have hi1' : i < bs1.length := by simp at hi1; exact hi1
  have hi2' : i < bs2.length := by simp at hi2; exact hi2
  exact (h.2 i hi1' hi2').2.1

private theorem zeroCentered_of_branchesStarPerm (T₁ T₂ : RootedH3Tree)
    (hbsp : BranchesStarPerm T₁.branchesA T₂.branchesA)
    (hB : T₁.starsB = T₂.starsB) (hL : T₁.centerLeaves = T₂.centerLeaves)
    (h2 : HasZeroCenteredGraceful T₂.numEdges T₂.toGraph .center) :
    HasZeroCenteredGraceful T₁.numEdges T₁.toGraph .center := by
  rcases hbsp with ⟨hlen, hitem⟩
  let pkg : ∀ i : Fin T₁.branchesA.length,
      { e : Equiv (Fin (T₁.branchesA[i]).stars.length)
                  (Fin (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).stars.length) //
        ∀ j, (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).stars[e.toFun j] = (T₁.branchesA[i]).stars[j] } :=
    fun i => Classical.choice (hitem i.val i.isLt (hlen ▸ i.isLt)).2.2
  let eS := fun i => (pkg i).1
  have hS := fun i j => (pkg i).2 j
  have hp : ∀ i : Fin T₁.branchesA.length,
      (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).p = (T₁.branchesA[i]).p :=
    fun i => (hitem i.val i.isLt (hlen ▸ i.isLt)).1.symm
  obtain ⟨iso, hc⟩ := T₁.isoOfReindexBranchStars T₂ hlen hp eS hS hB hL
  rw [iso_numEdges_eq iso]
  exact iso.preserves_zeroCentered hc h2

/-- Lift a 0-centered core `T_core` (`starsB = shL ++ shR`, `centerLeaves = 0`) across branch/star/shallow
    permutations and arbitrary `centerLeaves = r ≥ 0` (even shallow-star count `k = 2 * s_pairs`)! -/
theorem twocursor_lift_even_starsB
    (T : RootedH3Tree) (brL0 brR0 brL brR : List BranchA) (shL shR : List Nat)
    (hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t)
    (hpermA : ListPerm T.branchesA (brL0 ++ brR0))
    (hbsp : BranchesStarPerm (brL0 ++ brR0) (brL ++ brR))
    (hpermB : ListPerm T.starsB (shL ++ shR))
    (hcore :
      let T_core : RootedH3Tree :=
        { branchesA := brL ++ brR, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
      HasZeroCenteredGraceful T_core.numEdges T_core.toGraph .center) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let T_core : RootedH3Tree :=
    { branchesA := brL ++ brR, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
  let T_m2 : RootedH3Tree :=
    { branchesA := brL0 ++ brR0, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
  let T_m1 : RootedH3Tree :=
    { branchesA := brL0 ++ brR0, starsB := T.starsB, starsB_pos := T.starsB_pos, centerLeaves := 0 }
  have hm2 : HasZeroCenteredGraceful T_m2.numEdges T_m2.toGraph .center :=
    zeroCentered_of_branchesStarPerm T_m2 T_core hbsp rfl rfl hcore
  rcases hpermB with ⟨_, ⟨⟨eB, heB⟩⟩⟩
  obtain ⟨isoB, hcB⟩ := T_m1.isoOfReindexB T_m2 eB heB rfl rfl
  have hm1 : HasZeroCenteredGraceful T_m1.numEdges T_m1.toGraph .center := by
    rw [iso_numEdges_eq isoB]
    exact isoB.preserves_zeroCentered hcB hm2
  rcases hpermA with ⟨_, ⟨⟨eA, heA⟩⟩⟩
  obtain ⟨isoA, hcA⟩ := T.stripCenterLeaves.isoOfReindexA T_m1 eA heA rfl rfl
  have hstrip : HasZeroCenteredGraceful T.stripCenterLeaves.numEdges T.stripCenterLeaves.toGraph .center := by
    rw [iso_numEdges_eq isoA]
    exact isoA.preserves_zeroCentered hcA hm1
  exact lemma2_free_leaf_peeling T hstrip

/-- Lift a 0-centered core `T_core` (`starsB = shL ++ shR`, `centerLeaves = 0`) across branch/star/shallow
    permutations, one α-wrapped odd shallow star `t0 ≥ 1`, and arbitrary `centerLeaves = r ≥ 0`! -/
theorem twocursor_lift_odd_starsB
    (T : RootedH3Tree) (brL0 brR0 brL brR : List BranchA) (t0 : Nat) (shL shR : List Nat)
    (ht0 : 1 ≤ t0) (hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t)
    (hpermA : ListPerm T.branchesA (brL0 ++ brR0))
    (hbsp : BranchesStarPerm (brL0 ++ brR0) (brL ++ brR))
    (hpermB : ListPerm T.starsB (t0 :: (shL ++ shR)))
    (hcore :
      let T_core : RootedH3Tree :=
        { branchesA := brL ++ brR, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
      HasZeroCenteredGraceful T_core.numEdges T_core.toGraph .center) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  let T_core : RootedH3Tree :=
    { branchesA := brL ++ brR, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
  let T_m2 : RootedH3Tree :=
    { branchesA := brL0 ++ brR0, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
  let T_m1 : RootedH3Tree :=
    { branchesA := T.branchesA, starsB := shL ++ shR, starsB_pos := hsh_pos, centerLeaves := 0 }
  have hm2 : HasZeroCenteredGraceful T_m2.numEdges T_m2.toGraph .center :=
    zeroCentered_of_branchesStarPerm T_m2 T_core hbsp rfl rfl hcore
  rcases hpermA with ⟨_, ⟨⟨eA, heA⟩⟩⟩
  obtain ⟨isoA, hcA⟩ := T_m1.isoOfReindexA T_m2 eA heA rfl rfl
  have hm1 : HasZeroCenteredGraceful T_m1.numEdges T_m1.toGraph .center := by
    rw [iso_numEdges_eq isoA]
    exact isoA.preserves_zeroCentered hcA hm2
  have hwrap : HasGracefulLabeling (T_m1.wrapStarB t0 ht0 T.centerLeaves).numEdges
      (T_m1.wrapStarB t0 ht0 T.centerLeaves).toGraph :=
    lemma3_alpha_wrap_starB T_m1 t0 T.centerLeaves ht0 hm1
  rcases hpermB with ⟨_, ⟨⟨eB, heB⟩⟩⟩
  obtain ⟨isoB, _⟩ := T.isoOfReindexB (T_m1.wrapStarB t0 ht0 T.centerLeaves) eB heB rfl
    (Nat.zero_add T.centerLeaves).symm
  rw [iso_numEdges_eq isoB]
  exact isoB.preserves_hasGraceful hwrap

/-! ## 5. Adjacent-Sibling Parity-Flip Lemma & Main `Diam6Tree` Theorems (`T1`–`T5`) -/

private theorem BranchesStarPerm.mem_p_zero {bs1 bs2 : List BranchA}
    (h : BranchesStarPerm bs1 bs2) (hp : ∀ B ∈ bs1, B.p = 0) :
    ∀ B' ∈ bs2, B'.p = 0 := by
  intro B' hB'
  obtain ⟨idx, hi2, rfl⟩ := List.getElem_of_mem hB'
  have hi1 : idx < bs1.length := by rw [h.1]; exact hi2
  rw [← (h.2 idx hi1 hi2).1]
  exact hp (bs1[idx]'hi1) (List.getElem_mem hi1)

private theorem BranchesStarPerm.mem_star_prop {bs1 bs2 : List BranchA}
    (h : BranchesStarPerm bs1 bs2) (P : Nat → Prop)
    (hs : ∀ B ∈ bs1, ∀ s ∈ B.stars, P s) :
    ∀ B' ∈ bs2, ∀ s ∈ B'.stars, P s := by
  intro B' hB' s hs'
  obtain ⟨idx, hi2, rfl⟩ := List.getElem_of_mem hB'
  have hi1 : idx < bs1.length := by rw [h.1]; exact hi2
  have hs1 : s ∈ (bs1[idx]'hi1).stars := ((h.2 idx hi1 hi2).2.mem_iff s).mpr hs'
  exact hs (bs1[idx]'hi1) (List.getElem_mem hi1) s hs1

private def replaceAtB : List BranchA → Nat → BranchA → List BranchA
  | [], _, _ => []
  | _ :: bs, 0, B' => B' :: bs
  | b :: bs, k + 1, B' => b :: replaceAtB bs k B'

private theorem replaceAtB_length :
    (bs : List BranchA) → (k : Nat) → (B' : BranchA) →
    (replaceAtB bs k B').length = bs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: bs, k + 1, B' => by simp [replaceAtB, replaceAtB_length bs k B']

private theorem replaceAtB_getElem_eq :
    (bs : List BranchA) → (k : Nat) → (B' : BranchA) → (hk : k < bs.length) →
    (replaceAtB bs k B')[k]'(by rw [replaceAtB_length]; exact hk) = B'
  | [], _, _, hk => by simp at hk
  | _ :: _, 0, _, _ => rfl
  | _ :: bs, k + 1, B', hk =>
      replaceAtB_getElem_eq bs k B' (Nat.lt_of_succ_lt_succ hk)

private theorem replaceAtB_getElem_ne :
    (bs : List BranchA) → (k i : Nat) → (B' : BranchA) →
    (hi : i < bs.length) → i ≠ k →
    (replaceAtB bs k B')[i]'(by rw [replaceAtB_length]; exact hi) = bs[i]'hi
  | [], _, _, _, hi, _ => by simp at hi
  | _ :: _, 0, 0, _, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | _ :: bs, k + 1, i + 1, B', hi, hne =>
      replaceAtB_getElem_ne bs k i B' (Nat.lt_of_succ_lt_succ hi) (fun h => hne (by omega))

private theorem replaceAtB_bsp (bs : List BranchA) (k : Nat) (hk : k < bs.length)
    (B' : BranchA) (hb : BranchStarPerm (bs[k]'hk) B') :
    BranchesStarPerm bs (replaceAtB bs k B') := by
  refine ⟨(replaceAtB_length bs k B').symm, ?_⟩
  intro i hi1 hi2
  by_cases heq : i = k
  · subst heq
    rw [replaceAtB_getElem_eq bs i B' hi1]
    exact hb
  · rw [replaceAtB_getElem_ne bs k i B' hi1 heq]
    exact ⟨rfl, ListPerm.refl _⟩

private theorem coreSimS2_eq_of_bsp {brL1 brL2 brR1 brR2 : List BranchA}
    (hL : BranchesStarPerm brL1 brL2) (hR : BranchesStarPerm brR1 brR2)
    (s_pairs : Nat) (path_s2 : List CMove) :
    coreSimS2 brL1 brR1 s_pairs path_s2 = coreSimS2 brL2 brR2 s_pairs path_s2 := by
  unfold coreSimS2
  dsimp only
  rw [hL.1, hR.1, hL.map_deg_eq, hR.map_deg_eq]

private def mkPermBranch (B : BranchA) (stars' : List Nat)
    (hperm : ListPerm B.stars stars') : BranchA where
  p := B.p
  stars := stars'
  stars_ne := by
    intro hnil
    have hlen := hperm.length_eq
    rw [hnil] at hlen
    exact B.stars_ne (List.eq_nil_of_length_eq_zero hlen)
  stars_pos := fun s hs => B.stars_pos s ((hperm.mem_iff s).mpr hs)

private theorem getD_pair_0 :
    (pre : List Nat) → (a b : Nat) → (suf : List Nat) →
    (pre ++ a :: b :: suf).getD pre.length 0 = a
  | [], _, _, _ => rfl
  | _ :: pre, a, b, suf => getD_pair_0 pre a b suf

private theorem getD_pair_1 :
    (pre : List Nat) → (a b : Nat) → (suf : List Nat) →
    (pre ++ a :: b :: suf).getD (pre.length + 1) 0 = b
  | [], _, _, _ => rfl
  | _ :: pre, a, b, suf => getD_pair_1 pre a b suf

private theorem getD_pair_other :
    (pre : List Nat) → (a b : Nat) → (suf : List Nat) → (k : Nat) →
    k ≠ pre.length → k ≠ pre.length + 1 →
    (pre ++ a :: b :: suf).getD k 0 = (pre ++ b :: a :: suf).getD k 0
  | [], _, _, _, 0, h0, _ => absurd rfl h0
  | [], _, _, _, 1, _, h1 => absurd rfl h1
  | [], _, _, _, _ + 2, _, _ => rfl
  | _ :: _, _, _, _, 0, _, _ => rfl
  | _ :: pre, a, b, suf, k + 1, h0, h1 =>
      getD_pair_other pre a b suf k
        (fun he => h0 (by simp [he]))
        (fun he => h1 (by simp [he]))

private theorem two_extract_even_odd (stars : List Nat) (k0 : Nat)
    (hk0 : k0 + 1 < stars.length)
    {s0_ev s1_od : Nat}
    (hs0 : s0_ev ∈ stars) (hev0 : s0_ev % 2 = 0)
    (hs1 : s1_od ∈ stars) (hod1 : s1_od % 2 = 1) :
    ∃ (pre_s suf_s : List Nat) (a b : Nat),
      pre_s.length = k0 ∧ a % 2 = 0 ∧ b % 2 = 1 ∧
      ListPerm stars (pre_s ++ a :: b :: suf_s) ∧
      ListPerm stars (pre_s ++ b :: a :: suf_s) := by
  have hex1 := ListPerm.extract (fun s => s % 2 == 0) stars ⟨s0_ev, hs0, beq_iff_eq.mpr hev0⟩
  rcases hex1 with ⟨a, rest1, ha_b, hp1⟩
  have ha_ev : a % 2 = 0 := beq_iff_eq.mp ha_b
  have hs1_in1 : s1_od ∈ a :: rest1 := (hp1.mem_iff s1_od).mp hs1
  have hs1_ne_a : s1_od ≠ a := fun h => by omega
  have hs1_rest1 : s1_od ∈ rest1 := by
    rcases List.mem_cons.mp hs1_in1 with rfl | hr
    · exact absurd rfl hs1_ne_a
    · exact hr
  have hex2 := ListPerm.extract (fun s => s % 2 == 1) rest1 ⟨s1_od, hs1_rest1, beq_iff_eq.mpr hod1⟩
  rcases hex2 with ⟨b, rest2, hb_b, hp2⟩
  have hb_od : b % 2 = 1 := beq_iff_eq.mp hb_b
  have hlen_r2 : k0 ≤ rest2.length := by
    have l1 := hp1.length_eq
    have l2 := hp2.length_eq
    simp at l1 l2; omega
  let pre_s := rest2.take k0
  let suf_s := rest2.drop k0
  have hpre_len : pre_s.length = k0 := by
    dsimp [pre_s]; rw [List.length_take]; omega
  have happ : pre_s ++ suf_s = rest2 := List.take_append_drop k0 rest2
  have hp_ab0 : ListPerm stars (a :: b :: (pre_s ++ suf_s)) := by
    rw [happ]; exact hp1.trans (ListPerm.cons a hp2)
  have hp_ba0 : ListPerm stars (b :: a :: (pre_s ++ suf_s)) :=
    hp_ab0.trans (ListPerm.swap a b (pre_s ++ suf_s))
  exact ⟨pre_s, suf_s, a, b, hpre_len, ha_ev, hb_od,
    hp_ab0.trans (ListPerm.move2Past pre_s a b suf_s),
    hp_ba0.trans (ListPerm.move2Past pre_s b a suf_s)⟩

private theorem parOkSeq_flip_of_qbx_swap
    (qbx1 qbx2 : Nat → Nat) (a2 b2 g0 x a b : Nat) (ek : EntryKind)
    (ha2_pos : 1 ≤ a2) (ha2_g0 : a2 ≤ g0) (hg0_b2 : g0 ≤ b2 + 1)
    (hx_lo : a2 ≤ x) (hx_hi : x + 1 ≤ b2)
    (hx_side : x + 1 < g0 ∨ g0 ≤ x)
    (hx0 : qbx1 x = a ∧ qbx2 x = b)
    (hx1 : qbx1 (x + 1) = b ∧ qbx2 (x + 1) = a)
    (hother : ∀ z, z ≠ x → z ≠ x + 1 → qbx1 z = qbx2 z)
    (hopp : a % 2 ≠ b % 2) :
    parOkSeq ((List.range' a2 (g0 - a2)).map qbx1) ((revRange b2 (b2 + 1 - g0)).map qbx1) ek.cu ek.cv = true ∨
    parOkSeq ((List.range' a2 (g0 - a2)).map qbx2) ((revRange b2 (b2 + 1 - g0)).map qbx2) ek.cu ek.cv = true := by
  rcases hx_side with hlt | hge
  · have hqR_eq : (revRange b2 (b2 + 1 - g0)).map qbx1 = (revRange b2 (b2 + 1 - g0)).map qbx2 := by
      apply List.map_congr_left
      intro z hz
      have hzb := revRange_mem hz (by omega)
      exact hother z (by omega) (by omega)
    have hsplit : List.range' a2 (g0 - a2) =
        List.range' a2 (x - a2) ++ ([x, x + 1] ++ List.range' (x + 2) (g0 - (x + 2))) := by
      have hlen_eq : g0 - a2 = (x - a2) + (2 + (g0 - (x + 2))) := by omega
      rw [hlen_eq, range'_split_tc a2 (x - a2) (2 + (g0 - (x + 2)))]
      have ha_x : a2 + (x - a2) = x := by omega
      rw [ha_x, range'_split_tc x 2 (g0 - (x + 2))]
      rfl
    have hpre_eq : (List.range' a2 (x - a2)).map qbx1 = (List.range' a2 (x - a2)).map qbx2 := by
      apply List.map_congr_left
      intro z hz
      rw [List.mem_range'] at hz; simp only [Nat.one_mul] at hz
      obtain ⟨idx, hidx, rfl⟩ := hz
      exact hother (a2 + idx) (by omega) (by omega)
    have hsuf_eq : (List.range' (x + 2) (g0 - (x + 2))).map qbx1 =
        (List.range' (x + 2) (g0 - (x + 2))).map qbx2 := by
      apply List.map_congr_left
      intro z hz
      rw [List.mem_range'] at hz; simp only [Nat.one_mul] at hz
      obtain ⟨idx, hidx, rfl⟩ := hz
      exact hother (x + 2 + idx) (by omega) (by omega)
    let pre_q := (List.range' a2 (x - a2)).map qbx1
    let suf_q := (List.range' (x + 2) (g0 - (x + 2))).map qbx1
    let qR := (revRange b2 (b2 + 1 - g0)).map qbx1
    have hqL1 : (List.range' a2 (g0 - a2)).map qbx1 = pre_q ++ a :: b :: suf_q := by
      rw [hsplit, List.map_append, List.map_append]
      simp only [List.map_cons, List.map_nil, hx0.1, hx1.1]; rfl
    have hqL2 : (List.range' a2 (g0 - a2)).map qbx2 = pre_q ++ b :: a :: suf_q := by
      rw [hsplit, List.map_append, List.map_append, ← hpre_eq, ← hsuf_eq]
      simp only [List.map_cons, List.map_nil, hx0.2, hx1.2]; rfl
    rw [hqL1, hqL2, ← hqR_eq]
    have hflip := parOkSeq_swap_adjL pre_q suf_q qR a b ek.cu ek.cv hopp
    cases hb : parOkSeq (pre_q ++ b :: a :: suf_q) qR ek.cu ek.cv
    · rw [hb] at hflip; exact Or.inl hflip
    · exact Or.inr rfl
  · have hqL_eq : (List.range' a2 (g0 - a2)).map qbx1 = (List.range' a2 (g0 - a2)).map qbx2 := by
      apply List.map_congr_left
      intro z hz
      rw [List.mem_range'] at hz; simp only [Nat.one_mul] at hz
      obtain ⟨idx, hidx, rfl⟩ := hz
      exact hother (a2 + idx) (by omega) (by omega)
    have hsplit : revRange b2 (b2 + 1 - g0) =
        revRange b2 (b2 - (x + 1)) ++ ([x + 1, x] ++ revRange (x - 1) (x - g0)) := by
      have hlen_eq : b2 + 1 - g0 = (b2 - (x + 1)) + (2 + (x - g0)) := by omega
      rw [hlen_eq, revRange_split_tc (b2 - (x + 1)) b2 (2 + (x - g0)) (by omega)]
      have hb_x : b2 - (b2 - (x + 1)) = x + 1 := by omega
      rw [hb_x, revRange_split_tc 2 (x + 1) (x - g0) (by omega)]
      have hx2 : (x + 1) - 2 = x - 1 := by omega
      rw [hx2]
      have hpair : revRange (x + 1) 2 = [x + 1, x] := rfl
      rw [hpair]
    have hpre_eq : (revRange b2 (b2 - (x + 1))).map qbx1 = (revRange b2 (b2 - (x + 1))).map qbx2 := by
      apply List.map_congr_left
      intro z hz
      have hzb := revRange_mem hz (by omega)
      exact hother z (by omega) (by omega)
    have hsuf_eq : (revRange (x - 1) (x - g0)).map qbx1 = (revRange (x - 1) (x - g0)).map qbx2 := by
      apply List.map_congr_left
      intro z hz
      have hzb := revRange_mem hz (by omega)
      exact hother z (by omega) (by omega)
    let qL := (List.range' a2 (g0 - a2)).map qbx1
    let pre_q := (revRange b2 (b2 - (x + 1))).map qbx1
    let suf_q := (revRange (x - 1) (x - g0)).map qbx1
    have hqR1 : (revRange b2 (b2 + 1 - g0)).map qbx1 = pre_q ++ b :: a :: suf_q := by
      rw [hsplit, List.map_append, List.map_append]
      simp only [List.map_cons, List.map_nil, hx1.1, hx0.1]; rfl
    have hqR2 : (revRange b2 (b2 + 1 - g0)).map qbx2 = pre_q ++ a :: b :: suf_q := by
      rw [hsplit, List.map_append, List.map_append, ← hpre_eq, ← hsuf_eq]
      simp only [List.map_cons, List.map_nil, hx1.2, hx0.2]; rfl
    rw [hqR1, hqR2, ← hqL_eq]
    have hflip := parOkSeq_swap_adjR qL pre_q suf_q b a ek.cu ek.cv (fun h => hopp h.symm)
    cases hb : parOkSeq qL (pre_q ++ a :: b :: suf_q) ek.cu ek.cv
    · rw [hb] at hflip; exact Or.inl hflip
    · exact Or.inr rfl

private theorem twocursor_adj_swap_left {branches : List BranchA}
    (res : Stage2Result branches) (shL shR : List Nat) (s_pairs : Nat)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (i0 : Nat) (hi0 : i0 < res.brL.length)
    (hd3 : 3 ≤ (res.brL[i0]'hi0).stars.length)
    {s0_ev s1_od : Nat}
    (hs0 : s0_ev ∈ (res.brL[i0]'hi0).stars) (hev0 : s0_ev % 2 = 0)
    (hs1 : s1_od ∈ (res.brL[i0]'hi0).stars) (hod1 : s1_od % 2 = 1) :
    ∃ brL' : List BranchA,
      BranchesStarPerm res.brL brL' ∧
      parOkSeq (coreQL brL' res.brR shL shR s_pairs res.path)
               (coreQR brL' res.brR shL shR s_pairs res.path)
               res.ek.cu res.ek.cv = true := by
  obtain ⟨hg0_lo, hg0_hi, hb2_eq, _h4, _h5, _h6, _h7, hcnt_L, _h9, _h10,
    hbag_par_in, _h12, _h13, _h14, _h15, _h16, _h17, _h18, _h19, _h20⟩ :=
    twocursor_s2_buckets res.brL res.brR shL shR s_pairs res.v_start res.u_f res.v_f
      res.ek res.zL res.zR res.path hshL_len hshR_len res.shape res.walk_ok
      res.zL_zero res.zR_zero res.cu_eq res.cv_eq
  clear _h4 _h5 _h6 _h7 _h9 _h10 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20
  let nL_d := res.brL.length
  let nR_d := res.brR.length
  let M := (res.brL.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum
  let m := (nL_d + s_pairs) + M + (nR_d + s_pairs)
  let a2 := nL_d + 1
  let b2 := m - nR_d
  let a2_bag := a2 + s_pairs
  let s_s2 := coreSimS2 res.brL res.brR s_pairs res.path
  let g0 := s_s2.A
  change a2_bag ≤ g0 at hg0_lo
  change g0 ≤ a2_bag + M at hg0_hi
  change b2 + 1 = a2_bag + M + s_pairs at hb2_eq
  change ∀ z, a2_bag ≤ z → z < a2_bag + M →
    s_s2.par z ∈ List.range' 1 nL_d ++ revRange m nR_d at hbag_par_in
  obtain ⟨pre, suf, pat, u1, v1, qL1_w, qR1_w, hpath_eq, hpatL, hpre, hu1_raw⟩ :=
    res.consecL i0 hi0 hd3
  simp only [↓reduceIte] at hu1_raw
  have hwalk := res.walk_ok
  rw [hpath_eq, List.append_assoc, simWalk_append, hpre] at hwalk
  let s0 := (PartialGPT.initStarBag (nL_d + s_pairs) (nR_d + s_pairs) M).toSimPar
  have hs0_hR : s0.hR = (m : Int) - res.v_start := by
    dsimp [s0, PartialGPT.toSimPar, PartialGPT.initStarBag, m, nL_d, nR_d]
    rcases res.shape with ⟨h, hv⟩ | ⟨h, hv⟩ <;> omega
  have hz0 : res.zL.sum + res.zR.sum = 0 := by
    rw [allZeroList_sum_zero res.zL_zero, allZeroList_sum_zero res.zR_zero]
  have hconsec := simParWalk_consec_pair s0 1 m pre suf pat hpre hwalk rfl hz0
    (by omega) (by dsimp [m, nR_d]; rw [List.length_map]; omega) rfl hs0_hR
  dsimp only at hconsec
  rw [← hpath_eq, hpatL, hu1_raw.2] at hconsec
  simp only [↓reduceIte] at hconsec
  obtain ⟨x, hx_lo, hx_hi, hpar_x, hpar_x1, hx_side⟩ := hconsec
  have hs0_A : s0.A = a2_bag := by
    dsimp [s0, PartialGPT.toSimPar, PartialGPT.initStarBag, a2_bag, a2]; omega
  have hs0_rem : s0.rem = M := rfl
  rw [hs0_A] at hx_lo hx_hi
  rw [hs0_rem] at hx_hi
  change s_s2.par x = 1 + i0 at hpar_x
  change s_s2.par (x + 1) = 1 + i0 at hpar_x1
  change x + 1 < g0 ∨ g0 ≤ x at hx_side
  obtain ⟨k0, hk0_cs, hcs_k0, hcs_k1⟩ :=
    filter_range_consec_adj a2_bag M x (fun z => s_s2.par z == 1 + i0)
      hx_lo hx_hi (beq_iff_eq.mpr hpar_x) (beq_iff_eq.mpr hpar_x1)
  let cs := childrenIn s_s2.par a2_bag M (1 + i0)
  change k0 + 1 < cs.length at hk0_cs
  change cs.getD k0 0 = x at hcs_k0
  change cs.getD (k0 + 1) 0 = x + 1 at hcs_k1
  have hk0_0 : k0 < cs.length := by omega
  have hcs_len : cs.length = (res.brL[i0]'hi0).stars.length := hcnt_L i0 hi0
  obtain ⟨pre_s, suf_s, a, b, hpre_len, ha_ev, hb_od, hp_s1, hp_s2⟩ :=
    two_extract_even_odd (res.brL[i0]'hi0).stars k0 (by omega) hs0 hev0 hs1 hod1
  let B1 := mkPermBranch (res.brL[i0]'hi0) (pre_s ++ a :: b :: suf_s) hp_s1
  let B2 := mkPermBranch (res.brL[i0]'hi0) (pre_s ++ b :: a :: suf_s) hp_s2
  let brL1 := replaceAtB res.brL i0 B1
  let brL2 := replaceAtB res.brL i0 B2
  have hbsp1 : BranchesStarPerm res.brL brL1 := replaceAtB_bsp res.brL i0 hi0 B1 ⟨rfl, hp_s1⟩
  have hbsp2 : BranchesStarPerm res.brL brL2 := replaceAtB_bsp res.brL i0 hi0 B2 ⟨rfl, hp_s2⟩
  have hs_eq1 : coreSimS2 brL1 res.brR s_pairs res.path = s_s2 :=
    (coreSimS2_eq_of_bsp hbsp1 (BranchesStarPerm.refl _) s_pairs res.path).symm
  have hs_eq2 : coreSimS2 brL2 res.brR s_pairs res.path = s_s2 :=
    (coreSimS2_eq_of_bsp hbsp2 (BranchesStarPerm.refl _) s_pairs res.path).symm
  let qbx1 := coreQbx brL1 res.brR shL shR s_pairs res.path
  let qbx2 := coreQbx brL2 res.brR shL shR s_pairs res.path
  have hidx_x : indexOfNat x cs = k0 := by
    have hx_get : cs[k0]'hk0_0 = x := (getD_eq_getElem_gen cs k0 0 hk0_0).symm.trans hcs_k0
    rw [← hx_get]; exact indexOfNat_getElem (childrenIn_nodup _ _ _ _) k0 hk0_0
  have hidx_x1 : indexOfNat (x + 1) cs = k0 + 1 := by
    have hx1_get : cs[k0 + 1]'hk0_cs = x + 1 :=
      (getD_eq_getElem_gen cs (k0 + 1) 0 hk0_cs).symm.trans hcs_k1
    rw [← hx1_get]; exact indexOfNat_getElem (childrenIn_nodup _ _ _ _) (k0 + 1) hk0_cs
  have hM1 : (brL1.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum = M := by
    rw [← hbsp1.map_deg_eq]
  have hM2 : (brL2.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum = M := by
    rw [← hbsp2.map_deg_eq]
  have hlen1 : brL1.length = nL_d := replaceAtB_length res.brL i0 B1
  have hlen2 : brL2.length = nL_d := replaceAtB_length res.brL i0 B2
  have hx0_val : qbx1 x = a ∧ qbx2 x = b := by
    have h1 : qbx1 x = a := by
      dsimp [qbx1, coreQbx]
      rw [hlen1, hM1, hs_eq1]
      change (if x < a2_bag then _ else if a2_bag + M ≤ x then _ else _) = a
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x, ite_true_tc2 (by omega)]
      have hsub : 1 + i0 - 1 = i0 := by omega
      have hi0_1 : i0 < brL1.length := by rw [hlen1]; exact hi0
      rw [hsub, List.getElem?_eq_getElem hi0_1]
      dsimp only
      rw [replaceAtB_getElem_eq res.brL i0 B1 hi0]
      change (pre_s ++ a :: b :: suf_s).getD (indexOfNat x cs) 0 = a
      rw [hidx_x, ← hpre_len, getD_pair_0]
    have h2 : qbx2 x = b := by
      dsimp [qbx2, coreQbx]
      rw [hlen2, hM2, hs_eq2]
      change (if x < a2_bag then _ else if a2_bag + M ≤ x then _ else _) = b
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x, ite_true_tc2 (by omega)]
      have hsub : 1 + i0 - 1 = i0 := by omega
      have hi0_2 : i0 < brL2.length := by rw [hlen2]; exact hi0
      rw [hsub, List.getElem?_eq_getElem hi0_2]
      dsimp only
      rw [replaceAtB_getElem_eq res.brL i0 B2 hi0]
      change (pre_s ++ b :: a :: suf_s).getD (indexOfNat x cs) 0 = b
      rw [hidx_x, ← hpre_len, getD_pair_0]
    exact ⟨h1, h2⟩
  have hx1_val : qbx1 (x + 1) = b ∧ qbx2 (x + 1) = a := by
    have h1 : qbx1 (x + 1) = b := by
      dsimp [qbx1, coreQbx]
      rw [hlen1, hM1, hs_eq1]
      change (if x + 1 < a2_bag then _ else if a2_bag + M ≤ x + 1 then _ else _) = b
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x1, ite_true_tc2 (by omega)]
      have hsub : 1 + i0 - 1 = i0 := by omega
      have hi0_1 : i0 < brL1.length := by rw [hlen1]; exact hi0
      rw [hsub, List.getElem?_eq_getElem hi0_1]
      dsimp only
      rw [replaceAtB_getElem_eq res.brL i0 B1 hi0]
      change (pre_s ++ a :: b :: suf_s).getD (indexOfNat (x + 1) cs) 0 = b
      rw [hidx_x1, ← hpre_len, getD_pair_1]
    have h2 : qbx2 (x + 1) = a := by
      dsimp [qbx2, coreQbx]
      rw [hlen2, hM2, hs_eq2]
      change (if x + 1 < a2_bag then _ else if a2_bag + M ≤ x + 1 then _ else _) = a
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x1, ite_true_tc2 (by omega)]
      have hsub : 1 + i0 - 1 = i0 := by omega
      have hi0_2 : i0 < brL2.length := by rw [hlen2]; exact hi0
      rw [hsub, List.getElem?_eq_getElem hi0_2]
      dsimp only
      rw [replaceAtB_getElem_eq res.brL i0 B2 hi0]
      change (pre_s ++ b :: a :: suf_s).getD (indexOfNat (x + 1) cs) 0 = a
      rw [hidx_x1, ← hpre_len, getD_pair_1]
    exact ⟨h1, h2⟩
  have hother : ∀ z, z ≠ x → z ≠ x + 1 → qbx1 z = qbx2 z := by
    intro z hzx hzx1
    dsimp [qbx1, qbx2, coreQbx]
    rw [hlen1, hlen2, hM1, hM2, hs_eq1, hs_eq2]
    change (if z < a2_bag then shL.getD (z - a2) 0 else if a2_bag + M ≤ z then shR.getD (b2 - z) 0 else _) =
           (if z < a2_bag then shL.getD (z - a2) 0 else if a2_bag + M ≤ z then shR.getD (b2 - z) 0 else _)
    by_cases hlt1 : z < a2_bag
    · rw [ite_true_tc2 hlt1, ite_true_tc2 hlt1]
    · rw [ite_false_tc2 hlt1, ite_false_tc2 hlt1]
      by_cases hge2 : a2_bag + M ≤ z
      · rw [ite_true_tc2 hge2, ite_true_tc2 hge2]
      · rw [ite_false_tc2 hge2, ite_false_tc2 hge2]
        by_cases hleL : s_s2.par z ≤ nL_d
        · rw [ite_true_tc2 hleL, ite_true_tc2 hleL]
          have hpar_pos : 1 ≤ s_s2.par z := by
            rcases List.mem_append.mp (hbag_par_in z (by omega) (by omega)) with hL | hR
            · rw [List.mem_range'] at hL; simp only [Nat.one_mul] at hL
              obtain ⟨idx, _, _⟩ := hL; omega
            · have hzb := revRange_mem hR (by omega)
              exfalso; omega
          have hi_lt : s_s2.par z - 1 < nL_d := by omega
          have hi_1 : s_s2.par z - 1 < brL1.length := by rw [hlen1]; exact hi_lt
          have hi_2 : s_s2.par z - 1 < brL2.length := by rw [hlen2]; exact hi_lt
          rw [List.getElem?_eq_getElem hi_1, List.getElem?_eq_getElem hi_2]
          dsimp only
          by_cases heq_i : s_s2.par z - 1 = i0
          · have hpar_eq : s_s2.par z = 1 + i0 := by omega
            have hz_in_cs : z ∈ cs :=
              List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨z - a2_bag, by omega, by simp only [Nat.one_mul]; omega⟩,
                beq_iff_eq.mpr hpar_eq⟩
            obtain ⟨kz, hkz, hzk_eq⟩ := List.getElem_of_mem hz_in_cs
            have hidx_z : indexOfNat z cs = kz := by
              rw [← hzk_eq]; exact indexOfNat_getElem (childrenIn_nodup _ _ _ _) kz hkz
            have hkne0 : kz ≠ k0 := by
              intro hk0_eq; subst hk0_eq
              have : z = x := hzk_eq.symm.trans ((getD_eq_getElem_gen cs kz 0 hkz).symm.trans hcs_k0)
              exact hzx this
            have hkne1 : kz ≠ k0 + 1 := by
              intro hk1_eq; subst hk1_eq
              have : z = x + 1 := hzk_eq.symm.trans ((getD_eq_getElem_gen cs _ 0 hkz).symm.trans hcs_k1)
              exact hzx1 this
            have h1_b : brL1[s_s2.par z - 1]'hi_1 = B1 := by
              have : brL1[s_s2.par z - 1]'hi_1 = brL1[i0]'(by rw [hlen1]; exact hi0) := by congr 1
              rw [this, replaceAtB_getElem_eq res.brL i0 B1 hi0]
            have h2_b : brL2[s_s2.par z - 1]'hi_2 = B2 := by
              have : brL2[s_s2.par z - 1]'hi_2 = brL2[i0]'(by rw [hlen2]; exact hi0) := by congr 1
              rw [this, replaceAtB_getElem_eq res.brL i0 B2 hi0]
            rw [h1_b, h2_b, hpar_eq]
            change (pre_s ++ a :: b :: suf_s).getD (indexOfNat z cs) 0 =
                   (pre_s ++ b :: a :: suf_s).getD (indexOfNat z cs) 0
            rw [hidx_z]
            exact getD_pair_other pre_s a b suf_s kz (by omega) (by omega)
          · rw [replaceAtB_getElem_ne res.brL i0 (s_s2.par z - 1) B1 hi_lt heq_i,
                replaceAtB_getElem_ne res.brL i0 (s_s2.par z - 1) B2 hi_lt heq_i]
        · rw [ite_false_tc2 hleL, ite_false_tc2 hleL]
  have hqL1_eq : coreQL brL1 res.brR shL shR s_pairs res.path = (List.range' a2 (g0 - a2)).map qbx1 := by
    unfold coreQL; dsimp only; rw [hlen1, hs_eq1]
  have hqL2_eq : coreQL brL2 res.brR shL shR s_pairs res.path = (List.range' a2 (g0 - a2)).map qbx2 := by
    unfold coreQL; dsimp only; rw [hlen2, hs_eq2]
  have hqR1_eq : coreQR brL1 res.brR shL shR s_pairs res.path = (revRange b2 (b2 + 1 - g0)).map qbx1 := by
    unfold coreQR; dsimp only; rw [hlen1, hM1, hs_eq1]
  have hqR2_eq : coreQR brL2 res.brR shL shR s_pairs res.path = (revRange b2 (b2 + 1 - g0)).map qbx2 := by
    unfold coreQR; dsimp only; rw [hlen2, hM2, hs_eq2]
  have hor := parOkSeq_flip_of_qbx_swap qbx1 qbx2 a2 b2 g0 x a b res.ek
    (by dsimp [a2]; omega) (by omega) (by omega) (by omega) (by omega)
    hx_side hx0_val hx1_val hother (by omega)
  rcases hor with h1 | h2
  · exact ⟨brL1, hbsp1, by rw [hqL1_eq, hqR1_eq]; exact h1⟩
  · exact ⟨brL2, hbsp2, by rw [hqL2_eq, hqR2_eq]; exact h2⟩

private theorem le_sum_of_mem_tc : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum
  | _, [], h => by cases h
  | _, _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · simp
      · have ih := le_sum_of_mem_tc htail
        simp; omega

private theorem twocursor_adj_swap_right {branches : List BranchA}
    (res : Stage2Result branches) (shL shR : List Nat) (s_pairs : Nat)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (j0 : Nat) (hj0 : j0 < res.brR.length)
    (hd3 : 3 ≤ (res.brR[j0]'hj0).stars.length)
    {s0_ev s1_od : Nat}
    (hs0 : s0_ev ∈ (res.brR[j0]'hj0).stars) (hev0 : s0_ev % 2 = 0)
    (hs1 : s1_od ∈ (res.brR[j0]'hj0).stars) (hod1 : s1_od % 2 = 1) :
    ∃ brR' : List BranchA,
      BranchesStarPerm res.brR brR' ∧
      parOkSeq (coreQL res.brL brR' shL shR s_pairs res.path)
               (coreQR res.brL brR' shL shR s_pairs res.path)
               res.ek.cu res.ek.cv = true := by
  obtain ⟨hg0_lo, hg0_hi, hb2_eq, _h4, _h5, _h6, _h7, _h8, hcnt_R, _h10,
    hbag_par_in, _h12, _h13, _h14, _h15, _h16, _h17, _h18, _h19, _h20⟩ :=
    twocursor_s2_buckets res.brL res.brR shL shR s_pairs res.v_start res.u_f res.v_f
      res.ek res.zL res.zR res.path hshL_len hshR_len res.shape res.walk_ok
      res.zL_zero res.zR_zero res.cu_eq res.cv_eq
  clear _h4 _h5 _h6 _h7 _h8 _h10 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20
  let nL_d := res.brL.length
  let nR_d := res.brR.length
  let M := (res.brL.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum
  let m := (nL_d + s_pairs) + M + (nR_d + s_pairs)
  let a2 := nL_d + 1
  let b2 := m - nR_d
  let a2_bag := a2 + s_pairs
  let s_s2 := coreSimS2 res.brL res.brR s_pairs res.path
  let g0 := s_s2.A
  change a2_bag ≤ g0 at hg0_lo
  change g0 ≤ a2_bag + M at hg0_hi
  change b2 + 1 = a2_bag + M + s_pairs at hb2_eq
  change ∀ z, a2_bag ≤ z → z < a2_bag + M →
    s_s2.par z ∈ List.range' 1 nL_d ++ revRange m nR_d at hbag_par_in
  obtain ⟨pre, suf, pat, u1, v1, qL1_w, qR1_w, hpath_eq, hpatR, hpre, hv1_raw⟩ :=
    res.consecR j0 hj0 hd3
  simp only [Bool.false_eq_true, ↓reduceIte] at hv1_raw
  have hwalk := res.walk_ok
  rw [hpath_eq, List.append_assoc, simWalk_append, hpre] at hwalk
  let s0 := (PartialGPT.initStarBag (nL_d + s_pairs) (nR_d + s_pairs) M).toSimPar
  have hs0_hR : s0.hR = (m : Int) - res.v_start := by
    dsimp [s0, PartialGPT.toSimPar, PartialGPT.initStarBag, m, nL_d, nR_d]
    rcases res.shape with ⟨h, hv⟩ | ⟨h, hv⟩ <;> omega
  have hz0 : res.zL.sum + res.zR.sum = 0 := by
    rw [allZeroList_sum_zero res.zL_zero, allZeroList_sum_zero res.zR_zero]
  have hconsec := simParWalk_consec_pair s0 1 m pre suf pat hpre hwalk rfl hz0
    (by omega) (by dsimp [m, nR_d]; rw [List.length_map]; omega) rfl hs0_hR
  dsimp only at hconsec
  rw [← hpath_eq, hpatR, hv1_raw.2] at hconsec
  simp only [Bool.false_eq_true, ↓reduceIte] at hconsec
  obtain ⟨x, hx_lo, hx_hi, hpar_x, hpar_x1, hx_side⟩ := hconsec
  have hs0_A : s0.A = a2_bag := by
    dsimp [s0, PartialGPT.toSimPar, PartialGPT.initStarBag, a2_bag, a2]; omega
  have hs0_rem : s0.rem = M := rfl
  rw [hs0_A] at hx_lo hx_hi
  rw [hs0_rem] at hx_hi
  change s_s2.par x = m - j0 at hpar_x
  change s_s2.par (x + 1) = m - j0 at hpar_x1
  change x + 1 < g0 ∨ g0 ≤ x at hx_side
  obtain ⟨k0, hk0_cs, hcs_k0, hcs_k1⟩ :=
    filter_range_consec_adj a2_bag M x (fun z => s_s2.par z == m - j0)
      hx_lo hx_hi (beq_iff_eq.mpr hpar_x) (beq_iff_eq.mpr hpar_x1)
  let cs := childrenIn s_s2.par a2_bag M (m - j0)
  change k0 + 1 < cs.length at hk0_cs
  change cs.getD k0 0 = x at hcs_k0
  change cs.getD (k0 + 1) 0 = x + 1 at hcs_k1
  have hk0_0 : k0 < cs.length := by omega
  have hcs_len : cs.length = (res.brR[j0]'hj0).stars.length := hcnt_R j0 hj0
  obtain ⟨pre_s, suf_s, a, b, hpre_len, ha_ev, hb_od, hp_s1, hp_s2⟩ :=
    two_extract_even_odd (res.brR[j0]'hj0).stars k0 (by omega) hs0 hev0 hs1 hod1
  let B1 := mkPermBranch (res.brR[j0]'hj0) (pre_s ++ a :: b :: suf_s) hp_s1
  let B2 := mkPermBranch (res.brR[j0]'hj0) (pre_s ++ b :: a :: suf_s) hp_s2
  let brR1 := replaceAtB res.brR j0 B1
  let brR2 := replaceAtB res.brR j0 B2
  have hbsp1 : BranchesStarPerm res.brR brR1 := replaceAtB_bsp res.brR j0 hj0 B1 ⟨rfl, hp_s1⟩
  have hbsp2 : BranchesStarPerm res.brR brR2 := replaceAtB_bsp res.brR j0 hj0 B2 ⟨rfl, hp_s2⟩
  have hs_eq1 : coreSimS2 res.brL brR1 s_pairs res.path = s_s2 :=
    (coreSimS2_eq_of_bsp (BranchesStarPerm.refl _) hbsp1 s_pairs res.path).symm
  have hs_eq2 : coreSimS2 res.brL brR2 s_pairs res.path = s_s2 :=
    (coreSimS2_eq_of_bsp (BranchesStarPerm.refl _) hbsp2 s_pairs res.path).symm
  let qbx1 := coreQbx res.brL brR1 shL shR s_pairs res.path
  let qbx2 := coreQbx res.brL brR2 shL shR s_pairs res.path
  have hidx_x : indexOfNat x cs = k0 := by
    have hx_get : cs[k0]'hk0_0 = x := (getD_eq_getElem_gen cs k0 0 hk0_0).symm.trans hcs_k0
    rw [← hx_get]; exact indexOfNat_getElem (childrenIn_nodup _ _ _ _) k0 hk0_0
  have hidx_x1 : indexOfNat (x + 1) cs = k0 + 1 := by
    have hx1_get : cs[k0 + 1]'hk0_cs = x + 1 :=
      (getD_eq_getElem_gen cs (k0 + 1) 0 hk0_cs).symm.trans hcs_k1
    rw [← hx1_get]; exact indexOfNat_getElem (childrenIn_nodup _ _ _ _) (k0 + 1) hk0_cs
  have hM1 : (res.brL.map (·.stars.length)).sum + (brR1.map (·.stars.length)).sum = M := by
    rw [← hbsp1.map_deg_eq]
  have hM2 : (res.brL.map (·.stars.length)).sum + (brR2.map (·.stars.length)).sum = M := by
    rw [← hbsp2.map_deg_eq]
  have hlen1 : brR1.length = nR_d := replaceAtB_length res.brR j0 B1
  have hlen2 : brR2.length = nR_d := replaceAtB_length res.brR j0 B2
  have hM_ge3 : 3 ≤ M := by
    have hleR : (res.brR[j0]'hj0).stars.length ≤ (res.brR.map (·.stars.length)).sum :=
      le_sum_of_mem_tc (List.mem_map.mpr ⟨res.brR[j0]'hj0, List.getElem_mem hj0, rfl⟩)
    dsimp [M]; omega
  have hx0_val : qbx1 x = a ∧ qbx2 x = b := by
    have h1 : qbx1 x = a := by
      dsimp [qbx1, coreQbx]
      rw [hlen1, hM1, hs_eq1]
      change (if x < a2_bag then _ else if a2_bag + M ≤ x then _ else _) = a
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x, ite_false_tc2 (by dsimp [m]; omega)]
      have hsub : m - (m - j0) = j0 := by dsimp [m]; omega
      have hj0_1 : j0 < brR1.length := by rw [hlen1]; exact hj0
      rw [hsub, List.getElem?_eq_getElem hj0_1]
      dsimp only
      rw [replaceAtB_getElem_eq res.brR j0 B1 hj0]
      change (pre_s ++ a :: b :: suf_s).getD (indexOfNat x cs) 0 = a
      rw [hidx_x, ← hpre_len, getD_pair_0]
    have h2 : qbx2 x = b := by
      dsimp [qbx2, coreQbx]
      rw [hlen2, hM2, hs_eq2]
      change (if x < a2_bag then _ else if a2_bag + M ≤ x then _ else _) = b
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x, ite_false_tc2 (by dsimp [m]; omega)]
      have hsub : m - (m - j0) = j0 := by dsimp [m]; omega
      have hj0_2 : j0 < brR2.length := by rw [hlen2]; exact hj0
      rw [hsub, List.getElem?_eq_getElem hj0_2]
      dsimp only
      rw [replaceAtB_getElem_eq res.brR j0 B2 hj0]
      change (pre_s ++ b :: a :: suf_s).getD (indexOfNat x cs) 0 = b
      rw [hidx_x, ← hpre_len, getD_pair_0]
    exact ⟨h1, h2⟩
  have hx1_val : qbx1 (x + 1) = b ∧ qbx2 (x + 1) = a := by
    have h1 : qbx1 (x + 1) = b := by
      dsimp [qbx1, coreQbx]
      rw [hlen1, hM1, hs_eq1]
      change (if x + 1 < a2_bag then _ else if a2_bag + M ≤ x + 1 then _ else _) = b
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x1, ite_false_tc2 (by dsimp [m]; omega)]
      have hsub : m - (m - j0) = j0 := by dsimp [m]; omega
      have hj0_1 : j0 < brR1.length := by rw [hlen1]; exact hj0
      rw [hsub, List.getElem?_eq_getElem hj0_1]
      dsimp only
      rw [replaceAtB_getElem_eq res.brR j0 B1 hj0]
      change (pre_s ++ a :: b :: suf_s).getD (indexOfNat (x + 1) cs) 0 = b
      rw [hidx_x1, ← hpre_len, getD_pair_1]
    have h2 : qbx2 (x + 1) = a := by
      dsimp [qbx2, coreQbx]
      rw [hlen2, hM2, hs_eq2]
      change (if x + 1 < a2_bag then _ else if a2_bag + M ≤ x + 1 then _ else _) = a
      rw [ite_false_tc2 (by omega), ite_false_tc2 (by omega)]
      rw [hpar_x1, ite_false_tc2 (by dsimp [m]; omega)]
      have hsub : m - (m - j0) = j0 := by dsimp [m]; omega
      have hj0_2 : j0 < brR2.length := by rw [hlen2]; exact hj0
      rw [hsub, List.getElem?_eq_getElem hj0_2]
      dsimp only
      rw [replaceAtB_getElem_eq res.brR j0 B2 hj0]
      change (pre_s ++ b :: a :: suf_s).getD (indexOfNat (x + 1) cs) 0 = a
      rw [hidx_x1, ← hpre_len, getD_pair_1]
    exact ⟨h1, h2⟩
  have hother : ∀ z, z ≠ x → z ≠ x + 1 → qbx1 z = qbx2 z := by
    intro z hzx hzx1
    dsimp [qbx1, qbx2, coreQbx]
    rw [hlen1, hlen2, hM1, hM2, hs_eq1, hs_eq2]
    change (if z < a2_bag then shL.getD (z - a2) 0 else if a2_bag + M ≤ z then shR.getD (b2 - z) 0 else _) =
           (if z < a2_bag then shL.getD (z - a2) 0 else if a2_bag + M ≤ z then shR.getD (b2 - z) 0 else _)
    by_cases hlt1 : z < a2_bag
    · rw [ite_true_tc2 hlt1, ite_true_tc2 hlt1]
    · rw [ite_false_tc2 hlt1, ite_false_tc2 hlt1]
      by_cases hge2 : a2_bag + M ≤ z
      · rw [ite_true_tc2 hge2, ite_true_tc2 hge2]
      · rw [ite_false_tc2 hge2, ite_false_tc2 hge2]
        by_cases hleL : s_s2.par z ≤ nL_d
        · rw [ite_true_tc2 hleL, ite_true_tc2 hleL]
        · rw [ite_false_tc2 hleL, ite_false_tc2 hleL]
          have hpar_rng : m + 1 - nR_d ≤ s_s2.par z ∧ s_s2.par z ≤ m := by
            rcases List.mem_append.mp (hbag_par_in z (by omega) (by omega)) with hL | hR
            · rw [List.mem_range'] at hL; simp only [Nat.one_mul] at hL
              obtain ⟨idx, hidx, _⟩ := hL; exfalso; omega
            · exact revRange_mem hR (by omega)
          have hj_lt : m - s_s2.par z < nR_d := by omega
          have hj_1 : m - s_s2.par z < brR1.length := by rw [hlen1]; exact hj_lt
          have hj_2 : m - s_s2.par z < brR2.length := by rw [hlen2]; exact hj_lt
          rw [List.getElem?_eq_getElem hj_1, List.getElem?_eq_getElem hj_2]
          dsimp only
          by_cases heq_j : m - s_s2.par z = j0
          · have hpar_eq : s_s2.par z = m - j0 := by omega
            have hz_in_cs : z ∈ cs :=
              List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨z - a2_bag, by omega, by simp only [Nat.one_mul]; omega⟩,
                beq_iff_eq.mpr hpar_eq⟩
            obtain ⟨kz, hkz, hzk_eq⟩ := List.getElem_of_mem hz_in_cs
            have hidx_z : indexOfNat z cs = kz := by
              rw [← hzk_eq]; exact indexOfNat_getElem (childrenIn_nodup _ _ _ _) kz hkz
            have hkne0 : kz ≠ k0 := by
              intro hk0_eq; subst hk0_eq
              have : z = x := hzk_eq.symm.trans ((getD_eq_getElem_gen cs kz 0 hkz).symm.trans hcs_k0)
              exact hzx this
            have hkne1 : kz ≠ k0 + 1 := by
              intro hk1_eq; subst hk1_eq
              have : z = x + 1 := hzk_eq.symm.trans ((getD_eq_getElem_gen cs _ 0 hkz).symm.trans hcs_k1)
              exact hzx1 this
            have h1_b : brR1[m - s_s2.par z]'hj_1 = B1 := by
              have : brR1[m - s_s2.par z]'hj_1 = brR1[j0]'(by rw [hlen1]; exact hj0) := by congr 1
              rw [this, replaceAtB_getElem_eq res.brR j0 B1 hj0]
            have h2_b : brR2[m - s_s2.par z]'hj_2 = B2 := by
              have : brR2[m - s_s2.par z]'hj_2 = brR2[j0]'(by rw [hlen2]; exact hj0) := by congr 1
              rw [this, replaceAtB_getElem_eq res.brR j0 B2 hj0]
            rw [h1_b, h2_b, hpar_eq]
            change (pre_s ++ a :: b :: suf_s).getD (indexOfNat z cs) 0 =
                   (pre_s ++ b :: a :: suf_s).getD (indexOfNat z cs) 0
            rw [hidx_z]
            exact getD_pair_other pre_s a b suf_s kz (by omega) (by omega)
          · rw [replaceAtB_getElem_ne res.brR j0 (m - s_s2.par z) B1 hj_lt heq_j,
                replaceAtB_getElem_ne res.brR j0 (m - s_s2.par z) B2 hj_lt heq_j]
  have hqL1_eq : coreQL res.brL brR1 shL shR s_pairs res.path = (List.range' a2 (g0 - a2)).map qbx1 := by
    unfold coreQL; dsimp only; rw [hs_eq1]
  have hqL2_eq : coreQL res.brL brR2 shL shR s_pairs res.path = (List.range' a2 (g0 - a2)).map qbx2 := by
    unfold coreQL; dsimp only; rw [hs_eq2]
  have hqR1_eq : coreQR res.brL brR1 shL shR s_pairs res.path = (revRange b2 (b2 + 1 - g0)).map qbx1 := by
    unfold coreQR; dsimp only; rw [hlen1, hM1, hs_eq1]
  have hqR2_eq : coreQR res.brL brR2 shL shR s_pairs res.path = (revRange b2 (b2 + 1 - g0)).map qbx2 := by
    unfold coreQR; dsimp only; rw [hlen2, hM2, hs_eq2]
  have hor := parOkSeq_flip_of_qbx_swap qbx1 qbx2 a2 b2 g0 x a b res.ek
    (by dsimp [a2]; omega) (by omega) (by omega) (by omega) (by omega)
    hx_side hx0_val hx1_val hother (by omega)
  rcases hor with h1 | h2
  · exact ⟨brR1, hbsp1, by rw [hqL1_eq, hqR1_eq]; exact h1⟩
  · exact ⟨brR2, hbsp2, by rw [hqL2_eq, hqR2_eq]; exact h2⟩

/-- **Adjacent-Sibling Parity-Flip Lemma (`twocursor_adj_swap_exists`)**:
    Whenever `branches` contains at least one mixed-parity arm `B_mix` of degree `d_B ≥ 3`
    (`∃ even s0 ∈ B_mix.stars ∧ ∃ odd s1 ∈ B_mix.stars`), any `Stage2Result branches` admits a
    branch-star permutation `(brL', brR')` satisfying `parOkSeq = true`! -/
theorem twocursor_adj_swap_exists {branches : List BranchA}
    (res : Stage2Result branches) (shL shR : List Nat) (s_pairs : Nat)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hmix : ∃ B ∈ branches, 3 ≤ B.stars.length ∧
      (∃ s0 ∈ B.stars, s0 % 2 = 0) ∧ (∃ s1 ∈ B.stars, s1 % 2 = 1)) :
    ∃ brL' brR' : List BranchA,
      BranchesStarPerm res.brL brL' ∧
      BranchesStarPerm res.brR brR' ∧
      parOkSeq (coreQL brL' brR' shL shR s_pairs res.path)
               (coreQR brL' brR' shL shR s_pairs res.path)
               res.ek.cu res.ek.cv = true := by
  obtain ⟨B_mix, hB_mem, hd3, ⟨s0, hs0, hev0⟩, ⟨s1, hs1, hod1⟩⟩ := hmix
  have hB_in : B_mix ∈ res.brL ++ res.brR := (res.perm.mem_iff B_mix).mp hB_mem
  rcases List.mem_append.mp hB_in with hBL | hBR
  · obtain ⟨i0, hi0, hBi0⟩ := List.getElem_of_mem hBL
    obtain ⟨brL', hbspL, hpar⟩ :=
      twocursor_adj_swap_left res shL shR s_pairs hshL_len hshR_len i0 hi0
        (by rw [hBi0]; exact hd3) (by rw [hBi0]; exact hs0) hev0 (by rw [hBi0]; exact hs1) hod1
    exact ⟨brL', res.brR, hbspL, BranchesStarPerm.refl _, hpar⟩
  · obtain ⟨j0, hj0, hBj0⟩ := List.getElem_of_mem hBR
    obtain ⟨brR', hbspR, hpar⟩ :=
      twocursor_adj_swap_right res shL shR s_pairs hshL_len hshR_len j0 hj0
        (by rw [hBj0]; exact hd3) (by rw [hBj0]; exact hs0) hev0 (by rw [hBj0]; exact hs1) hod1
    exact ⟨res.brL, brR', BranchesStarPerm.refl _, hbspR, hpar⟩

private theorem coreQL_QR_even
    (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (v_start u_f v_f : Int) (ek : EntryKind) (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv)
    (hsh_ev : ∀ t ∈ shL ++ shR, t % 2 = 0)
    (hbr_ev : ∀ B ∈ brL ++ brR, ∀ s ∈ B.stars, s % 2 = 0) :
    (∀ x ∈ coreQL brL brR shL shR s_pairs path_s2, x % 2 = 0) ∧
    (∀ y ∈ coreQR brL brR shL shR s_pairs path_s2, y % 2 = 0) := by
  obtain ⟨hg0_lo, hg0_hi, hb2_eq, _h4, _h5, _h6, _h7, _h8, _h9, _h10,
    hbag_par_in, hcs_qbx_L, hcs_qbx_R, _h14, _h15, _h16, _h17, _h18, _h19, _h20⟩ :=
    twocursor_s2_buckets brL brR shL shR s_pairs v_start u_f v_f ek zL2 zR2 path_s2
      hshL_len hshR_len hshape hw_s2 hzL2 hzR2 hcu hcv
  clear _h4 _h5 _h6 _h7 _h8 _h9 _h10 _h14 _h15 _h16 _h17 _h18 _h19 _h20
  let nL_d := brL.length
  let nR_d := brR.length
  let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
  let m := (nL_d + s_pairs) + M + (nR_d + s_pairs)
  let a2 := nL_d + 1
  let b2 := m - nR_d
  let a2_bag := a2 + s_pairs
  let g0 := (coreSimS2 brL brR s_pairs path_s2).A
  let qbx := coreQbx brL brR shL shR s_pairs path_s2
  have hqbx_ev : ∀ z, a2 ≤ z → z ≤ b2 → qbx z % 2 = 0 := by
    intro z hz1 hz2
    by_cases hlt1 : z < a2_bag
    · dsimp [qbx, coreQbx]; rw [ite_true_tc2 hlt1]
      have hidx : z - a2 < shL.length := by rw [hshL_len]; dsimp [a2_bag] at hlt1; omega
      rw [getD_eq_getElem_gen shL (z - a2) 0 hidx]
      exact hsh_ev _ (List.mem_append_left _ (List.getElem_mem hidx))
    · by_cases hge2 : a2_bag + M ≤ z
      · dsimp [qbx, coreQbx]; rw [ite_false_tc2 hlt1, ite_true_tc2 hge2]
        have hidx : b2 - z < shR.length := by rw [hshR_len]; omega
        rw [getD_eq_getElem_gen shR (b2 - z) 0 hidx]
        exact hsh_ev _ (List.mem_append_right _ (List.getElem_mem hidx))
      · have hpar_in := hbag_par_in z (by omega) (by omega)
        have hz_in_cs : z ∈ childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M
            ((coreSimS2 brL brR s_pairs path_s2).par z) :=
          List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨z - a2_bag, by omega, by simp only [Nat.one_mul]; omega⟩,
            beq_self_eq_true _⟩
        rcases List.mem_append.mp hpar_in with hL | hR
        · rw [List.mem_range'] at hL; simp only [Nat.one_mul] at hL
          obtain ⟨i, hi, _⟩ := hL
          have heq_h' : (coreSimS2 brL brR s_pairs path_s2).par z = 1 + i := by omega
          rw [heq_h'] at hz_in_cs
          have hq_mem : qbx z ∈ (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (1 + i)).map qbx :=
            List.mem_map.mpr ⟨z, hz_in_cs, rfl⟩
          rw [hcs_qbx_L i hi] at hq_mem
          exact hbr_ev (brL[i]'hi) (List.mem_append_left _ (List.getElem_mem hi)) (qbx z) hq_mem
        · obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.getElem_of_mem hR
          have hj_lt : k_idx < nR_d := by rw [revRange_length] at hk_lt; exact hk_lt
          have hget : (revRange m nR_d)[k_idx]'hk_lt = m - k_idx := by
            rw [← getD_eq_getElem_gen (revRange m nR_d) k_idx 0 hk_lt, revRange_getD nR_d m k_idx 0 hj_lt]
          have heq_h : (coreSimS2 brL brR s_pairs path_s2).par z = m - k_idx := hk_eq.symm.trans hget
          rw [heq_h] at hz_in_cs
          have hq_mem : qbx z ∈ (childrenIn (coreSimS2 brL brR s_pairs path_s2).par a2_bag M (m - k_idx)).map qbx :=
            List.mem_map.mpr ⟨z, hz_in_cs, rfl⟩
          rw [hcs_qbx_R k_idx hj_lt] at hq_mem
          exact hbr_ev (brR[k_idx]'hj_lt) (List.mem_append_right _ (List.getElem_mem hj_lt)) (qbx z) hq_mem
  constructor
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'] at hz; simp only [Nat.one_mul] at hz
    obtain ⟨idx, hidx, rfl⟩ := hz
    exact hqbx_ev (a2 + idx) (by omega) (by omega)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hzb := revRange_mem hz (by omega)
    exact hqbx_ev z (by omega) hzb.2

private theorem sum_deg_eq_of_perm {bs1 bs2 : List BranchA} (hp : ListPerm bs1 bs2) :
    (bs1.map (·.stars.length)).sum = (bs2.map (·.stars.length)).sum := by
  rcases hp with ⟨_, ⟨⟨e, he⟩⟩⟩
  let mkUnit : BranchA → BranchA := fun B =>
    { p := 0
      stars := List.replicate B.stars.length 1
      stars_ne := by
        intro hn
        have h0 : (List.replicate B.stars.length 1).length = 0 := by rw [hn]; rfl
        rw [List.length_replicate] at h0
        exact B.stars_ne (List.eq_nil_of_length_eq_zero h0)
      stars_pos := fun s hs => by rw [List.mem_replicate] at hs; omega }
  let U1 : RootedH3Tree :=
    { branchesA := bs1.map mkUnit
      starsB := []
      starsB_pos := fun _ h => by cases h
      centerLeaves := 0 }
  let U2 : RootedH3Tree :=
    { branchesA := bs2.map mkUnit
      starsB := []
      starsB_pos := fun _ h => by cases h
      centerLeaves := 0 }
  have hU1 : U1.branchesA.length = bs1.length := List.length_map _
  have hU2 : U2.branchesA.length = bs2.length := List.length_map _
  let eU : Equiv (Fin U1.branchesA.length) (Fin U2.branchesA.length) :=
    { toFun := fun i =>
        ⟨(e.toFun ⟨i.val, hU1 ▸ i.isLt⟩).val,
         hU2.symm ▸ (e.toFun ⟨i.val, hU1 ▸ i.isLt⟩).isLt⟩
      invFun := fun j =>
        ⟨(e.invFun ⟨j.val, hU2 ▸ j.isLt⟩).val,
         hU1.symm ▸ (e.invFun ⟨j.val, hU2 ▸ j.isLt⟩).isLt⟩
      left_inv := fun i => by
        apply Fin.ext
        exact congrArg (@Fin.val bs1.length) (e.left_inv ⟨i.val, hU1 ▸ i.isLt⟩)
      right_inv := fun j => by
        apply Fin.ext
        exact congrArg (@Fin.val bs2.length) (e.right_inv ⟨j.val, hU2 ▸ j.isLt⟩) }
  obtain ⟨isoU, _⟩ := U1.isoOfReindexA U2 eU
    (fun i => by
      change (bs2.map mkUnit)[(e.toFun ⟨i.val, hU1 ▸ i.isLt⟩).val]'(hU2.symm ▸ (e.toFun ⟨i.val, hU1 ▸ i.isLt⟩).isLt) =
             (bs1.map mkUnit)[i.val]'i.isLt
      rw [List.getElem_map, List.getElem_map]
      exact congrArg mkUnit (he ⟨i.val, hU1 ▸ i.isLt⟩))
    rfl rfl
  have hne := iso_numEdges_eq isoU
  have hU_edges : ∀ bs : List BranchA,
      ({ branchesA := bs.map mkUnit, starsB := [],
         starsB_pos := fun _ h => (by cases h), centerLeaves := 0 } : RootedH3Tree).numEdges =
      bs.length + 2 * (bs.map (·.stars.length)).sum := by
    intro bs
    have hsum1 : ∀ n : Nat, (List.replicate n 1).sum = n := by
      intro n; induction n with | zero => rfl | succ n' ih => simp [List.replicate_succ, ih]; omega
    dsimp [RootedH3Tree.numEdges]
    induction bs with
    | nil => rfl
    | cons B bs' ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          mkUnit, BranchA.numEdges, BranchA.numL2, BranchA.numL3,
          List.length_replicate, hsum1] at ih ⊢
        omega
  have h1 := hU_edges bs1
  have h2 := hU_edges bs2
  dsimp [U1, U2] at hne
  omega

private theorem split_starsB (xs : List Nat) (hpos : ∀ t ∈ xs, 1 ≤ t) :
    let s_pairs := xs.length / 2
    ∃ shL shR : List Nat,
      shL.length = s_pairs ∧ shR.length = s_pairs ∧
      (∀ t ∈ shL ++ shR, t ∈ xs) ∧
      (ListPerm xs (shL ++ shR) ∨ ∃ t0, 1 ≤ t0 ∧ ListPerm xs (t0 :: (shL ++ shR))) := by
  let s_pairs := xs.length / 2
  by_cases hev : xs.length % 2 = 0
  · let shL := xs.take s_pairs
    let shR := xs.drop s_pairs
    have happ : shL ++ shR = xs := List.take_append_drop s_pairs xs
    refine ⟨shL, shR, ?_, ?_, ?_, Or.inl (ListPerm.of_eq happ.symm)⟩
    · dsimp [shL, s_pairs]; rw [List.length_take]; omega
    · dsimp [shR, s_pairs]; rw [List.length_drop]; omega
    · intro t ht; rw [happ] at ht; exact ht
  · cases xs with
    | nil => simp at hev
    | cons t0 xs' =>
        have hcons_len : (t0 :: xs').length = xs'.length + 1 := rfl
        have hlen' : xs'.length = 2 * s_pairs := by
          dsimp [s_pairs]; omega
        let shL := xs'.take s_pairs
        let shR := xs'.drop s_pairs
        have happ : shL ++ shR = xs' := List.take_append_drop s_pairs xs'
        refine ⟨shL, shR, ?_, ?_, ?_,
          Or.inr ⟨t0, hpos t0 List.mem_cons_self, ListPerm.of_eq (congrArg (t0 :: ·) happ.symm)⟩⟩
        · dsimp [shL]; rw [List.length_take]; omega
        · dsimp [shR]; rw [List.length_drop]; omega
        · intro t ht; rw [happ] at ht; exact List.mem_cons_of_mem t0 ht

private theorem zeroCentered_implies_graceful {n : Nat} {V : Type} {G : SimpleGraph V} {c : V}
    (h : HasZeroCenteredGraceful n G c) : HasGracefulLabeling n G :=
  let ⟨f, hf, _⟩ := h
  ⟨f, hf⟩

/-- **Theorem `T1b` (`twocursor_T1b_graceful`)**:
    Complete height-3 diameter-6 tree (`starsB = []`, `p_i = 0`, arbitrary `r ≥ 0`) with
    `M ≥ 6`, `∀ s ≥ 3`, and parity-valid zero-gap Stage-2 walk is 0-centered graceful! -/
theorem twocursor_T1b_graceful (T : Diam6Tree)
    (hB_nil : T.starsB = [])
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (brL brR : List BranchA) (v_start u_f v_f : Int) (ek : EntryKind)
    (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hpermA : ListPerm T.branchesA (brL ++ brR))
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv)
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum)
    (hs3 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 3 ≤ s)
    (hpar : parOkSeq (coreQL brL brR [] [] 0 path_s2)
                     (coreQR brL brR [] [] 0 path_s2) ek.cu ek.cv = true) :
    HasDiameter6 T.toGraph ∧ HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL brR [] [] 0 v_start u_f v_f ek zL2 zR2 path_s2
      rfl rfl hshape hw_s2 hzL2 hzR2 hcu hcv
  have hM_eq : (T.branchesA.map (·.stars.length)).sum =
      (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm hpermA, List.map_append, List.sum_append]
  obtain ⟨hvL, hvR⟩ := hvalid 3 (fun _ h => by cases h)
    (fun B hB s hs => hs3 B ((hpermA.mem_iff B).mpr hB) s hs)
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q3_entry_sound ek (by rw [hlen_tot, ← hM_eq]; omega) hlenOk hvL hvR hpar
  have hcore := hmk (fun B hB => hp0 B ((hpermA.mem_iff B).mpr hB))
    (fun _ h => by cases h) hw_s3 hzL3 hzR3
  exact twocursor_lift_even_starsB T.toRootedH3Tree brL brR brL brR [] []
    (fun _ h => by cases h) hpermA (BranchesStarPerm.refl _) (ListPerm.of_eq hB_nil) hcore

/-- **Theorem `T1` (`twocursor_T1_syntactic`)**:
    Pure syntactic hypothesis: any complete (`starsB = []`, `p_i = 0`, arbitrary `r ≥ 0`)
    `Diam6Tree` with `Stage2Admissible`, `M ≥ 6`, `∀ s ≥ 3`, and either all `s` even or
    at least one mixed-parity arm of degree `≥ 3` is 0-centered graceful! -/
theorem twocursor_T1_syntactic (T : Diam6Tree)
    (hB_nil : T.starsB = [])
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (hadm : Stage2Admissible (T.branchesA.map (·.stars.length)))
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum)
    (hs3 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 3 ≤ s)
    (hpar_syn : (∀ B ∈ T.branchesA, ∀ s ∈ B.stars, s % 2 = 0) ∨
      (∃ B ∈ T.branchesA, 3 ≤ B.stars.length ∧
        (∃ s0 ∈ B.stars, s0 % 2 = 0) ∧ (∃ s1 ∈ B.stars, s1 % 2 = 1))) :
    HasDiameter6 T.toGraph ∧ HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨res⟩ := stage2_zero_gap_sound T.branchesA hadm
  have hM_eq0 : (T.branchesA.map (·.stars.length)).sum =
      (res.brL.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm res.perm, List.map_append, List.sum_append]
  have hp_res : ∀ B ∈ res.brL ++ res.brR, B.p = 0 :=
    fun B hB => hp0 B ((res.perm.mem_iff B).mpr hB)
  have hs3_res : ∀ B ∈ res.brL ++ res.brR, ∀ s ∈ B.stars, 3 ≤ s :=
    fun B hB s hs => hs3 B ((res.perm.mem_iff B).mpr hB) s hs
  have hex_bsp : ∃ brL' brR' : List BranchA,
      BranchesStarPerm res.brL brL' ∧ BranchesStarPerm res.brR brR' ∧
      parOkSeq (coreQL brL' brR' [] [] 0 res.path)
               (coreQR brL' brR' [] [] 0 res.path) res.ek.cu res.ek.cv = true := by
    rcases hpar_syn with hall_ev | hmix
    · obtain ⟨hL_ev, hR_ev⟩ :=
        coreQL_QR_even res.brL res.brR [] [] 0 res.v_start res.u_f res.v_f res.ek
          res.zL res.zR res.path rfl rfl res.shape res.walk_ok res.zL_zero res.zR_zero
          res.cu_eq res.cv_eq (fun _ h => by cases h)
          (fun B hB s hs => hall_ev B ((res.perm.mem_iff B).mpr hB) s hs)
      exact ⟨res.brL, res.brR, BranchesStarPerm.refl _, BranchesStarPerm.refl _,
        parOkSeq_all_even res.ek.cu res.ek.cv hL_ev hR_ev⟩
    · exact twocursor_adj_swap_exists res [] [] 0 rfl rfl hmix
  obtain ⟨brL', brR', hbspL, hbspR, hpar⟩ := hex_bsp
  have hbsp : BranchesStarPerm (res.brL ++ res.brR) (brL' ++ brR') := hbspL.append hbspR
  have hshape' : (brR'.length = brL'.length + 1 ∧ res.v_start = 0) ∨
      (brR'.length = brL'.length + 2 ∧ res.v_start = 1) := by
    rw [← hbspL.1, ← hbspR.1]; exact res.shape
  have hwalk' : simWalk (-1) res.v_start (brL'.map (·.stars.length)) (brR'.map (·.stars.length)) res.path =
      some (res.u_f, res.v_f, res.zL, res.zR) := by
    rw [← hbspL.map_deg_eq, ← hbspR.map_deg_eq]; exact res.walk_ok
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL' brR' [] [] 0 res.v_start res.u_f res.v_f res.ek
      res.zL res.zR res.path rfl rfl hshape' hwalk' res.zL_zero res.zR_zero
      (by rw [← hbspL.1]; exact res.cu_eq) (by rw [← hbspR.1]; exact res.cv_eq)
  obtain ⟨hvL, hvR⟩ := hvalid 3 (fun _ h => by cases h) (hbsp.mem_star_prop (3 ≤ ·) hs3_res)
  have hsum6 : 6 ≤ (coreQL brL' brR' [] [] 0 res.path).length +
      (coreQR brL' brR' [] [] 0 res.path).length := by
    rw [hlen_tot, ← hbspL.map_deg_eq, ← hbspR.map_deg_eq, ← hM_eq0]; omega
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q3_entry_sound res.ek hsum6 hlenOk hvL hvR hpar
  have hcore := hmk (hbsp.mem_p_zero hp_res) (fun _ h => by cases h) hw_s3 hzL3 hzR3
  exact twocursor_lift_even_starsB T.toRootedH3Tree res.brL res.brR brL' brR' [] []
    (fun _ h => by cases h) res.perm hbsp (ListPerm.of_eq hB_nil) hcore

/-- **Theorem `T3` (`twocursor_T3_shallow`)**:
    Diameter-6 tree with `p_i = 0`, arbitrary `r ≥ 0`, arbitrary even or odd `k ≥ 0` shallow stars
    (core shallow stars `t ≥ 3`, optional odd wrapped shallow star `t0 ≥ 1`), `∀ s ≥ 3`,
    `M + 2 * s_pairs ≥ 6`, and parity-valid Stage-2 walk is graceful! -/
theorem twocursor_T3_shallow (T : Diam6Tree)
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (v_start u_f v_f : Int) (ek : EntryKind) (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hpermA : ListPerm T.branchesA (brL ++ brR))
    (hpermB : ListPerm T.starsB (shL ++ shR) ∨
              ∃ t0, 1 ≤ t0 ∧ ListPerm T.starsB (t0 :: (shL ++ shR)))
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv)
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum + 2 * s_pairs)
    (hs3 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 3 ≤ s)
    (ht3 : ∀ t ∈ shL ++ shR, 3 ≤ t)
    (hpar : parOkSeq (coreQL brL brR shL shR s_pairs path_s2)
                     (coreQR brL brR shL shR s_pairs path_s2) ek.cu ek.cv = true) :
    HasDiameter6 T.toGraph ∧ HasGracefulLabeling T.numEdges T.toGraph := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL brR shL shR s_pairs v_start u_f v_f ek zL2 zR2 path_s2
      hshL_len hshR_len hshape hw_s2 hzL2 hzR2 hcu hcv
  have hM_eq : (T.branchesA.map (·.stars.length)).sum =
      (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm hpermA, List.map_append, List.sum_append]
  obtain ⟨hvL, hvR⟩ := hvalid 3 ht3 (fun B hB s hs => hs3 B ((hpermA.mem_iff B).mpr hB) s hs)
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q3_entry_sound ek (by rw [hlen_tot, ← hM_eq]; exact hM6) hlenOk hvL hvR hpar
  have hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t := fun t ht => Nat.le_trans (by omega) (ht3 t ht)
  have hcore := hmk (fun B hB => hp0 B ((hpermA.mem_iff B).mpr hB)) hsh_pos hw_s3 hzL3 hzR3
  rcases hpermB with hp_ev | ⟨t0, ht0, hp_od⟩
  · exact zeroCentered_implies_graceful
      (twocursor_lift_even_starsB T.toRootedH3Tree brL brR brL brR shL shR
        hsh_pos hpermA (BranchesStarPerm.refl _) hp_ev hcore)
  · exact twocursor_lift_odd_starsB T.toRootedH3Tree brL brR brL brR t0 shL shR
      ht0 hsh_pos hpermA (BranchesStarPerm.refl _) hp_od hcore

/-- **Syntactic Theorem `T3` (`twocursor_T3_syntactic`)**:
    Pure syntactic version of `T3` for arbitrary `k ≥ 0` shallow stars (`∀ t ≥ 3`) and arbitrary
    `r ≥ 0` center leaves! -/
theorem twocursor_T3_syntactic (T : Diam6Tree)
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (hadm : Stage2Admissible (T.branchesA.map (·.stars.length)))
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum + 2 * (T.starsB.length / 2))
    (hs3 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 3 ≤ s)
    (ht3 : ∀ t ∈ T.starsB, 3 ≤ t)
    (hpar_syn : ((∀ B ∈ T.branchesA, ∀ s ∈ B.stars, s % 2 = 0) ∧ (∀ t ∈ T.starsB, t % 2 = 0)) ∨
      (∃ B ∈ T.branchesA, 3 ≤ B.stars.length ∧
        (∃ s0 ∈ B.stars, s0 % 2 = 0) ∧ (∃ s1 ∈ B.stars, s1 % 2 = 1))) :
    HasDiameter6 T.toGraph ∧ HasGracefulLabeling T.numEdges T.toGraph := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨res⟩ := stage2_zero_gap_sound T.branchesA hadm
  obtain ⟨shL, shR, hshL_len, hshR_len, hsh_sub, hpermB⟩ := split_starsB T.starsB T.starsB_pos
  let s_pairs := T.starsB.length / 2
  have hM_eq0 : (T.branchesA.map (·.stars.length)).sum =
      (res.brL.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm res.perm, List.map_append, List.sum_append]
  have hp_res : ∀ B ∈ res.brL ++ res.brR, B.p = 0 :=
    fun B hB => hp0 B ((res.perm.mem_iff B).mpr hB)
  have hs3_res : ∀ B ∈ res.brL ++ res.brR, ∀ s ∈ B.stars, 3 ≤ s :=
    fun B hB s hs => hs3 B ((res.perm.mem_iff B).mpr hB) s hs
  have ht3_sh : ∀ t ∈ shL ++ shR, 3 ≤ t := fun t ht => ht3 t (hsh_sub t ht)
  have hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t := fun t ht => T.starsB_pos t (hsh_sub t ht)
  have hex_bsp : ∃ brL' brR' : List BranchA,
      BranchesStarPerm res.brL brL' ∧ BranchesStarPerm res.brR brR' ∧
      parOkSeq (coreQL brL' brR' shL shR s_pairs res.path)
               (coreQR brL' brR' shL shR s_pairs res.path) res.ek.cu res.ek.cv = true := by
    rcases hpar_syn with ⟨hall_ev, ht_ev⟩ | hmix
    · obtain ⟨hL_ev, hR_ev⟩ :=
        coreQL_QR_even res.brL res.brR shL shR s_pairs res.v_start res.u_f res.v_f res.ek
          res.zL res.zR res.path hshL_len hshR_len res.shape res.walk_ok res.zL_zero res.zR_zero
          res.cu_eq res.cv_eq (fun t ht => ht_ev t (hsh_sub t ht))
          (fun B hB s hs => hall_ev B ((res.perm.mem_iff B).mpr hB) s hs)
      exact ⟨res.brL, res.brR, BranchesStarPerm.refl _, BranchesStarPerm.refl _,
        parOkSeq_all_even res.ek.cu res.ek.cv hL_ev hR_ev⟩
    · exact twocursor_adj_swap_exists res shL shR s_pairs hshL_len hshR_len hmix
  obtain ⟨brL', brR', hbspL, hbspR, hpar⟩ := hex_bsp
  have hbsp : BranchesStarPerm (res.brL ++ res.brR) (brL' ++ brR') := hbspL.append hbspR
  have hshape' : (brR'.length = brL'.length + 1 ∧ res.v_start = 0) ∨
      (brR'.length = brL'.length + 2 ∧ res.v_start = 1) := by
    rw [← hbspL.1, ← hbspR.1]; exact res.shape
  have hwalk' : simWalk (-1) res.v_start (brL'.map (·.stars.length)) (brR'.map (·.stars.length)) res.path =
      some (res.u_f, res.v_f, res.zL, res.zR) := by
    rw [← hbspL.map_deg_eq, ← hbspR.map_deg_eq]; exact res.walk_ok
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL' brR' shL shR s_pairs res.v_start res.u_f res.v_f res.ek
      res.zL res.zR res.path hshL_len hshR_len hshape' hwalk' res.zL_zero res.zR_zero
      (by rw [← hbspL.1]; exact res.cu_eq) (by rw [← hbspR.1]; exact res.cv_eq)
  obtain ⟨hvL, hvR⟩ := hvalid 3 ht3_sh (hbsp.mem_star_prop (3 ≤ ·) hs3_res)
  have hsum6 : 6 ≤ (coreQL brL' brR' shL shR s_pairs res.path).length +
      (coreQR brL' brR' shL shR s_pairs res.path).length := by
    rw [hlen_tot, ← hbspL.map_deg_eq, ← hbspR.map_deg_eq, ← hM_eq0]; exact hM6
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q3_entry_sound res.ek hsum6 hlenOk hvL hvR hpar
  have hcore := hmk (hbsp.mem_p_zero hp_res) hsh_pos hw_s3 hzL3 hzR3
  rcases hpermB with hp_ev | ⟨t0, ht0, hp_od⟩
  · exact zeroCentered_implies_graceful
      (twocursor_lift_even_starsB T.toRootedH3Tree res.brL res.brR brL' brR' shL shR
        hsh_pos res.perm hbsp hp_ev hcore)
  · exact twocursor_lift_odd_starsB T.toRootedH3Tree res.brL res.brR brL' brR' t0 shL shR
      ht0 hsh_pos res.perm hbsp hp_od hcore

/-- **Theorem `T2` (`twocursor_T2_graceful`)**:
    Complete height-3 diameter-6 tree (`starsB = []`, `p_i = 0`, arbitrary `r ≥ 0`) with
    `M ≥ 6`, `∀ s ≥ 2`, non-degenerate parity tuple, and parity-valid Stage-2 walk is
    0-centered graceful! -/
theorem twocursor_T2_graceful (T : Diam6Tree)
    (hB_nil : T.starsB = [])
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (brL brR : List BranchA) (v_start u_f v_f : Int) (ek : EntryKind)
    (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hpermA : ListPerm T.branchesA (brL ++ brR))
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv)
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum)
    (hs2 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 2 ≤ s)
    (hndeg : isQ2DegenSeq ek (coreQL brL brR [] [] 0 path_s2)
                             (coreQR brL brR [] [] 0 path_s2) = false)
    (hpar : parOkSeq (coreQL brL brR [] [] 0 path_s2)
                     (coreQR brL brR [] [] 0 path_s2) ek.cu ek.cv = true) :
    HasDiameter6 T.toGraph ∧ HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL brR [] [] 0 v_start u_f v_f ek zL2 zR2 path_s2
      rfl rfl hshape hw_s2 hzL2 hzR2 hcu hcv
  have hM_eq : (T.branchesA.map (·.stars.length)).sum =
      (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm hpermA, List.map_append, List.sum_append]
  obtain ⟨hvL, hvR⟩ := hvalid 2 (fun _ h => by cases h)
    (fun B hB s hs => hs2 B ((hpermA.mem_iff B).mpr hB) s hs)
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q2_entry_sound ek (by rw [hlen_tot, ← hM_eq]; omega) hlenOk hvL hvR hndeg hpar
  have hcore := hmk (fun B hB => hp0 B ((hpermA.mem_iff B).mpr hB))
    (fun _ h => by cases h) hw_s3 hzL3 hzR3
  exact twocursor_lift_even_starsB T.toRootedH3Tree brL brR brL brR [] []
    (fun _ h => by cases h) hpermA (BranchesStarPerm.refl _) (ListPerm.of_eq hB_nil) hcore

/-- **Syntactic Theorem `T2` (`twocursor_T2_syntactic`)**:
    Pure syntactic version of `T2` (`starsB = []`, `p_i = 0`, arbitrary `r ≥ 0`, `M ≥ 6`, `∀ s ≥ 2`)
    whenever all `s` are even OR `M % 4 ≠ 0` with at least one mixed-parity arm of degree `≥ 3`! -/
theorem twocursor_T2_syntactic (T : Diam6Tree)
    (hB_nil : T.starsB = [])
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (hadm : Stage2Admissible (T.branchesA.map (·.stars.length)))
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum)
    (hs2 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 2 ≤ s)
    (hpar_syn : (∀ B ∈ T.branchesA, ∀ s ∈ B.stars, s % 2 = 0) ∨
      ((T.branchesA.map (·.stars.length)).sum % 4 ≠ 0 ∧
        ∃ B ∈ T.branchesA, 3 ≤ B.stars.length ∧
          (∃ s0 ∈ B.stars, s0 % 2 = 0) ∧ (∃ s1 ∈ B.stars, s1 % 2 = 1))) :
    HasDiameter6 T.toGraph ∧ HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨res⟩ := stage2_zero_gap_sound T.branchesA hadm
  have hM_eq0 : (T.branchesA.map (·.stars.length)).sum =
      (res.brL.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm res.perm, List.map_append, List.sum_append]
  have hp_res : ∀ B ∈ res.brL ++ res.brR, B.p = 0 :=
    fun B hB => hp0 B ((res.perm.mem_iff B).mpr hB)
  have hs2_res : ∀ B ∈ res.brL ++ res.brR, ∀ s ∈ B.stars, 2 ≤ s :=
    fun B hB s hs => hs2 B ((res.perm.mem_iff B).mpr hB) s hs
  have hex_bsp : ∃ brL' brR' : List BranchA,
      BranchesStarPerm res.brL brL' ∧ BranchesStarPerm res.brR brR' ∧
      isQ2DegenSeq res.ek (coreQL brL' brR' [] [] 0 res.path)
                          (coreQR brL' brR' [] [] 0 res.path) = false ∧
      parOkSeq (coreQL brL' brR' [] [] 0 res.path)
               (coreQR brL' brR' [] [] 0 res.path) res.ek.cu res.ek.cv = true := by
    rcases hpar_syn with hall_ev | ⟨hmod4, hmix⟩
    · obtain ⟨hL_ev, hR_ev⟩ :=
        coreQL_QR_even res.brL res.brR [] [] 0 res.v_start res.u_f res.v_f res.ek
          res.zL res.zR res.path rfl rfl res.shape res.walk_ok res.zL_zero res.zR_zero
          res.cu_eq res.cv_eq (fun _ h => by cases h)
          (fun B hB s hs => hall_ev B ((res.perm.mem_iff B).mpr hB) s hs)
      exact ⟨res.brL, res.brR, BranchesStarPerm.refl _, BranchesStarPerm.refl _,
        not_isQ2DegenSeq_of_all_even res.ek _ _ hL_ev hR_ev,
        parOkSeq_all_even res.ek.cu res.ek.cv hL_ev hR_ev⟩
    · obtain ⟨brL', brR', hbspL, hbspR, hpar⟩ :=
        twocursor_adj_swap_exists res [] [] 0 rfl rfl hmix
      have hshape' : (brR'.length = brL'.length + 1 ∧ res.v_start = 0) ∨
          (brR'.length = brL'.length + 2 ∧ res.v_start = 1) := by
        rw [← hbspL.1, ← hbspR.1]; exact res.shape
      have hwalk' : simWalk (-1) res.v_start (brL'.map (·.stars.length)) (brR'.map (·.stars.length)) res.path =
          some (res.u_f, res.v_f, res.zL, res.zR) := by
        rw [← hbspL.map_deg_eq, ← hbspR.map_deg_eq]; exact res.walk_ok
      obtain ⟨hlen_tot, _, _, _⟩ :=
        twocursor_core_props brL' brR' [] [] 0 res.v_start res.u_f res.v_f res.ek
          res.zL res.zR res.path rfl rfl hshape' hwalk' res.zL_zero res.zR_zero
          (by rw [← hbspL.1]; exact res.cu_eq) (by rw [← hbspR.1]; exact res.cv_eq)
      have hndeg := not_isQ2DegenSeq_of_not_mod4 res.ek
        (coreQL brL' brR' [] [] 0 res.path) (coreQR brL' brR' [] [] 0 res.path)
        (by rw [hlen_tot, ← hbspL.map_deg_eq, ← hbspR.map_deg_eq, ← hM_eq0]; simpa using hmod4)
      exact ⟨brL', brR', hbspL, hbspR, hndeg, hpar⟩
  obtain ⟨brL', brR', hbspL, hbspR, hndeg, hpar⟩ := hex_bsp
  have hbsp : BranchesStarPerm (res.brL ++ res.brR) (brL' ++ brR') := hbspL.append hbspR
  have hshape' : (brR'.length = brL'.length + 1 ∧ res.v_start = 0) ∨
      (brR'.length = brL'.length + 2 ∧ res.v_start = 1) := by
    rw [← hbspL.1, ← hbspR.1]; exact res.shape
  have hwalk' : simWalk (-1) res.v_start (brL'.map (·.stars.length)) (brR'.map (·.stars.length)) res.path =
      some (res.u_f, res.v_f, res.zL, res.zR) := by
    rw [← hbspL.map_deg_eq, ← hbspR.map_deg_eq]; exact res.walk_ok
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL' brR' [] [] 0 res.v_start res.u_f res.v_f res.ek
      res.zL res.zR res.path rfl rfl hshape' hwalk' res.zL_zero res.zR_zero
      (by rw [← hbspL.1]; exact res.cu_eq) (by rw [← hbspR.1]; exact res.cv_eq)
  obtain ⟨hvL, hvR⟩ := hvalid 2 (fun _ h => by cases h) (hbsp.mem_star_prop (2 ≤ ·) hs2_res)
  have hsum6 : 6 ≤ (coreQL brL' brR' [] [] 0 res.path).length +
      (coreQR brL' brR' [] [] 0 res.path).length := by
    rw [hlen_tot, ← hbspL.map_deg_eq, ← hbspR.map_deg_eq, ← hM_eq0]; omega
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q2_entry_sound res.ek hsum6 hlenOk hvL hvR hndeg hpar
  have hcore := hmk (hbsp.mem_p_zero hp_res) (fun _ h => by cases h) hw_s3 hzL3 hzR3
  exact twocursor_lift_even_starsB T.toRootedH3Tree res.brL res.brR brL' brR' [] []
    (fun _ h => by cases h) res.perm hbsp (ListPerm.of_eq hB_nil) hcore

/-- **Theorem `T4` (`twocursor_T4_shallow`)**:
    Diameter-6 tree with `p_i = 0`, arbitrary `r ≥ 0`, arbitrary even or odd `k ≥ 0` shallow stars
    (core shallow stars `t ≥ 2`, optional odd wrapped shallow star `t0 ≥ 1`), `∀ s ≥ 2`,
    `M + 2 * s_pairs ≥ 6`, non-degenerate parity tuple, and parity-valid Stage-2 walk is graceful! -/
theorem twocursor_T4_shallow (T : Diam6Tree)
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (brL brR : List BranchA) (shL shR : List Nat) (s_pairs : Nat)
    (v_start u_f v_f : Int) (ek : EntryKind) (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hpermA : ListPerm T.branchesA (brL ++ brR))
    (hpermB : ListPerm T.starsB (shL ++ shR) ∨
              ∃ t0, 1 ≤ t0 ∧ ListPerm T.starsB (t0 :: (shL ++ shR)))
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv)
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum + 2 * s_pairs)
    (hs2 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 2 ≤ s)
    (ht2 : ∀ t ∈ shL ++ shR, 2 ≤ t)
    (hndeg : isQ2DegenSeq ek (coreQL brL brR shL shR s_pairs path_s2)
                             (coreQR brL brR shL shR s_pairs path_s2) = false)
    (hpar : parOkSeq (coreQL brL brR shL shR s_pairs path_s2)
                     (coreQR brL brR shL shR s_pairs path_s2) ek.cu ek.cv = true) :
    HasDiameter6 T.toGraph ∧ HasGracefulLabeling T.numEdges T.toGraph := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL brR shL shR s_pairs v_start u_f v_f ek zL2 zR2 path_s2
      hshL_len hshR_len hshape hw_s2 hzL2 hzR2 hcu hcv
  have hM_eq : (T.branchesA.map (·.stars.length)).sum =
      (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm hpermA, List.map_append, List.sum_append]
  obtain ⟨hvL, hvR⟩ := hvalid 2 ht2 (fun B hB s hs => hs2 B ((hpermA.mem_iff B).mpr hB) s hs)
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q2_entry_sound ek (by rw [hlen_tot, ← hM_eq]; exact hM6) hlenOk hvL hvR hndeg hpar
  have hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t := fun t ht => Nat.le_trans (by omega) (ht2 t ht)
  have hcore := hmk (fun B hB => hp0 B ((hpermA.mem_iff B).mpr hB)) hsh_pos hw_s3 hzL3 hzR3
  rcases hpermB with hp_ev | ⟨t0, ht0, hp_od⟩
  · exact zeroCentered_implies_graceful
      (twocursor_lift_even_starsB T.toRootedH3Tree brL brR brL brR shL shR
        hsh_pos hpermA (BranchesStarPerm.refl _) hp_ev hcore)
  · exact twocursor_lift_odd_starsB T.toRootedH3Tree brL brR brL brR t0 shL shR
      ht0 hsh_pos hpermA (BranchesStarPerm.refl _) hp_od hcore

/-- **Syntactic Theorem `T4` (`twocursor_T4_syntactic`)**:
    Pure syntactic version of `T4` for arbitrary `k ≥ 0` shallow stars (`∀ t ≥ 2`) and arbitrary
    `r ≥ 0` center leaves whenever all quotas are even OR `(M + 2 * ⌊k/2⌋) % 4 ≠ 0` with at least
    one mixed-parity arm of degree `≥ 3`! -/
theorem twocursor_T4_syntactic (T : Diam6Tree)
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (hadm : Stage2Admissible (T.branchesA.map (·.stars.length)))
    (hM6 : 6 ≤ (T.branchesA.map (·.stars.length)).sum + 2 * (T.starsB.length / 2))
    (hs2 : ∀ B ∈ T.branchesA, ∀ s ∈ B.stars, 2 ≤ s)
    (ht2 : ∀ t ∈ T.starsB, 2 ≤ t)
    (hpar_syn : ((∀ B ∈ T.branchesA, ∀ s ∈ B.stars, s % 2 = 0) ∧ (∀ t ∈ T.starsB, t % 2 = 0)) ∨
      (((T.branchesA.map (·.stars.length)).sum + 2 * (T.starsB.length / 2)) % 4 ≠ 0 ∧
        ∃ B ∈ T.branchesA, 3 ≤ B.stars.length ∧
          (∃ s0 ∈ B.stars, s0 % 2 = 0) ∧ (∃ s1 ∈ B.stars, s1 % 2 = 1))) :
    HasDiameter6 T.toGraph ∧ HasGracefulLabeling T.numEdges T.toGraph := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨res⟩ := stage2_zero_gap_sound T.branchesA hadm
  obtain ⟨shL, shR, hshL_len, hshR_len, hsh_sub, hpermB⟩ := split_starsB T.starsB T.starsB_pos
  let s_pairs := T.starsB.length / 2
  have hM_eq0 : (T.branchesA.map (·.stars.length)).sum =
      (res.brL.map (·.stars.length)).sum + (res.brR.map (·.stars.length)).sum := by
    rw [sum_deg_eq_of_perm res.perm, List.map_append, List.sum_append]
  have hp_res : ∀ B ∈ res.brL ++ res.brR, B.p = 0 :=
    fun B hB => hp0 B ((res.perm.mem_iff B).mpr hB)
  have hs2_res : ∀ B ∈ res.brL ++ res.brR, ∀ s ∈ B.stars, 2 ≤ s :=
    fun B hB s hs => hs2 B ((res.perm.mem_iff B).mpr hB) s hs
  have ht2_sh : ∀ t ∈ shL ++ shR, 2 ≤ t := fun t ht => ht2 t (hsh_sub t ht)
  have hsh_pos : ∀ t ∈ shL ++ shR, 1 ≤ t := fun t ht => T.starsB_pos t (hsh_sub t ht)
  have hex_bsp : ∃ brL' brR' : List BranchA,
      BranchesStarPerm res.brL brL' ∧ BranchesStarPerm res.brR brR' ∧
      isQ2DegenSeq res.ek (coreQL brL' brR' shL shR s_pairs res.path)
                          (coreQR brL' brR' shL shR s_pairs res.path) = false ∧
      parOkSeq (coreQL brL' brR' shL shR s_pairs res.path)
               (coreQR brL' brR' shL shR s_pairs res.path) res.ek.cu res.ek.cv = true := by
    rcases hpar_syn with ⟨hall_ev, ht_ev⟩ | ⟨hmod4, hmix⟩
    · obtain ⟨hL_ev, hR_ev⟩ :=
        coreQL_QR_even res.brL res.brR shL shR s_pairs res.v_start res.u_f res.v_f res.ek
          res.zL res.zR res.path hshL_len hshR_len res.shape res.walk_ok res.zL_zero res.zR_zero
          res.cu_eq res.cv_eq (fun t ht => ht_ev t (hsh_sub t ht))
          (fun B hB s hs => hall_ev B ((res.perm.mem_iff B).mpr hB) s hs)
      exact ⟨res.brL, res.brR, BranchesStarPerm.refl _, BranchesStarPerm.refl _,
        not_isQ2DegenSeq_of_all_even res.ek _ _ hL_ev hR_ev,
        parOkSeq_all_even res.ek.cu res.ek.cv hL_ev hR_ev⟩
    · obtain ⟨brL', brR', hbspL, hbspR, hpar⟩ :=
        twocursor_adj_swap_exists res shL shR s_pairs hshL_len hshR_len hmix
      have hshape' : (brR'.length = brL'.length + 1 ∧ res.v_start = 0) ∨
          (brR'.length = brL'.length + 2 ∧ res.v_start = 1) := by
        rw [← hbspL.1, ← hbspR.1]; exact res.shape
      have hwalk' : simWalk (-1) res.v_start (brL'.map (·.stars.length)) (brR'.map (·.stars.length)) res.path =
          some (res.u_f, res.v_f, res.zL, res.zR) := by
        rw [← hbspL.map_deg_eq, ← hbspR.map_deg_eq]; exact res.walk_ok
      obtain ⟨hlen_tot, _, _, _⟩ :=
        twocursor_core_props brL' brR' shL shR s_pairs res.v_start res.u_f res.v_f res.ek
          res.zL res.zR res.path hshL_len hshR_len hshape' hwalk' res.zL_zero res.zR_zero
          (by rw [← hbspL.1]; exact res.cu_eq) (by rw [← hbspR.1]; exact res.cv_eq)
      have hndeg := not_isQ2DegenSeq_of_not_mod4 res.ek
        (coreQL brL' brR' shL shR s_pairs res.path) (coreQR brL' brR' shL shR s_pairs res.path)
        (by rw [hlen_tot, ← hbspL.map_deg_eq, ← hbspR.map_deg_eq, ← hM_eq0]; exact hmod4)
      exact ⟨brL', brR', hbspL, hbspR, hndeg, hpar⟩
  obtain ⟨brL', brR', hbspL, hbspR, hndeg, hpar⟩ := hex_bsp
  have hbsp : BranchesStarPerm (res.brL ++ res.brR) (brL' ++ brR') := hbspL.append hbspR
  have hshape' : (brR'.length = brL'.length + 1 ∧ res.v_start = 0) ∨
      (brR'.length = brL'.length + 2 ∧ res.v_start = 1) := by
    rw [← hbspL.1, ← hbspR.1]; exact res.shape
  have hwalk' : simWalk (-1) res.v_start (brL'.map (·.stars.length)) (brR'.map (·.stars.length)) res.path =
      some (res.u_f, res.v_f, res.zL, res.zR) := by
    rw [← hbspL.map_deg_eq, ← hbspR.map_deg_eq]; exact res.walk_ok
  obtain ⟨hlen_tot, hlenOk, hvalid, hmk⟩ :=
    twocursor_core_props brL' brR' shL shR s_pairs res.v_start res.u_f res.v_f res.ek
      res.zL res.zR res.path hshL_len hshR_len hshape' hwalk' res.zL_zero res.zR_zero
      (by rw [← hbspL.1]; exact res.cu_eq) (by rw [← hbspR.1]; exact res.cv_eq)
  obtain ⟨hvL, hvR⟩ := hvalid 2 ht2_sh (hbsp.mem_star_prop (2 ≤ ·) hs2_res)
  have hsum6 : 6 ≤ (coreQL brL' brR' shL shR s_pairs res.path).length +
      (coreQR brL' brR' shL shR s_pairs res.path).length := by
    rw [hlen_tot, ← hbspL.map_deg_eq, ← hbspR.map_deg_eq, ← hM_eq0]; exact hM6
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    twoCursor_q2_entry_sound res.ek hsum6 hlenOk hvL hvR hndeg hpar
  have hcore := hmk (hbsp.mem_p_zero hp_res) hsh_pos hw_s3 hzL3 hzR3
  rcases hpermB with hp_ev | ⟨t0, ht0, hp_od⟩
  · exact zeroCentered_implies_graceful
      (twocursor_lift_even_starsB T.toRootedH3Tree res.brL res.brR brL' brR' shL shR
        hsh_pos res.perm hbsp hp_ev hcore)
  · exact twocursor_lift_odd_starsB T.toRootedH3Tree res.brL res.brR brL' brR' t0 shL shR
      ht0 hsh_pos res.perm hbsp hp_od hcore

/-- **Corollary `T5` (`twocursor_T5_prefix`)**:
    Matched `(1, 1)^t` outer prefix at `ek ∈ {.R1, .L1}` (e.g. symmetric `B_1` shallow-star pairs)
    followed by a parity-valid `q_min = 2` tail `(remL, remR)` of length `≥ 2` on each side,
    with optional odd wrapped shallow star `t0 ≥ 1` and arbitrary `r ≥ 0` center leaves! -/
theorem twocursor_T5_prefix (T : Diam6Tree)
    (hp0 : ∀ B ∈ T.branchesA, B.p = 0)
    (brL brR : List BranchA) (shL shR : List Nat) (s_pairs t : Nat) (remL remR : List Nat)
    (v_start u_f v_f : Int) (ek : EntryKind) (zL2 zR2 : List Nat) (path_s2 : List CMove)
    (hshL_len : shL.length = s_pairs) (hshR_len : shR.length = s_pairs)
    (hpermA : ListPerm T.branchesA (brL ++ brR))
    (hpermB : ListPerm T.starsB (shL ++ shR) ∨
              ∃ t0, 1 ≤ t0 ∧ ListPerm T.starsB (t0 :: (shL ++ shR)))
    (hshape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
              (brR.length = brL.length + 2 ∧ v_start = 1))
    (hw_s2 : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
             some (u_f, v_f, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hcu : u_f - (brL.length : Int) = ek.cu) (hcv : v_f - (brR.length : Int) = ek.cv)
    (hek : ek = .R1 ∨ ek = .L1)
    (hqL_rep : coreQL brL brR shL shR s_pairs path_s2 = List.replicate t 1 ++ remL)
    (hqR_rep : coreQR brL brR shL shR s_pairs path_s2 = List.replicate t 1 ++ remR)
    (hrem2L : 2 ≤ remL.length) (hrem2R : 2 ≤ remR.length)
    (hvL : ValidQuotas 2 remL) (hvR : ValidQuotas 2 remR)
    (hpar : parOkSeq remL remR ek.cu ek.cv = true) :
    HasDiameter6 T.toGraph ∧ HasGracefulLabeling T.numEdges T.toGraph := by
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨_, hlenOk, _, hmk⟩ :=
    twocursor_core_props brL brR shL shR s_pairs v_start u_f v_f ek zL2 zR2 path_s2
      hshL_len hshR_len hshape hw_s2 hzL2 hzR2 hcu hcv
  have hlen_rem : ek.lenOk remL.length remR.length := by
    rw [hqL_rep, hqR_rep] at hlenOk
    rcases hek with rfl | rfl <;>
      (dsimp [EntryKind.lenOk] at hlenOk ⊢; simp [List.length_replicate] at hlenOk; omega)
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3_rep, hzL3, hzR3⟩ :=
    twoCursor_T5_entry_sound ek t hek hrem2L hrem2R hlen_rem hvL hvR hpar
  rw [← hqL_rep, ← hqR_rep] at hw_s3_rep
  have hsh_pos : ∀ t' ∈ shL ++ shR, 1 ≤ t' := by
    intro t' ht'
    rcases hpermB with hp_ev | ⟨t0, _, hp_od⟩
    · exact T.starsB_pos t' ((hp_ev.mem_iff t').mpr ht')
    · exact T.starsB_pos t' ((hp_od.mem_iff t').mpr (List.mem_cons_of_mem t0 ht'))
  have hcore := hmk (fun B hB => hp0 B ((hpermA.mem_iff B).mpr hB)) hsh_pos hw_s3_rep hzL3 hzR3
  rcases hpermB with hp_ev | ⟨t0, ht0, hp_od⟩
  · exact zeroCentered_implies_graceful
      (twocursor_lift_even_starsB T.toRootedH3Tree brL brR brL brR shL shR
        hsh_pos hpermA (BranchesStarPerm.refl _) hp_ev hcore)
  · exact twocursor_lift_odd_starsB T.toRootedH3Tree brL brR brL brR t0 shL shR
      ht0 hsh_pos hpermA (BranchesStarPerm.refl _) hp_od hcore

end TwoCursor
end GracefulDiam6
