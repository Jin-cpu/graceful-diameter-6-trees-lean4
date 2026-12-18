import GracefulDiam6.Superdock62
import GracefulDiam6.IntervalCover

namespace GracefulDiam6

/-! # Extensions of Superdock 6.2 & Closed-Form `D = 4, m = (2, 2, 2, 3)` `L_2`-Bridges

Zero-escape, zero-Mathlib Lean 4 formalization of:
1. **`theorem_Q3_superdock_4t_zeroCentered`**: Every complete diameter-6 tree with odd
   height-3 center degree `D = 4t + (2u + 1)` (`t ≥ 1, u ≥ 0`), `E_A = 4t` even-length
   branches of arbitrary positive even lengths `2k_i ≥ 2`, `O_A = 2u + 1` odd-length
   branches, arbitrary `L_3` star sizes `s(w) ≥ 1`, and arbitrary center leaves `r ≥ 0`
   has diameter 6 and admits a 0-centered graceful labeling. Strictly unifies and
   generalizes `theorem_T6_4t_2_zeroCentered` and `superdock_conjecture_6_2_zeroCentered`
   while reusing the 191 strictly nice `FIRST` certificates already in `Superdock62Certs`.
2. **`theorem_B1_d4_2223_zeroCentered`** and **`theorem_B2_d4_2223_zeroCentered`**
   (plus permutation-lifted `*_equiv_zeroCentered` corollaries): Two 8-parameter
   complete `D = 4, m = (2, 2, 2, 3)` 1-step `L_2`-bridge families with arbitrary
   center leaves `r ≥ 0`, proved via `IntervalCover` and `lemma2_free_leaf_peeling`. -/

/-! ## 1. Small Private Helpers (Mirroring `Superdock62` Internals) -/

private theorem ite_true_ext {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : P) :
    (if P then t else e) = t := by
  by_cases hp : P
  · simp [hp]
  · exact absurd h hp

private theorem ite_false_ext {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : ¬P) :
    (if P then t else e) = e := by
  by_cases hp : P
  · exact absurd hp h
  · simp [hp]

private def fin4E_0 : Fin 4 := ⟨0, by exact of_decide_eq_true rfl⟩
private def fin4E_1 : Fin 4 := ⟨1, by exact of_decide_eq_true rfl⟩
private def fin4E_2 : Fin 4 := ⟨2, by exact of_decide_eq_true rfl⟩
private def fin4E_3 : Fin 4 := ⟨3, by exact of_decide_eq_true rfl⟩

private theorem evenFam8_code_inj_ext {f g : EvenFam8} (h : f.code = g.code) : f = g := by
  cases f <;> cases g <;> first | rfl | (dsimp [EvenFam8.code] at h; omega)

private theorem sort2Nat_rel_ext (x y : Nat) :
    let p := sort2Nat x y
    (p.1 = x ∧ p.2 = y ∧ x ≤ y) ∨ (p.1 = y ∧ p.2 = x ∧ y < x) := by
  dsimp only [sort2Nat]
  by_cases h : x ≤ y
  · rw [ite_true_ext h]; exact Or.inl ⟨rfl, rfl, h⟩
  · rw [ite_false_ext h]; exact Or.inr ⟨rfl, rfl, by omega⟩

private theorem sort4Codes_ordered_ext (c0 c1 c2 c3 : Nat)
    (h0 : c0 < 8) (h1 : c1 < 8) (h2 : c2 < 8) (h3 : c3 < 8) :
    let (t1, t2, t3, t4) := sort4Codes c0 c1 c2 c3
    t1 ≤ t2 ∧ t2 ≤ t3 ∧ t3 ≤ t4 ∧ t4 < 8 := by
  unfold sort4Codes
  have s1 := sort2Nat_rel_ext c0 c1; rcases hp1 : sort2Nat c0 c1 with ⟨a1, b1⟩; rw [hp1] at s1; dsimp only at s1 ⊢
  have s2 := sort2Nat_rel_ext c2 c3; rcases hp2 : sort2Nat c2 c3 with ⟨c1', d1⟩; rw [hp2] at s2; dsimp only at s2 ⊢
  have s3 := sort2Nat_rel_ext a1 c1'; rcases hp3 : sort2Nat a1 c1' with ⟨a2, c2'⟩; rw [hp3] at s3; dsimp only at s3 ⊢
  have s4 := sort2Nat_rel_ext b1 d1; rcases hp4 : sort2Nat b1 d1 with ⟨b2, d2⟩; rw [hp4] at s4; dsimp only at s4 ⊢
  have s5 := sort2Nat_rel_ext b2 c2'; rcases hp5 : sort2Nat b2 c2' with ⟨b3, c3'⟩; rw [hp5] at s5; dsimp only at s5 ⊢
  omega

private theorem mem_profKeysHalf_ext {t1 t2 t3 t4 : Nat}
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h34 : t3 ≤ t4) (h4 : t4 < 8) :
    (t1, t2, t3, t4) ∈ profKeysHalf t1 (decide (2 ≤ t2)) := by
  unfold profKeysHalf
  rw [List.mem_flatMap]
  refine ⟨t2, List.mem_range.mpr (by omega), ?_⟩
  have hc1 : (t1 ≤ t2 && (if decide (2 ≤ t2) then decide (2 ≤ t2) else decide (t2 < 2))) = true := by
    by_cases h2 : 2 ≤ t2 <;> simp [h12, h2] <;> omega
  rw [ite_true_ext hc1, List.mem_flatMap]
  refine ⟨t3, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_true_ext h23, List.mem_flatMap]
  refine ⟨t4, List.mem_range.mpr h4, ?_⟩
  rw [ite_true_ext h34]; simp

private theorem getFam4E_0 (g : Tuple4 EvenFam8) : getFam4 g fin4E_0 = g.1 := rfl
private theorem getFam4E_1 (g : Tuple4 EvenFam8) : getFam4 g fin4E_1 = g.2.1 := rfl
private theorem getFam4E_2 (g : Tuple4 EvenFam8) : getFam4 g fin4E_2 = g.2.2.1 := rfl
private theorem getFam4E_3 (g : Tuple4 EvenFam8) : getFam4 g fin4E_3 = g.2.2.2 := rfl

private theorem alignEven4ToFams_ext (s₀ s₁ s₂ s₃ : List Nat)
    (hvb : ValidBranches [s₀, s₁, s₂, s₃])
    (hev : s₀.length % 2 = 0 ∧ s₁.length % 2 = 0 ∧ s₂.length % 2 = 0 ∧ s₃.length % 2 = 0)
    (g : Tuple4 EvenFam8)
    (hsort : sortFam4 (classifyEven8 s₀).1 (classifyEven8 s₁).1 (classifyEven8 s₂).1 (classifyEven8 s₃).1 =
             sortFam4 g.1 g.2.1 g.2.2.1 g.2.2.2) :
    ∃ (b : Tuple4 (List Nat)) (aVec bVec : Fin 4 → Nat),
      BranchEquiv [s₀, s₁, s₂, s₃] (listOf4 b) ∧
      ValidBranches (listOf4 b) ∧
      (countO b.1 = (getFam4 g fin4E_0).baseO + (if (getFam4 g fin4E_0).hasO then 2 * aVec fin4E_0 else 0) ∧
       countE b.1 = (getFam4 g fin4E_0).baseE + (if (getFam4 g fin4E_0).hasE then 4 * bVec fin4E_0 else 0)) ∧
      (countO b.2.1 = (getFam4 g fin4E_1).baseO + (if (getFam4 g fin4E_1).hasO then 2 * aVec fin4E_1 else 0) ∧
       countE b.2.1 = (getFam4 g fin4E_1).baseE + (if (getFam4 g fin4E_1).hasE then 4 * bVec fin4E_1 else 0)) ∧
      (countO b.2.2.1 = (getFam4 g fin4E_2).baseO + (if (getFam4 g fin4E_2).hasO then 2 * aVec fin4E_2 else 0) ∧
       countE b.2.2.1 = (getFam4 g fin4E_2).baseE + (if (getFam4 g fin4E_2).hasE then 4 * bVec fin4E_2 else 0)) ∧
      (countO b.2.2.2 = (getFam4 g fin4E_3).baseO + (if (getFam4 g fin4E_3).hasO then 2 * aVec fin4E_3 else 0) ∧
       countE b.2.2.2 = (getFam4 g fin4E_3).baseE + (if (getFam4 g fin4E_3).hasE then 4 * bVec fin4E_3 else 0)) := by
  obtain ⟨b_tup, ⟨hlp⟩, hcodes⟩ :=
    alignTuple4ByKey (fun x => (classifyEven8 x).1.code) EvenFam8.code (s₀, s₁, s₂, s₃) g hsort
  have hbe : BranchEquiv [s₀, s₁, s₂, s₃] (listOf4 b_tup) := .perm hlp
  have hvb' : ValidBranches (listOf4 b_tup) := hbe.valid hvb
  have hev' : ∀ x ∈ listOf4 b_tup, x.length % 2 = 0 := by
    intro x hx
    have hx0 := hlp.mem_iff.mpr hx
    simp [listOf4] at hx0
    rcases hx0 with rfl | rfl | rfl | rfl
    · exact hev.1
    · exact hev.2.1
    · exact hev.2.2.1
    · exact hev.2.2.2
  rcases b_tup with ⟨b0, b1, b2, b3⟩
  dsimp [mapTuple4] at hcodes
  injection hcodes with hc0 hr1
  injection hr1 with hc1 hr2
  injection hr2 with hc2 hc3
  have hf0 := evenFam8_code_inj_ext hc0
  have hf1 := evenFam8_code_inj_ext hc1
  have hf2 := evenFam8_code_inj_ext hc2
  have hf3 := evenFam8_code_inj_ext hc3
  let getB := fun k => match k with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
  let aVec : Fin 4 → Nat := fun i => (classifyEven8 (getB i.val)).2.1
  let bVec : Fin 4 → Nat := fun i => (classifyEven8 (getB i.val)).2.2
  refine ⟨(b0, b1, b2, b3), aVec, bVec, hbe, hvb', ?_, ?_, ?_, ?_⟩
  · have hsp := classifyEven8_spec b0 (hvb' b0 (by simp [listOf4])).1 (hev' b0 (by simp [listOf4]))
    rw [getFam4E_0, ← hf0]; exact hsp.2
  · have hsp := classifyEven8_spec b1 (hvb' b1 (by simp [listOf4])).1 (hev' b1 (by simp [listOf4]))
    rw [getFam4E_1, ← hf1]; exact hsp.2
  · have hsp := classifyEven8_spec b2 (hvb' b2 (by simp [listOf4])).1 (hev' b2 (by simp [listOf4]))
    rw [getFam4E_2, ← hf2]; exact hsp.2
  · have hsp := classifyEven8_spec b3 (hvb' b3 (by simp [listOf4])).1 (hev' b3 (by simp [listOf4]))
    rw [getFam4E_3, ← hf3]; exact hsp.2

private theorem gw_nonempty_of_valid_ext : {steps : List (Nat × Nat)} →
    validGSteps steps = true → 2 ≤ (gadgetWord steps).length
  | [], h => by simp [validGSteps, validGStepsAux] at h
  | [(v, extra)], h => by
      simp only [validGSteps, validGStepsAux, decide_eq_true_eq] at h
      rcases h with ⟨_, _, _, h14, _, _⟩
      cases h14
  | (v, extra) :: next :: rest, h => by
      obtain ⟨_, h2qr, _⟩ := gadgetWord_props h
      simp only [validGSteps, validGStepsAux, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨_, _, hv1, hv4, _, hv_ne, hdep⟩, _⟩
      have hv24 : v = 2 ∨ v = 4 := by omega
      have hqr : 1 ≤ (qrOwners 0 1 ((v, extra) :: next :: rest)).length := by
        rcases hv24 with rfl | rfl <;> (dsimp [qrOwners, stepQr, gHigher, natDist]; simp; omega)
      omega

private theorem oddItems_props_ext : (B : List (List Nat)) →
    ValidBranches B → (∀ s ∈ B, s.length % 2 = 1) →
    planBranches (B.map Stage1Item.odd) = B ∧
    planParWord (B.map Stage1Item.odd) = parFlat B ∧
    (∀ it ∈ B.map Stage1Item.odd, it.Valid)
  | [], _, _ => ⟨rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | s :: bs, hvb, hodd => by
      obtain ⟨hb_r, hp_r, hv_r⟩ := oddItems_props_ext bs
        (fun t ht => hvb t (List.mem_cons_of_mem _ ht))
        (fun t ht => hodd t (List.mem_cons_of_mem _ ht))
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, planBranches_cons, hb_r]; rfl
      · rw [List.map_cons, planParWord_cons, hp_r, parFlat_cons]; rfl
      · intro it hit
        rcases List.mem_cons.mp hit with rfl | hr
        · exact ⟨fun t ht => by simp at ht; rw [ht]; exact hvb s List.mem_cons_self,
                 hodd s List.mem_cons_self⟩
        · exact hv_r it hr

private theorem filter_even_map_stars_ext : (A : List BranchA) →
    ((A.map BranchA.stars).filter (fun s => decide (s.length % 2 = 0))).length =
      (A.filter (fun b => b.stars.length % 2 = 0)).length
  | [] => rfl
  | b :: bs => by
      dsimp only [List.map_cons, List.filter]
      by_cases h : b.stars.length % 2 = 0 <;> simp [h, filter_even_map_stars_ext bs]

private theorem list_eq_four_of_len_ext {α : Type} : (xs : List α) → xs.length = 4 →
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3]
  | [x0, x1, x2, x3], _ => ⟨x0, x1, x2, x3, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

/-! ## 2. Theorem Q3: Complete-Tree `E_A = 4t` Generalization of Theorem Q -/

private def isOddECode (c : Nat) : Nat := if c = 2 ∨ c = 5 then 1 else 0

private def isNice4Profile (t1 t2 t3 t4 : Nat) : Bool :=
  decide ((isOddECode t1 + isOddECode t2 + isOddECode t3 + isOddECode t4) % 2 = 0) &&
  decide ((t1, t2, t3, t4) ≠ (1, 1, 3, 6)) &&
  decide ((t1, t2, t3, t4) ≠ (3, 3, 3, 6)) &&
  decide ((t1, t2, t3, t4) ≠ (3, 6, 6, 6))

private def locIsFirst (loc : Option (Nat × Nat)) : Bool :=
  match loc with
  | some (cid, idx) =>
      match getC62RowOpt cid idx with
      | some row => row.isFirst
      | none => false
  | none => false

private def checkNice4Entry (entry : (Nat × Nat × Nat × Nat) × Witness4) : Bool :=
  let (t1, t2, t3, t4) := entry.1
  if isNice4Profile t1 t2 t3 t4 then
    locIsFirst entry.2.1 || locIsFirst entry.2.2.1 ||
    locIsFirst entry.2.2.2.1 || locIsFirst entry.2.2.2.2
  else true

private theorem c62_nice4_0_0 : c62ProfWitness_0_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_0_1 : c62ProfWitness_0_1.all checkNice4Entry = true := by decide
private theorem c62_nice4_1_0 : c62ProfWitness_1_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_1_1 : c62ProfWitness_1_1.all checkNice4Entry = true := by decide
private theorem c62_nice4_2_0 : c62ProfWitness_2_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_2_1 : c62ProfWitness_2_1.all checkNice4Entry = true := by decide
private theorem c62_nice4_3_0 : c62ProfWitness_3_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_3_1 : c62ProfWitness_3_1.all checkNice4Entry = true := by decide
private theorem c62_nice4_4_0 : c62ProfWitness_4_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_4_1 : c62ProfWitness_4_1.all checkNice4Entry = true := by decide
private theorem c62_nice4_5_0 : c62ProfWitness_5_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_5_1 : c62ProfWitness_5_1.all checkNice4Entry = true := by decide
private theorem c62_nice4_6_0 : c62ProfWitness_6_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_6_1 : c62ProfWitness_6_1.all checkNice4Entry = true := by decide
private theorem c62_nice4_7_0 : c62ProfWitness_7_0.all checkNice4Entry = true := by decide
private theorem c62_nice4_7_1 : c62ProfWitness_7_1.all checkNice4Entry = true := by decide

private theorem getC62ProfWitness_nice4 (t1 : Nat) (ht1 : t1 < 8) (hi : Bool) :
    (getC62ProfWitness t1 hi).all checkNice4Entry = true := by
  rcases t1 with _ | _ | _ | _ | _ | _ | _ | _ | t1
  · cases hi; exact c62_nice4_0_0; exact c62_nice4_0_1
  · cases hi; exact c62_nice4_1_0; exact c62_nice4_1_1
  · cases hi; exact c62_nice4_2_0; exact c62_nice4_2_1
  · cases hi; exact c62_nice4_3_0; exact c62_nice4_3_1
  · cases hi; exact c62_nice4_4_0; exact c62_nice4_4_1
  · cases hi; exact c62_nice4_5_0; exact c62_nice4_5_1
  · cases hi; exact c62_nice4_6_0; exact c62_nice4_6_1
  · cases hi; exact c62_nice4_7_0; exact c62_nice4_7_1
  · omega

private theorem lookup_c62_witness_ext (t1 t2 t3 t4 r : Nat)
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h34 : t3 ≤ t4) (h4 : t4 < 8) (hr : r < 4) :
    ∃ wopt : Option (Nat × Nat), checkWitnessOpt t1 t2 t3 t4 r wopt = true := by
  have ht1 : t1 < 8 := by omega
  let hi := decide (2 ≤ t2)
  have hmem_k : (t1, t2, t3, t4) ∈ (getC62ProfWitness t1 hi).map Prod.fst := by
    rw [getC62ProfWitness_keys t1 ht1 hi]
    exact mem_profKeysHalf_ext h12 h23 h34 h4
  rcases List.mem_map.mp hmem_k with ⟨⟨p, w4⟩, hmem_pw, hp_eq⟩
  dsimp at hp_eq; subst hp_eq
  have hw4_ok := List.all_eq_true.mp (getC62ProfWitness_valid t1 ht1 hi) ((t1, t2, t3, t4), w4) hmem_pw
  unfold checkProfileWitness4 at hw4_ok
  simp only [Bool.and_eq_true] at hw4_ok
  rcases hw4_ok with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · exact ⟨w4.1, hr0⟩
  · exact ⟨w4.2.1, hr1⟩
  · exact ⟨w4.2.2.1, hr2⟩
  · exact ⟨w4.2.2.2, hr3⟩

private theorem extract_first_row_of_loc {t1 t2 t3 t4 r : Nat} {wopt : Option (Nat × Nat)}
    (hw : checkWitnessOpt t1 t2 t3 t4 r wopt = true) (hf : locIsFirst wopt = true) :
    ∃ row : C62Row, checkC62Row row = true ∧ row.isFirst = true ∧
      sortFam4 row.fams.1 row.fams.2.1 row.fams.2.2.1 row.fams.2.2.2 = (t1, t2, t3, t4) := by
  cases wopt with
  | none => cases hf
  | some loc =>
      rcases loc with ⟨cid, idx⟩
      unfold checkWitnessOpt at hw; unfold locIsFirst at hf
      dsimp only at hw hf
      cases hrow : getC62RowOpt cid idx with
      | none => rw [hrow] at hf; cases hf
      | some row =>
          rw [hrow] at hw hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          exact ⟨row, getC62RowOpt_valid hrow, hf, hw.1⟩

private theorem lookup_nice_first_row (t1 t2 t3 t4 : Nat)
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h34 : t3 ≤ t4) (h4 : t4 < 8)
    (hnice : isNice4Profile t1 t2 t3 t4 = true) :
    ∃ row : C62Row, checkC62Row row = true ∧ row.isFirst = true ∧
      sortFam4 row.fams.1 row.fams.2.1 row.fams.2.2.1 row.fams.2.2.2 = (t1, t2, t3, t4) := by
  have ht1 : t1 < 8 := by omega
  let hi := decide (2 ≤ t2)
  have hmem_k : (t1, t2, t3, t4) ∈ (getC62ProfWitness t1 hi).map Prod.fst := by
    rw [getC62ProfWitness_keys t1 ht1 hi]
    exact mem_profKeysHalf_ext h12 h23 h34 h4
  rcases List.mem_map.mp hmem_k with ⟨⟨p, w4⟩, hmem_pw, hp_eq⟩
  dsimp at hp_eq; subst hp_eq
  have hw4_ok := List.all_eq_true.mp (getC62ProfWitness_valid t1 ht1 hi) ((t1, t2, t3, t4), w4) hmem_pw
  have hw4_n := List.all_eq_true.mp (getC62ProfWitness_nice4 t1 ht1 hi) ((t1, t2, t3, t4), w4) hmem_pw
  unfold checkProfileWitness4 at hw4_ok
  unfold checkNice4Entry at hw4_n
  dsimp only at hw4_n
  simp only [Bool.and_eq_true] at hw4_ok
  rw [hnice, ite_true_ext rfl] at hw4_n
  simp only [Bool.or_eq_true] at hw4_n
  rcases hw4_ok with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
  rcases hw4_n with ((h0 | h1) | h2) | h3
  · exact extract_first_row_of_loc hr0 h0
  · exact extract_first_row_of_loc hr1 h1
  · exact extract_first_row_of_loc hr2 h2
  · exact extract_first_row_of_loc hr3 h3

/-- Expand any verified `C62Row` on 4 matching even-length branches into a valid `Stage1Item.block4`. -/
private theorem c62Row_to_block4 (s₀ s₁ s₂ s₃ : List Nat)
    (hvb4 : ValidBranches [s₀, s₁, s₂, s₃])
    (hev4 : s₀.length % 2 = 0 ∧ s₁.length % 2 = 0 ∧ s₂.length % 2 = 0 ∧ s₃.length % 2 = 0)
    (row : C62Row) (hrow_ok : checkC62Row row = true)
    (hsort_eq : sortFam4 (classifyEven8 s₀).1 (classifyEven8 s₁).1 (classifyEven8 s₂).1 (classifyEven8 s₃).1 =
                sortFam4 row.fams.1 row.fams.2.1 row.fams.2.2.1 row.fams.2.2.2) :
    ∃ (it4 : Stage1Item) (aVec bVec : Fin 4 → Nat),
      BranchEquiv [s₀, s₁, s₂, s₃] it4.branches ∧
      it4.Valid ∧
      2 ≤ it4.parWord.length ∧
      evalSymWord aVec bVec (applyPumpSym (row.cw0.map litOfPar) row.pumpOps) = it4.parWord ∧
      (if row.isFirst then row.termAtom = none else row.rOpt.isSome ∧ (row.termAtom.isSome ∨ row.niceAtoms ≠ [])) ∧
      symAtomsValid row.niceAtoms row.termAtom = true ∧
      symAtomsWord row.niceAtoms row.termAtom =
        List.replicate (if row.isFirst then 0 else row.rOpt.getD 0) .litE ++
          applyPumpSym (row.cw0.map litOfPar) row.pumpOps := by
  obtain ⟨b_tup, aVec, bVec, hbe4, hvb_btup, hb0, hb1, hb2, hb3⟩ :=
    alignEven4ToFams_ext s₀ s₁ s₂ s₃ hvb4 hev4 row.fams hsort_eq
  unfold checkC62Row at hrow_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow_ok
  rcases hrow_ok with ⟨⟨⟨⟨⟨⟨⟨hvg0, hlen0⟩, hmode_ok⟩, hbase_cnt⟩, hv_sites⟩, hv_vars⟩, hsym_val⟩, hsym_eq⟩
  obtain ⟨hpar_ops, hextra_cnt⟩ := checkPumpVarsMatchFams_sound aVec bVec row.fams row.pumpOps hv_vars
  let sites := row.pumpOps.map Prod.fst
  let deltas := row.pumpOps.map (fun (_, vk) => vk.evalDelta aVec bVec)
  have hzip_eq : List.zip sites deltas = evalPumpOps aVec bVec row.pumpOps := by
    dsimp [sites, deltas, evalPumpOps]
    induction row.pumpOps with
    | nil => rfl
    | cons x xs ih => simp [ih]
  obtain ⟨hvg', hlen', _, hcnt_pumped⟩ :=
    pumpGOps_sound hvg0 hlen0 sites deltas (by simp [sites, deltas]) hv_sites
  rw [hzip_eq] at hvg' hlen' hcnt_pumped
  let steps' := applyPumpSteps row.steps (evalPumpOps aVec bVec row.pumpOps)
  let cw' := applyPumpCW row.cw0 (evalPumpOps aVec bVec row.pumpOps)
  have hcw'_eval : evalSymWord aVec bVec (applyPumpSym (row.cw0.map litOfPar) row.pumpOps) = cw' :=
    evalSymWord_applyPumpSym aVec bVec row.cw0 row.pumpOps hlen0 hv_sites hpar_ops
  have hcw'_ge2 : 2 ≤ cw'.length := by rw [← hlen']; exact gw_nonempty_of_valid_ext hvg'
  have hit4_valid : (Stage1Item.block4 steps' b_tup.1 b_tup.2.1 b_tup.2.2.1 b_tup.2.2.2 cw').Valid := by
    have hbase0 := hbase_cnt fin4E_0 (by decide); have hbase1 := hbase_cnt fin4E_1 (by decide)
    have hbase2 := hbase_cnt fin4E_2 (by decide); have hbase3 := hbase_cnt fin4E_3 (by decide)
    have hex0 := hextra_cnt fin4E_0; have hex1 := hextra_cnt fin4E_1
    have hex2 := hextra_cnt fin4E_2; have hex3 := hextra_cnt fin4E_3
    change countPar .o (demandOf 1 _ _) = _ ∧ countPar .e (demandOf 1 _ _) = _ at hbase0
    change countPar .o (demandOf 2 _ _) = _ ∧ countPar .e (demandOf 2 _ _) = _ at hbase1
    change countPar .o (demandOf 3 _ _) = _ ∧ countPar .e (demandOf 3 _ _) = _ at hbase2
    change countPar .o (demandOf 4 _ _) = _ ∧ countPar .e (demandOf 4 _ _) = _ at hbase3
    change pumpedExtraCount 1 .o _ = _ ∧ pumpedExtraCount 1 .e _ = _ at hex0
    change pumpedExtraCount 2 .o _ = _ ∧ pumpedExtraCount 2 .e _ = _ at hex1
    change pumpedExtraCount 3 .o _ = _ ∧ pumpedExtraCount 3 .e _ = _ at hex2
    change pumpedExtraCount 4 .o _ = _ ∧ pumpedExtraCount 4 .e _ = _ at hex3
    have hp0 := hcnt_pumped 1; have hp1 := hcnt_pumped 2
    have hp2 := hcnt_pumped 3; have hp3 := hcnt_pumped 4
    dsimp only [Stage1Item.Valid, listOf4, steps', cw'] at hvb_btup ⊢
    exact ⟨hvg', hvb_btup, hlen',
      by rw [hb0.1, hp0.1, hbase0.1, hex0.1], by rw [hb0.2, hp0.2, hbase0.2, hex0.2],
      by rw [hb1.1, hp1.1, hbase1.1, hex1.1], by rw [hb1.2, hp1.2, hbase1.2, hex1.2],
      by rw [hb2.1, hp2.1, hbase2.1, hex2.1], by rw [hb2.2, hp2.2, hbase2.2, hex2.2],
      by rw [hb3.1, hp3.1, hbase3.1, hex3.1], by rw [hb3.2, hp3.2, hbase3.2, hex3.2]⟩
  have hmode_prop : if row.isFirst then row.termAtom = none
      else row.rOpt.isSome ∧ (row.termAtom.isSome ∨ row.niceAtoms ≠ []) := by
    cases hfi : row.isFirst <;> simp_all
  exact ⟨.block4 steps' b_tup.1 b_tup.2.1 b_tup.2.2.1 b_tup.2.2.2 cw',
    aVec, bVec, hbe4, hit4_valid, hcw'_ge2, hcw'_eval, hmode_prop, hsym_val, hsym_eq⟩

/-! ### Pure-Arithmetic Pigeonhole for Peeling a Strictly Nice `FIRST` 4-Block (`k ≥ 6`) -/

private def countCodeEq (c : Nat) (x y z w : Nat) : Nat :=
  (if x = c then 1 else 0) + (if y = c then 1 else 0) +
  (if z = c then 1 else 0) + (if w = c then 1 else 0)

private theorem sort4Codes_countEq (c c0 c1 c2 c3 : Nat) :
    let t := sort4Codes c0 c1 c2 c3
    countCodeEq c t.1 t.2.1 t.2.2.1 t.2.2.2 = countCodeEq c c0 c1 c2 c3 := by
  unfold sort4Codes countCodeEq
  have s1 := sort2Nat_rel_ext c0 c1; rcases hp1 : sort2Nat c0 c1 with ⟨a1, b1⟩; rw [hp1] at s1; dsimp only at s1 ⊢
  have s2 := sort2Nat_rel_ext c2 c3; rcases hp2 : sort2Nat c2 c3 with ⟨c1', d1⟩; rw [hp2] at s2; dsimp only at s2 ⊢
  have s3 := sort2Nat_rel_ext a1 c1'; rcases hp3 : sort2Nat a1 c1' with ⟨a2, c2'⟩; rw [hp3] at s3; dsimp only at s3 ⊢
  have s4 := sort2Nat_rel_ext b1 d1; rcases hp4 : sort2Nat b1 d1 with ⟨b2, d2⟩; rw [hp4] at s4; dsimp only at s4 ⊢
  have s5 := sort2Nat_rel_ext b2 c2'; rcases hp5 : sort2Nat b2 c2' with ⟨b3, c3'⟩; rw [hp5] at s5; dsimp only at s5 ⊢
  rcases s1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
  rcases s2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
  rcases s3 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
  rcases s4 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
  rcases s5 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega

private theorem isOddE_split (x : Nat) :
    isOddECode x = (if x = 2 then 1 else 0) + (if x = 5 then 1 else 0) := by
  unfold isOddECode
  by_cases h2 : x = 2
  · subst h2; rfl
  · by_cases h5 : x = 5
    · subst h5; rfl
    · simp [h2, h5]

private theorem sort4Codes_isOddESum (c0 c1 c2 c3 : Nat) :
    let t := sort4Codes c0 c1 c2 c3
    isOddECode t.1 + isOddECode t.2.1 + isOddECode t.2.2.1 + isOddECode t.2.2.2 =
    isOddECode c0 + isOddECode c1 + isOddECode c2 + isOddECode c3 := by
  have h2 := sort4Codes_countEq 2 c0 c1 c2 c3
  have h5 := sort4Codes_countEq 5 c0 c1 c2 c3
  dsimp only [countCodeEq] at h2 h5 ⊢
  simp only [isOddE_split]
  omega

private theorem sum_count136_le (x : Nat) :
    (if x = 1 then 1 else 0) + (if x = 3 then 1 else 0) + (if x = 6 then 1 else 0) ≤ 1 := by
  by_cases h1 : x = 1
  · subst h1; decide
  · by_cases h3 : x = 3
    · subst h3; decide
    · by_cases h6 : x = 6
      · subst h6; decide
      · simp [h1, h3, h6]

private theorem isNice4_of_even_and_ne136 (c0 c1 c2 c3 : Nat)
    (heven : (isOddECode c0 + isOddECode c1 + isOddECode c2 + isOddECode c3) % 2 = 0)
    (h1 : c0 ≠ 1) (h3 : c0 ≠ 3) (h6 : c0 ≠ 6) :
    let t := sort4Codes c0 c1 c2 c3
    isNice4Profile t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
  have hodd := sort4Codes_isOddESum c0 c1 c2 c3
  have hc1 := sort4Codes_countEq 1 c0 c1 c2 c3
  have hc3 := sort4Codes_countEq 3 c0 c1 c2 c3
  have hc6 := sort4Codes_countEq 6 c0 c1 c2 c3
  have hs0 : countCodeEq 1 c0 c1 c2 c3 + countCodeEq 3 c0 c1 c2 c3 + countCodeEq 6 c0 c1 c2 c3 ≤ 3 := by
    have b1 := sum_count136_le c1; have b2 := sum_count136_le c2; have b3 := sum_count136_le c3
    unfold countCodeEq; simp only [h1, h3, h6, ite_false]; omega
  rcases ht : sort4Codes c0 c1 c2 c3 with ⟨t1, t2, t3, t4⟩
  rw [ht] at hodd hc1 hc3 hc6
  dsimp only at hodd hc1 hc3 hc6 ⊢
  unfold isNice4Profile
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
  · intro heq; cases heq; change 2 = _ at hc1; change 1 = _ at hc3; change 1 = _ at hc6; omega
  · intro heq; cases heq; change 3 = _ at hc3; change 1 = _ at hc6; omega
  · intro heq; cases heq; change 1 = _ at hc3; change 3 = _ at hc6; omega

private theorem list_eq_cons_of_ge1 {α : Type} : (xs : List α) → 1 ≤ xs.length →
    ∃ a r, xs = a :: r
  | a :: r, _ => ⟨a, r, rfl⟩
  | [], h => by simp at h

private theorem list_eq_cons2_of_ge2 {α : Type} : (xs : List α) → 2 ≤ xs.length →
    ∃ a b r, xs = a :: b :: r
  | a :: b :: r, _ => ⟨a, b, r, rfl⟩
  | [], h | [_], h => by simp at h; try omega

private theorem list_eq_cons3_of_ge3 {α : Type} : (xs : List α) → 3 ≤ xs.length →
    ∃ a b c r, xs = a :: b :: c :: r
  | a :: b :: c :: r, _ => ⟨a, b, c, r, rfl⟩
  | [], h | [_], h | [_, _], h => by simp at h; try omega

private theorem list_eq_cons4_of_ge4 {α : Type} : (xs : List α) → 4 ≤ xs.length →
    ∃ a b c d r, xs = a :: b :: c :: d :: r
  | a :: b :: c :: d :: r, _ => ⟨a, b, c, d, r, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h => by simp at h; try omega

private def lperm_split22 {α : Type} (a b c d : α) (r₁ r₂ : List α) :
    LPerm ((a :: b :: r₁) ++ (c :: d :: r₂)) ([a, b, c, d] ++ (r₁ ++ r₂)) := by
  have h1 : (a :: b :: r₁) ++ (c :: d :: r₂) = [a, b] ++ (r₁ ++ ([c, d] ++ r₂)) := by simp
  have h2 : [a, b, c, d] ++ (r₁ ++ r₂) = [a, b] ++ (([c, d] ++ r₁) ++ r₂) := by simp
  rw [h1, h2]
  apply LPerm.append (LPerm.refl _)
  rw [← List.append_assoc]
  exact LPerm.append (LPerm.appendComm r₁ [c, d]) (LPerm.refl _)

private def lperm_split13 {α : Type} (a b c d : α) (r₁ r₂ : List α) :
    LPerm ((a :: r₁) ++ (b :: c :: d :: r₂)) ([a, b, c, d] ++ (r₁ ++ r₂)) := by
  have h1 : (a :: r₁) ++ (b :: c :: d :: r₂) = [a] ++ (r₁ ++ ([b, c, d] ++ r₂)) := by simp
  have h2 : [a, b, c, d] ++ (r₁ ++ r₂) = [a] ++ (([b, c, d] ++ r₁) ++ r₂) := by simp
  rw [h1, h2]
  apply LPerm.append (LPerm.refl _)
  rw [← List.append_assoc]
  exact LPerm.append (LPerm.appendComm r₁ [b, c, d]) (LPerm.refl _)

private def lperm_split31 {α : Type} (a b c d : α) (r₁ r₂ : List α) :
    LPerm ((a :: b :: c :: r₁) ++ (d :: r₂)) ([a, b, c, d] ++ (r₁ ++ r₂)) := by
  have h1 : (a :: b :: c :: r₁) ++ (d :: r₂) = [a, b, c] ++ (r₁ ++ ([d] ++ r₂)) := by simp
  have h2 : [a, b, c, d] ++ (r₁ ++ r₂) = [a, b, c] ++ (([d] ++ r₁) ++ r₂) := by simp
  rw [h1, h2]
  apply LPerm.append (LPerm.refl _)
  rw [← List.append_assoc]
  exact LPerm.append (LPerm.appendComm r₁ [d]) (LPerm.refl _)

private def famCode (s : List Nat) : Nat := (classifyEven8 s).1.code

/-- **Q3 Pigeonhole Lemma (`k ≥ 6`)**: Every list of `≥ 6` even-length branches contains
    4 branches whose sorted `EvenFam8` 4-profile satisfies `isNice4Profile`. -/
private theorem peelNice4_of_ge6 (xs : List (List Nat)) (hge : 6 ≤ xs.length) :
    ∃ (s0 s1 s2 s3 : List Nat) (rest : List (List Nat)),
      Nonempty (LPerm xs ([s0, s1, s2, s3] ++ rest)) ∧
      let t := sort4Codes (famCode s0) (famCode s1) (famCode s2) (famCode s3)
      isNice4Profile t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
  let pO := fun s : List Nat => decide (famCode s = 2 ∨ famCode s = 5)
  let O := xs.filter pO
  let E := xs.filter (fun s => !pO s)
  have hlpOE : LPerm xs (O ++ E) := LPerm.filterPartition pO xs
  have hlenOE : O.length + E.length = xs.length := by rw [← List.length_append, ← hlpOE.length_eq]
  have hO_odd : ∀ s ∈ O, isOddECode (famCode s) = 1 ∧ famCode s ≠ 1 ∧ famCode s ≠ 3 ∧ famCode s ≠ 6 := by
    intro s hs
    have h := of_decide_eq_true (List.mem_filter.mp hs).2
    rcases h with h2 | h5
    · rw [h2]; decide
    · rw [h5]; decide
  have hE_ev : ∀ s ∈ E, isOddECode (famCode s) = 0 := by
    intro s hs
    have hn : (!pO s) = true := (List.mem_filter.mp hs).2
    dsimp [pO] at hn; unfold isOddECode
    by_cases h : famCode s = 2 ∨ famCode s = 5
    · simp [h] at hn
    · simp [h]
  by_cases hO4 : 4 ≤ O.length
  · obtain ⟨a, b, c, d, rO, hOeq⟩ := list_eq_cons4_of_ge4 O hO4
    have ha := hO_odd a (by rw [hOeq]; simp)
    have hb := hO_odd b (by rw [hOeq]; simp)
    have hc := hO_odd c (by rw [hOeq]; simp)
    have hd := hO_odd d (by rw [hOeq]; simp)
    refine ⟨a, b, c, d, rO ++ E, ⟨by rw [hOeq] at hlpOE; simpa using hlpOE⟩, ?_⟩
    exact isNice4_of_even_and_ne136 _ _ _ _ (by omega) ha.2.1 ha.2.2.1 ha.2.2.2
  by_cases hO2 : 2 ≤ O.length
  · have hE2 : 2 ≤ E.length := by omega
    obtain ⟨a, b, rO, hOeq⟩ := list_eq_cons2_of_ge2 O hO2
    obtain ⟨c, d, rE, hEeq⟩ := list_eq_cons2_of_ge2 E hE2
    have ha := hO_odd a (by rw [hOeq]; simp)
    have hb := hO_odd b (by rw [hOeq]; simp)
    have hc := hE_ev c (by rw [hEeq]; simp)
    have hd := hE_ev d (by rw [hEeq]; simp)
    refine ⟨a, b, c, d, rO ++ rE, ⟨by rw [hOeq, hEeq] at hlpOE; exact .trans hlpOE (lperm_split22 a b c d rO rE)⟩, ?_⟩
    exact isNice4_of_even_and_ne136 _ _ _ _ (by omega) ha.2.1 ha.2.2.1 ha.2.2.2
  -- Now `O.length ≤ 1`, so `E.length ≥ 5`. All 4-subsets of `E` have even odd-e count `0`.
  have hE5 : 5 ≤ E.length := by omega
  have hlpEO : LPerm xs (E ++ O) := .trans hlpOE (LPerm.appendComm O E)
  let pBad := fun s : List Nat => decide (famCode s = 1 ∨ famCode s = 3 ∨ famCode s = 6)
  let G := E.filter (fun s => !pBad s)
  let B := E.filter pBad
  have hlpGB : LPerm E (G ++ B) := by
    have h := LPerm.filterPartition (fun s => !pBad s) E
    have hB : E.filter (fun s => !(!pBad s)) = B := by
      dsimp [B]; congr 1; funext s; simp
    rw [hB] at h; exact h
  have hlenGB : G.length + B.length = E.length := by rw [← List.length_append, ← hlpGB.length_eq]
  have hG_prop : ∀ s ∈ G, famCode s ≠ 1 ∧ famCode s ≠ 3 ∧ famCode s ≠ 6 ∧ isOddECode (famCode s) = 0 := by
    intro s hs
    have h1 := List.mem_filter.mp hs
    have hn : (!pBad s) = true := h1.2
    dsimp [pBad] at hn
    refine ⟨?_, ?_, ?_, hE_ev s h1.1⟩
    · intro h; simp [h] at hn
    · intro h; simp [h] at hn
    · intro h; simp [h] at hn
  by_cases hG1 : 1 ≤ G.length
  · obtain ⟨a, rG, hGeq⟩ := list_eq_cons_of_ge1 G hG1
    obtain ⟨b, c, d, rRest, hReq⟩ := list_eq_cons3_of_ge3 (rG ++ B) (by rw [List.length_append]; rw [hGeq, List.length_cons] at hlenGB; omega)
    have hlp_tot : LPerm xs ([a, b, c, d] ++ (rRest ++ O)) := by
      have h1 : LPerm E (a :: (rG ++ B)) := by rw [hGeq] at hlpGB; simpa using hlpGB
      rw [hReq] at h1
      have h2 := LPerm.append h1 (LPerm.refl O)
      simpa using LPerm.trans hlpEO h2
    have ha := hG_prop a (by rw [hGeq]; simp)
    have hmemE : ∀ z ∈ [b, c, d], z ∈ E := fun z hz => by
      have h1 : z ∈ rG ++ B := by
        rw [hReq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> simp
      rcases List.mem_append.mp h1 with hg | hb
      · have hg' : z ∈ G := by rw [hGeq]; exact List.mem_cons_of_mem _ hg
        exact (List.mem_filter.mp hg').1
      · exact (List.mem_filter.mp hb).1
    have hb := hE_ev b (hmemE b (by simp))
    have hc := hE_ev c (hmemE c (by simp))
    have hd := hE_ev d (hmemE d (by simp))
    refine ⟨a, b, c, d, rRest ++ O, ⟨hlp_tot⟩, ?_⟩
    exact isNice4_of_even_and_ne136 _ _ _ _ (by omega) ha.1 ha.2.1 ha.2.2.1
  -- Now `G = []`, so `B.length ≥ 5` and every element of `B` has `famCode ∈ {1, 3, 6}`.
  have hB5 : 5 ≤ B.length := by omega
  have hlpBO : LPerm xs (B ++ (G ++ O)) := by
    have h1 := LPerm.append (.trans hlpGB (LPerm.appendComm G B)) (LPerm.refl O)
    simpa [List.append_assoc] using LPerm.trans hlpEO h1
  let B1 := B.filter (fun s => decide (famCode s = 1))
  let B36 := B.filter (fun s => !decide (famCode s = 1))
  have hlp1_36 : LPerm B (B1 ++ B36) := LPerm.filterPartition (fun s => decide (famCode s = 1)) B
  have hB1_eq : ∀ s ∈ B1, famCode s = 1 := fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have hB36_eq : ∀ s ∈ B36, famCode s = 3 ∨ famCode s = 6 := by
    intro s hs
    have h := List.mem_filter.mp hs
    have hb := of_decide_eq_true (List.mem_filter.mp h.1).2
    by_cases h1 : famCode s = 1
    · simp [h1] at h
    · rcases hb with h1' | h3 | h6
      · exact absurd h1' h1
      · exact Or.inl h3
      · exact Or.inr h6
  have hlen1_36 : B1.length + B36.length = B.length := by rw [← List.length_append, ← hlp1_36.length_eq]
  have finishB : ∀ a b c d rest, LPerm B ([a, b, c, d] ++ rest) →
      (let t := sort4Codes (famCode a) (famCode b) (famCode c) (famCode d)
       isNice4Profile t.1 t.2.1 t.2.2.1 t.2.2.2 = true) →
      ∃ (s0 s1 s2 s3 : List Nat) (r : List (List Nat)),
        Nonempty (LPerm xs ([s0, s1, s2, s3] ++ r)) ∧
        let t := sort4Codes (famCode s0) (famCode s1) (famCode s2) (famCode s3)
        isNice4Profile t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
    intro a b c d rest hlpB hnice
    refine ⟨a, b, c, d, rest ++ (G ++ O), ⟨by
      have h := LPerm.append hlpB (LPerm.refl (G ++ O))
      simpa [List.append_assoc] using LPerm.trans hlpBO h⟩, hnice⟩
  by_cases h1_3 : 3 ≤ B1.length
  · obtain ⟨a, b, c, r1, h1eq⟩ := list_eq_cons3_of_ge3 B1 h1_3
    obtain ⟨d, rRest, hReq⟩ := list_eq_cons_of_ge1 (r1 ++ B36) (by rw [List.length_append]; rw [h1eq, List.length_cons, List.length_cons, List.length_cons] at hlen1_36; omega)
    have hlpB : LPerm B ([a, b, c, d] ++ rRest) := by
      rw [h1eq] at hlp1_36; simpa [hReq] using hlp1_36
    have fa := hB1_eq a (by rw [h1eq]; simp); have fb := hB1_eq b (by rw [h1eq]; simp); have fc := hB1_eq c (by rw [h1eq]; simp)
    have fd_m : d ∈ B := by
      have h1 : d ∈ r1 ++ B36 := by rw [hReq]; simp
      rcases List.mem_append.mp h1 with hr | h36
      · have hd' : d ∈ B1 := by rw [h1eq]; simp [hr]
        exact (List.mem_filter.mp hd').1
      · exact (List.mem_filter.mp h36).1
    have fd := of_decide_eq_true (List.mem_filter.mp fd_m).2
    exact finishB a b c d rRest hlpB (by dsimp only; rw [fa, fb, fc]; rcases fd with h | h | h <;> rw [h] <;> decide)
  let B3 := B36.filter (fun s => decide (famCode s = 3))
  let B6 := B36.filter (fun s => !decide (famCode s = 3))
  have hlp36 : LPerm B36 (B3 ++ B6) := LPerm.filterPartition (fun s => decide (famCode s = 3)) B36
  have hB3_eq : ∀ s ∈ B3, famCode s = 3 := fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have hB6_eq : ∀ s ∈ B6, famCode s = 6 := by
    intro s hs
    have h := List.mem_filter.mp hs
    have h36 := hB36_eq s h.1
    by_cases h3 : famCode s = 3
    · simp [h3] at h
    · rcases h36 with h3' | h6
      · exact absurd h3' h3
      · exact h6
  have hlen36 : B3.length + B6.length = B36.length := by rw [← List.length_append, ← hlp36.length_eq]
  have hlpB_136 : LPerm B (B1 ++ (B3 ++ B6)) := .trans hlp1_36 (LPerm.append (LPerm.refl B1) hlp36)
  by_cases h1_2 : 2 ≤ B1.length
  · obtain ⟨a, b, r1, h1eq⟩ := list_eq_cons2_of_ge2 B1 h1_2
    have fa := hB1_eq a (by rw [h1eq]; simp); have fb := hB1_eq b (by rw [h1eq]; simp)
    by_cases h3_2 : 2 ≤ B3.length
    · obtain ⟨c, d, r3, h3eq⟩ := list_eq_cons2_of_ge2 B3 h3_2
      have fc := hB3_eq c (by rw [h3eq]; simp); have fd := hB3_eq d (by rw [h3eq]; simp)
      rw [h1eq, h3eq] at hlpB_136
      have hlpB : LPerm B ([a, b, c, d] ++ (r1 ++ (r3 ++ B6))) := by
        have h : (a :: b :: r1) ++ ((c :: d :: r3) ++ B6) = (a :: b :: r1) ++ (c :: d :: (r3 ++ B6)) := by simp
        rw [h] at hlpB_136; exact .trans hlpB_136 (lperm_split22 a b c d r1 (r3 ++ B6))
      exact finishB a b c d _ hlpB (by dsimp only; rw [fa, fb, fc, fd]; decide)
    · have h6_2 : 2 ≤ B6.length := by omega
      obtain ⟨c, d, r6, h6eq⟩ := list_eq_cons2_of_ge2 B6 h6_2
      have fc := hB6_eq c (by rw [h6eq]; simp); have fd := hB6_eq d (by rw [h6eq]; simp)
      have hlpB_163 : LPerm B (B1 ++ (B6 ++ B3)) := .trans hlpB_136 (LPerm.append (LPerm.refl B1) (LPerm.appendComm B3 B6))
      rw [h1eq, h6eq] at hlpB_163
      have hlpB : LPerm B ([a, b, c, d] ++ (r1 ++ (r6 ++ B3))) := by
        have h : (a :: b :: r1) ++ ((c :: d :: r6) ++ B3) = (a :: b :: r1) ++ (c :: d :: (r6 ++ B3)) := by simp
        rw [h] at hlpB_163; exact .trans hlpB_163 (lperm_split22 a b c d r1 (r6 ++ B3))
      exact finishB a b c d _ hlpB (by dsimp only; rw [fa, fb, fc, fd]; decide)
  by_cases h1_1 : 1 ≤ B1.length
  · obtain ⟨a, r1, h1eq⟩ := list_eq_cons_of_ge1 B1 h1_1
    obtain ⟨b, c, d, r36, h36eq⟩ := list_eq_cons3_of_ge3 B36 (by omega)
    have fa := hB1_eq a (by rw [h1eq]; simp)
    have fb := hB36_eq b (by rw [h36eq]; simp); have fc := hB36_eq c (by rw [h36eq]; simp); have fd := hB36_eq d (by rw [h36eq]; simp)
    rw [h1eq, h36eq] at hlp1_36
    have hlpB : LPerm B ([a, b, c, d] ++ (r1 ++ r36)) := .trans hlp1_36 (lperm_split13 a b c d r1 r36)
    exact finishB a b c d _ hlpB
      (by dsimp only; rw [fa]; rcases fb with hb | hb <;> rcases fc with hc | hc <;> rcases fd with hd | hd <;> rw [hb, hc, hd] <;> decide)
  -- Now `B1 = []`, so `B3.length + B6.length ≥ 5`.
  have hlpB_36 : LPerm B (B3 ++ (B6 ++ B1)) := by
    have h1 := LPerm.trans hlpB_136 (LPerm.appendComm B1 (B3 ++ B6))
    simpa [List.append_assoc] using h1
  by_cases h3_4 : 4 ≤ B3.length
  · obtain ⟨a, b, c, d, r3, h3eq⟩ := list_eq_cons4_of_ge4 B3 h3_4
    have fa := hB3_eq a (by rw [h3eq]; simp); have fb := hB3_eq b (by rw [h3eq]; simp)
    have fc := hB3_eq c (by rw [h3eq]; simp); have fd := hB3_eq d (by rw [h3eq]; simp)
    rw [h3eq] at hlpB_36
    exact finishB a b c d _ (by simpa using hlpB_36) (by dsimp only; rw [fa, fb, fc, fd]; decide)
  by_cases h6_4 : 4 ≤ B6.length
  · obtain ⟨a, b, c, d, r6, h6eq⟩ := list_eq_cons4_of_ge4 B6 h6_4
    have fa := hB6_eq a (by rw [h6eq]; simp); have fb := hB6_eq b (by rw [h6eq]; simp)
    have fc := hB6_eq c (by rw [h6eq]; simp); have fd := hB6_eq d (by rw [h6eq]; simp)
    have hlpB_63 : LPerm B (B6 ++ (B3 ++ B1)) := by
      have h1 := LPerm.trans hlpB_136 (LPerm.append (LPerm.refl B1) (LPerm.appendComm B3 B6))
      simpa [List.append_assoc] using LPerm.trans h1 (LPerm.appendComm B1 (B6 ++ B3))
    rw [h6eq] at hlpB_63
    exact finishB a b c d _ (by simpa using hlpB_63) (by dsimp only; rw [fa, fb, fc, fd]; decide)
  · have h3_2 : 2 ≤ B3.length := by omega
    have h6_2 : 2 ≤ B6.length := by omega
    obtain ⟨a, b, r3, h3eq⟩ := list_eq_cons2_of_ge2 B3 h3_2
    obtain ⟨c, d, r6, h6eq⟩ := list_eq_cons2_of_ge2 B6 h6_2
    have fa := hB3_eq a (by rw [h3eq]; simp); have fb := hB3_eq b (by rw [h3eq]; simp)
    have fc := hB6_eq c (by rw [h6eq]; simp); have fd := hB6_eq d (by rw [h6eq]; simp)
    rw [h3eq, h6eq] at hlpB_36
    have hlpB : LPerm B ([a, b, c, d] ++ (r3 ++ (r6 ++ B1))) := by
      have h : (a :: b :: r3) ++ ((c :: d :: r6) ++ B1) = (a :: b :: r3) ++ (c :: d :: (r6 ++ B1)) := by simp
      rw [h] at hlpB_36; exact .trans hlpB_36 (lperm_split22 a b c d r3 (r6 ++ B1))
    exact finishB a b c d _ hlpB (by dsimp only; rw [fa, fb, fc, fd]; decide)

/-- Peel `k` strictly nice `FIRST` 4-blocks from `4k + 4` arbitrary even-length branches,
    leaving 4 even-length branches for the `Superdock62` tail. -/
private theorem peelNice4Blocks : (k : Nat) → (xs : List (List Nat)) →
    ValidBranches xs → (∀ s ∈ xs, s.length % 2 = 0) → xs.length = 4 * k + 4 →
    ∃ (plan_pre : List Stage1Item) (s0 s1 s2 s3 : List Nat),
      BranchEquiv xs (planBranches plan_pre ++ [s0, s1, s2, s3]) ∧
      ValidBranches [s0, s1, s2, s3] ∧
      (s0.length % 2 = 0 ∧ s1.length % 2 = 0 ∧ s2.length % 2 = 0 ∧ s3.length % 2 = 0) ∧
      (∀ it ∈ plan_pre, it.Valid) ∧
      NiceChain (planParWord plan_pre)
  | 0, xs, hvb, hev, hlen => by
      obtain ⟨s0, s1, s2, s3, hEq⟩ := list_eq_four_of_len_ext xs hlen
      refine ⟨[], s0, s1, s2, s3, by rw [hEq]; exact .refl _, by rw [← hEq]; exact hvb,
        ⟨hev s0 (by rw [hEq]; simp), hev s1 (by rw [hEq]; simp),
         hev s2 (by rw [hEq]; simp), hev s3 (by rw [hEq]; simp)⟩,
        fun _ h => False.elim (List.not_mem_nil h), NiceChain.nil⟩
  | k + 1, xs, hvb, hev, hlen => by
      obtain ⟨a0, a1, a2, a3, rest, ⟨hlp⟩, hnice⟩ := peelNice4_of_ge6 xs (by omega)
      have hvb_ar : ValidBranches ([a0, a1, a2, a3] ++ rest) := (BranchEquiv.perm hlp).valid hvb
      have hvb4 : ValidBranches [a0, a1, a2, a3] := fun s hs => hvb_ar s (List.mem_append_left _ hs)
      have hvb_r : ValidBranches rest := fun s hs => hvb_ar s (List.mem_append_right _ hs)
      have hev_ar : ∀ s ∈ [a0, a1, a2, a3] ++ rest, s.length % 2 = 0 :=
        fun s hs => hev s (hlp.mem_iff.mpr hs)
      have hev4 : a0.length % 2 = 0 ∧ a1.length % 2 = 0 ∧ a2.length % 2 = 0 ∧ a3.length % 2 = 0 :=
        ⟨hev_ar a0 (by simp), hev_ar a1 (by simp), hev_ar a2 (by simp), hev_ar a3 (by simp)⟩
      have hev_r : ∀ s ∈ rest, s.length % 2 = 0 := fun s hs => hev_ar s (List.mem_append_right _ hs)
      have hc0 := (classifyEven8_spec a0 (hvb4 a0 (by simp)).1 hev4.1).1
      have hc1 := (classifyEven8_spec a1 (hvb4 a1 (by simp)).1 hev4.2.1).1
      have hc2 := (classifyEven8_spec a2 (hvb4 a2 (by simp)).1 hev4.2.2.1).1
      have hc3 := (classifyEven8_spec a3 (hvb4 a3 (by simp)).1 hev4.2.2.2).1
      let sf := sortFam4 (classifyEven8 a0).1 (classifyEven8 a1).1 (classifyEven8 a2).1 (classifyEven8 a3).1
      have hsf_ord := sort4Codes_ordered_ext _ _ _ _ hc0 hc1 hc2 hc3
      obtain ⟨row, hrow_ok, hrow_first, hrow_sort⟩ :=
        lookup_nice_first_row sf.1 sf.2.1 sf.2.2.1 sf.2.2.2
          hsf_ord.1 hsf_ord.2.1 hsf_ord.2.2.1 hsf_ord.2.2.2 hnice
      have hsf_eta : sf = (sf.1, sf.2.1, sf.2.2.1, sf.2.2.2) := rfl
      obtain ⟨it4, aVec, bVec, hbe4, hit4_v, _, hcw_eval, hmode, hsym_val, hsym_eq⟩ :=
        c62Row_to_block4 a0 a1 a2 a3 hvb4 hev4 row hrow_ok (hsf_eta.trans hrow_sort.symm)
      rw [hrow_first] at hmode hsym_eq
      simp only [ite_true, List.replicate_zero, List.nil_append] at hmode hsym_eq
      have hnc4 : NiceChain it4.parWord := by
        rw [← hcw_eval, ← hsym_eq]
        dsimp [symAtomsWord]; rw [hmode, List.append_nil]
        unfold symAtomsValid at hsym_val; simp only [Bool.and_eq_true] at hsym_val
        exact symNiceList_niceChain aVec bVec row.niceAtoms hsym_val.1
      have hlen_r : rest.length = 4 * k + 4 := by
        have h := hlp.length_eq; simp at h; omega
      obtain ⟨plan_r, s0, s1, s2, s3, hbe_r, hvb_s, hev_s, hv_pr, hnc_pr⟩ :=
        peelNice4Blocks k rest hvb_r hev_r hlen_r
      refine ⟨it4 :: plan_r, s0, s1, s2, s3, ?_, hvb_s, hev_s, ?_, ?_⟩
      · rw [planBranches_cons, List.append_assoc]
        exact .trans (.perm hlp) (hbe4.append hbe_r)
      · intro it hit; rcases List.mem_cons.mp hit with rfl | hr
        · exact hit4_v
        · exact hv_pr it hr
      · rw [planParWord_cons]; exact hnc4.append hnc_pr

private def steps330Ext : List (Nat × Nat) :=
  [(2, 0), (1, 1), (2, 1), (1, 1), (4, 0), (3, 0), (4, 1), (5, 1)]

private def cw330Ext : List StarParity :=
  [.o, .e, .e, .o, .o, .e, .e, .o, .o, .e, .e, .o, .o, .o]

private def pumpOps330Ext : List (PumpSite × PumpVarKind) := [
  (⟨0, 0, 0, 1, .o⟩, .oo (0 : Fin 4)),
  (⟨1, 1, 1, 2, .e⟩, .e4 (1 : Fin 4)),
  (⟨5, 9, 9, 4, .o⟩, .oo (3 : Fin 4)),
  (⟨6, 9, 9, 3, .e⟩, .e4 (2 : Fin 4))
]

private def nicePrefix330Ext : List SymNiceAtom := [
  .varOO (0 : Fin 4),
  .litO,
  .varE4 (1 : Fin 4),
  .eeBlocksEE [] [] [.litO, .litO] [] [],
  .litO,
  .litO,
  .varOO (3 : Fin 4),
  .varE4 (2 : Fin 4)
]

private def fams330Ext : Tuple4 EvenFam8 := (.P_40, .P_04, .P_02, .P_40)

private def check330CertExt : Bool :=
  let gw := gadgetWord steps330Ext
  validGSteps steps330Ext &&
  decide (gw.length = cw330Ext.length) &&
  [(0 : Fin 4), 1, 2, 3].all (fun i =>
    let f := getFam4 fams330Ext i
    decide (
      countPar .o (demandOf (i.val + 1) gw cw330Ext) = f.baseO ∧
      countPar .e (demandOf (i.val + 1) gw cw330Ext) = f.baseE)) &&
  validPumpSites steps330Ext gw (pumpOps330Ext.map Prod.fst) &&
  checkPumpVarsMatchFams fams330Ext pumpOps330Ext &&
  nicePrefix330Ext.all SymNiceAtom.valid &&
  decide (applyPumpSym (cw330Ext.map litOfPar) pumpOps330Ext =
    symNiceListWord nicePrefix330Ext ++ [.litE, .litE, .litO, .litO, .litO])

private theorem check330CertExt_true : check330CertExt = true := by decide

/-- Build the `Stage1Item` tail plan for the final 4 even branches and `2u + 1` odd branches. -/
private theorem buildC62TailPlan (s₀ s₁ s₂ s₃ : List Nat)
    (hvb4 : ValidBranches [s₀, s₁, s₂, s₃])
    (hev4 : s₀.length % 2 = 0 ∧ s₁.length % 2 = 0 ∧ s₂.length % 2 = 0 ∧ s₃.length % 2 = 0)
    (B_odd : List (List Nat)) (hvb_od : ValidBranches B_odd)
    (hod_1 : ∀ s ∈ B_odd, s.length % 2 = 1) (hM_odd : B_odd.length % 2 = 1) :
    ∃ plan_tail : List Stage1Item,
      BranchEquiv ([s₀, s₁, s₂, s₃] ++ B_odd) (planBranches plan_tail) ∧
      (∀ it ∈ plan_tail, it.Valid) ∧
      Attainable (planParWord plan_tail) := by
  obtain ⟨B_odd', P_odd, r, hbe_odd, hodd_odd', hpf_odd', hnc_odd, hr_lt4, _⟩ :=
    oddBranches_lemma21 B_odd hod_1
  have hvb_odd' : ValidBranches B_odd' := hbe_odd.valid hvb_od
  have hc0 := (classifyEven8_spec s₀ (hvb4 s₀ (by simp)).1 hev4.1).1
  have hc1 := (classifyEven8_spec s₁ (hvb4 s₁ (by simp)).1 hev4.2.1).1
  have hc2 := (classifyEven8_spec s₂ (hvb4 s₂ (by simp)).1 hev4.2.2.1).1
  have hc3 := (classifyEven8_spec s₃ (hvb4 s₃ (by simp)).1 hev4.2.2.2).1
  let sf := sortFam4 (classifyEven8 s₀).1 (classifyEven8 s₁).1 (classifyEven8 s₂).1 (classifyEven8 s₃).1
  have hsf_ord := sort4Codes_ordered_ext _ _ _ _ hc0 hc1 hc2 hc3
  obtain ⟨wopt, hw_ok⟩ :=
    lookup_c62_witness_ext sf.1 sf.2.1 sf.2.2.1 sf.2.2.2 r hsf_ord.1 hsf_ord.2.1 hsf_ord.2.2.1 hsf_ord.2.2.2 hr_lt4
  cases wopt with
  | some loc =>
      rcases loc with ⟨cid, idx⟩
      unfold checkWitnessOpt at hw_ok; dsimp only at hw_ok
      cases hrow : getC62RowOpt cid idx with
      | none => rw [hrow] at hw_ok; cases hw_ok
      | some row =>
          rw [hrow] at hw_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw_ok
          rcases hw_ok with ⟨hrow_sort, hcov_r⟩
          have hsf_eta : sf = (sf.1, sf.2.1, sf.2.2.1, sf.2.2.2) := rfl
          obtain ⟨it4, aVec, bVec, hbe4, hit4_v, hcw_ge2, hcw_eval, hmode, hsym_val, hsym_eq⟩ :=
            c62Row_to_block4 s₀ s₁ s₂ s₃ hvb4 hev4 row (getC62RowOpt_valid hrow) (hsf_eta.trans hrow_sort.symm)
          obtain ⟨hod_br, hod_pw, hod_v⟩ := oddItems_props_ext B_odd' hvb_odd' hodd_odd'
          cases hfirst : row.isFirst with
          | true =>
              rw [hfirst] at hmode hsym_eq
              simp only [ite_true, List.replicate_zero, List.nil_append] at hmode hsym_eq
              have hnc4 : NiceChain it4.parWord := by
                rw [← hcw_eval, ← hsym_eq]
                dsimp [symAtomsWord]; rw [hmode, List.append_nil]
                unfold symAtomsValid at hsym_val; simp only [Bool.and_eq_true] at hsym_val
                exact symNiceList_niceChain aVec bVec row.niceAtoms hsym_val.1
              refine ⟨it4 :: B_odd'.map Stage1Item.odd, ?_, ?_, ?_⟩
              · rw [planBranches_cons, hod_br]; exact hbe4.append hbe_odd
              · intro it hit; rcases List.mem_cons.mp hit with rfl | h2
                · exact hit4_v
                · exact hod_v it h2
              · rw [planParWord_cons, hod_pw, hpf_odd', ← List.append_assoc]
                by_cases hr0 : r = 0
                · subst hr0; simp only [List.replicate_zero, List.append_nil]
                  exact (hnc4.append hnc_odd).2 (by
                    intro hnil; have hl := congrArg List.length hnil
                    simp only [List.length_append, List.length_nil] at hl; omega)
                · exact (hnc4.append hnc_odd).append_att (att_e_rem r (by omega) hr_lt4)
          | false =>
              rw [hfirst] at hmode hsym_eq
              simp only [Bool.false_eq_true, ite_false] at hsym_eq
              unfold rowCoversR at hcov_r
              have hrOpt_eq : row.rOpt = some r := by
                cases hro : row.rOpt with
                | none => rw [hro, hfirst] at hcov_r; cases hcov_r
                | some r0 => rw [hro] at hcov_r; simp only [decide_eq_true_eq] at hcov_r; subst hcov_r; rfl
              rw [hrOpt_eq] at hsym_eq; dsimp only [Option.getD] at hsym_eq
              have hsym_eval : evalSymWord aVec bVec (symAtomsWord row.niceAtoms row.termAtom) =
                  List.replicate r .e ++ it4.parWord := by
                rw [hsym_eq, evalSymWord_append, evalSymWord_replicate_litE, hcw_eval]
              have hatt_tail : Attainable (List.replicate r .e ++ it4.parWord) := by
                rw [← hsym_eval]
                exact symAtoms_attainable aVec bVec row.niceAtoms row.termAtom hsym_val (by
                  rw [hsym_eval]; intro hnil; have hl := congrArg List.length hnil
                  simp only [List.length_append, List.length_nil] at hl; omega)
              refine ⟨B_odd'.map Stage1Item.odd ++ [it4], ?_, ?_, ?_⟩
              · rw [planBranches_append, hod_br]
                have h1 : planBranches [it4] = it4.branches := by simp [planBranches]
                rw [h1]
                exact .trans (hbe4.append hbe_odd) (.perm (LPerm.appendComm it4.branches B_odd'))
              · intro it hit; rcases List.mem_append.mp hit with h1 | h2
                · exact hod_v it h1
                · simp at h2; subst h2; exact hit4_v
              · rw [planParWord_append, hod_pw, hpf_odd']
                have h1 : planParWord [it4] = it4.parWord := by simp [planParWord]
                rw [h1, List.append_assoc]
                exact hnc_odd.append_att hatt_tail
  | none =>
      unfold checkWitnessOpt at hw_ok; dsimp only at hw_ok
      simp only [decide_eq_true_eq] at hw_ok
      rcases hw_ok with ⟨ht1, ht2, ht3, ht4, hr_even⟩
      have hE_even : (countPar .e (parFlat B_odd)) % 2 = 0 := by
        rw [hbe_odd.countPar_eq .e, hpf_odd', countPar_append, countPar_replicate]
        dsimp [countPar]
        rcases hr_even with rfl | rfl <;> omega
      have hsf_330 : sf = (1, 1, 3, 6) := by
        have hsf_eta : sf = (sf.1, sf.2.1, sf.2.2.1, sf.2.2.2) := rfl
        rw [hsf_eta, ht1, ht2, ht3, ht4]
      have hfams330_sort : sortFam4 fams330Ext.1 fams330Ext.2.1 fams330Ext.2.2.1 fams330Ext.2.2.2 = (1, 1, 3, 6) := rfl
      obtain ⟨b_tup, aVec, bVec, hbe4, hvb_btup, hb0, hb1, hb2, hb3⟩ :=
        alignEven4ToFams_ext s₀ s₁ s₂ s₃ hvb4 hev4 fams330Ext (hsf_330.trans hfams330_sort.symm)
      obtain ⟨B_pre, B_post, P_pre, hbe_split, hodd_pre, hodd_post, hpf_pre, hnc_pre, hatt_post⟩ :=
        oddBranches_split_330_even_E B_odd hod_1 hM_odd hE_even
      have hvb_prepost : ValidBranches (B_pre ++ B_post) := hbe_split.valid hvb_od
      have hvb_pre : ValidBranches B_pre := fun s hs => hvb_prepost s (List.mem_append_left _ hs)
      have hvb_post : ValidBranches B_post := fun s hs => hvb_prepost s (List.mem_append_right _ hs)
      have hc := check330CertExt_true
      unfold check330CertExt at hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨hvg0, hlen0⟩, hbase_cnt⟩, hv_sites⟩, hv_vars⟩, hns_val⟩, hsym_eq⟩
      obtain ⟨hpar_ops, hextra_cnt⟩ := checkPumpVarsMatchFams_sound aVec bVec fams330Ext pumpOps330Ext hv_vars
      let sites := pumpOps330Ext.map Prod.fst
      let deltas := pumpOps330Ext.map (fun (_, vk) => vk.evalDelta aVec bVec)
      have hzip_eq : List.zip sites deltas = evalPumpOps aVec bVec pumpOps330Ext := rfl
      obtain ⟨hvg', hlen', _, hcnt_pumped⟩ :=
        pumpGOps_sound hvg0 hlen0 sites deltas rfl hv_sites
      rw [hzip_eq] at hvg' hlen' hcnt_pumped
      let steps' := applyPumpSteps steps330Ext (evalPumpOps aVec bVec pumpOps330Ext)
      let cw' := applyPumpCW cw330Ext (evalPumpOps aVec bVec pumpOps330Ext)
      have hcw'_eval : evalSymWord aVec bVec (applyPumpSym (cw330Ext.map litOfPar) pumpOps330Ext) = cw' :=
        evalSymWord_applyPumpSym aVec bVec cw330Ext pumpOps330Ext hlen0 hv_sites hpar_ops
      have hcw'_split : cw' = evalSymWord aVec bVec (symNiceListWord nicePrefix330Ext) ++ [.e, .e, .o, .o, .o] := by
        rw [← hcw'_eval, hsym_eq, evalSymWord_append]; rfl
      have hnc_pref330 : NiceChain (evalSymWord aVec bVec (symNiceListWord nicePrefix330Ext)) :=
        symNiceList_niceChain aVec bVec nicePrefix330Ext (List.all_eq_true.mpr hns_val)
      let it4 := Stage1Item.block4 steps' b_tup.1 b_tup.2.1 b_tup.2.2.1 b_tup.2.2.2 cw'
      have hit4_v : it4.Valid := by
        have hbase0 := hbase_cnt fin4E_0 (by decide); have hbase1 := hbase_cnt fin4E_1 (by decide)
        have hbase2 := hbase_cnt fin4E_2 (by decide); have hbase3 := hbase_cnt fin4E_3 (by decide)
        have hex0 := hextra_cnt fin4E_0; have hex1 := hextra_cnt fin4E_1
        have hex2 := hextra_cnt fin4E_2; have hex3 := hextra_cnt fin4E_3
        change countPar .o (demandOf 1 _ _) = _ ∧ countPar .e (demandOf 1 _ _) = _ at hbase0
        change countPar .o (demandOf 2 _ _) = _ ∧ countPar .e (demandOf 2 _ _) = _ at hbase1
        change countPar .o (demandOf 3 _ _) = _ ∧ countPar .e (demandOf 3 _ _) = _ at hbase2
        change countPar .o (demandOf 4 _ _) = _ ∧ countPar .e (demandOf 4 _ _) = _ at hbase3
        change pumpedExtraCount 1 .o _ = _ ∧ pumpedExtraCount 1 .e _ = _ at hex0
        change pumpedExtraCount 2 .o _ = _ ∧ pumpedExtraCount 2 .e _ = _ at hex1
        change pumpedExtraCount 3 .o _ = _ ∧ pumpedExtraCount 3 .e _ = _ at hex2
        change pumpedExtraCount 4 .o _ = _ ∧ pumpedExtraCount 4 .e _ = _ at hex3
        have hp0 := hcnt_pumped 1; have hp1 := hcnt_pumped 2
        have hp2 := hcnt_pumped 3; have hp3 := hcnt_pumped 4
        dsimp only [it4, Stage1Item.Valid, listOf4, steps', cw'] at hvb_btup ⊢
        exact ⟨hvg', hvb_btup, hlen',
          by rw [hb0.1, hp0.1, hbase0.1, hex0.1], by rw [hb0.2, hp0.2, hbase0.2, hex0.2],
          by rw [hb1.1, hp1.1, hbase1.1, hex1.1], by rw [hb1.2, hp1.2, hbase1.2, hex1.2],
          by rw [hb2.1, hp2.1, hbase2.1, hex2.1], by rw [hb2.2, hp2.2, hbase2.2, hex2.2],
          by rw [hb3.1, hp3.1, hbase3.1, hex3.1], by rw [hb3.2, hp3.2, hbase3.2, hex3.2]⟩
      obtain ⟨hpre_br, hpre_pw, hpre_v⟩ := oddItems_props_ext B_pre hvb_pre hodd_pre
      obtain ⟨hpost_br, hpost_pw, hpost_v⟩ := oddItems_props_ext B_post hvb_post hodd_post
      refine ⟨B_pre.map Stage1Item.odd ++ [it4] ++ B_post.map Stage1Item.odd, ?_, ?_, ?_⟩
      · have h1 : planBranches [it4] = listOf4 b_tup := by simp [planBranches, it4, Stage1Item.branches, listOf4]
        rw [planBranches_append, planBranches_append, hpre_br, h1, hpost_br]
        have hstep1 := hbe4.append hbe_split
        have hstep2 : BranchEquiv (listOf4 b_tup ++ (B_pre ++ B_post)) ((B_pre ++ listOf4 b_tup) ++ B_post) := by
          rw [← List.append_assoc]
          exact (BranchEquiv.perm (LPerm.appendComm (listOf4 b_tup) B_pre)).append (.refl B_post)
        exact .trans hstep1 hstep2
      · intro it hit
        rcases List.mem_append.mp hit with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hpre_v it h1
          · simp at h2; subst h2; exact hit4_v
        · exact hpost_v it h3
      · have h1 : planParWord [it4] = cw' := by simp [planParWord, it4, Stage1Item.parWord]
        rw [planParWord_append, planParWord_append, hpre_pw, hpf_pre, h1, hcw'_split, hpost_pw]
        have hassoc : (P_pre ++ (evalSymWord aVec bVec (symNiceListWord nicePrefix330Ext) ++
            [.e, .e, .o, .o, .o])) ++ parFlat B_post =
            (P_pre ++ evalSymWord aVec bVec (symNiceListWord nicePrefix330Ext)) ++
            ([.e, .e, .o, .o, .o] ++ parFlat B_post) := by simp [List.append_assoc]
        rw [hassoc]
        exact (hnc_pre.append hnc_pref330).append_att hatt_post

/-- **Theorem Q3 (`theorem_Q3_superdock_4t_zeroCentered`)**:
    Every complete diameter-6 tree (`starsB = []`, `∀ b ∈ branchesA, b.p = 0`, arbitrary
    `centerLeaves ≥ 0`) with odd height-3 center degree `D = 4t + (2u + 1)` (`t ≥ 1, u ≥ 0`),
    where `4t` branches have **arbitrary positive even** child counts `2k_i ≥ 2` and the
    remaining `2u + 1` branches have arbitrary positive odd child counts, has diameter 6
    and admits a 0-centered graceful labeling. -/
theorem theorem_Q3_superdock_4t_zeroCentered (T : Diam6Tree) (t : Nat)
    (ht : 1 ≤ t)
    (hB : T.toRootedH3Tree.starsB = [])
    (hp : ∀ b ∈ T.toRootedH3Tree.branchesA, b.p = 0)
    (hD_odd : T.toRootedH3Tree.branchesA.length % 2 = 1)
    (heven_cnt : (T.toRootedH3Tree.branchesA.filter (fun b => b.stars.length % 2 = 0)).length = 4 * t) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  apply lemma2_free_leaf_peeling
  rw [strip_eq_treeOfBranches T.toRootedH3Tree hB hp]
  let A := T.toRootedH3Tree.branchesA
  let B₀ := A.map BranchA.stars
  have hB₀ : ValidBranches B₀ := validBranches_of_complete A
  have hB₀_odd : B₀.length % 2 = 1 := by dsimp [B₀]; rw [List.length_map]; exact hD_odd
  let pEv := fun s : List Nat => decide (s.length % 2 = 0)
  let B_even := B₀.filter pEv
  let B_odd := B₀.filter (fun s => !pEv s)
  have hlp_part : LPerm B₀ (B_even ++ B_odd) := LPerm.filterPartition pEv B₀
  have hvb_ev : ValidBranches B_even := fun s hs => hB₀ s (List.mem_filter.mp hs).1
  have hvb_od : ValidBranches B_odd := fun s hs => hB₀ s (List.mem_filter.mp hs).1
  have hev_len : B_even.length = 4 * (t - 1) + 4 := by
    have h1 : B_even.length = 4 * t := by
      dsimp [B_even, B₀, pEv]; rw [filter_even_map_stars_ext]; exact heven_cnt
    omega
  have hev_mod : ∀ s ∈ B_even, s.length % 2 = 0 :=
    fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have hod_1 : ∀ s ∈ B_odd, s.length % 2 = 1 := by
    intro s hs
    have hnot : (!pEv s) = true := (List.mem_filter.mp hs).2
    dsimp [pEv] at hnot
    by_cases he : s.length % 2 = 0
    · simp [he] at hnot
    · omega
  have hM_odd : B_odd.length % 2 = 1 := by
    have hpart_len : B₀.length = B_even.length + B_odd.length := by
      rw [hlp_part.length_eq, List.length_append]
    omega
  obtain ⟨plan_pre, s0, s1, s2, s3, hbe_pre, hvb4, hev4, hv_pre, hnc_pre⟩ :=
    peelNice4Blocks (t - 1) B_even hvb_ev hev_mod hev_len
  obtain ⟨plan_tail, hbe_tail, hv_tail, hatt_tail⟩ :=
    buildC62TailPlan s0 s1 s2 s3 hvb4 hev4 B_odd hvb_od hod_1 hM_odd
  let plan := plan_pre ++ plan_tail
  have hbe_all : BranchEquiv B₀ (planBranches plan) := by
    dsimp [plan]; rw [planBranches_append]
    have h1 : BranchEquiv (B_even ++ B_odd) (planBranches plan_pre ++ ([s0, s1, s2, s3] ++ B_odd)) := by
      rw [← List.append_assoc]; exact hbe_pre.append (.refl B_odd)
    exact .trans (.perm hlp_part) (.trans h1 ((BranchEquiv.refl _).append hbe_tail))
  have hv_all : ∀ it ∈ plan, it.Valid := by
    intro it hit; rcases List.mem_append.mp hit with h1 | h2
    · exact hv_pre it h1
    · exact hv_tail it h2
  have hatt_all : Attainable (planParWord plan) := by
    dsimp [plan]; rw [planParWord_append]
    exact hnc_pre.append_att hatt_tail
  exact executeStage1Plan hB₀ plan hbe_all hB₀_odd hv_all hatt_all

/-! ## 3. Theorem B: Closed-Form `D = 4, m = (2, 2, 2, 3)` 1-Step `L_2`-Bridge Families -/

open IntervalCover

private theorem zeroCentered_of_intervalCover {T : RootedH3Tree} {f : H3Vertex T → Nat}
    (hf : ∀ j, j ≤ T.numEdges → Hit f j)
    (hw : ∀ j, j ≤ T.numEdges → Hit (weight f) j)
    (hc : f .center = 0) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  have ⟨inj, bd⟩ := exactRange hf
  have wi := (exactRange hw).1
  let F : H3Vertex T → Fin (T.numEdges + 1) := fun x => ⟨f x, Nat.lt_succ_of_le (bd x)⟩
  refine ⟨F, ⟨bijective_of_injective_equiv T.vertexEquiv (fun _ _ h => inj (congrArg Fin.val h)), ?_⟩, hc⟩
  intro d hd hn
  obtain ⟨v, hv⟩ := hw d hn
  have ne : v ≠ .center := by
    intro he; subst v; simp [weight, H3Vertex.parent, natDist_self] at hv; omega
  have uniq : ∀ u w, T.toGraph.adj u w → f u < f w → f w - f u = d →
      (u = v ∧ w = v.parent) ∨ (w = v ∧ u = v.parent) := by
    intro u w hadj hlt hdiff
    change (u ≠ .center ∧ u.parent = w) ∨ (w ≠ .center ∧ w.parent = u) at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have he : u = v := wi (by rw [hv, weight, natDist_of_lt hlt, hdiff])
      exact Or.inl ⟨he, congrArg H3Vertex.parent he⟩
    · have he : w = v := wi (by rw [hv, weight, natDist_symm, natDist_of_lt hlt, hdiff])
      exact Or.inr ⟨he, congrArg H3Vertex.parent he⟩
  unfold weight at hv
  by_cases hl : f v < f v.parent
  · refine ⟨v, v.parent, Or.inl ⟨ne, rfl⟩, hl, (natDist_of_lt hl).symm.trans hv, ?_⟩
    intro x y ha hxy hdif
    rcases uniq x y ha hxy hdif with h | ⟨rfl, rfl⟩
    · exact h
    · exact False.elim (Nat.lt_asymm hl hxy)
  · have hr : f v.parent < f v := by unfold natDist at hv; split at hv <;> omega
    refine ⟨v.parent, v, Or.inr ⟨ne, rfl⟩, hr, ?_, ?_⟩
    · change f v - f v.parent = d
      rw [← natDist_of_lt hr, natDist_symm, hv]
    · intro x y ha hxy hdif
      rcases uniq x y ha hxy hdif with ⟨rfl, rfl⟩ | h
      · exact False.elim (Nat.lt_asymm hr hxy)
      · exact ⟨h.2, h.1⟩

private theorem zeroCentered_of_covers_root {T : RootedH3Tree} {f : H3Vertex T → Nat}
    (hc : f .center = 0)
    (htop : Covers f 0 1 T.numEdges) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply zeroCentered_of_intervalCover (f := f) _ _ hc
  · intro j hj
    by_cases h0 : j = 0
    · exact ⟨.center, hc.trans h0.symm⟩
    · exact (htop j (by omega) hj).1
  · intro d hd
    by_cases h0 : d = 0
    · exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self, h0]⟩
    · have hit := (htop d (by omega) hd).2
      have he : natDist d 0 = d := by unfold natDist; split <;> omega
      rwa [he] at hit

private def pairLabelShift1 (x0 l r a b k : Nat) : Nat :=
  match k with
  | 0 => x0
  | k' + 1 => pairLabel l r a b k'

private def linLabelShift1 (x0 l k : Nat) : Nat :=
  match k with
  | 0 => x0
  | k' + 1 => l + k'

/-! ### 3.1 Subfamily B1 -/

/-- Canonical parameters for the 8-parameter B1 subfamily (`r ≥ 0` center leaves):
    `e1 = [1, 2*vb1+2]`, `e2 = [2*ua2+1, 2*vb2+2]`, `o3 = [2*vb3+2, 2*vb4+2, ws9+2]`,
    `e4 = [2*ua4+1, 2*ua5+1]`. -/
structure B1Params where
  vb1 : Nat
  ua2 : Nat
  vb2 : Nat
  vb3 : Nat
  vb4 : Nat
  ws9 : Nat
  ua4 : Nat
  ua5 : Nat

def B1Params.tree (z : B1Params) (r : Nat := 0) : Diam6Tree where
  branchesA := [
    ⟨0, [1, 2 * z.vb1 + 2], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega⟩,
    ⟨0, [2 * z.ua2 + 1, 2 * z.vb2 + 2], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega⟩,
    ⟨0, [2 * z.vb3 + 2, 2 * z.vb4 + 2, z.ws9 + 2], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl <;> omega⟩,
    ⟨0, [2 * z.ua4 + 1, 2 * z.ua5 + 1], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega⟩
  ]
  starsB := []
  starsB_pos := by simp
  centerLeaves := r
  m_ge_two := by simp

private abbrev b1T (z : B1Params) : RootedH3Tree := (z.tree 0).toRootedH3Tree

private def b1N (z : B1Params) : Nat :=
  27 + 2 * z.vb1 + 2 * z.ua2 + 2 * z.vb2 + 2 * z.vb3 + 2 * z.vb4 + z.ws9 + 2 * z.ua4 + 2 * z.ua5

private theorem b1N_eq (z : B1Params) : (b1T z).numEdges = b1N z := by
  simp [b1T, B1Params.tree, RootedH3Tree.numEdges, BranchA.numEdges, BranchA.numL2, BranchA.numL3, b1N]
  omega

private def b1l0 : Nat := 8
private def b1r0 (z : B1Params) : Nat := b1N z - 7
private def b1l1 (z : B1Params) : Nat := b1l0 + z.ua2
private def b1r1 (z : B1Params) : Nat := b1r0 z - (z.ua2 + 1)
private def b1l2 (z : B1Params) : Nat := b1l1 z + (z.ua5 + 1)
private def b1r2 (z : B1Params) : Nat := b1r1 z - z.ua5
private def b1l3 (z : B1Params) : Nat := b1l2 z + z.ua4
private def b1r3 (z : B1Params) : Nat := b1r2 z - (z.ua4 + 1)
private def b1l4 (z : B1Params) : Nat := b1l3 z + 1
private def b1r4 (z : B1Params) : Nat := b1r3 z
private def b1l5 (z : B1Params) : Nat := b1l4 z + (z.vb1 + 1)
private def b1r5 (z : B1Params) : Nat := b1r4 z - (z.vb1 + 1)
private def b1l6 (z : B1Params) : Nat := b1l5 z + (z.vb2 + 1)
private def b1r6 (z : B1Params) : Nat := b1r5 z - z.vb2
private def b1l7 (z : B1Params) : Nat := b1l6 z + z.vb3
private def b1r7 (z : B1Params) : Nat := b1r6 z - (z.vb3 + 2)
private def b1l8 (z : B1Params) : Nat := b1l7 z + 1
private def b1r8 (z : B1Params) : Nat := b1r7 z
private def b1l9 (z : B1Params) : Nat := b1l8 z + (z.vb4 + 1)
private def b1r9 (z : B1Params) : Nat := b1r8 z - (z.vb4 + 1)

private def b1Leaf (z : B1Params) (i j k : Nat) : Nat :=
  match i, j with
  | 0, 0 => b1N z - 5
  | 0, _ => pairLabel (b1l4 z) (b1r4 z) (b1l5 z) (b1r5 z) k
  | 1, 0 => pairLabel b1l0 (b1r0 z) (b1l1 z) (b1r1 z) k
  | 1, _ => pairLabelShift1 (b1l3 z) (b1l5 z) (b1r5 z) (b1l6 z) (b1r6 z) k
  | 2, 0 => pairLabel (b1l6 z) (b1r6 z) (b1l7 z) (b1r7 z) k
  | 2, 1 => pairLabel (b1l8 z) (b1r8 z) (b1l9 z) (b1r9 z) k
  | 2, _ => linLabelShift1 (b1l7 z) (b1l9 z) k
  | _, 0 => pairLabel (b1l2 z) (b1r2 z) (b1l3 z) (b1r3 z) k
  | _, _ => pairLabel (b1l1 z) (b1r1 z) (b1l2 z) (b1r2 z) k

private def b1Label (z : B1Params) : H3Vertex (b1T z) → Nat
  | .center => 0
  | .l1Leaf _ | .bRoot _ | .bLeaf .. | .aL2Leaf .. => 0
  | .aRoot i => match i.val with
    | 0 => b1N z - 1
    | 1 => 1
    | 2 => b1N z - 2
    | _ => b1N z
  | .aL2Star i j => match i.val, j.val with
    | 0, 0 => 2
    | 0, _ => 5
    | 1, 0 => 3
    | 1, _ => b1N z - 4
    | 2, 0 => 6
    | 2, 1 => 7
    | 2, _ => b1N z - 6
    | _, 0 => 4
    | _, _ => b1N z - 3
  | .aL3Leaf i j k => b1Leaf z i.val j.val k.val

private theorem b1_zeroCentered_r0 (z : B1Params) :
    HasZeroCenteredGraceful (b1T z).numEdges (b1T z).toGraph .center := by
  apply zeroCentered_of_covers_root (f := b1Label z) rfl
  rw [b1N_eq]
  have hn_ge : 27 ≤ b1N z := by unfold b1N; omega
  have hr9_eq : b1r9 z = b1l9 z + z.ws9 := by
    simp only [b1r9, b1r8, b1r7, b1r6, b1r5, b1r4, b1r3, b1r2, b1r1, b1r0,
      b1l9, b1l8, b1l7, b1l6, b1l5, b1l4, b1l3, b1l2, b1l1, b1l0, b1N]; omega
  have c9 : Covers (b1Label z) (b1N z - 6) (b1l9 z) (b1r9 z) := by
    intro x xl xr
    apply at_hits
    let j : Fin (z.ws9 + 2) := ⟨x - b1l9 z + 1, by omega⟩
    refine ⟨.aL3Leaf ⟨2, by exact of_decide_eq_true rfl⟩ ⟨2, by exact of_decide_eq_true rfl⟩ j, ?_, rfl⟩
    change b1l9 z + (x - b1l9 z) = x; omega
  have c8 : Covers (b1Label z) 7 (b1l8 z) (b1r8 z) := by
    have hb : z.vb4 + 1 ≤ b1r8 z := by simp only [b1r8, b1r7, b1r6, b1r5, b1r4, b1r3, b1r2, b1r1, b1r0, b1N]; omega
    apply shrink _ _ c9
    · simp only [b1l9, b1r9, b1l8, b1r8, b1l7, b1r7, b1l6, b1r6, b1l5, b1r5, b1l4, b1r4, b1l3, b1r3, b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · exact splitChildren (m := 2 * z.vb4 + 2)
        (fun k => .aL3Leaf (T := b1T z) ⟨2, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b1l9; omega) (by unfold b1r9; omega) (by unfold b1l9 b1r9; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c7 : Covers (b1Label z) (b1N z - 6) (b1l7 z) (b1r7 z) := by
    apply shrink _ _ c8
    · simp only [b1l8, b1r8, b1l7, b1r7, b1l6, b1r6, b1l5, b1r5, b1l4, b1r4, b1l3, b1r3, b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · intro x xl xr xo
      have hx : x = b1l7 z := by unfold b1l8 b1r8 at xo; omega
      let j : Fin (z.ws9 + 2) := ⟨0, by omega⟩
      subst x; exact ⟨.aL3Leaf ⟨2, by exact of_decide_eq_true rfl⟩ ⟨2, by exact of_decide_eq_true rfl⟩ j, rfl, rfl⟩
  have c6 : Covers (b1Label z) 6 (b1l6 z) (b1r6 z) := by
    have hb : z.vb3 + 2 ≤ b1r6 z := by simp only [b1r6, b1r5, b1r4, b1r3, b1r2, b1r1, b1r0, b1N]; omega
    apply shrink _ _ c7
    · simp only [b1l7, b1r7, b1l6, b1r6, b1l5, b1r5, b1l4, b1r4, b1l3, b1r3, b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · exact splitChildren (m := 2 * z.vb3 + 2)
        (fun k => .aL3Leaf (T := b1T z) ⟨2, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b1l7; omega) (by unfold b1r7; omega) (by unfold b1l7 b1r7; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c5 : Covers (b1Label z) (b1N z - 4) (b1l5 z) (b1r5 z) := by
    have hb : z.vb2 ≤ b1r5 z := by simp only [b1r5, b1r4, b1r3, b1r2, b1r1, b1r0, b1N]; omega
    apply shrink _ _ c6
    · simp only [b1l6, b1r6, b1l5, b1r5, b1l4, b1r4, b1l3, b1r3, b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · exact splitChildren (m := 2 * z.vb2 + 1)
        (fun k =>
          let j : Fin (2 * z.vb2 + 2) := ⟨k.val + 1, by omega⟩
          .aL3Leaf (T := b1T z) ⟨1, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ j)
        (by unfold b1l6; omega) (by unfold b1r6; omega) (by unfold b1l6 b1r6; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c4 : Covers (b1Label z) 5 (b1l4 z) (b1r4 z) := by
    have hb : z.vb1 + 1 ≤ b1r4 z := by simp only [b1r4, b1r3, b1r2, b1r1, b1r0, b1N]; omega
    apply shrink _ _ c5
    · simp only [b1l5, b1r5, b1l4, b1r4, b1l3, b1r3, b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · exact splitChildren (m := 2 * z.vb1 + 2)
        (fun k => .aL3Leaf (T := b1T z) ⟨0, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b1l5; omega) (by unfold b1r5; omega) (by unfold b1l5 b1r5; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c3 : Covers (b1Label z) (b1N z - 4) (b1l3 z) (b1r3 z) := by
    apply shrink _ _ c4
    · simp only [b1l4, b1r4, b1l3, b1r3, b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · intro x xl xr xo
      have hx : x = b1l3 z := by unfold b1l4 b1r4 at xo; omega
      let j : Fin (2 * z.vb2 + 2) := ⟨0, by omega⟩
      subst x; exact ⟨.aL3Leaf ⟨1, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ j, rfl, rfl⟩
  have c2 : Covers (b1Label z) 4 (b1l2 z) (b1r2 z) := by
    have hb : z.ua4 + 1 ≤ b1r2 z := by simp only [b1r2, b1r1, b1r0, b1N]; omega
    apply shrink _ _ c3
    · simp only [b1l3, b1r3, b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · exact splitChildren (m := 2 * z.ua4 + 1)
        (fun k => .aL3Leaf (T := b1T z) ⟨3, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b1l3; omega) (by unfold b1r3; omega) (by unfold b1l3 b1r3; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c1 : Covers (b1Label z) (b1N z - 3) (b1l1 z) (b1r1 z) := by
    have hb : z.ua5 ≤ b1r1 z := by simp only [b1r1, b1r0, b1N]; omega
    apply shrink _ _ c2
    · simp only [b1l2, b1r2, b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · exact splitChildren (m := 2 * z.ua5 + 1)
        (fun k => .aL3Leaf (T := b1T z) ⟨3, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b1l2; omega) (by unfold b1r2; omega) (by unfold b1l2 b1r2; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c0 : Covers (b1Label z) 3 b1l0 (b1r0 z) := by
    have hb : z.ua2 + 1 ≤ b1r0 z := by simp only [b1r0, b1N]; omega
    apply shrink _ _ c1
    · simp only [b1l1, b1r1, b1l0, b1r0, b1N]; omega
    · exact splitChildren (m := 2 * z.ua2 + 1)
        (fun k => .aL3Leaf (T := b1T z) ⟨1, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b1l1; omega) (by unfold b1r1; omega) (by unfold b1l1 b1r1; omega)
        (fun _ => rfl) (fun _ => rfl)
  have t7 : Covers (b1Label z) (b1N z - 2) 6 (b1N z - 6) := by
    apply shrink _ _ c0
    · unfold b1l0 b1r0; omega
    · intro x xl xr xo
      have hx : x = 6 ∨ x = 7 ∨ x = b1N z - 6 := by unfold b1l0 b1r0 at xo; omega
      rcases hx with rfl | rfl | rfl
      · exact ⟨.aL2Star ⟨2, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
      · exact ⟨.aL2Star ⟨2, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
      · exact ⟨.aL2Star ⟨2, by exact of_decide_eq_true rfl⟩ ⟨2, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t6 : Covers (b1Label z) 2 6 (b1N z - 5) := by
    apply shrink _ _ t7
    · omega
    · intro x xl xr xo
      have hx : x = b1N z - 5 := by omega
      subst x; exact ⟨.aL3Leaf ⟨0, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t5 : Covers (b1Label z) (b1N z - 1) 5 (b1N z - 5) := by
    apply shrink _ _ t6
    · omega
    · intro x xl xr xo
      have hx : x = 5 := by omega
      subst x; exact ⟨.aL2Star ⟨0, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t4 : Covers (b1Label z) 1 5 (b1N z - 4) := by
    apply shrink _ _ t5
    · omega
    · intro x xl xr xo
      have hx : x = b1N z - 4 := by omega
      subst x; exact ⟨.aL2Star ⟨1, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t3 : Covers (b1Label z) (b1N z) 4 (b1N z - 3) := by
    apply shrink _ _ t4
    · omega
    · intro x xl xr xo
      have hx : x = 4 ∨ x = b1N z - 3 := by omega
      rcases hx with rfl | rfl
      · exact ⟨.aL2Star ⟨3, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
      · exact ⟨.aL2Star ⟨3, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t2 : Covers (b1Label z) 1 3 (b1N z - 3) := by
    apply shrink _ _ t3
    · omega
    · intro x xl xr xo
      have hx : x = 3 := by omega
      subst x; exact ⟨.aL2Star ⟨1, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t1 : Covers (b1Label z) (b1N z - 1) 2 (b1N z - 3) := by
    apply shrink _ _ t2
    · omega
    · intro x xl xr xo
      have hx : x = 2 := by omega
      subst x; exact ⟨.aL2Star ⟨0, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  apply shrink _ _ t1
  · omega
  · intro x xl xr xo
    have hx : x = 1 ∨ x = b1N z - 2 ∨ x = b1N z - 1 ∨ x = b1N z := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨.aRoot ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
    · exact ⟨.aRoot ⟨2, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
    · exact ⟨.aRoot ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
    · exact ⟨.aRoot ⟨3, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩

/-- **Theorem B1 (`theorem_B1_d4_2223_zeroCentered`)**:
    Every complete diameter-6 tree in the 8-parameter subfamily
    `([1, 2*vb1+2], [2*ua2+1, 2*vb2+2], [2*vb3+2, 2*vb4+2, ws9+2], [2*ua4+1, 2*ua5+1])`
    with arbitrary `r ≥ 0` center leaves has diameter 6 and admits a 0-centered graceful labeling. -/
theorem theorem_B1_d4_2223_zeroCentered (z : B1Params) (r : Nat) :
    HasDiameter6 (z.tree r).toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful (z.tree r).toRootedH3Tree.numEdges (z.tree r).toRootedH3Tree.toGraph .center :=
  ⟨(z.tree r).hasDiameter6, lemma2_free_leaf_peeling (z.tree r).toRootedH3Tree (b1_zeroCentered_r0 z)⟩

/-- Permutation-invariant form of Theorem B1 for any complete `Diam6Tree` whose branch
    multiset matches `B1Params`. -/
theorem theorem_B1_d4_2223_equiv_zeroCentered (T : Diam6Tree) (z : B1Params)
    (hB : T.toRootedH3Tree.starsB = [])
    (hp : ∀ b ∈ T.toRootedH3Tree.branchesA, b.p = 0)
    (heq : BranchEquiv (T.toRootedH3Tree.branchesA.map BranchA.stars)
      [[1, 2 * z.vb1 + 2], [2 * z.ua2 + 1, 2 * z.vb2 + 2],
       [2 * z.vb3 + 2, 2 * z.vb4 + 2, z.ws9 + 2], [2 * z.ua4 + 1, 2 * z.ua5 + 1]]) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  apply lemma2_free_leaf_peeling
  rw [strip_eq_treeOfBranches T.toRootedH3Tree hB hp]
  have h1 : ValidBranches (T.toRootedH3Tree.branchesA.map BranchA.stars) := validBranches_of_complete _
  have h2 : ValidBranches [[1, 2 * z.vb1 + 2], [2 * z.ua2 + 1, 2 * z.vb2 + 2],
      [2 * z.vb3 + 2, 2 * z.vb4 + 2, z.ws9 + 2], [2 * z.ua4 + 1, 2 * z.ua5 + 1]] := heq.valid h1
  apply heq.zeroCentered h1 h2
  have hbase : treeOfBranches _ h2 = b1T z := rfl
  rw [hbase]
  exact b1_zeroCentered_r0 z

/-! ### 3.2 Subfamily B2 -/

/-- Canonical parameters for the 8-parameter B2 subfamily (`r ≥ 0` center leaves):
    `e1 = [2*vb1+2, ws9+1]`, `o2 = [1, 2*ua2+1, 2*ua3+1]`,
    `e3 = [2*ua4+1, 2*vb2+2]`, `e4 = [2*vb3+2, 2*vb4+2]`. -/
structure B2Params where
  vb1 : Nat
  ws9 : Nat
  ua2 : Nat
  ua3 : Nat
  ua4 : Nat
  vb2 : Nat
  vb3 : Nat
  vb4 : Nat

def B2Params.tree (z : B2Params) (r : Nat := 0) : Diam6Tree where
  branchesA := [
    ⟨0, [2 * z.vb1 + 2, z.ws9 + 1], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega⟩,
    ⟨0, [1, 2 * z.ua2 + 1, 2 * z.ua3 + 1], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl <;> omega⟩,
    ⟨0, [2 * z.ua4 + 1, 2 * z.vb2 + 2], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega⟩,
    ⟨0, [2 * z.vb3 + 2, 2 * z.vb4 + 2], by simp, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega⟩
  ]
  starsB := []
  starsB_pos := by simp
  centerLeaves := r
  m_ge_two := by simp

private abbrev b2T (z : B2Params) : RootedH3Tree := (z.tree 0).toRootedH3Tree

private def b2N (z : B2Params) : Nat :=
  26 + 2 * z.vb1 + z.ws9 + 2 * z.ua2 + 2 * z.ua3 + 2 * z.ua4 + 2 * z.vb2 + 2 * z.vb3 + 2 * z.vb4

private theorem b2N_eq (z : B2Params) : (b2T z).numEdges = b2N z := by
  simp [b2T, B2Params.tree, RootedH3Tree.numEdges, BranchA.numEdges, BranchA.numL2, BranchA.numL3, b2N]
  omega

private def b2l0 : Nat := 8
private def b2r0 (z : B2Params) : Nat := b2N z - 7
private def b2l1 (z : B2Params) : Nat := b2l0 + z.vb1
private def b2r1 (z : B2Params) : Nat := b2r0 z - (z.vb1 + 2)
private def b2l2 (z : B2Params) : Nat := b2l1 z + (z.vb4 + 2)
private def b2r2 (z : B2Params) : Nat := b2r1 z - z.vb4
private def b2l3 (z : B2Params) : Nat := b2l2 z + z.vb3
private def b2r3 (z : B2Params) : Nat := b2r2 z - (z.vb3 + 2)
private def b2l4 (z : B2Params) : Nat := b2l3 z + (z.ua3 + 1)
private def b2r4 (z : B2Params) : Nat := b2r3 z - z.ua3
private def b2l5 (z : B2Params) : Nat := b2l4 z + (z.ua4 + 1)
private def b2r5 (z : B2Params) : Nat := b2r4 z - z.ua4
private def b2l6 (z : B2Params) : Nat := b2l5 z + (z.ua2 + 1)
private def b2r6 (z : B2Params) : Nat := b2r5 z - z.ua2
private def b2l7 (z : B2Params) : Nat := b2l6 z + z.vb2
private def b2r7 (z : B2Params) : Nat := b2r6 z - (z.vb2 + 2)

private def b2Leaf (z : B2Params) (i j k : Nat) : Nat :=
  match i, j with
  | 0, 0 => pairLabel b2l0 (b2r0 z) (b2l1 z) (b2r1 z) k
  | 0, _ => b2l7 z + k
  | 1, 0 => 7
  | 1, 1 => pairLabel (b2l5 z) (b2r5 z) (b2l6 z) (b2r6 z) k
  | 1, _ => pairLabel (b2l3 z) (b2r3 z) (b2l4 z) (b2r4 z) k
  | 2, 0 => pairLabel (b2l4 z) (b2r4 z) (b2l5 z) (b2r5 z) k
  | 2, _ => pairLabel (b2l6 z) (b2r6 z) (b2l7 z) (b2r7 z) k
  | _, 0 => pairLabel (b2l2 z) (b2r2 z) (b2l3 z) (b2r3 z) k
  | _, _ => pairLabel (b2l1 z) (b2r1 z) (b2l2 z) (b2r2 z) k

private def b2Label (z : B2Params) : H3Vertex (b2T z) → Nat
  | .center => 0
  | .l1Leaf _ | .bRoot _ | .bLeaf .. | .aL2Leaf .. => 0
  | .aRoot i => match i.val with
    | 0 => b2N z - 1
    | 1 => 1
    | 2 => b2N z - 2
    | _ => b2N z
  | .aL2Star i j => match i.val, j.val with
    | 0, 0 => 2
    | 0, _ => b2N z - 6
    | 1, 0 => 3
    | 1, 1 => b2N z - 4
    | 1, _ => b2N z - 5
    | 2, 0 => 5
    | 2, _ => 6
    | _, 0 => 4
    | _, _ => b2N z - 3
  | .aL3Leaf i j k => b2Leaf z i.val j.val k.val

private theorem b2_zeroCentered_r0 (z : B2Params) :
    HasZeroCenteredGraceful (b2T z).numEdges (b2T z).toGraph .center := by
  apply zeroCentered_of_covers_root (f := b2Label z) rfl
  rw [b2N_eq]
  have hn_ge : 26 ≤ b2N z := by unfold b2N; omega
  have hr7_eq : b2r7 z = b2l7 z + z.ws9 := by
    simp only [b2r7, b2r6, b2r5, b2r4, b2r3, b2r2, b2r1, b2r0,
      b2l7, b2l6, b2l5, b2l4, b2l3, b2l2, b2l1, b2l0, b2N]; omega
  have c7 : Covers (b2Label z) (b2N z - 6) (b2l7 z) (b2r7 z) := by
    intro x xl xr
    apply at_hits
    let j : Fin (z.ws9 + 1) := ⟨x - b2l7 z, by omega⟩
    refine ⟨.aL3Leaf ⟨0, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ j, ?_, rfl⟩
    change b2l7 z + (x - b2l7 z) = x; omega
  have c6 : Covers (b2Label z) 6 (b2l6 z) (b2r6 z) := by
    have hb : z.vb2 + 2 ≤ b2r6 z := by simp only [b2r6, b2r5, b2r4, b2r3, b2r2, b2r1, b2r0, b2N]; omega
    apply shrink _ _ c7
    · simp only [b2l7, b2r7, b2l6, b2r6, b2l5, b2r5, b2l4, b2r4, b2l3, b2r3, b2l2, b2r2, b2l1, b2r1, b2l0, b2r0, b2N]; omega
    · exact splitChildren (m := 2 * z.vb2 + 2)
        (fun k => .aL3Leaf (T := b2T z) ⟨2, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b2l7; omega) (by unfold b2r7; omega) (by unfold b2l7 b2r7; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c5 : Covers (b2Label z) (b2N z - 4) (b2l5 z) (b2r5 z) := by
    have hb : z.ua2 ≤ b2r5 z := by simp only [b2r5, b2r4, b2r3, b2r2, b2r1, b2r0, b2N]; omega
    apply shrink _ _ c6
    · simp only [b2l6, b2r6, b2l5, b2r5, b2l4, b2r4, b2l3, b2r3, b2l2, b2r2, b2l1, b2r1, b2l0, b2r0, b2N]; omega
    · exact splitChildren (m := 2 * z.ua2 + 1)
        (fun k => .aL3Leaf (T := b2T z) ⟨1, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b2l6; omega) (by unfold b2r6; omega) (by unfold b2l6 b2r6; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c4 : Covers (b2Label z) 5 (b2l4 z) (b2r4 z) := by
    have hb : z.ua4 ≤ b2r4 z := by simp only [b2r4, b2r3, b2r2, b2r1, b2r0, b2N]; omega
    apply shrink _ _ c5
    · simp only [b2l5, b2r5, b2l4, b2r4, b2l3, b2r3, b2l2, b2r2, b2l1, b2r1, b2l0, b2r0, b2N]; omega
    · exact splitChildren (m := 2 * z.ua4 + 1)
        (fun k => .aL3Leaf (T := b2T z) ⟨2, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b2l5; omega) (by unfold b2r5; omega) (by unfold b2l5 b2r5; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c3 : Covers (b2Label z) (b2N z - 5) (b2l3 z) (b2r3 z) := by
    have hb : z.ua3 ≤ b2r3 z := by simp only [b2r3, b2r2, b2r1, b2r0, b2N]; omega
    apply shrink _ _ c4
    · simp only [b2l4, b2r4, b2l3, b2r3, b2l2, b2r2, b2l1, b2r1, b2l0, b2r0, b2N]; omega
    · exact splitChildren (m := 2 * z.ua3 + 1)
        (fun k => .aL3Leaf (T := b2T z) ⟨1, by exact of_decide_eq_true rfl⟩ ⟨2, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b2l4; omega) (by unfold b2r4; omega) (by unfold b2l4 b2r4; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c2 : Covers (b2Label z) 4 (b2l2 z) (b2r2 z) := by
    have hb : z.vb3 + 2 ≤ b2r2 z := by simp only [b2r2, b2r1, b2r0, b2N]; omega
    apply shrink _ _ c3
    · simp only [b2l3, b2r3, b2l2, b2r2, b2l1, b2r1, b2l0, b2r0, b2N]; omega
    · exact splitChildren (m := 2 * z.vb3 + 2)
        (fun k => .aL3Leaf (T := b2T z) ⟨3, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b2l3; omega) (by unfold b2r3; omega) (by unfold b2l3 b2r3; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c1 : Covers (b2Label z) (b2N z - 3) (b2l1 z) (b2r1 z) := by
    have hb : z.vb4 ≤ b2r1 z := by simp only [b2r1, b2r0, b2N]; omega
    apply shrink _ _ c2
    · simp only [b2l2, b2r2, b2l1, b2r1, b2l0, b2r0, b2N]; omega
    · exact splitChildren (m := 2 * z.vb4 + 2)
        (fun k => .aL3Leaf (T := b2T z) ⟨3, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b2l2; omega) (by unfold b2r2; omega) (by unfold b2l2 b2r2; omega)
        (fun _ => rfl) (fun _ => rfl)
  have c0 : Covers (b2Label z) 2 b2l0 (b2r0 z) := by
    have hb : z.vb1 + 2 ≤ b2r0 z := by simp only [b2r0, b2N]; omega
    apply shrink _ _ c1
    · simp only [b2l1, b2r1, b2l0, b2r0, b2N]; omega
    · exact splitChildren (m := 2 * z.vb1 + 2)
        (fun k => .aL3Leaf (T := b2T z) ⟨0, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ k)
        (by unfold b2l1; omega) (by unfold b2r1; omega) (by unfold b2l1 b2r1; omega)
        (fun _ => rfl) (fun _ => rfl)
  have t7 : Covers (b2Label z) (b2N z - 1) 8 (b2N z - 6) := by
    apply shrink _ _ c0
    · unfold b2l0 b2r0; omega
    · intro x xl xr xo
      have hx : x = b2N z - 6 := by unfold b2l0 b2r0 at xo; omega
      subst x; exact ⟨.aL2Star ⟨0, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t6 : Covers (b2Label z) 3 7 (b2N z - 6) := by
    apply shrink _ _ t7
    · omega
    · intro x xl xr xo
      have hx : x = 7 := by omega
      subst x; exact ⟨.aL3Leaf ⟨1, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t5 : Covers (b2Label z) (b2N z - 2) 5 (b2N z - 6) := by
    apply shrink _ _ t6
    · omega
    · intro x xl xr xo
      have hx : x = 5 ∨ x = 6 := by omega
      rcases hx with rfl | rfl
      · exact ⟨.aL2Star ⟨2, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
      · exact ⟨.aL2Star ⟨2, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t4 : Covers (b2Label z) 1 5 (b2N z - 4) := by
    apply shrink _ _ t5
    · omega
    · intro x xl xr xo
      have hx : x = b2N z - 5 ∨ x = b2N z - 4 := by omega
      rcases hx with rfl | rfl
      · exact ⟨.aL2Star ⟨1, by exact of_decide_eq_true rfl⟩ ⟨2, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
      · exact ⟨.aL2Star ⟨1, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t3 : Covers (b2Label z) (b2N z) 4 (b2N z - 3) := by
    apply shrink _ _ t4
    · omega
    · intro x xl xr xo
      have hx : x = 4 ∨ x = b2N z - 3 := by omega
      rcases hx with rfl | rfl
      · exact ⟨.aL2Star ⟨3, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
      · exact ⟨.aL2Star ⟨3, by exact of_decide_eq_true rfl⟩ ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t2 : Covers (b2Label z) 1 3 (b2N z - 3) := by
    apply shrink _ _ t3
    · omega
    · intro x xl xr xo
      have hx : x = 3 := by omega
      subst x; exact ⟨.aL2Star ⟨1, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  have t1 : Covers (b2Label z) (b2N z - 1) 2 (b2N z - 3) := by
    apply shrink _ _ t2
    · omega
    · intro x xl xr xo
      have hx : x = 2 := by omega
      subst x; exact ⟨.aL2Star ⟨0, by exact of_decide_eq_true rfl⟩ ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  apply shrink _ _ t1
  · omega
  · intro x xl xr xo
    have hx : x = 1 ∨ x = b2N z - 2 ∨ x = b2N z - 1 ∨ x = b2N z := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨.aRoot ⟨1, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
    · exact ⟨.aRoot ⟨2, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
    · exact ⟨.aRoot ⟨0, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
    · exact ⟨.aRoot ⟨3, by exact of_decide_eq_true rfl⟩, rfl, rfl⟩

/-- **Theorem B2 (`theorem_B2_d4_2223_zeroCentered`)**:
    Every complete diameter-6 tree in the 8-parameter subfamily
    `([2*vb1+2, ws9+1], [1, 2*ua2+1, 2*ua3+1], [2*ua4+1, 2*vb2+2], [2*vb3+2, 2*vb4+2])`
    with arbitrary `r ≥ 0` center leaves has diameter 6 and admits a 0-centered graceful labeling. -/
theorem theorem_B2_d4_2223_zeroCentered (z : B2Params) (r : Nat) :
    HasDiameter6 (z.tree r).toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful (z.tree r).toRootedH3Tree.numEdges (z.tree r).toRootedH3Tree.toGraph .center :=
  ⟨(z.tree r).hasDiameter6, lemma2_free_leaf_peeling (z.tree r).toRootedH3Tree (b2_zeroCentered_r0 z)⟩

/-- Permutation-invariant form of Theorem B2 for any complete `Diam6Tree` whose branch
    multiset matches `B2Params`. -/
theorem theorem_B2_d4_2223_equiv_zeroCentered (T : Diam6Tree) (z : B2Params)
    (hB : T.toRootedH3Tree.starsB = [])
    (hp : ∀ b ∈ T.toRootedH3Tree.branchesA, b.p = 0)
    (heq : BranchEquiv (T.toRootedH3Tree.branchesA.map BranchA.stars)
      [[2 * z.vb1 + 2, z.ws9 + 1], [1, 2 * z.ua2 + 1, 2 * z.ua3 + 1],
       [2 * z.ua4 + 1, 2 * z.vb2 + 2], [2 * z.vb3 + 2, 2 * z.vb4 + 2]]) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  apply lemma2_free_leaf_peeling
  rw [strip_eq_treeOfBranches T.toRootedH3Tree hB hp]
  have h1 : ValidBranches (T.toRootedH3Tree.branchesA.map BranchA.stars) := validBranches_of_complete _
  have h2 : ValidBranches [[2 * z.vb1 + 2, z.ws9 + 1], [1, 2 * z.ua2 + 1, 2 * z.ua3 + 1],
      [2 * z.ua4 + 1, 2 * z.vb2 + 2], [2 * z.vb3 + 2, 2 * z.vb4 + 2]] := heq.valid h1
  apply heq.zeroCentered h1 h2
  have hbase : treeOfBranches _ h2 = b2T z := rfl
  rw [hbase]
  exact b2_zeroCentered_r0 z

end GracefulDiam6
