import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Stage2
import GracefulDiam6.Theorems1
import GracefulDiam6.Automaton

namespace GracefulDiam6

/-!
# Theorem 2B Helpers

Modular helper lemmas for Theorem 2B (`Theorems2.lean`):
1. 4-class branch partition (`branchIsOddOnly`, `branchIsMix`, `branchIsEvenOnly`, `branchIsL2`)
   and star-sorting invariance.
2. Per-group star assignment along the canonical alternating chain (`pureGroup_assign_on_chain`,
   `mixGroup_assign_on_chain`, `l2Group_assign_on_chain`).
3. Odd/even prefix split finder (`theorem2B_find_split`).
4. Final tree assembler (`theorem2B_pack`).
-/

theorem list_getElem_eq_of_eq2B {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

theorem hasChildren_congr2B {n : Nat} {G : GracefulParentTree n}
    {w₁ w₂ : Fin (n + 1)} {d₁ d₂ : Nat} (hw : w₁ = w₂) (hd : d₁ = d₂)
    (h : HasChildren G w₁ d₁) : HasChildren G w₂ d₂ := by
  subst hw; subst hd; exact h

theorem list_stars_len_le_numL2 :
    ∀ (bs : List BranchA), (bs.map (fun b => b.stars.length)).sum ≤ (bs.map (fun b => b.numL2)).sum
  | [] => Nat.le_refl 0
  | b :: t => by
    have ih := list_stars_len_le_numL2 t
    have hb : b.stars.length ≤ b.numL2 := Nat.le_add_left _ _
    simp only [List.map_cons, List.sum_cons]
    omega

theorem assignedSlice_map_unpack2B {n : Nat} {α : Type} (l : List α) (f : α → Nat)
    {st0 st1 : BagState n} {P : Fin (n + 1) → Prop}
    (hsl : AssignedSlice st0 st1 (l.map f) P) :
    BagExtends st0 st1 ∧
    ∃ (lbls : Fin l.length → Fin (n + 1)) (kids : Fin l.length → List (Fin (n + 1))),
      (∀ i1 i2, lbls i1 = lbls i2 → i1 = i2) ∧
      (∀ i, P (lbls i)) ∧
      (∀ i, (kids i).length = f (l[i])) ∧
      (∀ i, (kids i).Nodup) ∧
      (∀ i, ∀ x ∈ kids i,
        st0.L ≤ x.val ∧ x.val ≤ st0.R ∧ (x.val < st1.L ∨ st1.R < x.val) ∧
        x ≠ st1.tree.root ∧ st1.tree.par x = lbls i) := by
  obtain ⟨hext, lbls0, kids0, hinj0, hP0, hlen0, hnd0, hpar0⟩ := hsl
  have hm : (l.map f).length = l.length := List.length_map f
  refine ⟨hext,
    fun i => lbls0 ⟨i.val, hm.symm ▸ i.isLt⟩,
    fun i => kids0 ⟨i.val, hm.symm ▸ i.isLt⟩,
    fun i1 i2 h => Fin.ext (by
      have h' := congrArg Fin.val (hinj0 ⟨i1.val, hm.symm ▸ i1.isLt⟩ ⟨i2.val, hm.symm ▸ i2.isLt⟩ h)
      exact h'),
    fun i => hP0 ⟨i.val, hm.symm ▸ i.isLt⟩,
    fun i => by rw [hlen0 ⟨i.val, hm.symm ▸ i.isLt⟩]; simp [List.getElem_map],
    fun i => hnd0 ⟨i.val, hm.symm ▸ i.isLt⟩,
    fun i x hx => hpar0 ⟨i.val, hm.symm ▸ i.isLt⟩ x hx⟩

theorem auto_slice_disj {n : Nat} {a1 b1 c1 d1 a2 b2 c2 d2 : Nat}
    (hL : b1 ≤ a2) (hR : d2 ≤ c1) (h12 : b1 ≤ c2 + 1) (h21 : b2 ≤ c1 + 1)
    (x : Fin (n + 1)) :
    ((a1 ≤ x.val ∧ x.val < b1) ∨ (c1 < x.val ∧ x.val ≤ d1)) →
    ¬ ((a2 ≤ x.val ∧ x.val < b2) ∨ (c2 < x.val ∧ x.val ≤ d2)) := by
  intro h1 h2
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem auto_range_in_L1 {n q a b c d : Nat}
    (ha : 1 ≤ a) (hb : b ≤ q + 1) (hc : n - q - 1 ≤ c) (x : Fin (n + 1)) :
    ((a ≤ x.val ∧ x.val < b) ∨ (c < x.val ∧ x.val ≤ d)) →
    (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := by
  intro h
  rcases h with ⟨_, _⟩ | ⟨_, _⟩
  · left; omega
  · right; omega

/-! ## 1. Branch Classes, Group Counts, & Partition Lemmas -/

/-- The 4 disjoint height-3 branch classes of Theorem 2B. -/
def branchIsL2 (b : BranchA) : Bool := decide (1 ≤ b.p)
def branchIsOddOnly (b : BranchA) : Bool := decide (b.p = 0) && b.stars.all (fun s => s % 2 == 1)
def branchIsEvenOnly (b : BranchA) : Bool := decide (b.p = 0) && b.stars.all (fun s => s % 2 == 0)
def branchIsMix (b : BranchA) : Bool :=
  decide (b.p = 0) && !(b.stars.all (fun s => s % 2 == 1)) && !(b.stars.all (fun s => s % 2 == 0))

/-- Count odd-`numL2` and even-`numL2` branches in a group `G : List BranchA`. -/
def groupOddCountA (G : List BranchA) : Nat := (G.filter (fun b => !(b.numL2 % 2 == 0))).length
def groupEvenCountA (G : List BranchA) : Nat := (G.filter (fun b => b.numL2 % 2 == 0)).length

/-- Count odd and even stars in `T.starsB`. -/
def groupOddCountB (B : List Nat) : Nat := (B.filter (fun t => !(t % 2 == 0))).length
def groupEvenCountB (B : List Nat) : Nat := (B.filter (fun t => t % 2 == 0)).length

theorem filter_map_length2B {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  rw [List.filter_map, List.length_map]; rfl

theorem branchClass_disj (b : BranchA) :
    (branchIsOddOnly b = true → branchIsMix b = false ∧ branchIsEvenOnly b = false ∧ branchIsL2 b = false) ∧
    (branchIsMix b = true → branchIsOddOnly b = false ∧ branchIsEvenOnly b = false ∧ branchIsL2 b = false) ∧
    (branchIsEvenOnly b = true → branchIsOddOnly b = false ∧ branchIsMix b = false ∧ branchIsL2 b = false) ∧
    (branchIsL2 b = true → branchIsOddOnly b = false ∧ branchIsMix b = false ∧ branchIsEvenOnly b = false) ∧
    (branchIsOddOnly b = true ∨ branchIsMix b = true ∨ branchIsEvenOnly b = true ∨ branchIsL2 b = true) := by
  have hnot_both : ¬ (b.stars.all (fun s => s % 2 == 1) = true ∧ b.stars.all (fun s => s % 2 == 0) = true) := by
    rintro ⟨h1, h2⟩
    rcases hs : b.stars with _ | ⟨s0, _⟩
    · exact b.stars_ne hs
    · rw [hs] at h1 h2; simp at h1 h2; omega
  unfold branchIsOddOnly branchIsMix branchIsEvenOnly branchIsL2
  cases hp0 : decide (b.p = 0) <;> cases h1 : b.stars.all (fun s => s % 2 == 1) <;>
    cases h2 : b.stars.all (fun s => s % 2 == 0)
  · have hL : decide (1 ≤ b.p) = true := by
      rw [decide_eq_true_eq]; rw [decide_eq_false_iff_not] at hp0; omega
    simp [hL]
  · have hL : decide (1 ≤ b.p) = true := by
      rw [decide_eq_true_eq]; rw [decide_eq_false_iff_not] at hp0; omega
    simp [hL]
  · have hL : decide (1 ≤ b.p) = true := by
      rw [decide_eq_true_eq]; rw [decide_eq_false_iff_not] at hp0; omega
    simp [hL]
  · exact absurd ⟨h1, h2⟩ hnot_both
  · have hL : decide (1 ≤ b.p) = false := by
      rw [decide_eq_false_iff_not]; rw [decide_eq_true_eq] at hp0; omega
    simp [hL]
  · have hL : decide (1 ≤ b.p) = false := by
      rw [decide_eq_false_iff_not]; rw [decide_eq_true_eq] at hp0; omega
    simp [hL]
  · have hL : decide (1 ≤ b.p) = false := by
      rw [decide_eq_false_iff_not]; rw [decide_eq_true_eq] at hp0; omega
    simp [hL]
  · exact absurd ⟨h1, h2⟩ hnot_both

theorem mem_sortBranchStarsOddFirst (b : BranchA) (s : Nat) :
    s ∈ (sortBranchStarsOddFirst b).stars ↔ s ∈ b.stars := by
  dsimp [sortBranchStarsOddFirst, listFilterPartition]
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hm : (!(s % 2 == 0)) = true
    · exact Or.inl ⟨h, hm⟩
    · exact Or.inr ⟨h, by simp [hm]⟩

theorem all_sortBranchStarsOddFirst (b : BranchA) (p : Nat → Bool) :
    (sortBranchStarsOddFirst b).stars.all p = b.stars.all p := by
  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
  exact ⟨fun h s hs => h s ((mem_sortBranchStarsOddFirst b s).mpr hs),
         fun h s hs => h s ((mem_sortBranchStarsOddFirst b s).mp hs)⟩

theorem branchClass_sortBranchStarsOddFirst (b : BranchA) :
    branchIsL2 (sortBranchStarsOddFirst b) = branchIsL2 b ∧
    branchIsOddOnly (sortBranchStarsOddFirst b) = branchIsOddOnly b ∧
    branchIsEvenOnly (sortBranchStarsOddFirst b) = branchIsEvenOnly b ∧
    branchIsMix (sortBranchStarsOddFirst b) = branchIsMix b ∧
    (sortBranchStarsOddFirst b).numL2 = b.numL2 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold branchIsOddOnly; rw [all_sortBranchStarsOddFirst]; rfl
  · unfold branchIsEvenOnly; rw [all_sortBranchStarsOddFirst]; rfl
  · unfold branchIsMix; rw [all_sortBranchStarsOddFirst, all_sortBranchStarsOddFirst]; rfl
  · unfold BranchA.numL2; rw [sortBranchStarsOddFirst_length]; rfl

theorem partition4_branchesA (bs : List BranchA) :
    let L2 := listFilterPartition bs branchIsOddOnly
    let L3 := listFilterPartition L2 (fun b => branchIsOddOnly b || branchIsMix b)
    let L4 := listFilterPartition L3 (fun b => !branchIsL2 b)
    L4 = bs.filter branchIsOddOnly ++ bs.filter branchIsMix ++
         bs.filter branchIsEvenOnly ++ bs.filter branchIsL2 := by
  intro L2 L3 L4
  let G1 := bs.filter branchIsOddOnly
  let G2 := bs.filter branchIsMix
  let G3 := bs.filter branchIsEvenOnly
  let G4 := bs.filter branchIsL2
  have h1_keep : G1.filter (fun b => branchIsOddOnly b || branchIsMix b) = G1 :=
    List.filter_eq_self.mpr (fun b hb => by rw [(List.mem_filter.mp hb).2]; rfl)
  have h1_drop : G1.filter (fun b => !(branchIsOddOnly b || branchIsMix b)) = [] := by
    rw [List.filter_eq_nil_iff]; intro b hb; simp [(List.mem_filter.mp hb).2]
  have hL3_left : L2.filter (fun b => branchIsOddOnly b || branchIsMix b) = G1 ++ G2 := by
    dsimp [L2, listFilterPartition]; rw [List.filter_append, h1_keep]; congr 1
    rw [List.filter_filter]; apply List.filter_congr; intro b _
    have hd := branchClass_disj b
    cases h1 : branchIsOddOnly b <;> cases h2 : branchIsMix b
    · rfl
    · rfl
    · rfl
    · exact absurd h2 (by rw [(hd.1 h1).1]; decide)
  have hL3_right : L2.filter (fun b => !(branchIsOddOnly b || branchIsMix b)) =
      bs.filter (fun b => branchIsEvenOnly b || branchIsL2 b) := by
    dsimp [L2, listFilterPartition]; rw [List.filter_append, h1_drop, List.nil_append, List.filter_filter]
    apply List.filter_congr; intro b _
    have hd := branchClass_disj b
    rcases hd.2.2.2.2 with h | h | h | h
    · simp [h, (hd.1 h).1, (hd.1 h).2.1, (hd.1 h).2.2]
    · simp [h, (hd.2.1 h).1, (hd.2.1 h).2.1, (hd.2.1 h).2.2]
    · simp [h, (hd.2.2.1 h).1, (hd.2.2.1 h).2.1, (hd.2.2.1 h).2.2]
    · simp [h, (hd.2.2.2.1 h).1, (hd.2.2.2.1 h).2.1, (hd.2.2.2.1 h).2.2]
  have hL3 : L3 = (G1 ++ G2) ++ bs.filter (fun b => branchIsEvenOnly b || branchIsL2 b) := by
    dsimp [L3, listFilterPartition]; rw [hL3_left, hL3_right]
  have h12_notL2 : (G1 ++ G2).filter (fun b => !branchIsL2 b) = G1 ++ G2 :=
    List.filter_eq_self.mpr (fun b hb => by
      rw [List.mem_append, List.mem_filter, List.mem_filter] at hb
      rcases hb with ⟨_, h⟩ | ⟨_, h⟩
      · simp [(branchClass_disj b).1 h |>.2.2]
      · simp [(branchClass_disj b).2.1 h |>.2.2])
  have h12_L2 : (G1 ++ G2).filter (fun b => !(!branchIsL2 b)) = [] := by
    rw [List.filter_eq_nil_iff]; intro b hb
    rw [List.mem_append, List.mem_filter, List.mem_filter] at hb
    rcases hb with ⟨_, h⟩ | ⟨_, h⟩
    · simp [(branchClass_disj b).1 h |>.2.2]
    · simp [(branchClass_disj b).2.1 h |>.2.2]
  have h3_eq : (bs.filter (fun b => branchIsEvenOnly b || branchIsL2 b)).filter (fun b => !branchIsL2 b) = G3 := by
    rw [List.filter_filter]; apply List.filter_congr; intro b _
    have hd := branchClass_disj b
    cases he : branchIsEvenOnly b <;> cases hl : branchIsL2 b
    · rfl
    · rfl
    · rfl
    · exact absurd hl (by rw [(hd.2.2.1 he).2.2]; decide)
  have h4_eq : (bs.filter (fun b => branchIsEvenOnly b || branchIsL2 b)).filter (fun b => !(!branchIsL2 b)) = G4 := by
    rw [List.filter_filter]; apply List.filter_congr; intro b _
    cases branchIsL2 b <;> simp
  dsimp [L4, listFilterPartition]
  rw [hL3, List.filter_append, h12_notL2, h3_eq, List.filter_append, h12_L2, List.nil_append, h4_eq, List.append_assoc]

/-! ## 2. Per-Group Star Assignment Helpers on the Canonical Chain -/

/-- Pure `p = 0` group (`G_odd` or `G_even`): star assignment via `assignedSlice_pigeonhole`. -/
theorem pureGroup_assign_on_chain {n : Nat} (G : List BranchA) (st0 st1 stEnd : BagState n)
    (P_G : Fin (n + 1) → Prop) (C_seg : List (Fin (n + 1)))
    (hp0 : ∀ b ∈ G, b.p = 0)
    (hsl : AssignedSlice st0 st1 (G.map (fun b => b.numL2)) P_G)
    (hext1E : BagExtends st1 stEnd)
    (hC_nd : C_seg.Nodup)
    (hC_len : C_seg.length = (G.map (fun b => b.stars.length)).sum)
    (hsub : ∀ x : Fin (n + 1), st0.L ≤ x.val → x.val ≤ st0.R → (x.val < st1.L ∨ st1.R < x.val) → x ∈ C_seg) :
    ∃ (lbls : Fin G.length → Fin (n + 1)) (kids : Fin G.length → List (Fin (n + 1))) (sG : Fin (n + 1) → Nat),
      (∀ i1 i2, lbls i1 = lbls i2 → i1 = i2) ∧
      (∀ i, P_G (lbls i)) ∧
      (∀ i, (kids i).length = (G[i]).stars.length) ∧
      (∀ i, (kids i).Nodup) ∧
      (∀ i, ∀ x ∈ kids i, x ∈ C_seg ∧ x ≠ stEnd.tree.root ∧ stEnd.tree.par x = lbls i ∧
        (x.val < stEnd.L ∨ stEnd.R < x.val)) ∧
      (C_seg.map sG).sum = (G.map (fun b => b.stars.sum)).sum ∧
      (∀ P : Nat → Prop, (∀ b ∈ G, ∀ s ∈ b.stars, P s) → ∀ w ∈ C_seg, P (sG w)) ∧
      (∀ (i : Fin G.length) (j : Fin (G[i]).stars.length) (hj : j.val < (kids i).length),
        sG ((kids i)[j.val]'hj) = (G[i]).stars[j]) := by
  have hmap_eq : G.map (fun b => b.numL2) = G.map (fun b => b.stars.length) :=
    List.map_congr_left (fun b hb => by unfold BranchA.numL2; rw [hp0 b hb, Nat.zero_add])
  rw [hmap_eq] at hsl
  obtain ⟨_, lbls, kids, hinj, hP, hk_len, hk_nd, hk_par⟩ := assignedSlice_map_unpack2B G (fun b => b.stars.length) hsl
  obtain ⟨sG, hsG_sum, hsG_P, hsG_get⟩ :=
    assignedSlice_pigeonhole G st1.tree.par lbls kids C_seg hC_nd hC_len hinj hk_len hk_nd
      (fun i x hx => let p := hk_par i x hx; ⟨hsub x p.1 p.2.1 p.2.2.1, p.2.2.2.2⟩)
  have hL1E := hext1E.L_le; have hR1E := hext1E.R_le
  refine ⟨lbls, kids, sG, hinj, hP, hk_len, hk_nd, fun i x hx => ?_, hsG_sum, hsG_P, hsG_get⟩
  have p := hk_par i x hx
  exact ⟨hsub x p.1 p.2.1 p.2.2.1, by rw [hext1E.root_eq]; exact p.2.2.2.1,
    by rw [hext1E.par_out x p.2.2.1]; exact p.2.2.2.2, by omega⟩

/-- Singleton group `G_mix` (`G_mix.length ≤ 1`): aligns children directly with `C_mix`. -/
theorem mixGroup_assign_on_chain {n : Nat} (G_mix : List BranchA) (st1 st2 stEnd : BagState n)
    (P_mix : Fin (n + 1) → Prop) (C_mix : List (Fin (n + 1)))
    (hlen_le : G_mix.length ≤ 1) (hp0 : ∀ b ∈ G_mix, b.p = 0)
    (hsl : AssignedSlice st1 st2 (G_mix.map (fun b => b.numL2)) P_mix)
    (hext2E : BagExtends st2 stEnd)
    (hC_nd : C_mix.Nodup)
    (hC_len : C_mix.length = (G_mix.map (fun b => b.stars.length)).sum)
    (hsub : ∀ x : Fin (n + 1), st1.L ≤ x.val → x.val ≤ st1.R → (x.val < st2.L ∨ st2.R < x.val) → x ∈ C_mix) :
    ∃ (lbls : Fin G_mix.length → Fin (n + 1)) (kids : Fin G_mix.length → List (Fin (n + 1))) (sM : Fin (n + 1) → Nat),
      (∀ i1 i2, lbls i1 = lbls i2 → i1 = i2) ∧
      (∀ i, P_mix (lbls i)) ∧
      (∀ i, (kids i).length = (G_mix[i]).stars.length) ∧
      (∀ i, (kids i).Nodup) ∧
      (∀ i, ∀ x ∈ kids i, x ∈ C_mix ∧ x ≠ stEnd.tree.root ∧ stEnd.tree.par x = lbls i ∧
        (x.val < stEnd.L ∨ stEnd.R < x.val)) ∧
      (C_mix.map sM).sum = (G_mix.map (fun b => b.stars.sum)).sum ∧
      (∀ (b : BranchA) (hb : G_mix = [b]) (k : Nat) (hk : k < C_mix.length),
        sM (C_mix[k]'hk) = b.stars[k]'(by rw [hb] at hC_len; simp at hC_len; omega)) ∧
      (∀ (i : Fin G_mix.length) (j : Fin (G_mix[i]).stars.length) (hj : j.val < (kids i).length),
        sM ((kids i)[j.val]'hj) = (G_mix[i]).stars[j]) := by
  have hL2E := hext2E.L_le; have hR2E := hext2E.R_le
  rcases G_mix with _ | ⟨b, r⟩
  · have hC_nil : C_mix = [] := List.eq_nil_of_length_eq_zero (by simpa using hC_len)
    subst hC_nil
    exact ⟨fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _), fun _ => 0,
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), rfl, (fun _ h => by cases h),
      fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  · have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hlen_le; omega)
    subst hr_nil
    have hb_p : b.p = 0 := hp0 b List.mem_cons_self
    have hmap_eq : ([b] : List BranchA).map (fun x => x.numL2) = [b.stars.length] := by
      simp [BranchA.numL2, hb_p]
    rw [hmap_eq] at hsl
    obtain ⟨_, lbls0, kids0, _, hP0, hk0_len, hk0_nd, hk0_par⟩ := hsl
    have hk0_eq : (kids0 ⟨0, by simp⟩).length = b.stars.length := hk0_len ⟨0, by simp⟩
    have hC_len' : C_mix.length = b.stars.length := by simpa using hC_len
    have hperm := list_perm_props_of_sub_eq_len (kids0 ⟨0, by simp⟩) C_mix (hk0_nd ⟨0, by simp⟩) hC_nd
      (by omega) (fun x hx => let p := hk0_par ⟨0, by simp⟩ x hx; hsub x p.1 p.2.1 p.2.2.1)
    let sM := listLookup C_mix b.stars
    refine ⟨fun _ => lbls0 ⟨0, by simp⟩, fun _ => C_mix, sM,
      fun i1 i2 _ => Fin.ext (by have h1 : i1.val < 1 := i1.isLt; have h2 : i2.val < 1 := i2.isLt; omega),
      fun _ => hP0 ⟨0, by simp⟩,
      fun i => by
        cases i with | mk iv hv =>
          have hv0 : iv = 0 := by simp at hv; omega
          subst hv0; exact hC_len',
      fun _ => hC_nd,
      fun _ x hx => by
        have hxk : x ∈ kids0 ⟨0, by simp⟩ := hperm.1 x hx
        have p := hk0_par ⟨0, by simp⟩ x hxk
        exact ⟨hx, by rw [hext2E.root_eq]; exact p.2.2.2.1,
          by rw [hext2E.par_out x p.2.2.1]; exact p.2.2.2.2, by omega⟩,
      by simp [sM, listLookup_map_eq C_mix b.stars hC_nd hC_len'],
      fun b' hb' k hk => by
        cases hb'; exact listLookup_getElem C_mix b.stars hC_nd hC_len' k hk,
      fun i j hj => by
        cases i with | mk iv hv =>
          have hv0 : iv = 0 := by simp at hv; omega
          subst hv0; exact listLookup_getElem C_mix b.stars hC_nd hC_len' j.val hj⟩

/-- Singleton group `G_L2` (`G_L2.length ≤ 1`): stars on `C_L2.take b.stars.length`, leaves on `C_L2.drop`. -/
theorem l2Group_assign_on_chain {n : Nat} (G_L2 : List BranchA) (st3 st4 stEnd : BagState n)
    (P_L2 : Fin (n + 1) → Prop) (C_L2 : List (Fin (n + 1)))
    (hlen_le : G_L2.length ≤ 1)
    (hsl : AssignedSlice st3 st4 (G_L2.map (fun b => b.numL2)) P_L2)
    (hext4E : BagExtends st4 stEnd)
    (hC_nd : C_L2.Nodup)
    (hC_len : C_L2.length = (G_L2.map (fun b => b.numL2)).sum)
    (hsub : ∀ x : Fin (n + 1), st3.L ≤ x.val → x.val ≤ st3.R → (x.val < st4.L ∨ st4.R < x.val) → x ∈ C_L2) :
    ∃ (lbls : Fin G_L2.length → Fin (n + 1))
      (kL kS : Fin G_L2.length → List (Fin (n + 1))) (sL : Fin (n + 1) → Nat),
      (∀ i1 i2, lbls i1 = lbls i2 → i1 = i2) ∧
      (∀ i, P_L2 (lbls i)) ∧
      (∀ i, (kL i).length = (G_L2[i]).p) ∧ (∀ i, (kL i).Nodup) ∧
      (∀ i, ∀ x ∈ kL i, x ≠ stEnd.tree.root ∧ stEnd.tree.par x = lbls i ∧
        (x.val < stEnd.L ∨ stEnd.R < x.val)) ∧
      (∀ i, (kS i).length = (G_L2[i]).stars.length) ∧ (∀ i, (kS i).Nodup) ∧
      (∀ i, ∀ x ∈ kS i, x ∈ C_L2.take (G_L2.map (fun b => b.stars.length)).sum ∧
        x ≠ stEnd.tree.root ∧ stEnd.tree.par x = lbls i ∧ (x.val < stEnd.L ∨ stEnd.R < x.val)) ∧
      (∀ i, ∀ x ∈ kL i, x ∉ kS i) ∧
      ((C_L2.take (G_L2.map (fun b => b.stars.length)).sum).map sL).sum = (G_L2.map (fun b => b.stars.sum)).sum ∧
      (∀ (b : BranchA), G_L2 = [b] → ∀ (k : Nat) (hk : k < (C_L2.take b.stars.length).length),
        sL ((C_L2.take b.stars.length)[k]'hk) = b.stars[k]'(by rw [List.length_take] at hk; omega)) ∧
      (∀ (i : Fin G_L2.length) (j : Fin (G_L2[i]).stars.length) (hj : j.val < (kS i).length),
        sL ((kS i)[j.val]'hj) = (G_L2[i]).stars[j]) := by
  have hL4E := hext4E.L_le; have hR4E := hext4E.R_le
  rcases G_L2 with _ | ⟨b, r⟩
  · have hC_nil : C_L2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hC_len)
    subst hC_nil
    exact ⟨fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun _ => 0,
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), rfl, (fun _ h => by cases h),
      fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  · have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hlen_le; omega)
    subst hr_nil
    have hC_len' : C_L2.length = b.p + b.stars.length := by simpa [BranchA.numL2] using hC_len
    obtain ⟨_, lbls0, kids0, _, hP0, hk0_len, hk0_nd, hk0_par⟩ := hsl
    have hk0_eq : (kids0 ⟨0, by simp⟩).length = b.p + b.stars.length := by simpa [BranchA.numL2] using hk0_len ⟨0, by simp⟩
    have hperm := list_perm_props_of_sub_eq_len (kids0 ⟨0, by simp⟩) C_L2 (hk0_nd ⟨0, by simp⟩) hC_nd
      (by omega) (fun x hx => let p := hk0_par ⟨0, by simp⟩ x hx; hsub x p.1 p.2.1 p.2.2.1)
    let C_S := C_L2.take b.stars.length
    let C_L := C_L2.drop b.stars.length
    have hCS_len : C_S.length = b.stars.length := by dsimp [C_S]; rw [List.length_take]; omega
    have hCL_len : C_L.length = b.p := by dsimp [C_L]; rw [List.length_drop]; omega
    have hsp : C_S ++ C_L = C_L2 := List.take_append_drop b.stars.length C_L2
    have hnd_sp : C_S.Nodup ∧ C_L.Nodup ∧ (∀ x ∈ C_S, ∀ y ∈ C_L, x ≠ y) := by
      have h := hC_nd; rw [← hsp, List.nodup_append] at h; exact h
    let sL := listLookup C_S b.stars
    have hsum_eq : (([b] : List BranchA).map (fun x => x.stars.length)).sum = b.stars.length := by simp
    refine ⟨fun _ => lbls0 ⟨0, by simp⟩, fun _ => C_L, fun _ => C_S, sL,
      fun i1 i2 _ => Fin.ext (by have h1 : i1.val < 1 := i1.isLt; have h2 : i2.val < 1 := i2.isLt; omega),
      fun _ => hP0 ⟨0, by simp⟩,
      fun i => by
        cases i with | mk iv hv =>
          have hv0 : iv = 0 := by simp at hv; omega
          subst hv0; exact hCL_len,
      fun _ => hnd_sp.2.1,
      fun _ x hx => by
        have hxm : x ∈ C_L2 := hsp ▸ List.mem_append_right _ hx
        have hxk : x ∈ kids0 ⟨0, by simp⟩ := hperm.1 x hxm
        have p := hk0_par ⟨0, by simp⟩ x hxk
        exact ⟨by rw [hext4E.root_eq]; exact p.2.2.2.1,
          by rw [hext4E.par_out x p.2.2.1]; exact p.2.2.2.2, by omega⟩,
      fun i => by
        cases i with | mk iv hv =>
          have hv0 : iv = 0 := by simp at hv; omega
          subst hv0; exact hCS_len,
      fun _ => hnd_sp.1,
      fun _ x hx => by
        have hxm : x ∈ C_L2 := hsp ▸ List.mem_append_left _ hx
        have hxk : x ∈ kids0 ⟨0, by simp⟩ := hperm.1 x hxm
        have p := hk0_par ⟨0, by simp⟩ x hxk
        exact ⟨by rw [hsum_eq]; exact hx, by rw [hext4E.root_eq]; exact p.2.2.2.1,
          by rw [hext4E.par_out x p.2.2.1]; exact p.2.2.2.2, by omega⟩,
      fun _ x hxL hxS => hnd_sp.2.2 x hxS x hxL rfl,
      by rw [hsum_eq]; simp [sL, C_S, listLookup_map_eq C_S b.stars hnd_sp.1 hCS_len],
      fun b' hb' k hk => by cases hb'; exact listLookup_getElem C_S b.stars hnd_sp.1 hCS_len k hk,
      fun i j hj => by
        cases i with | mk iv hv =>
          have hv0 : iv = 0 := by simp at hv; omega
          subst hv0; exact listLookup_getElem C_S b.stars hnd_sp.1 hCS_len j.val hj⟩

/-! ## 3. Odd/Even Prefix Split Finder Along Active Chain -/

theorem theorem2B_find_split {n : Nat}
    (G_odd G_mix G_even G_L2 : List BranchA)
    (C_act C1 C2 C3 C4 : List (Fin (n + 1)))
    (s1_f s2_f s3_f s4_f sFun : Fin (n + 1) → Nat)
    (hG1_p : ∀ b ∈ G_odd, b.p = 0 ∧ ∀ s ∈ b.stars, 1 ≤ s ∧ s % 2 = 1)
    (hG3_p : ∀ b ∈ G_even, b.p = 0 ∧ ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hG2_le : G_mix.length ≤ 1) (hG4_le : G_L2.length ≤ 1)
    (hG4_ev : G_mix ≠ [] ∨ G_even ≠ [] → ∀ b ∈ G_L2, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hstars_sorted : ∀ b ∈ G_odd ++ G_mix ++ G_even ++ G_L2, ∃ o : Nat, o ≤ b.stars.length ∧
      (∀ s ∈ b.stars.take o, 1 ≤ s ∧ s % 2 = 1) ∧
      (∀ s ∈ b.stars.drop o, 2 ≤ s ∧ s % 2 = 0))
    (hC1_len : C1.length = (G_odd.map (fun b => b.stars.length)).sum)
    (hC2_len : C2.length = (G_mix.map (fun b => b.stars.length)).sum)
    (hC3_len : C3.length = (G_even.map (fun b => b.stars.length)).sum)
    (hC4_len : C4.length = (G_L2.map (fun b => b.numL2)).sum)
    (hCact_sp : C_act = C1 ++ C2 ++ C3 ++ C4.take (G_L2.map (fun b => b.stars.length)).sum)
    (hsFun1 : ∀ w ∈ C1, sFun w = s1_f w)
    (hsFun2 : ∀ w ∈ C2, sFun w = s2_f w)
    (hsFun3 : ∀ w ∈ C3, sFun w = s3_f w)
    (hsFun4 : ∀ w ∈ C4.take (G_L2.map (fun b => b.stars.length)).sum, sFun w = s4_f w)
    (hs1_P : ∀ P : Nat → Prop, (∀ b ∈ G_odd, ∀ s ∈ b.stars, P s) → ∀ w ∈ C1, P (s1_f w))
    (hs2_C : ∀ (b : BranchA) (hb : G_mix = [b]) (k : Nat) (hk : k < C2.length),
      s2_f (C2[k]'hk) = b.stars[k]'(by rw [hb] at hC2_len; simp at hC2_len; omega))
    (hs3_P : ∀ P : Nat → Prop, (∀ b ∈ G_even, ∀ s ∈ b.stars, P s) → ∀ w ∈ C3, P (s3_f w))
    (hs4_C : ∀ (b : BranchA), G_L2 = [b] → ∀ (k : Nat) (hk : k < (C4.take b.stars.length).length),
      s4_f ((C4.take b.stars.length)[k]'hk) = b.stars[k]'(by rw [List.length_take] at hk; omega)) :
    ∃ o : Nat, o ≤ C_act.length ∧
      (∀ w ∈ C_act.take o, 1 ≤ sFun w ∧ sFun w % 2 = 1) ∧
      (∀ w ∈ C_act.drop o, 2 ≤ sFun w ∧ sFun w % 2 = 0) := by
  let sL2_cnt := (G_L2.map (fun b => b.stars.length)).sum
  let C4S := C4.take sL2_cnt
  have hsL2_le : sL2_cnt ≤ C4.length := by rw [hC4_len]; exact list_stars_len_le_numL2 G_L2
  have hC4S_len : C4S.length = sL2_cnt := by dsimp [C4S]; rw [List.length_take]; omega
  have hCact_len : C_act.length = C1.length + C2.length + C3.length + C4S.length := by
    rw [hCact_sp]; simp only [C4S, List.length_append]; rfl
  by_cases h23 : G_mix ≠ [] ∨ G_even ≠ []
  · have h4_ev : ∀ w ∈ C4S, 2 ≤ sFun w ∧ sFun w % 2 = 0 := fun w hw => by
      rw [hsFun4 w hw]
      rcases hG4_eq : G_L2 with _ | ⟨b4, r4'⟩
      · simp [C4S, sL2_cnt, hG4_eq] at hw
      · have hr4_nil : r4' = [] := List.eq_nil_of_length_eq_zero (by rw [hG4_eq, List.length_cons] at hG4_le; omega)
        subst hr4_nil
        have hC4S_eq : C4S = C4.take b4.stars.length := by simp [C4S, sL2_cnt, hG4_eq]
        rw [hC4S_eq] at hw; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        rw [hs4_C b4 hG4_eq k hk]
        exact hG4_ev h23 b4 (by rw [hG4_eq]; simp) _ (List.getElem_mem _)
    rcases hG2_eq : G_mix with _ | ⟨b2, r2'⟩
    · have hC2_nil : C2 = [] := List.eq_nil_of_length_eq_zero (by rw [hC2_len, hG2_eq]; rfl)
      refine ⟨C1.length, by omega, ?_, ?_⟩
      · intro w hw
        rw [hCact_sp, hC2_nil, List.append_nil, List.append_assoc,
            List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hw
        rw [hsFun1 w hw]; exact hs1_P (fun s => 1 ≤ s ∧ s % 2 = 1) (fun b hb => (hG1_p b hb).2) w hw
      · intro w hw
        rw [hCact_sp, hC2_nil, List.append_nil, List.append_assoc,
            List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append, List.mem_append] at hw
        rcases hw with h3 | h4
        · rw [hsFun3 w h3]; exact hs3_P (fun s => 2 ≤ s ∧ s % 2 = 0) (fun b hb => (hG3_p b hb).2) w h3
        · exact h4_ev w h4
    · have hr2_nil : r2' = [] := List.eq_nil_of_length_eq_zero (by rw [hG2_eq, List.length_cons] at hG2_le; omega)
      subst hr2_nil
      have hb2_mem : b2 ∈ G_odd ++ G_mix ++ G_even ++ G_L2 := by rw [hG2_eq]; simp
      obtain ⟨o2, ho2_le, ho2_odd, ho2_ev⟩ := hstars_sorted b2 hb2_mem
      have hC2_b2 : C2.length = b2.stars.length := by rw [hC2_len, hG2_eq]; simp
      refine ⟨C1.length + o2, by omega, ?_, ?_⟩
      · intro w hw
        rw [hCact_sp, List.append_assoc, List.append_assoc, List.take_append,
            List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.take_append_of_le_length (by omega), List.mem_append] at hw
        rcases hw with h1 | h2
        · rw [hsFun1 w h1]; exact hs1_P (fun s => 1 ≤ s ∧ s % 2 = 1) (fun b hb => (hG1_p b hb).2) w h1
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h2
          rw [List.getElem_take]
          have hk' : k < C2.length := by rw [List.length_take] at hk; omega
          rw [hsFun2 _ (List.getElem_mem hk'), hs2_C b2 hG2_eq k hk']
          have hmem_tk : b2.stars[k]'(by omega) ∈ b2.stars.take o2 := by
            have hk_o2 : k < (b2.stars.take o2).length := by rw [List.length_take] at hk ⊢; omega
            have h := List.getElem_mem hk_o2; rw [List.getElem_take] at h; exact h
          exact ho2_odd _ hmem_tk
      · intro w hw
        rw [hCact_sp, List.append_assoc, List.append_assoc, List.drop_append,
            List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left,
            List.drop_append_of_le_length (by omega), List.mem_append, List.mem_append] at hw
        rcases hw with h2 | h3 | h4
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h2
          rw [List.getElem_drop]
          have hk' : o2 + k < C2.length := by rw [List.length_drop] at hk; omega
          rw [hsFun2 _ (List.getElem_mem hk'), hs2_C b2 hG2_eq (o2 + k) hk']
          have hmem_dr : b2.stars[o2 + k]'(by omega) ∈ b2.stars.drop o2 := by
            have hk_o2 : k < (b2.stars.drop o2).length := by rw [List.length_drop] at hk ⊢; omega
            have h := List.getElem_mem hk_o2; rw [List.getElem_drop] at h; exact h
          exact ho2_ev _ hmem_dr
        · rw [hsFun3 w h3]; exact hs3_P (fun s => 2 ≤ s ∧ s % 2 = 0) (fun b hb => (hG3_p b hb).2) w h3
        · exact h4_ev w h4
  · have hG2_nil : G_mix = [] := Classical.byContradiction (fun h => h23 (Or.inl h))
    have hG3_nil : G_even = [] := Classical.byContradiction (fun h => h23 (Or.inr h))
    have hC2_nil : C2 = [] := List.eq_nil_of_length_eq_zero (by rw [hC2_len, hG2_nil]; rfl)
    have hC3_nil : C3 = [] := List.eq_nil_of_length_eq_zero (by rw [hC3_len, hG3_nil]; rfl)
    rcases hG4_eq : G_L2 with _ | ⟨b4, r4'⟩
    · have hC4S_nil : C4S = [] := by simp [C4S, sL2_cnt, hG4_eq]
      refine ⟨C1.length, by omega, ?_, ?_⟩
      · intro w hw
        rw [hCact_sp, hC2_nil, hC3_nil] at hw
        change w ∈ (C1 ++ [] ++ [] ++ C4S).take C1.length at hw
        rw [hC4S_nil] at hw; simp only [List.append_nil, List.take_length] at hw
        rw [hsFun1 w hw]; exact hs1_P (fun s => 1 ≤ s ∧ s % 2 = 1) (fun b hb => (hG1_p b hb).2) w hw
      · intro w hw
        rw [hCact_sp, hC2_nil, hC3_nil] at hw
        change w ∈ (C1 ++ [] ++ [] ++ C4S).drop C1.length at hw
        rw [hC4S_nil] at hw; simp only [List.append_nil, List.drop_length] at hw; simp at hw
    · have hr4_nil : r4' = [] := List.eq_nil_of_length_eq_zero (by rw [hG4_eq, List.length_cons] at hG4_le; omega)
      subst hr4_nil
      have hb4_mem : b4 ∈ G_odd ++ G_mix ++ G_even ++ G_L2 := by rw [hG4_eq]; simp
      obtain ⟨o4, ho4_le, ho4_odd, ho4_ev⟩ := hstars_sorted b4 hb4_mem
      have hC4S_eq : C4S = C4.take b4.stars.length := by simp [C4S, sL2_cnt, hG4_eq]
      have hC4S_b4 : C4S.length = b4.stars.length := by rw [hC4S_len]; simp [sL2_cnt, hG4_eq]
      refine ⟨C1.length + o4, by omega, ?_, ?_⟩
      · intro w hw
        rw [hCact_sp, hC2_nil, hC3_nil] at hw
        change w ∈ (C1 ++ [] ++ [] ++ C4S).take (C1.length + o4) at hw
        simp only [List.append_nil] at hw
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.mem_append] at hw
        rcases hw with h1 | h4
        · rw [hsFun1 w h1]; exact hs1_P (fun s => 1 ≤ s ∧ s % 2 = 1) (fun b hb => (hG1_p b hb).2) w h1
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h4
          rw [List.getElem_take]
          have hk' : k < C4S.length := by rw [List.length_take] at hk; omega
          rw [hsFun4 _ (List.getElem_mem hk')]
          have h1 := list_getElem_eq_of_eq2B hC4S_eq k hk' (by rw [← hC4S_eq]; exact hk')
          rw [h1, hs4_C b4 hG4_eq k (by rw [← hC4S_eq]; exact hk')]
          have hmem_tk : b4.stars[k]'(by omega) ∈ b4.stars.take o4 := by
            have hk_o4 : k < (b4.stars.take o4).length := by rw [List.length_take] at hk ⊢; omega
            have h := List.getElem_mem hk_o4; rw [List.getElem_take] at h; exact h
          exact ho4_odd _ hmem_tk
      · intro w hw
        rw [hCact_sp, hC2_nil, hC3_nil] at hw
        change w ∈ (C1 ++ [] ++ [] ++ C4S).drop (C1.length + o4) at hw
        simp only [List.append_nil] at hw
        rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left] at hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        rw [List.getElem_drop]
        have hk' : o4 + k < C4S.length := by rw [List.length_drop] at hk; omega
        rw [hsFun4 _ (List.getElem_mem hk')]
        have h1 := list_getElem_eq_of_eq2B hC4S_eq (o4 + k) hk' (by rw [← hC4S_eq]; exact hk')
        rw [h1, hs4_C b4 hG4_eq (o4 + k) (by rw [← hC4S_eq]; exact hk')]
        have hmem_dr : b4.stars[o4 + k]'(by omega) ∈ b4.stars.drop o4 := by
          have hk_o4 : k < (b4.stars.drop o4).length := by rw [List.length_drop] at hk ⊢; omega
          have h := List.getElem_mem hk_o4; rw [List.getElem_drop] at h; exact h
        exact ho4_ev _ hmem_dr

/-! ## 4. Compositional `GroupPack` Assembler for Theorem 2B -/

/-- Packed Stage-1 + Stage-2 realization of a contiguous list `Gs` of height-3 branches inside `G`. -/
structure GroupPack (n : Nat) (G : GracefulParentTree n) (Gs : List BranchA) (P : Fin (n + 1) → Prop) where
  lbl : Fin Gs.length → Fin (n + 1)
  kL : Fin Gs.length → List (Fin (n + 1))
  kS : Fin Gs.length → List (Fin (n + 1))
  inj : ∀ i1 i2 : Fin Gs.length, lbl i1 = lbl i2 → i1 = i2
  inP : ∀ i : Fin Gs.length, P (lbl i)
  kL_len : ∀ i : Fin Gs.length, (kL i).length = (Gs[i]).p
  kL_nd : ∀ i : Fin Gs.length, (kL i).Nodup
  kL_par : ∀ (i : Fin Gs.length), ∀ x ∈ kL i, x ≠ G.root ∧ G.par x = lbl i
  kS_len : ∀ i : Fin Gs.length, (kS i).length = (Gs[i]).stars.length
  kS_nd : ∀ i : Fin Gs.length, (kS i).Nodup
  kS_par : ∀ (i : Fin Gs.length), ∀ x ∈ kS i, x ≠ G.root ∧ G.par x = lbl i
  disj : ∀ (i : Fin Gs.length), ∀ x ∈ kL i, x ∉ kS i
  ch : ∀ (i : Fin Gs.length) (j : Fin (Gs[i]).stars.length) (hj : j.val < (kS i).length),
    HasChildren G ((kS i)[j.val]'hj) ((Gs[i]).stars[j])

/-- Construct a `GroupPack` for a pure `p = 0` branch group. -/
def GroupPack.ofPure {n : Nat} {G : GracefulParentTree n} {Gs : List BranchA} {P : Fin (n + 1) → Prop}
    (hp0 : ∀ b ∈ Gs, b.p = 0)
    (lbl : Fin Gs.length → Fin (n + 1)) (kS : Fin Gs.length → List (Fin (n + 1)))
    (inj : ∀ i1 i2 : Fin Gs.length, lbl i1 = lbl i2 → i1 = i2)
    (inP : ∀ i : Fin Gs.length, P (lbl i))
    (kS_len : ∀ i : Fin Gs.length, (kS i).length = (Gs[i]).stars.length)
    (kS_nd : ∀ i : Fin Gs.length, (kS i).Nodup)
    (kS_par : ∀ (i : Fin Gs.length), ∀ x ∈ kS i, x ≠ G.root ∧ G.par x = lbl i)
    (ch : ∀ (i : Fin Gs.length) (j : Fin (Gs[i]).stars.length) (hj : j.val < (kS i).length),
      HasChildren G ((kS i)[j.val]'hj) ((Gs[i]).stars[j])) :
    GroupPack n G Gs P where
  lbl := lbl
  kL := fun _ => []
  kS := kS
  inj := inj
  inP := inP
  kL_len := fun i => (hp0 _ (List.getElem_mem i.isLt)).symm
  kL_nd := fun _ => List.nodup_nil
  kL_par := fun _ _ hx => absurd hx List.not_mem_nil
  kS_len := kS_len
  kS_nd := kS_nd
  kS_par := kS_par
  disj := fun _ _ hx => absurd hx List.not_mem_nil
  ch := ch

/-- Transport a `GroupPack` along a list equality `Gs1 = Gs2`. -/
def GroupPack.castList {n : Nat} {G : GracefulParentTree n} {Gs1 Gs2 : List BranchA}
    {P : Fin (n + 1) → Prop} (h : Gs1 = Gs2) (g : GroupPack n G Gs1 P) :
    GroupPack n G Gs2 P := by
  subst h; exact g

/-- Concatenate two disjoint `GroupPack`s (`Gs1 ++ Gs2`). -/
def GroupPack.append {n : Nat} {G : GracefulParentTree n}
    {Gs1 Gs2 : List BranchA} {P1 P2 : Fin (n + 1) → Prop}
    (g1 : GroupPack n G Gs1 P1) (g2 : GroupPack n G Gs2 P2)
    (hdisj : ∀ x, P1 x → ¬ P2 x) :
    GroupPack n G (Gs1 ++ Gs2) (fun x => P1 x ∨ P2 x) where
  lbl := fun i =>
    if h : i.val < Gs1.length then g1.lbl ⟨i.val, h⟩
    else g2.lbl ⟨i.val - Gs1.length, by have hlen : (Gs1 ++ Gs2).length = Gs1.length + Gs2.length := List.length_append; have := i.isLt; omega⟩
  kL := fun i =>
    if h : i.val < Gs1.length then g1.kL ⟨i.val, h⟩
    else g2.kL ⟨i.val - Gs1.length, by have hlen : (Gs1 ++ Gs2).length = Gs1.length + Gs2.length := List.length_append; have := i.isLt; omega⟩
  kS := fun i =>
    if h : i.val < Gs1.length then g1.kS ⟨i.val, h⟩
    else g2.kS ⟨i.val - Gs1.length, by have hlen : (Gs1 ++ Gs2).length = Gs1.length + Gs2.length := List.length_append; have := i.isLt; omega⟩
  inj := fun i1 i2 heq => by
    by_cases h1 : i1.val < Gs1.length <;> by_cases h2 : i2.val < Gs1.length
    · rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hv := congrArg Fin.val (g1.inj ⟨i1.val, h1⟩ ⟨i2.val, h2⟩ heq)
      exact Fin.ext hv
    · rw [dite_eq_left h1, dite_eq_right h2] at heq
      have p1 := g1.inP ⟨i1.val, h1⟩; rw [heq] at p1
      exact absurd (g2.inP _) (hdisj _ p1)
    · rw [dite_eq_right h1, dite_eq_left h2] at heq
      have p1 := g1.inP ⟨i2.val, h2⟩; rw [← heq] at p1
      exact absurd (g2.inP _) (hdisj _ p1)
    · rw [dite_eq_right h1, dite_eq_right h2] at heq
      have hv := congrArg Fin.val (g2.inj _ _ heq); dsimp at hv
      exact Fin.ext (by omega)
  inP := fun i => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h]; exact Or.inl (g1.inP _)
    · rw [dite_eq_right h]; exact Or.inr (g2.inP _)
  kL_len := fun i => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h, g1.kL_len ⟨i.val, h⟩]; simp only [Fin.getElem_fin, List.getElem_append_left h]
    · rw [dite_eq_right h, g2.kL_len _]; simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt h)]
  kL_nd := fun i => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h]; exact g1.kL_nd _
    · rw [dite_eq_right h]; exact g2.kL_nd _
  kL_par := fun i x hx => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h] at hx ⊢; exact g1.kL_par _ x hx
    · rw [dite_eq_right h] at hx ⊢; exact g2.kL_par _ x hx
  kS_len := fun i => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h, g1.kS_len ⟨i.val, h⟩]; simp only [Fin.getElem_fin, List.getElem_append_left h]
    · rw [dite_eq_right h, g2.kS_len _]; simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt h)]
  kS_nd := fun i => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h]; exact g1.kS_nd _
    · rw [dite_eq_right h]; exact g2.kS_nd _
  kS_par := fun i x hx => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h] at hx ⊢; exact g1.kS_par _ x hx
    · rw [dite_eq_right h] at hx ⊢; exact g2.kS_par _ x hx
  disj := fun i x hx => by
    by_cases h : i.val < Gs1.length
    · rw [dite_eq_left h] at hx ⊢; exact g1.disj _ x hx
    · rw [dite_eq_right h] at hx ⊢; exact g2.disj _ x hx
  ch := fun i j hj => by
    have hlen : (Gs1 ++ Gs2).length = Gs1.length + Gs2.length := List.length_append
    by_cases h : i.val < Gs1.length
    · have hg : (Gs1 ++ Gs2)[i] = Gs1[i.val]'h := by simp only [Fin.getElem_fin, List.getElem_append_left h]
      have hj' : j.val < (Gs1[i.val]'h).stars.length := by rw [← hg]; exact j.isLt
      have hkj : j.val < (g1.kS ⟨i.val, h⟩).length := by rw [g1.kS_len _]; exact hj'
      have hlist : (if h' : i.val < Gs1.length then g1.kS ⟨i.val, h'⟩ else
          g2.kS ⟨i.val - Gs1.length, by have := i.isLt; omega⟩) = g1.kS ⟨i.val, h⟩ :=
        dite_eq_left h
      have hw := list_getElem_eq_of_eq2B hlist j.val hj hkj
      have hs := list_getElem_eq_of_eq2B (congrArg BranchA.stars hg.symm) j.val hj' j.isLt
      exact hasChildren_congr2B hw.symm hs (g1.ch ⟨i.val, h⟩ ⟨j.val, hj'⟩ hkj)
    · have hi2 : i.val - Gs1.length < Gs2.length := by have := i.isLt; omega
      have hg : (Gs1 ++ Gs2)[i] = Gs2[i.val - Gs1.length]'hi2 := by
        simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt h)]
      have hj' : j.val < (Gs2[i.val - Gs1.length]'hi2).stars.length := by rw [← hg]; exact j.isLt
      have hkj : j.val < (g2.kS ⟨i.val - Gs1.length, hi2⟩).length := by rw [g2.kS_len _]; exact hj'
      have hlist : (if h' : i.val < Gs1.length then g1.kS ⟨i.val, h'⟩ else
          g2.kS ⟨i.val - Gs1.length, by have := i.isLt; omega⟩) =
          g2.kS ⟨i.val - Gs1.length, hi2⟩ := dite_eq_right h
      have hw := list_getElem_eq_of_eq2B hlist j.val hj hkj
      have hs := list_getElem_eq_of_eq2B (congrArg BranchA.stars hg.symm) j.val hj' j.isLt
      exact hasChildren_congr2B hw.symm hs (g2.ch ⟨i.val - Gs1.length, hi2⟩ ⟨j.val, hj'⟩ hkj)

/-- Final assembly: convert a packed `GroupPack` for `T.branchesA` + B-stars into `HasZeroCenteredGraceful`. -/
theorem GroupPack.toZeroCentered (T : RootedH3Tree) (q : Nat)
    (hr : T.centerLeaves = 0) (hqn : q + 1 ≤ T.numEdges)
    (st0 stB : BagState T.numEdges) (G : GracefulParentTree T.numEdges)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hext0B : BagExtends st0 stB) (hextBG : TreeExtendsBag stB G)
    (P_A P_B : Fin (T.numEdges + 1) → Prop)
    (hP_L1 : ∀ x : Fin (T.numEdges + 1), P_A x ∨ P_B x →
      (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hAB_disj : ∀ x : Fin (T.numEdges + 1), P_A x → ¬ P_B x)
    (gA : GroupPack T.numEdges G T.branchesA P_A)
    (bLbl : Fin T.starsB.length → Fin (T.numEdges + 1))
    (bKids : Fin T.starsB.length → List (Fin (T.numEdges + 1)))
    (hb_inj : ∀ j1 j2 : Fin T.starsB.length, bLbl j1 = bLbl j2 → j1 = j2)
    (hb_P : ∀ j : Fin T.starsB.length, P_B (bLbl j))
    (hb_len : ∀ j : Fin T.starsB.length, (bKids j).length = T.starsB[j])
    (hb_nd : ∀ j : Fin T.starsB.length, (bKids j).Nodup)
    (hb_par : ∀ (j : Fin T.starsB.length), ∀ x ∈ bKids j, x ≠ G.root ∧ G.par x = bLbl j) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  have hext0G := hextBG.trans_bag hext0B
  have hrootG : G.root.val = 0 := by rw [hext0G.root_eq]; exact hst0_root
  have hpar_of_L1 : ∀ x : Fin (T.numEdges + 1),
      (P_A x ∨ P_B x) → x ≠ G.root ∧ G.par x = G.root := fun x hx => by
    have hl := hP_L1 x hx
    refine ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; omega, ?_⟩
    rw [hext0G.par_out x (by omega), hext0G.root_eq]
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hst0_parL x h1 h2
    · exact hst0_parR x h1 h2
  exact T.zeroCentered_of_children hr rfl G (Or.inl hrootG)
    gA.lbl gA.inj (fun i => hpar_of_L1 (gA.lbl i) (Or.inl (gA.inP i)))
    bLbl hb_inj (fun j => hpar_of_L1 (bLbl j) (Or.inr (hb_P j)))
    (fun i j heq => hAB_disj (gA.lbl i) (gA.inP i) (heq ▸ hb_P j))
    (fun j => ⟨bKids j, hb_len j, hb_nd j, hb_par j⟩)
    gA.kL gA.kL_len gA.kL_nd gA.kL_par
    gA.kS gA.kS_len gA.kS_nd gA.kS_par gA.disj
    (fun i j => gA.ch i j (by rw [gA.kS_len i]; exact j.isLt))

end GracefulDiam6
