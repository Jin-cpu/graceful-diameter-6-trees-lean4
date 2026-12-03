/-
  GracefulDiam6.Obstructions
  ==========================
  Zero-sorry Lean 4 formalization of Section 5 (Structural Obstructions to Full
  Diameter-6 Closure) of `proofs/main_proof.md`:
  - Proposition 1 (`proposition1_no_alpha_labeling` + concrete `n = 14` witness
    `prop1MinimalTree_no_alpha`): Rosa parity obstruction yielding an infinite
    family of diameter-6 trees admitting NO α-labeling.
  - Proposition 2 (`proposition2_depth2_alpha_iff`, `proposition2_single_branch_alpha_iff`):
    Exact boundary α-gluing obstructions for depth-2 collections (`k = 1` iff)
    and single height-3 branches (`m_0^+ = 1` iff).
  - Proposition 3 (`ContiguousTransferWalk.telescoping`, `proposition3_contiguous_stage1_balance`):
    Zero-centered contiguous Stage-1 balance obstruction (`|W_L| - |W_R| = u_last + w_1 - x_1 ≠ 0`,
    hence `||W_L| - |W_R|| ≥ 2` when `|L_2|` is even).
-/

import GracefulDiam6.TransferAlgebra

namespace GracefulDiam6

/-! ## 1. Finite List Bijection Counting, Sums, and Parity Helpers -/

private theorem list_split_mem {α : Type} {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ p q : List α, l = p ++ x :: q
  | [], h => nomatch h
  | a :: rest, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨[], rest, rfl⟩
    · obtain ⟨p, q, rfl⟩ := list_split_mem hrest
      exact ⟨a :: p, q, rfl⟩

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add, Nat.mul_one]
    omega

private theorem list_sum_map_le_mul {α : Type} (l : List α) (f : α → Nat) (m : Nat)
    (hle : ∀ x ∈ l, f x ≤ m) :
    (l.map f).sum ≤ m * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : f a ≤ m := hle a List.mem_cons_self
    have hrest : (rest.map f).sum ≤ m * rest.length :=
      ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem list_all_eq_of_sum_eq_mul {α : Type} (l : List α) (f : α → Nat) (m : Nat)
    (hle : ∀ x ∈ l, f x ≤ m) (heq : (l.map f).sum = m * l.length) :
    ∀ x ∈ l, f x = m := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    have ha : f a ≤ m := hle a List.mem_cons_self
    have hrest_le : (rest.map f).sum ≤ m * rest.length :=
      list_sum_map_le_mul rest f m (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one] at heq
    have hfa : f a = m := by omega
    have hrest_eq : (rest.map f).sum = m * rest.length := by omega
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hfa
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hrest_eq x hx'

private theorem list_sum_map_mod2 {α : Type} (l : List α) (f g : α → Nat)
    (hmod : ∀ x ∈ l, f x % 2 = g x % 2) :
    (l.map f).sum % 2 = (l.map g).sum % 2 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hmod a List.mem_cons_self
    have hrest := ih (fun x hx => hmod x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem list_sum_map_zero_mod2 {α : Type} (l : List α) (f : α → Nat)
    (hmod : ∀ x ∈ l, f x % 2 = 0) :
    (l.map f).sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hmod a List.mem_cons_self
    have hrest := ih (fun x hx => hmod x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Finite Bijection Counting & Summation Principle**:
    If a `Nodup` list `l` maps bijectively via `g : α → Nat` onto `{0, ..., k - 1}`, then
    `l.length = k` and `∑_{x ∈ l} w (g x) = ∑_{j = 0}^{k - 1} w j` for every weight `w`. -/
theorem list_bij_range_props {α : Type} :
    ∀ (k : Nat) (l : List α) (g : α → Nat) (w : Nat → Nat),
      l.Nodup →
      (∀ x ∈ l, g x < k) →
      (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) →
      (∀ i : Nat, i < k → ∃ x ∈ l, g x = i) →
      l.length = k ∧ (l.map (fun x => w (g x))).sum = ((List.range k).map w).sum
  | 0, l, g, w, _, hlt, _, _ => by
    cases l with
    | nil => simp
    | cons a _ => exact absurd (hlt a List.mem_cons_self) (Nat.not_lt_zero _)
  | k + 1, l, g, w, hnd, hlt, hinj, hsurj => by
    obtain ⟨x₀, hx₀_mem, hgx₀⟩ := hsurj k (Nat.lt_succ_self k)
    obtain ⟨p, q, rfl⟩ := list_split_mem hx₀_mem
    let l' := p ++ q
    have hnd_app := List.nodup_append.mp hnd
    have hnd_cons := List.nodup_cons.mp hnd_app.2.1
    have hx₀_not_p : x₀ ∉ p := fun hp => hnd_app.2.2 x₀ hp x₀ List.mem_cons_self rfl
    have hx₀_not_q : x₀ ∉ q := hnd_cons.1
    have hnd' : l'.Nodup := by
      dsimp [l']
      rw [List.nodup_append]
      refine ⟨hnd_app.1, hnd_cons.2, ?_⟩
      intro a ha b hb hab
      exact hnd_app.2.2 a ha b (List.mem_cons_of_mem _ hb) hab
    have hmem_sub : ∀ x ∈ l', x ∈ p ++ x₀ :: q := by
      intro x hx
      dsimp [l'] at hx
      rw [List.mem_append] at hx ⊢
      rcases hx with hp | hq
      · exact Or.inl hp
      · exact Or.inr (List.mem_cons_of_mem _ hq)
    have hne_x₀ : ∀ x ∈ l', x ≠ x₀ := by
      intro x hx hEq
      subst hEq
      dsimp [l'] at hx
      rw [List.mem_append] at hx
      rcases hx with hp | hq
      · exact hx₀_not_p hp
      · exact hx₀_not_q hq
    have hlt' : ∀ x ∈ l', g x < k := by
      intro x hx
      have h1 : g x < k + 1 := hlt x (hmem_sub x hx)
      have hne : g x ≠ k := fun hgk =>
        hne_x₀ x hx (hinj x (hmem_sub x hx) x₀ (by simp) (hgk.trans hgx₀.symm))
      omega
    have hinj' : ∀ x ∈ l', ∀ y ∈ l', g x = g y → x = y := fun x hx y hy =>
      hinj x (hmem_sub x hx) y (hmem_sub y hy)
    have hsurj' : ∀ i : Nat, i < k → ∃ x ∈ l', g x = i := by
      intro i hi
      obtain ⟨x, hx, hgx⟩ := hsurj i (by omega)
      have hxne : x ≠ x₀ := fun heq => by subst heq; omega
      have hxl' : x ∈ l' := by
        dsimp [l']
        rw [List.mem_append] at hx ⊢
        rcases hx with hp | hxq
        · exact Or.inl hp
        · rw [List.mem_cons] at hxq
          rcases hxq with rfl | hq
          · exact absurd rfl hxne
          · exact Or.inr hq
      exact ⟨x, hxl', hgx⟩
    have ⟨hlen', hsum'⟩ := list_bij_range_props k l' g w hnd' hlt' hinj' hsurj'
    constructor
    · simp only [List.length_append, List.length_cons] at hlen' ⊢
      dsimp [l'] at hlen'; simp only [List.length_append] at hlen'
      omega
    · simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, hgx₀]
      dsimp [l'] at hsum'
      simp only [List.map_append, List.sum_append] at hsum'
      omega

private theorem sum_range_shift_add (a k : Nat) :
    ((List.range k).map (fun j => a + j)).sum = a * k + (List.range k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.sum_append, List.sum_singleton, ih, Nat.mul_add, Nat.mul_one]
    omega

private theorem sum_range_shift_even_mod2 (a t : Nat) :
    ((List.range (2 * t)).map (fun j => a + j)).sum % 2 = t % 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [h2, List.range_succ, List.range_succ]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

private theorem sum_range_one_to_even_mod2 (t : Nat) :
    ((List.range (2 * t)).map (fun j => j + 1)).sum % 2 = t % 2 := by
  have h := sum_range_shift_even_mod2 1 t
  have heq : ((List.range (2 * t)).map (fun j => j + 1)) =
      ((List.range (2 * t)).map (fun j => 1 + j)) := by
    apply List.map_congr_left
    intro j _; omega
  rw [heq]; exact h

private theorem list_length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem list_nodup_filter {α : Type} {l : List α} (p : α → Bool) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩

private theorem finRange_map_eq_nil {α : Type} {n : Nat} (hn : n = 0) (f : Fin n → α) :
    (List.finRange n).map f = [] := by
  subst hn; rfl

private theorem list_eq_singleton_of_length_one {α : Type} (l : List α) (h : l.length = 1) :
    l = [l[0]'(by omega)] := by
  cases l with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp at h

private theorem min_max_symm (a b : Nat) : min a b = min b a ∧ max a b = max b a :=
  ⟨by omega, by omega⟩

private theorem list_exists_max_nat (P : Nat → Prop) :
    ∀ (m : Nat), (∃ x, 1 ≤ x ∧ x ≤ m ∧ P x) →
      ∃ x, 1 ≤ x ∧ x ≤ m ∧ P x ∧ ∀ y, x < y → y ≤ m → ¬ P y
  | 0, ⟨x, h1, h2, _⟩ => by omega
  | m + 1, ⟨x, h1, h2, hPx⟩ => by
    by_cases htop : P (m + 1)
    · exact ⟨m + 1, by omega, Nat.le_refl _, htop, fun y hy1 hy2 => by omega⟩
    · have hxle : x ≤ m := by
        by_cases heq : x = m + 1
        · subst heq; exact absurd hPx htop
        · omega
      obtain ⟨x', hx'1, hx'2, hPx', hmax'⟩ := list_exists_max_nat P m ⟨x, h1, hxle, hPx⟩
      refine ⟨x', hx'1, by omega, hPx', fun y hy1 hy2 => ?_⟩
      by_cases hym : y = m + 1
      · subst hym; exact htop
      · exact hmax' y hy1 (by omega)

/-! ## 2. Global Graceful Edge-Difference Identity & Bipartition Threshold for `RootedH3Tree` -/

/-- Non-root vertex list of `T : RootedH3Tree` (exact tail of `T.allVertices`). -/
def RootedH3Tree.nonRootVertices (T : RootedH3Tree) : List (H3Vertex T) :=
  T.allVertices.tail

theorem RootedH3Tree.allVertices_eq_cons (T : RootedH3Tree) :
    T.allVertices = .center :: T.nonRootVertices := rfl

theorem RootedH3Tree.nonRootVertices_length (T : RootedH3Tree) :
    T.nonRootVertices.length = T.numEdges := by
  have h := T.allVertices_length
  rw [T.allVertices_eq_cons, List.length_cons] at h
  omega

theorem RootedH3Tree.nonRootVertices_nodup (T : RootedH3Tree) :
    T.nonRootVertices.Nodup := by
  have h := T.allVertices_nodup
  rw [T.allVertices_eq_cons, List.nodup_cons] at h
  exact h.2

theorem RootedH3Tree.mem_nonRootVertices_iff (T : RootedH3Tree) (v : H3Vertex T) :
    v ∈ T.nonRootVertices ↔ v ≠ .center := by
  constructor
  · intro hv hEq
    subst hEq
    have h := T.allVertices_nodup
    rw [T.allVertices_eq_cons, List.nodup_cons] at h
    exact h.1 hv
  · intro hne
    have hmem := T.mem_allVertices v
    rw [T.allVertices_eq_cons, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact absurd rfl hne
    · exact htail

/-- **Rosa's Exact Edge-Difference Sum Identity** on any gracefully labeled `RootedH3Tree`:
    summing `|f(v) - f(parent v)|` over all non-root vertices equals `∑_{d=1}^{n} d`. -/
theorem RootedH3Tree.graceful_edge_diff_sum (T : RootedH3Tree)
    {f : H3Vertex T → Fin (T.numEdges + 1)} (hf : IsGraceful T.numEdges T.toGraph f) :
    (T.nonRootVertices.map (fun v => natDist (f v).val (f v.parent).val)).sum =
      ((List.range T.numEdges).map (fun j => j + 1)).sum := by
  rcases hf with ⟨⟨hf_inj, _⟩, hf_diff⟩
  let g : H3Vertex T → Nat := fun v => natDist (f v).val (f v.parent).val - 1
  have hpos : ∀ v ∈ T.nonRootVertices, 1 ≤ natDist (f v).val (f v.parent).val := by
    intro v hv
    have hvne : v ≠ .center := (T.mem_nonRootVertices_iff v).mp hv
    have hne_par : v ≠ v.parent := by
      intro heq
      have := T.toParentTree.rank_lt v hvne
      change v.parent.depth < v.depth at this
      rw [← heq] at this
      exact Nat.lt_irrefl _ this
    have hfne : (f v).val ≠ (f v.parent).val := fun hval => hne_par (hf_inj (Fin.ext hval))
    exact natDist_pos_of_ne hfne
  have hlt : ∀ v ∈ T.nonRootVertices, g v < T.numEdges := by
    intro v hv
    have hp := hpos v hv
    have h1 := (f v).isLt
    have h2 := (f v.parent).isLt
    have hle : natDist (f v).val (f v.parent).val ≤ T.numEdges :=
      natDist_le_of_le (by omega) (by omega)
    dsimp [g]; omega
  have huniq_nr : ∀ v₁ ∈ T.nonRootVertices, ∀ v₂ ∈ T.nonRootVertices,
      natDist (f v₁).val (f v₁.parent).val = natDist (f v₂).val (f v₂.parent).val → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hdeq
    let d := natDist (f v₁).val (f v₁.parent).val
    have hd1 : 1 ≤ d := hpos v₁ hv₁
    have hdn : d ≤ T.numEdges := by
      have h1 := (f v₁).isLt; have h2 := (f v₁.parent).isLt
      exact natDist_le_of_le (by omega) (by omega)
    obtain ⟨u, w, _, _, _, huniq⟩ := hf_diff d hd1 hdn
    have hv₁ne : v₁ ≠ .center := (T.mem_nonRootVertices_iff v₁).mp hv₁
    have hv₂ne : v₂ ≠ .center := (T.mem_nonRootVertices_iff v₂).mp hv₂
    have horient : ∀ (x : H3Vertex T), x ≠ .center → natDist (f x).val (f x.parent).val = d →
        (x = u ∧ x.parent = w) ∨ (x.parent = u ∧ x = w) := by
      intro x hxne hxd
      by_cases hlt' : (f x).val < (f x.parent).val
      · left
        have hsub : (f x.parent).val - (f x).val = d := by rw [← natDist_of_lt hlt']; exact hxd
        exact huniq x x.parent (Or.inl ⟨hxne, rfl⟩) hlt' hsub
      · right
        have hgt : (f x.parent).val < (f x).val := by
          have : (f x).val ≠ (f x.parent).val := by
            intro h; rw [h, natDist_self] at hxd; omega
          omega
        have hsub : (f x).val - (f x.parent).val = d := by
          rw [← natDist_of_lt hgt, natDist_symm]; exact hxd
        exact huniq x.parent x (Or.inr ⟨hxne, rfl⟩) hgt hsub
    have h1 := horient v₁ hv₁ne rfl
    have h2 := horient v₂ hv₂ne hdeq.symm
    rcases h1 with ⟨rfl, hp1⟩ | ⟨hp1, rfl⟩ <;> rcases h2 with ⟨rfl, hp2⟩ | ⟨hp2, rfl⟩
    · rfl
    · exfalso
      have r1 : v₁.parent.depth < v₁.depth := T.toParentTree.rank_lt v₁ hv₁ne
      have r2 : v₂.parent.depth < v₂.depth := T.toParentTree.rank_lt v₂ hv₂ne
      rw [hp1] at r1; rw [hp2] at r2
      omega
    · exfalso
      have r1 : v₁.parent.depth < v₁.depth := T.toParentTree.rank_lt v₁ hv₁ne
      have r2 : v₂.parent.depth < v₂.depth := T.toParentTree.rank_lt v₂ hv₂ne
      rw [hp1] at r1; rw [hp2] at r2
      omega
    · rfl
  have hinj : ∀ x ∈ T.nonRootVertices, ∀ y ∈ T.nonRootVertices, g x = g y → x = y := by
    intro x hx y hy hgx
    have hpx := hpos x hx
    have hpy := hpos y hy
    dsimp [g] at hgx
    exact huniq_nr x hx y hy (by omega)
  have hsurj : ∀ i : Nat, i < T.numEdges → ∃ x ∈ T.nonRootVertices, g x = i := by
    intro i hi
    obtain ⟨u, w, hadj, hlt_uw, hsub, _⟩ := hf_diff (i + 1) (by omega) (by omega)
    rcases hadj with ⟨hu_ne, rfl⟩ | ⟨hw_ne, rfl⟩
    · dsimp only [RootedH3Tree.toParentTree] at hlt_uw hsub
      refine ⟨u, (T.mem_nonRootVertices_iff u).mpr hu_ne, ?_⟩
      dsimp [g]
      have hd : natDist (f u).val (f u.parent).val = i + 1 := by rw [natDist_of_lt hlt_uw]; exact hsub
      omega
    · dsimp only [RootedH3Tree.toParentTree] at hlt_uw hsub
      refine ⟨w, (T.mem_nonRootVertices_iff w).mpr hw_ne, ?_⟩
      dsimp [g]
      have hd : natDist (f w).val (f w.parent).val = i + 1 := by
        rw [natDist_symm, natDist_of_lt hlt_uw]; exact hsub
      omega
  have hsum := (list_bij_range_props T.numEdges T.nonRootVertices g (fun j => j + 1)
    T.nonRootVertices_nodup hlt hinj hsurj).2
  have hcongr : T.nonRootVertices.map (fun v => natDist (f v).val (f v.parent).val) =
      T.nonRootVertices.map (fun v => g v + 1) := by
    apply List.map_congr_left
    intro v hv
    have hp := hpos v hv
    dsimp [g]; omega
  rw [hcongr]
  exact hsum

/-- **Rosa's Global Parity Identity** on any gracefully labeled `RootedH3Tree`. -/
theorem RootedH3Tree.rosa_parity_identity (T : RootedH3Tree)
    {f : H3Vertex T → Fin (T.numEdges + 1)} (hf : IsGraceful T.numEdges T.toGraph f) :
    (T.nonRootVertices.map (fun v => (f v).val + (f v.parent).val)).sum % 2 =
      ((List.range T.numEdges).map (fun j => j + 1)).sum % 2 := by
  have h1 := T.graceful_edge_diff_sum hf
  have h2 : (T.nonRootVertices.map (fun v => natDist (f v).val (f v.parent).val)).sum % 2 =
      (T.nonRootVertices.map (fun v => (f v).val + (f v.parent).val)).sum % 2 :=
    list_sum_map_mod2 _ _ _ (fun v _ => natDist_mod2 _ _)
  omega

/-- Bipartition threshold characterization for any α-labeling of a `RootedH3Tree`:
    depth parity strictly separates `{0, ..., lam}` from `{lam + 1, ..., n}`. -/
theorem RootedH3Tree.alpha_depth_split (T : RootedH3Tree)
    {f : H3Vertex T → Fin (T.numEdges + 1)} {lam : Nat}
    (hlam : ∀ u v : H3Vertex T, T.toGraph.adj u v →
      min (f u).val (f v).val ≤ lam ∧ lam < max (f u).val (f v).val) :
    ((f .center).val ≤ lam →
      ∀ v : H3Vertex T, (v.depth % 2 = 0 → (f v).val ≤ lam) ∧ (v.depth % 2 = 1 → lam < (f v).val)) ∧
    (lam < (f .center).val →
      ∀ v : H3Vertex T, (v.depth % 2 = 0 → lam < (f v).val) ∧ (v.depth % 2 = 1 → (f v).val ≤ lam)) := by
  have hstep_le : ∀ v : H3Vertex T, v ≠ .center → (f v.parent).val ≤ lam → lam < (f v).val := by
    intro v hv hp
    have h := hlam v v.parent (Or.inl ⟨hv, rfl⟩)
    omega
  have hstep_gt : ∀ v : H3Vertex T, v ≠ .center → lam < (f v.parent).val → (f v).val ≤ lam := by
    intro v hv hp
    have h := hlam v v.parent (Or.inl ⟨hv, rfl⟩)
    omega
  constructor
  · intro hc v
    cases v with
    | center => exact ⟨fun _ => hc, by simp [H3Vertex.depth]⟩
    | l1Leaf idx => exact ⟨by simp [H3Vertex.depth], fun _ => hstep_le _ (by intro h; cases h) hc⟩
    | bRoot j => exact ⟨by simp [H3Vertex.depth], fun _ => hstep_le _ (by intro h; cases h) hc⟩
    | bLeaf j k =>
      have h1 : lam < (f (.bRoot j)).val := hstep_le (.bRoot j) (by intro h; cases h) hc
      exact ⟨fun _ => hstep_gt _ (by intro h; cases h) h1, by simp [H3Vertex.depth]⟩
    | aRoot i => exact ⟨by simp [H3Vertex.depth], fun _ => hstep_le _ (by intro h; cases h) hc⟩
    | aL2Leaf i k =>
      have h1 : lam < (f (.aRoot i)).val := hstep_le (.aRoot i) (by intro h; cases h) hc
      exact ⟨fun _ => hstep_gt _ (by intro h; cases h) h1, by simp [H3Vertex.depth]⟩
    | aL2Star i j =>
      have h1 : lam < (f (.aRoot i)).val := hstep_le (.aRoot i) (by intro h; cases h) hc
      exact ⟨fun _ => hstep_gt _ (by intro h; cases h) h1, by simp [H3Vertex.depth]⟩
    | aL3Leaf i j k =>
      have h1 : lam < (f (.aRoot i)).val := hstep_le (.aRoot i) (by intro h; cases h) hc
      have h2 : (f (.aL2Star i j)).val ≤ lam := hstep_gt (.aL2Star i j) (by intro h; cases h) h1
      exact ⟨by simp [H3Vertex.depth], fun _ => hstep_le _ (by intro h; cases h) h2⟩
  · intro hc v
    cases v with
    | center => exact ⟨fun _ => hc, by simp [H3Vertex.depth]⟩
    | l1Leaf idx => exact ⟨by simp [H3Vertex.depth], fun _ => hstep_gt _ (by intro h; cases h) hc⟩
    | bRoot j => exact ⟨by simp [H3Vertex.depth], fun _ => hstep_gt _ (by intro h; cases h) hc⟩
    | bLeaf j k =>
      have h1 : (f (.bRoot j)).val ≤ lam := hstep_gt (.bRoot j) (by intro h; cases h) hc
      exact ⟨fun _ => hstep_le _ (by intro h; cases h) h1, by simp [H3Vertex.depth]⟩
    | aRoot i => exact ⟨by simp [H3Vertex.depth], fun _ => hstep_gt _ (by intro h; cases h) hc⟩
    | aL2Leaf i k =>
      have h1 : (f (.aRoot i)).val ≤ lam := hstep_gt (.aRoot i) (by intro h; cases h) hc
      exact ⟨fun _ => hstep_le _ (by intro h; cases h) h1, by simp [H3Vertex.depth]⟩
    | aL2Star i j =>
      have h1 : (f (.aRoot i)).val ≤ lam := hstep_gt (.aRoot i) (by intro h; cases h) hc
      exact ⟨fun _ => hstep_le _ (by intro h; cases h) h1, by simp [H3Vertex.depth]⟩
    | aL3Leaf i j k =>
      have h1 : (f (.aRoot i)).val ≤ lam := hstep_gt (.aRoot i) (by intro h; cases h) hc
      have h2 : lam < (f (.aL2Star i j)).val := hstep_le (.aL2Star i j) (by intro h; cases h) h1
      exact ⟨by simp [H3Vertex.depth], fun _ => hstep_gt _ (by intro h; cases h) h2⟩

/-- Even-depth vertices of `T : RootedH3Tree`. -/
def RootedH3Tree.evenVertices (T : RootedH3Tree) : List (H3Vertex T) :=
  T.allVertices.filter (fun v => decide (v.depth % 2 = 0))

/-- Odd-depth vertices of `T : RootedH3Tree`. -/
def RootedH3Tree.oddVertices (T : RootedH3Tree) : List (H3Vertex T) :=
  T.allVertices.filter (fun v => decide (v.depth % 2 = 1))

theorem RootedH3Tree.even_add_odd_length (T : RootedH3Tree) :
    T.evenVertices.length + T.oddVertices.length = T.numEdges + 1 := by
  have hodd : T.oddVertices = T.allVertices.filter (fun v => !(decide (v.depth % 2 = 0))) := by
    unfold oddVertices
    congr 1; funext v
    by_cases h : v.depth % 2 = 0
    · have h1 : v.depth % 2 ≠ 1 := by omega
      simp [h]
    · have h1 : v.depth % 2 = 1 := by omega
      simp [h1]
  rw [hodd]
  unfold evenVertices
  rw [list_length_filter_add_not, T.allVertices_length]

/-- In any α-labeling of `T : RootedH3Tree`, `f(oddVertices)` is a contiguous block of
    `|oddVertices|` integers (`{lam + 1, ..., n}` or `{0, ..., lam}`), and `|evenVertices| = lam + 1`
    whenever `(f .center).val ≤ lam`. -/
theorem RootedH3Tree.alpha_odd_block (T : RootedH3Tree)
    {f : H3Vertex T → Fin (T.numEdges + 1)} (hα : IsAlphaLabeling T.numEdges T.toGraph f) :
    ∃ a : Nat,
      (T.oddVertices.map (fun v => (f v).val)).sum =
        ((List.range T.oddVertices.length).map (fun j => a + j)).sum := by
  rcases hα with ⟨⟨⟨hf_inj, hf_surj⟩, _⟩, lam, hlam_lt, hlam⟩
  have hsplit := T.alpha_depth_split hlam
  have hnd_odd : T.oddVertices.Nodup := list_nodup_filter _ T.allVertices_nodup
  by_cases hc : (f .center).val ≤ lam
  · have hdir := hsplit.1 hc
    let g : H3Vertex T → Nat := fun v => (f v).val - (lam + 1)
    have hlt : ∀ v ∈ T.oddVertices, g v < T.numEdges - lam := by
      intro v hv
      have hd1 : v.depth % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hv).2
      have hgt := (hdir v).2 hd1
      have hfv := (f v).isLt
      dsimp [g]; omega
    have hinj : ∀ x ∈ T.oddVertices, ∀ y ∈ T.oddVertices, g x = g y → x = y := by
      intro x hx y hy hgx
      have hgx' := (hdir x).2 (of_decide_eq_true (List.mem_filter.mp hx).2)
      have hgy' := (hdir y).2 (of_decide_eq_true (List.mem_filter.mp hy).2)
      dsimp [g] at hgx
      exact hf_inj (Fin.ext (by omega))
    have hsurj : ∀ i : Nat, i < T.numEdges - lam → ∃ v ∈ T.oddVertices, g v = i := by
      intro i hi
      obtain ⟨v, hv⟩ := hf_surj ⟨lam + 1 + i, by omega⟩
      have hfv : (f v).val = lam + 1 + i := congrArg Fin.val hv
      have hd1 : v.depth % 2 = 1 := by
        by_cases h0 : v.depth % 2 = 0
        · have := (hdir v).1 h0; omega
        · omega
      refine ⟨v, List.mem_filter.mpr ⟨T.mem_allVertices v, decide_eq_true hd1⟩, ?_⟩
      dsimp [g]; omega
    have ⟨hlen, hsum⟩ := list_bij_range_props (T.numEdges - lam) T.oddVertices g
      (fun j => (lam + 1) + j) hnd_odd hlt hinj hsurj
    refine ⟨lam + 1, ?_⟩
    rw [hlen]
    have hcongr : T.oddVertices.map (fun v => (f v).val) =
        T.oddVertices.map (fun v => (lam + 1) + g v) := by
      apply List.map_congr_left
      intro v hv
      have hgt := (hdir v).2 (of_decide_eq_true (List.mem_filter.mp hv).2)
      dsimp [g]; omega
    rw [hcongr]
    exact hsum
  · have hc' : lam < (f .center).val := by omega
    have hdir := hsplit.2 hc'
    let g : H3Vertex T → Nat := fun v => (f v).val
    have hlt : ∀ v ∈ T.oddVertices, g v < lam + 1 := by
      intro v hv
      have hd1 : v.depth % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hv).2
      have hle := (hdir v).2 hd1
      dsimp [g]; omega
    have hinj : ∀ x ∈ T.oddVertices, ∀ y ∈ T.oddVertices, g x = g y → x = y := fun x _ y _ h =>
      hf_inj (Fin.ext h)
    have hsurj : ∀ i : Nat, i < lam + 1 → ∃ v ∈ T.oddVertices, g v = i := by
      intro i hi
      obtain ⟨v, hv⟩ := hf_surj ⟨i, by omega⟩
      have hfv : (f v).val = i := congrArg Fin.val hv
      have hd1 : v.depth % 2 = 1 := by
        by_cases h0 : v.depth % 2 = 0
        · have := (hdir v).1 h0; omega
        · omega
      exact ⟨v, List.mem_filter.mpr ⟨T.mem_allVertices v, decide_eq_true hd1⟩, hfv⟩
    have ⟨hlen, hsum⟩ := list_bij_range_props (lam + 1) T.oddVertices g
      (fun j => 0 + j) hnd_odd hlt hinj hsurj
    refine ⟨0, ?_⟩
    rw [hlen]
    have hcongr : T.oddVertices.map (fun v => (f v).val) =
        T.oddVertices.map (fun v => 0 + g v) := by
      apply List.map_congr_left; intro v _; dsimp [g]; omega
    rw [hcongr]
    exact hsum

/-- When `(f .center).val ≤ lam` in an α-labeling of `T`, the threshold satisfies
    `lam + 1 = T.evenVertices.length`. -/
theorem RootedH3Tree.alpha_lam_of_center_le (T : RootedH3Tree)
    {f : H3Vertex T → Fin (T.numEdges + 1)} {lam : Nat}
    (hf : IsGraceful T.numEdges T.toGraph f)
    (hlam_lt : lam < T.numEdges)
    (hlam : ∀ u v : H3Vertex T, T.toGraph.adj u v →
      min (f u).val (f v).val ≤ lam ∧ lam < max (f u).val (f v).val)
    (hc : (f .center).val ≤ lam) :
    T.evenVertices.length = lam + 1 := by
  have hdir := (T.alpha_depth_split hlam).1 hc
  have hnd_ev : T.evenVertices.Nodup := list_nodup_filter _ T.allVertices_nodup
  have hlt : ∀ v ∈ T.evenVertices, (f v).val < lam + 1 := by
    intro v hv
    have hd0 : v.depth % 2 = 0 := of_decide_eq_true (List.mem_filter.mp hv).2
    have := (hdir v).1 hd0
    omega
  have hinj : ∀ x ∈ T.evenVertices, ∀ y ∈ T.evenVertices, (f x).val = (f y).val → x = y :=
    fun x _ y _ h => hf.1.1 (Fin.ext h)
  have hsurj : ∀ i : Nat, i < lam + 1 → ∃ v ∈ T.evenVertices, (f v).val = i := by
    intro i hi
    obtain ⟨v, hv⟩ := hf.1.2 ⟨i, by omega⟩
    have hfv : (f v).val = i := congrArg Fin.val hv
    have hd0 : v.depth % 2 = 0 := by
      by_cases h0 : v.depth % 2 = 0
      · exact h0
      · have h1 : v.depth % 2 = 1 := by omega
        have := (hdir v).2 h1
        omega
    exact ⟨v, List.mem_filter.mpr ⟨T.mem_allVertices v, decide_eq_true hd0⟩, hfv⟩
  exact (list_bij_range_props (lam + 1) T.evenVertices (fun v => (f v).val) id
    hnd_ev hlt hinj hsurj).1

/-! ## 3. Proposition 1: Rosa Parity Obstruction (Infinite Non-α Diameter-6 Family) -/

/-- Total number of depth-2 vertices `|L_2|` in a `RootedH3Tree`. -/
def RootedH3Tree.numL2 (T : RootedH3Tree) : Nat :=
  T.starsB.sum + (T.branchesA.map BranchA.numL2).sum

private theorem list_filter_append {α : Type} (p : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).filter p = l₁.filter p ++ l₂.filter p := by simp [List.filter_append]

private theorem list_filter_flatten {α : Type} (p : α → Bool) (ls : List (List α)) :
    ls.flatten.filter p = (ls.map (List.filter p)).flatten := by
  induction ls with
  | nil => simp
  | cons a rest ih => simp [List.flatten_cons, List.filter_append, ih]

private theorem list_filter_map_true {α β : Type} (p : β → Bool) (f : α → β) (l : List α)
    (hp : ∀ x ∈ l, p (f x) = true) :
    (l.map f).filter p = l.map f := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons, hp a List.mem_cons_self, ↓reduceIte]
    congr 1
    exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))

private theorem list_filter_map_false {α β : Type} (p : β → Bool) (f : α → β) (l : List α)
    (hp : ∀ x ∈ l, p (f x) = false) :
    (l.map f).filter p = [] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons, hp a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))

private theorem list_sum_map_flatten {α : Type} (ls : List (List α)) (f : α → Nat) :
    (ls.flatten.map f).sum = (ls.map (fun l => (l.map f).sum)).sum := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_finRange_eq {α : Type} (l : List α) (f : α → Nat) :
    ((List.finRange l.length).map (fun i => f l[i])).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
      Function.comp_def, List.sum_cons]
    congr 1

private theorem list_filter_cons_true {α : Type} (p : α → Bool) (a : α) (l : List α) (h : p a = true) :
    (a :: l).filter p = a :: l.filter p := by
  simp only [List.filter_cons, h, ↓reduceIte]

private theorem list_filter_cons_false {α : Type} (p : α → Bool) (a : α) (l : List α) (h : p a = false) :
    (a :: l).filter p = l.filter p := by
  simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]

private theorem list_sum_map_zero {α : Type} (l : List α) (f : α → Nat) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, hf a List.mem_cons_self, Nat.zero_add]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- Universal count of even-depth vertices for any `T : RootedH3Tree`:
    `|evenVertices| = 1 + |L_2|`. -/
theorem RootedH3Tree.evenVertices_length (T : RootedH3Tree) :
    T.evenVertices.length = 1 + T.numL2 := by
  let p : H3Vertex T → Bool := fun v => decide (v.depth % 2 = 0)
  change (T.allVertices.filter p).length = 1 + T.numL2
  unfold RootedH3Tree.allVertices RootedH3Tree.numL2
  rw [list_filter_append, list_filter_append, list_filter_append,
      List.length_append, List.length_append, List.length_append,
      list_filter_flatten, List.length_flatten, list_filter_flatten, List.length_flatten]
  simp only [List.map_map, Function.comp_def]
  have h1 : ([H3Vertex.center].filter p).length = 1 := rfl
  have h2 : (((List.finRange T.centerLeaves).map H3Vertex.l1Leaf).filter p).length = 0 := by
    rw [list_filter_map_false p _ _ (fun _ _ => by simp [p, H3Vertex.depth])]; rfl
  have hB : ((List.finRange T.starsB.length).map (fun j =>
      ((H3Vertex.bRoot j :: (List.finRange T.starsB[j]).map (H3Vertex.bLeaf j)).filter p).length)).sum =
      T.starsB.sum := by
    have hsum := sum_finRange_eq T.starsB id
    simp only [List.map_id, id_eq] at hsum
    rw [← hsum]
    congr 1; apply List.map_congr_left; intro j _
    rw [list_filter_cons_false p (.bRoot j) _ (by simp [p, H3Vertex.depth]),
        list_filter_map_true p _ _ (fun _ _ => by simp [p, H3Vertex.depth]),
        List.length_map, List.length_finRange]
  have hA : ((List.finRange T.branchesA.length).map (fun i =>
      (((H3Vertex.aRoot i :: (List.finRange (T.branchesA[i]).p).map (H3Vertex.aL2Leaf i) ++
         (List.finRange (T.branchesA[i]).stars.length).map (H3Vertex.aL2Star i) ++
         ((List.finRange (T.branchesA[i]).stars.length).map fun j =>
           (List.finRange ((T.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).filter p).length))).sum =
      (T.branchesA.map BranchA.numL2).sum := by
    rw [← sum_finRange_eq T.branchesA BranchA.numL2]
    congr 1; apply List.map_congr_left; intro i _
    rw [List.cons_append, List.cons_append,
        list_filter_cons_false p (.aRoot i) _ (by simp [p, H3Vertex.depth]),
        list_filter_append, list_filter_append, list_filter_flatten,
        List.length_append, List.length_append, List.length_flatten]
    simp only [List.map_map, Function.comp_def]
    rw [list_filter_map_true p _ _ (fun _ _ => by simp [p, H3Vertex.depth]),
        list_filter_map_true p _ _ (fun _ _ => by simp [p, H3Vertex.depth])]
    have hl3 : ((List.finRange (T.branchesA[i]).stars.length).map
        (fun x => (((List.finRange ((T.branchesA[i]).stars[x])).map (H3Vertex.aL3Leaf i x)).filter p).length)).sum = 0 := by
      apply list_sum_map_zero
      intro j _
      rw [list_filter_map_false p _ _ (fun _ _ => by simp [p, H3Vertex.depth])]; rfl
    rw [hl3, List.length_map, List.length_map, List.length_finRange, List.length_finRange]
    unfold BranchA.numL2; omega
  rw [h1, h2, hB, hA]
  omega

/-- **Proposition 1 (Rosa Parity Obstruction: Infinite Non-α Diameter-6 Family)**:
    Every diameter-6 tree with `k = r = 0`, `p_i = 0` for all `i`, even `m = deg(c) ≥ 2`,
    every `m_i` even, every `s(w)` odd, and `|L_2| ≡ 2 (mod 4)` admits NO α-labeling. -/
theorem proposition1_no_alpha_labeling (T : Diam6Tree)
    (hk : T.starsB = [])
    (hr : T.centerLeaves = 0)
    (hp : ∀ A ∈ T.branchesA, A.p = 0)
    (hm_even : T.branchesA.length % 2 = 0)
    (hmi_even : ∀ A ∈ T.branchesA, A.stars.length % 2 = 0)
    (hs_odd : ∀ A ∈ T.branchesA, ∀ s ∈ A.stars, s % 2 = 1)
    (hL2_mod4 : T.toRootedH3Tree.numL2 % 4 = 2) :
    ∀ f : H3Vertex T.toRootedH3Tree → Fin (T.toRootedH3Tree.numEdges + 1),
      ¬ IsAlphaLabeling T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph f := by
  let R := T.toRootedH3Tree
  have hhk : R.starsB = [] := hk
  have hhr : R.centerLeaves = 0 := hr
  have hBlen : R.starsB.length = 0 := by rw [hhk]; rfl
  have hm_even' : R.branchesA.length % 2 = 0 := hm_even
  have hL2_mod4' : R.numL2 % 4 = 2 := hL2_mod4
  intro f hα
  -- 1. Prove `R.numEdges` is even.
  have hn_even : R.numEdges % 2 = 0 := by
    unfold RootedH3Tree.numEdges
    rw [hhk, hhr]
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    have hA_odd : ∀ A ∈ R.branchesA, A.numEdges % 2 = 1 := by
      intro A hA
      unfold BranchA.numEdges BranchA.numL2 BranchA.numL3
      have hAp := hp A hA
      have hAm := hmi_even A hA
      have hS_mod : A.stars.sum % 2 = A.stars.length % 2 := by
        have h := list_sum_map_mod2 A.stars id (fun _ => 1) (fun s hs => by
          dsimp; exact hs_odd A hA s hs)
        rw [List.map_id, list_sum_map_const, Nat.one_mul] at h
        exact h
      omega
    have hsum_mod : (R.branchesA.map BranchA.numEdges).sum % 2 = R.branchesA.length % 2 := by
      have h := list_sum_map_mod2 R.branchesA BranchA.numEdges (fun _ => 1) hA_odd
      rw [list_sum_map_const, Nat.one_mul] at h
      exact h
    omega
  -- 2. Compute `R.evenVertices.length = 1 + R.numL2`, hence `|V_odd| + |L_2| = n` and `|V_odd|` is even.
  have hev_len : R.evenVertices.length = 1 + R.numL2 := R.evenVertices_length
  have hodd_len : R.oddVertices.length + R.numL2 = R.numEdges := by
    have := R.even_add_odd_length
    omega
  have hodd_even : R.oddVertices.length % 2 = 0 := by omega
  -- 3. Compute RHS of Rosa's parity identity: `(∑_{j=0}^{n-1} (j+1)) % 2 = (n / 2) % 2`.
  have hrosa := R.rosa_parity_identity hα.1
  have hrhs_mod : ((List.range R.numEdges).map (fun j => j + 1)).sum % 2 = (R.numEdges / 2) % 2 := by
    have h := sum_range_one_to_even_mod2 (R.numEdges / 2)
    have h2 : 2 * (R.numEdges / 2) = R.numEdges := by omega
    rw [h2] at h; exact h
  -- 4. Compute LHS of Rosa's parity identity: equals `(R.oddVertices.map (f ·).val).sum % 2`.
  have hlhs_mod : (R.nonRootVertices.map (fun v => (f v).val + (f v.parent).val)).sum % 2 =
      (R.oddVertices.map (fun v => (f v).val)).sum % 2 := by
    have hnr_eq : R.nonRootVertices =
        ((List.finRange R.branchesA.length).map fun i =>
          H3Vertex.aRoot i ::
          (List.finRange (R.branchesA[i]).p).map (H3Vertex.aL2Leaf i) ++
          (List.finRange (R.branchesA[i]).stars.length).map (H3Vertex.aL2Star i) ++
          ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
            (List.finRange ((R.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).flatten := by
      unfold RootedH3Tree.nonRootVertices RootedH3Tree.allVertices
      rw [finRange_map_eq_nil hhr, finRange_map_eq_nil hBlen]
      simp
    have hodd_eq : R.oddVertices =
        ((List.finRange R.branchesA.length).map fun i =>
          H3Vertex.aRoot i ::
          ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
            (List.finRange ((R.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).flatten := by
      let q : H3Vertex R → Bool := fun v => decide (v.depth % 2 = 1)
      change R.allVertices.filter q = _
      unfold RootedH3Tree.allVertices
      rw [finRange_map_eq_nil hhr, finRange_map_eq_nil hBlen]
      simp only [List.flatten_nil, List.append_nil, List.singleton_append]
      rw [list_filter_cons_false q .center _ (by simp [q, H3Vertex.depth]),
          list_filter_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      have hpi : (R.branchesA[i.val]).p = 0 := hp _ (List.getElem_mem _)
      dsimp [Function.comp_def]
      rw [finRange_map_eq_nil hpi]
      simp only [List.nil_append]
      rw [list_filter_cons_true q (.aRoot i) _ (by simp [q, H3Vertex.depth])]
      congr 1
      rw [list_filter_append,
          list_filter_map_false q _ _ (fun _ _ => by simp [q, H3Vertex.depth]),
          List.nil_append, list_filter_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      exact list_filter_map_true q _ _ (fun _ _ => by simp [q, H3Vertex.depth])
    rw [hnr_eq, hodd_eq, list_sum_map_flatten, list_sum_map_flatten]
    have hbranch_mod : ∀ i : Fin R.branchesA.length,
        (((H3Vertex.aRoot i ::
            (List.finRange (R.branchesA[i]).p).map (H3Vertex.aL2Leaf i) ++
            (List.finRange (R.branchesA[i]).stars.length).map (H3Vertex.aL2Star i) ++
            ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
              (List.finRange ((R.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).map
          (fun v => (f v).val + (f v.parent).val)).sum) % 2 =
        ((f .center).val +
          ((H3Vertex.aRoot i ::
            ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
              (List.finRange ((R.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).map
            (fun v => (f v).val)).sum) % 2 := by
      intro i
      have hpi : (R.branchesA[i]).p = 0 := hp _ (List.getElem_mem _)
      have hmi : (R.branchesA[i]).stars.length % 2 = 0 := hmi_even _ (List.getElem_mem _)
      rw [finRange_map_eq_nil hpi]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append, H3Vertex.parent, list_sum_map_flatten,
        List.map_map, Function.comp_def]
      let S3 := ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
        ((List.finRange ((R.branchesA[i]).stars[j])).map fun k => (f (.aL3Leaf i j k)).val).sum).sum
      let SW := ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
        (f (.aL2Star i j)).val).sum
      let SWs := ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
        (f (.aL2Star i j)).val * ((R.branchesA[i]).stars[j])).sum
      have hl2_split : ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
          (f (.aL2Star i j)).val + (f (.aRoot i)).val).sum =
          SW + (f (.aRoot i)).val * (R.branchesA[i]).stars.length := by
        rw [list_sum_map_add, list_sum_map_const, List.length_finRange]
      have hl3_split : ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
          ((List.finRange ((R.branchesA[i]).stars[j])).map fun k =>
            (f (.aL3Leaf i j k)).val + (f (.aL2Star i j)).val).sum).sum = S3 + SWs := by
        rw [← list_sum_map_add]
        congr 1; apply List.map_congr_left; intro j _
        rw [list_sum_map_add, list_sum_map_const, List.length_finRange]
      have hw_even : (SW + SWs) % 2 = 0 := by
        dsimp [SW, SWs]
        rw [← list_sum_map_add]
        apply list_sum_map_zero_mod2
        intro j _
        have hsj : (R.branchesA[i.val]).stars[j.val] % 2 = 1 :=
          hs_odd _ (List.getElem_mem _) _ (List.getElem_mem _)
        have hmul : (f (.aL2Star i j)).val * ((R.branchesA[i.val]).stars[j.val]) % 2 =
            (f (.aL2Star i j)).val % 2 := by
          rw [Nat.mul_mod, hsj, Nat.mul_one, Nat.mod_mod]
        omega
      have ha_even : ((f (.aRoot i)).val * (R.branchesA[i]).stars.length) % 2 = 0 := by
        rw [Nat.mul_mod, hmi, Nat.mul_zero]
      change ((f (.aRoot i)).val + (f .center).val +
        (((List.finRange (R.branchesA[i]).stars.length).map fun j =>
            (f (.aL2Star i j)).val + (f (.aRoot i)).val).sum +
         ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
            ((List.finRange ((R.branchesA[i]).stars[j])).map fun k =>
              (f (.aL3Leaf i j k)).val + (f (.aL2Star i j)).val).sum).sum)) % 2 =
        ((f .center).val + ((f (.aRoot i)).val + S3)) % 2
      rw [hl2_split, hl3_split]
      omega
    have hstep1 := list_sum_map_mod2 (List.finRange R.branchesA.length)
      (fun i => ((H3Vertex.aRoot i ::
          (List.finRange (R.branchesA[i]).p).map (H3Vertex.aL2Leaf i) ++
          (List.finRange (R.branchesA[i]).stars.length).map (H3Vertex.aL2Star i) ++
          ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
            (List.finRange ((R.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).map
        (fun v => (f v).val + (f v.parent).val)).sum)
      (fun i => (f .center).val +
        ((H3Vertex.aRoot i ::
          ((List.finRange (R.branchesA[i]).stars.length).map fun j =>
            (List.finRange ((R.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).map
          (fun v => (f v).val)).sum)
      (fun i _ => hbranch_mod i)
    simp only [List.map_map, Function.comp_def] at hstep1 ⊢
    rw [hstep1, list_sum_map_add, list_sum_map_const, List.length_finRange]
    have hceven : ((f .center).val * R.branchesA.length) % 2 = 0 := by
      rw [Nat.mul_mod, hm_even', Nat.mul_zero]
    omega
  -- 5. Compute `(R.oddVertices.map (f ·).val).sum % 2 = (|V_odd| / 2) % 2` via `alpha_odd_block`.
  obtain ⟨a, ha_sum⟩ := R.alpha_odd_block hα
  have hodd_mod : (R.oddVertices.map (fun v => (f v).val)).sum % 2 = (R.oddVertices.length / 2) % 2 := by
    rw [ha_sum]
    have h := sum_range_shift_even_mod2 a (R.oddVertices.length / 2)
    have h2 : 2 * (R.oddVertices.length / 2) = R.oddVertices.length := by omega
    rw [h2] at h; exact h
  -- 6. Contradiction: `(|V_odd| / 2) % 2 = (n / 2) % 2 = (|V_odd| / 2 + |L_2| / 2) % 2 = (|V_odd| / 2 + 1) % 2`.
  have hchain : (R.oddVertices.length / 2) % 2 = (R.numEdges / 2) % 2 := by
    rw [← hodd_mod, ← hlhs_mod, hrosa, hrhs_mod]
  omega

/-- Concrete minimal witness for Proposition 1 (`m = 2`, `m_1 = 2`, `m_2 = 4`, all `s = 1`, `n = 14`). -/
def prop1MinimalTree : Diam6Tree where
  branchesA :=
    [ { p := 0, stars := [1, 1],
        stars_ne := (fun h => by cases h),
        stars_pos := (fun s hs => by simp at hs; omega) },
      { p := 0, stars := [1, 1, 1, 1],
        stars_ne := (fun h => by cases h),
        stars_pos := (fun s hs => by simp at hs; omega) } ]
  starsB := []
  starsB_pos := fun _ h => nomatch h
  centerLeaves := 0
  m_ge_two := by decide

theorem prop1MinimalTree_numEdges : prop1MinimalTree.toRootedH3Tree.numEdges = 14 := rfl

theorem prop1MinimalTree_no_alpha :
    ∀ f : H3Vertex prop1MinimalTree.toRootedH3Tree → Fin (prop1MinimalTree.toRootedH3Tree.numEdges + 1),
      ¬ IsAlphaLabeling prop1MinimalTree.toRootedH3Tree.numEdges prop1MinimalTree.toRootedH3Tree.toGraph f :=
  proposition1_no_alpha_labeling prop1MinimalTree rfl rfl
    (fun A hA => by simp [prop1MinimalTree] at hA; rcases hA with rfl | rfl <;> rfl)
    rfl
    (fun A hA => by simp [prop1MinimalTree] at hA; rcases hA with rfl | rfl <;> rfl)
    (fun A hA s hs => by
      simp [prop1MinimalTree] at hA
      rcases hA with rfl | rfl <;> (simp at hs; omega))
    rfl

/-! ## 4. Proposition 2: Exact Boundary α-Gluing Obstruction -/

/-- **Proposition 2(1) (Depth-2 α-Gluing Boundary)**:
    A depth-2 collection `T = (c; ∅; B_1, ..., B_k; l_1, ..., l_r)` (`k ≥ 1`) admits an
    α-labeling `f` with `f(c) = 0` **if and only if** `k = 1`. -/
theorem proposition2_depth2_alpha_iff (T : RootedH3Tree)
    (hA : T.branchesA = [])
    (hk : T.starsB.length ≥ 1) :
    (∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsAlphaLabeling T.numEdges T.toGraph f ∧ (f .center).val = 0) ↔
    T.starsB.length = 1 := by
  have hAlen : T.branchesA.length = 0 := by rw [hA]; rfl
  constructor
  · -- Necessity: α-labeling with `f(c) = 0` forces `k = 1`.
    rintro ⟨f, ⟨hf, lam, hlam_lt, hlam⟩, hf0⟩
    have hc_le : (f .center).val ≤ lam := by omega
    have hdir := (T.alpha_depth_split hlam).1 hc_le
    -- Compute `|evenVertices| = 1 + T.starsB.sum`, hence `lam = T.starsB.sum`.
    have hev_len : T.evenVertices.length = 1 + T.starsB.sum := by
      rw [T.evenVertices_length]; unfold RootedH3Tree.numL2; rw [hA]; simp
    have hlam_eq : lam = T.starsB.sum := by
      have h1 := T.alpha_lam_of_center_le hf hlam_lt hlam hc_le
      omega
    have hS_pos : 1 ≤ T.starsB.sum := by
      cases hB : T.starsB with
      | nil => rw [hB] at hk; simp at hk
      | cons t rest =>
        have ht : t ≥ 1 := T.starsB_pos t (by rw [hB]; exact List.mem_cons_self)
        simp; omega
    have hn_ge : T.starsB.sum + 1 ≤ T.numEdges := by omega
    -- Edge difference `1` must come from some `bLeaf j₁ l₁ — bRoot j₁` with `f(bRoot j₁) = S + 1`.
    obtain ⟨u1, v1, hadj1, hlt1, hsub1, _⟩ := hf.2 1 (by omega) (by omega)
    have h1_broot : ∃ j₁ : Fin T.starsB.length, (f (.bRoot j₁)).val = T.starsB.sum + 1 := by
      have hu1_ev : u1.depth % 2 = 0 := by
        have h := hlam u1 v1 hadj1
        by_cases h0 : u1.depth % 2 = 0
        · exact h0
        · have := (hdir u1).2 (by omega); omega
      have hv1_odd : v1.depth % 2 = 1 := by
        have h := hlam u1 v1 hadj1
        by_cases h1' : v1.depth % 2 = 1
        · exact h1'
        · have := (hdir v1).1 (by omega); omega
      have hu1_le : (f u1).val ≤ T.starsB.sum := by have := (hdir u1).1 hu1_ev; omega
      have hv1_gt : T.starsB.sum < (f v1).val := by have := (hdir v1).2 hv1_odd; omega
      have hfv1 : (f v1).val = T.starsB.sum + 1 := by omega
      have hfu1 : (f u1).val = T.starsB.sum := by omega
      cases v1 with
      | center => simp [H3Vertex.depth] at hv1_odd
      | bLeaf _ _ => simp [H3Vertex.depth] at hv1_odd
      | aL2Leaf _ _ => simp [H3Vertex.depth] at hv1_odd
      | aL2Star _ _ => simp [H3Vertex.depth] at hv1_odd
      | aRoot i => exact absurd i.isLt (by omega)
      | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
      | bRoot j₁ => exact ⟨j₁, hfv1⟩
      | l1Leaf idx =>
        exfalso
        rcases hadj1 with ⟨hu1_ne, hpu1⟩ | ⟨_, rfl⟩
        · cases u1 <;> simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpu1
        · change (f .center).val = T.starsB.sum at hfu1
          omega
    obtain ⟨j₁, hj₁_val⟩ := h1_broot
    -- Suppose for contradiction `T.starsB.length ≥ 2`; pick `j₂ ≠ j₁` and a leaf of `j₂`.
    by_cases hk1 : T.starsB.length = 1
    · exact hk1
    · exfalso
      have hj₂_ex : ∃ j₂ : Fin T.starsB.length, j₂ ≠ j₁ := by
        by_cases h0 : j₁.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨j₂, hj₂_ne⟩ := hj₂_ex
      have ht₂ : 0 < T.starsB[j₂] := T.starsB_pos _ (List.getElem_mem _)
      -- Define predicate `P x`: the unique vertex with label `x` is NOT a `bLeaf j₁ _`.
      let P : Nat → Prop := fun x =>
        ∃ v : H3Vertex T, (f v).val = x ∧ ∀ k : Fin T.starsB[j₁], v ≠ .bLeaf j₁ k
      have hP_ex : ∃ x, 1 ≤ x ∧ x ≤ T.starsB.sum ∧ P x := by
        refine ⟨(f (.bLeaf j₂ ⟨0, ht₂⟩)).val, ?_, ?_, .bLeaf j₂ ⟨0, ht₂⟩, rfl,
          fun k h => by cases h; exact hj₂_ne rfl⟩
        · have hne : (f (.bLeaf j₂ ⟨0, ht₂⟩)).val ≠ 0 := by
            intro h0
            have : (H3Vertex.bLeaf j₂ ⟨0, ht₂⟩ : H3Vertex T) = .center := hf.1.1 (Fin.ext (by omega))
            cases this
          omega
        · have := (hdir (.bLeaf j₂ ⟨0, ht₂⟩)).1 (by simp [H3Vertex.depth]); omega
      obtain ⟨xStar, hx1, hxS, ⟨vStar, hvStar_val, hvStar_not⟩, hmax⟩ :=
        list_exists_max_nat P T.starsB.sum hP_ex
      -- Realize difference `d* = S + 1 - x*`.
      let dStar := T.starsB.sum + 1 - xStar
      obtain ⟨u, v, hadj, hlt_uv, hsub_uv, _⟩ := hf.2 dStar (by omega) (by omega)
      have hu_ev : u.depth % 2 = 0 := by
        have h := hlam u v hadj
        by_cases h0 : u.depth % 2 = 0
        · exact h0
        · have := (hdir u).2 (by omega); omega
      have hv_odd : v.depth % 2 = 1 := by
        have h := hlam u v hadj
        by_cases h1' : v.depth % 2 = 1
        · exact h1'
        · have := (hdir v).1 (by omega); omega
      have hu_le : (f u).val ≤ T.starsB.sum := by have := (hdir u).1 hu_ev; omega
      have hv_gt : T.starsB.sum < (f v).val := by have := (hdir v).2 hv_odd; omega
      cases u with
      | center =>
        -- `(f v).val - 0 = d* ≤ S`, contradicting `S < (f v).val`.
        omega
      | l1Leaf _ => simp [H3Vertex.depth] at hu_ev
      | bRoot _ => simp [H3Vertex.depth] at hu_ev
      | aRoot _ => simp [H3Vertex.depth] at hu_ev
      | aL3Leaf _ _ _ => simp [H3Vertex.depth] at hu_ev
      | aL2Leaf i _ => exact absurd i.isLt (by omega)
      | aL2Star i _ => exact absurd i.isLt (by omega)
      | bLeaf j k =>
        have hv_eq : v = .bRoot j := by
          rcases hadj with ⟨_, rfl⟩ | ⟨_, hpv⟩
          · rfl
          · cases v <;> simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpv
        subst hv_eq
        by_cases hj : j = j₁
        · subst j
          have hfu_eq : (f (.bLeaf j₁ k)).val = xStar := by dsimp [dStar] at hsub_uv; omega
          have hveq : vStar = .bLeaf j₁ k := hf.1.1 (Fin.ext (hvStar_val.trans hfu_eq.symm))
          exact hvStar_not k hveq
        · have hfv_ne : (f (.bRoot j)).val ≠ T.starsB.sum + 1 := fun h =>
            hj (by
              have : (H3Vertex.bRoot j : H3Vertex T) = .bRoot j₁ :=
                hf.1.1 (Fin.ext (h.trans hj₁_val.symm))
              cases this; rfl)
          have hfu_gt : xStar < (f (.bLeaf j k)).val := by dsimp [dStar] at hsub_uv; omega
          have hnotP := hmax (f (.bLeaf j k)).val hfu_gt hu_le
          exact hnotP ⟨.bLeaf j k, rfl, fun k' h => by cases h; exact hj rfl⟩
  · -- Sufficiency: `k = 1` admits an explicit 0-centered α-labeling with `lam = t`.
    intro hk1
    let j0 : Fin T.starsB.length := ⟨0, by omega⟩
    let t := T.starsB[j0]
    let r := T.centerLeaves
    have hB_eq : T.starsB = [t] := by
      cases hB : T.starsB with
      | nil => rw [hB] at hk1; simp at hk1
      | cons a rest =>
        cases rest with
        | nil =>
          have : t = a := by dsimp [t, j0]; simp [hB]
          rw [this]
        | cons _ _ => rw [hB] at hk1; simp at hk1
    have ht_pos : t ≥ 1 := T.starsB_pos t (by rw [hB_eq]; exact List.mem_cons_self)
    have hn : T.numEdges = t + r + 1 := by
      unfold RootedH3Tree.numEdges
      rw [hA, hB_eq]
      dsimp [r]; simp; omega
    let f : H3Vertex T → Fin (T.numEdges + 1)
      | .center => ⟨0, by omega⟩
      | .bRoot _ => ⟨t + 1, by omega⟩
      | .bLeaf j k => ⟨k.val + 1, by
          have hj : j = j0 := Fin.ext (by have := j.isLt; dsimp [j0]; omega)
          have hklt : k.val < t := by subst hj; exact k.isLt
          omega⟩
      | .l1Leaf idx => ⟨t + 2 + idx.val, by have := idx.isLt; dsimp [r] at *; omega⟩
      | .aRoot i => absurd i.isLt (by omega)
      | .aL2Leaf i _ => absurd i.isLt (by omega)
      | .aL2Star i _ => absurd i.isLt (by omega)
      | .aL3Leaf i _ _ => absurd i.isLt (by omega)
    have hinj : Function.Injective f := by
      intro u v huv
      have hv := congrArg Fin.val huv
      cases u with
      | aRoot i => exact absurd i.isLt (by omega)
      | aL2Leaf i _ => exact absurd i.isLt (by omega)
      | aL2Star i _ => exact absurd i.isLt (by omega)
      | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
      | center =>
        cases v with
        | center => rfl
        | aRoot i => exact absurd i.isLt (by omega)
        | aL2Leaf i _ => exact absurd i.isLt (by omega)
        | aL2Star i _ => exact absurd i.isLt (by omega)
        | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
        | bRoot _ => dsimp [f] at hv; omega
        | bLeaf _ _ => dsimp [f] at hv; omega
        | l1Leaf _ => dsimp [f] at hv; omega
      | bRoot j1 =>
        have hj1 : j1 = j0 := Fin.ext (by have := j1.isLt; dsimp [j0]; omega)
        subst hj1
        cases v with
        | bRoot j2 =>
          have hj2 : j2 = j0 := Fin.ext (by have := j2.isLt; dsimp [j0]; omega)
          subst hj2; rfl
        | aRoot i => exact absurd i.isLt (by omega)
        | aL2Leaf i _ => exact absurd i.isLt (by omega)
        | aL2Star i _ => exact absurd i.isLt (by omega)
        | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
        | center => dsimp [f] at hv; omega
        | bLeaf j2 k2 =>
          have hj2 : j2 = j0 := Fin.ext (by have := j2.isLt; dsimp [j0]; omega)
          subst hj2; have hk2 : k2.val < t := k2.isLt; dsimp [f] at hv; omega
        | l1Leaf _ => dsimp [f] at hv; omega
      | bLeaf j1 k1 =>
        have hj1 : j1 = j0 := Fin.ext (by have := j1.isLt; dsimp [j0]; omega)
        subst hj1
        have hk1' : k1.val < t := k1.isLt
        cases v with
        | bLeaf j2 k2 =>
          have hj2 : j2 = j0 := Fin.ext (by have := j2.isLt; dsimp [j0]; omega)
          subst hj2
          dsimp [f] at hv
          exact congrArg (H3Vertex.bLeaf j0) (Fin.ext (by omega))
        | aRoot i => exact absurd i.isLt (by omega)
        | aL2Leaf i _ => exact absurd i.isLt (by omega)
        | aL2Star i _ => exact absurd i.isLt (by omega)
        | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
        | center => dsimp [f] at hv; omega
        | bRoot _ => dsimp [f] at hv; omega
        | l1Leaf _ => dsimp [f] at hv; omega
      | l1Leaf i1 =>
        cases v with
        | l1Leaf i2 =>
          dsimp [f] at hv
          exact congrArg H3Vertex.l1Leaf (Fin.ext (by omega))
        | aRoot i => exact absurd i.isLt (by omega)
        | aL2Leaf i _ => exact absurd i.isLt (by omega)
        | aL2Star i _ => exact absurd i.isLt (by omega)
        | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
        | center => dsimp [f] at hv; omega
        | bRoot _ => dsimp [f] at hv; omega
        | bLeaf j2 k2 =>
          have hj2 : j2 = j0 := Fin.ext (by have := j2.isLt; dsimp [j0]; omega)
          subst hj2; have hk2 : k2.val < t := k2.isLt; dsimp [f] at hv; omega
    have hbij : Bijective f := bijective_of_injective_equiv T.vertexEquiv hinj
    have hclass_edge : ∀ u v : H3Vertex T, T.toGraph.adj u v → (f u).val < (f v).val →
        (∃ k : Fin (T.starsB[j0]), u = .bLeaf j0 k ∧ v = .bRoot j0 ∧ (f v).val - (f u).val = t - k.val) ∨
        (u = .center ∧ v = .bRoot j0 ∧ (f v).val - (f u).val = t + 1) ∨
        (∃ idx : Fin T.centerLeaves, u = .center ∧ v = .l1Leaf idx ∧ (f v).val - (f u).val = t + 2 + idx.val) := by
      have hdir_e : ∀ x : H3Vertex T, x ≠ .center →
          (∃ k : Fin (T.starsB[j0]), x = .bLeaf j0 k ∧ x.parent = .bRoot j0 ∧
            (f x).val < (f (.bRoot j0)).val ∧ (f (.bRoot j0)).val - (f x).val = t - k.val) ∨
          (x = .bRoot j0 ∧ x.parent = .center ∧ (f .center).val < (f x).val ∧
            (f x).val - (f .center).val = t + 1) ∨
          (∃ idx : Fin T.centerLeaves, x = .l1Leaf idx ∧ x.parent = .center ∧
            (f .center).val < (f x).val ∧ (f x).val - (f .center).val = t + 2 + idx.val) := by
        intro x hx
        cases x with
        | center => exact absurd rfl hx
        | aRoot i => exact absurd i.isLt (by omega)
        | aL2Leaf i _ => exact absurd i.isLt (by omega)
        | aL2Star i _ => exact absurd i.isLt (by omega)
        | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
        | bRoot j =>
          have hj : j = j0 := Fin.ext (by have := j.isLt; dsimp [j0]; omega)
          subst hj
          right; left; exact ⟨rfl, rfl, by dsimp [f]; omega, by dsimp [f]⟩
        | bLeaf j k =>
          have hj : j = j0 := Fin.ext (by have := j.isLt; dsimp [j0]; omega)
          subst hj
          left; have hklt : k.val < t := k.isLt
          exact ⟨k, rfl, rfl, by dsimp [f]; omega, by dsimp [f]; omega⟩
        | l1Leaf idx =>
          right; right; exact ⟨idx, rfl, rfl, by dsimp [f]; omega, by dsimp [f]⟩
      intro u v hadj hlt
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
        rcases hdir_e u hu with ⟨k, rfl, hp, _, hdiff⟩ | ⟨rfl, hp, hlt', _⟩ | ⟨idx, rfl, hp, hlt', _⟩
        · left; rw [hp]; exact ⟨k, rfl, rfl, hdiff⟩
        · rw [hp] at hlt; omega
        · rw [hp] at hlt; omega
      · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
        rcases hdir_e v hv with ⟨k, rfl, hp, hlt', _⟩ | ⟨rfl, hp, _, hdiff⟩ | ⟨idx, rfl, hp, _, hdiff⟩
        · rw [hp] at hlt; omega
        · right; left; rw [hp]; exact ⟨rfl, rfl, hdiff⟩
        · right; right; rw [hp]; exact ⟨idx, rfl, rfl, hdiff⟩
    refine ⟨f, ⟨⟨hbij, ?_⟩, t, by omega, ?_⟩, rfl⟩
    · intro d hd1 hdn
      by_cases h1 : d ≤ t
      · let k : Fin (T.starsB[j0]) := ⟨t - d, by change t - d < t; omega⟩
        refine ⟨.bLeaf j0 k, .bRoot j0,
          Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
          by dsimp [f, k]; omega, by dsimp [f, k]; omega, ?_⟩
        intro u' v' hadj' hlt' heq'
        rcases hclass_edge u' v' hadj' hlt' with ⟨k', rfl, rfl, hd'⟩ | ⟨_, _, hd'⟩ | ⟨_, _, _, hd'⟩
        · have hk' : k'.val < t := k'.isLt
          exact ⟨by congr 1; exact Fin.ext (by dsimp [k]; omega), rfl⟩
        · omega
        · omega
      · by_cases h2 : d = t + 1
        · refine ⟨.center, .bRoot j0,
            Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
            by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
          intro u' v' hadj' hlt' heq'
          rcases hclass_edge u' v' hadj' hlt' with ⟨k', _, _, hd'⟩ | ⟨rfl, rfl, _⟩ | ⟨_, _, _, hd'⟩
          · omega
          · exact ⟨rfl, rfl⟩
          · omega
        · let idx : Fin T.centerLeaves := ⟨d - (t + 2), by dsimp [r] at hn; omega⟩
          refine ⟨.center, .l1Leaf idx,
            Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
            by dsimp [f, idx]; omega, by dsimp [f, idx]; omega, ?_⟩
          intro u' v' hadj' hlt' heq'
          rcases hclass_edge u' v' hadj' hlt' with ⟨_, _, _, hd'⟩ | ⟨_, _, hd'⟩ | ⟨idx', rfl, rfl, hd'⟩
          · omega
          · omega
          · exact ⟨rfl, congrArg H3Vertex.l1Leaf (Fin.ext (by dsimp [idx]; omega))⟩
    · intro u v hadj
      have hpar_lam : ∀ x : H3Vertex T, x ≠ .center →
          min (f x).val (f x.parent).val ≤ t ∧ t < max (f x).val (f x.parent).val := by
        intro x hx
        cases x with
        | center => exact absurd rfl hx
        | aRoot i => exact absurd i.isLt (by omega)
        | aL2Leaf i _ => exact absurd i.isLt (by omega)
        | aL2Star i _ => exact absurd i.isLt (by omega)
        | aL3Leaf i _ _ => exact absurd i.isLt (by omega)
        | bRoot _ => simp [f, H3Vertex.parent]
        | l1Leaf _ => simp [f, H3Vertex.parent]; omega
        | bLeaf j k =>
          have hj : j = j0 := Fin.ext (by have := j.isLt; dsimp [j0]; omega)
          subst hj; have hklt : k.val < t := k.isLt; simp [f, H3Vertex.parent]; omega
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact hpar_lam u hu
      · dsimp only [RootedH3Tree.toParentTree]
        have h := hpar_lam v hv
        have ⟨hm1, hm2⟩ := min_max_symm (f v.parent).val (f v).val
        rw [hm1, hm2]; exact h

/-- **Proposition 2(2) (Single Height-3 Branch α-Gluing Boundary)**:
    A single height-3 branch `T = (c; [A₀]; ∅; 0)` admits an α-labeling `f` with `f(c) = 0`
    **if and only if** `A₀.stars.length = 1` (i.e. `A₀` is a caterpillar branch). -/
theorem proposition2_single_branch_alpha_iff (T : RootedH3Tree) (A₀ : BranchA)
    (hA : T.branchesA = [A₀])
    (hB : T.starsB = [])
    (hL : T.centerLeaves = 0) :
    (∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsAlphaLabeling T.numEdges T.toGraph f ∧ (f .center).val = 0) ↔
    A₀.stars.length = 1 := by
  have hAlen : T.branchesA.length = 1 := by rw [hA]; rfl
  have hBlen : T.starsB.length = 0 := by rw [hB]; rfl
  let i0 : Fin T.branchesA.length := ⟨0, by omega⟩
  have hAi0 : T.branchesA[i0] = A₀ := by
    have : T.branchesA[0]'(by omega) = A₀ := by simp [hA]
    exact this
  have hAi0_p : (T.branchesA[i0]).p = A₀.p := congrArg BranchA.p hAi0
  have hAi0_slen : (T.branchesA[i0]).stars.length = A₀.stars.length :=
    congrArg (fun b => b.stars.length) hAi0
  have hi_uniq : ∀ i : Fin T.branchesA.length, i = i0 := fun i =>
    Fin.ext (by have := i.isLt; dsimp [i0]; omega)
  have hn : T.numEdges = 1 + A₀.numL2 + A₀.numL3 := by
    unfold RootedH3Tree.numEdges BranchA.numEdges
    rw [hA, hB, hL]; simp
  constructor
  · -- Necessity: α-labeling with `f(c) = 0` forces `A₀.stars.length = 1`.
    rintro ⟨f, ⟨hf, lam, hlam_lt, hlam⟩, hf0⟩
    have hc_le : (f .center).val ≤ lam := by omega
    have hdir := (T.alpha_depth_split hlam).1 hc_le
    -- 1. Compute `|evenVertices| = 1 + A₀.numL2`, hence `lam = A₀.numL2`.
    have hev_len : T.evenVertices.length = 1 + A₀.numL2 := by
      rw [T.evenVertices_length]; unfold RootedH3Tree.numL2; rw [hA, hB]; simp
    have hlam_eq : lam = A₀.numL2 := by
      have h1 := T.alpha_lam_of_center_le hf hlam_lt hlam hc_le
      omega
    -- 2. Edge difference `n` forces `f(.aRoot i0) = n`.
    have hn_pos : 1 ≤ T.numEdges := by omega
    obtain ⟨uN, vN, hadjN, hltN, hsubN, _⟩ := hf.2 T.numEdges hn_pos (Nat.le_refl _)
    have hfuN : (f uN).val = 0 := by have := (f vN).isLt; omega
    have hfvN : (f vN).val = T.numEdges := by have := (f vN).isLt; omega
    have huN_c : uN = .center := hf.1.1 (Fin.ext (hfuN.trans hf0.symm))
    subst huN_c
    have hvN_a0 : vN = .aRoot i0 := by
      rcases hadjN with ⟨hc, _⟩ | ⟨hv_ne, hpv⟩
      · exact absurd rfl hc
      · cases vN with
        | center => exact absurd rfl hv_ne
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf _ _ => simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpv
        | aL2Leaf _ _ => simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpv
        | aL2Star _ _ => simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpv
        | aL3Leaf _ _ _ => simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpv
        | aRoot i => rw [hi_uniq i]
    subst hvN_a0
    -- 3. Define `L₃` as all depth-3 vertices.
    let L3 : List (H3Vertex T) := T.allVertices.filter (fun v => decide (v.depth = 3))
    have hL3_nd : L3.Nodup := list_nodup_filter _ T.allVertices_nodup
    have hL3_mem : ∀ v : H3Vertex T, v ∈ L3 ↔ v.depth = 3 := fun v => by
      dsimp [L3]; simp [T.mem_allVertices v]
    have hL3_val_bounds : ∀ y ∈ L3, A₀.numL2 + 1 ≤ (f y).val ∧ (f y).val ≤ A₀.numL2 + A₀.numL3 := by
      intro y hy
      have hd3 : y.depth = 3 := (hL3_mem y).mp hy
      have hgt : lam < (f y).val := (hdir y).2 (by omega)
      have hne : y ≠ .aRoot i0 := fun h => by subst h; simp [H3Vertex.depth] at hd3
      have hfne : (f y).val ≠ T.numEdges := fun h => hne (hf.1.1 (Fin.ext (h.trans hfvN.symm)))
      have hlt' := (f y).isLt
      omega
    -- 4. Bijection `L₃ → {0, ..., S - 1}` via `y ↦ f(y) - (m₀ + 1)` gives `|L₃| = S` and `∑ f(y)`.
    let gVal : H3Vertex T → Nat := fun y => (f y).val - (A₀.numL2 + 1)
    have hVal_lt : ∀ y ∈ L3, gVal y < A₀.numL3 := fun y hy => by
      have ⟨h1, h2⟩ := hL3_val_bounds y hy; dsimp [gVal]; omega
    have hVal_inj : ∀ x ∈ L3, ∀ y ∈ L3, gVal x = gVal y → x = y := fun x hx y hy h => by
      have ⟨hx1, _⟩ := hL3_val_bounds x hx; have ⟨hy1, _⟩ := hL3_val_bounds y hy
      dsimp [gVal] at h; exact hf.1.1 (Fin.ext (by omega))
    have hVal_surj : ∀ j : Nat, j < A₀.numL3 → ∃ y ∈ L3, gVal y = j := by
      intro j hj
      obtain ⟨y, hy⟩ := hf.1.2 ⟨A₀.numL2 + 1 + j, by omega⟩
      have hfy : (f y).val = A₀.numL2 + 1 + j := congrArg Fin.val hy
      have hd1 : y.depth % 2 = 1 := by
        by_cases h0 : y.depth % 2 = 0
        · have := (hdir y).1 h0; omega
        · omega
      have hd3 : y.depth = 3 := by
        cases y with
        | center => simp [H3Vertex.depth] at hd1
        | bLeaf _ _ => simp [H3Vertex.depth] at hd1
        | aL2Leaf _ _ => simp [H3Vertex.depth] at hd1
        | aL2Star _ _ => simp [H3Vertex.depth] at hd1
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot idx => exact absurd idx.isLt (by omega)
        | aRoot i =>
          have hi := hi_uniq i; subst hi; omega
        | aL3Leaf _ _ _ => rfl
      exact ⟨y, (hL3_mem y).mpr hd3, by dsimp [gVal]; omega⟩
    have ⟨hL3_len, hL3_sum_val⟩ := list_bij_range_props A₀.numL3 L3 gVal
      (fun j => (A₀.numL2 + 1) + j) hL3_nd hVal_lt hVal_inj hVal_surj
    have hsum_fy : (L3.map (fun y => (f y).val)).sum =
        (A₀.numL2 + 1) * A₀.numL3 + (List.range A₀.numL3).sum := by
      have hcongr : L3.map (fun y => (f y).val) = L3.map (fun y => (A₀.numL2 + 1) + gVal y) := by
        apply List.map_congr_left
        intro y hy
        have ⟨h1, _⟩ := hL3_val_bounds y hy; dsimp [gVal]; omega
      rw [hcongr, hL3_sum_val, sum_range_shift_add]
    -- 5. Every `y ∈ L₃` has `1 ≤ f(y) - f(y.parent) ≤ S`, bijectively onto `{1, ..., S}`.
    have hpar_le : ∀ y ∈ L3, (f y.parent).val ≤ A₀.numL2 := by
      intro y hy
      have hd3 : y.depth = 3 := (hL3_mem y).mp hy
      cases y with
      | aL3Leaf i j k =>
        have := (hdir (.aL2Star i j)).1 (by simp [H3Vertex.depth])
        simpa [H3Vertex.parent, hlam_eq] using this
      | _ => simp [H3Vertex.depth] at hd3
    have hdiff_bounds : ∀ y ∈ L3, 1 ≤ (f y).val - (f y.parent).val ∧ (f y).val - (f y.parent).val ≤ A₀.numL3 := by
      intro y hy
      have ⟨hy1, hy2⟩ := hL3_val_bounds y hy
      have hple := hpar_le y hy
      refine ⟨by omega, ?_⟩
      by_cases hle : (f y).val - (f y.parent).val ≤ A₀.numL3
      · exact hle
      · exfalso
        let d := (f y).val - (f y.parent).val
        have hd1 : 1 ≤ d := by omega
        have hdn : d ≤ T.numEdges := by omega
        have hxlt : T.numEdges - d ≤ A₀.numL2 := by omega
        obtain ⟨x, hx⟩ := hf.1.2 ⟨T.numEdges - d, by omega⟩
        have hfx : (f x).val = T.numEdges - d := congrArg Fin.val hx
        have hx_ev : x.depth % 2 = 0 := by
          by_cases h0 : x.depth % 2 = 0
          · exact h0
          · have := (hdir x).2 (by omega); omega
        have hx_adj : T.toGraph.adj x (.aRoot i0) := by
          cases x with
          | center => exact Or.inr ⟨(by intro h; cases h), rfl⟩
          | aL2Leaf i k =>
            have hi := hi_uniq i; subst hi; exact Or.inl ⟨(by intro h; cases h), rfl⟩
          | aL2Star i j =>
            have hi := hi_uniq i; subst hi; exact Or.inl ⟨(by intro h; cases h), rfl⟩
          | bLeaf j _ => exact absurd j.isLt (by omega)
          | l1Leaf _ => simp [H3Vertex.depth] at hx_ev
          | bRoot _ => simp [H3Vertex.depth] at hx_ev
          | aRoot _ => simp [H3Vertex.depth] at hx_ev
          | aL3Leaf _ _ _ => simp [H3Vertex.depth] at hx_ev
        obtain ⟨u0, v0, _, _, _, huniq⟩ := hf.2 d hd1 hdn
        have hpair1 := huniq x (.aRoot i0) hx_adj (by omega) (by omega)
        have hy_ne : y ≠ .center := fun h => by subst h; have := (hL3_mem .center).mp hy; simp [H3Vertex.depth] at this
        have hpair2 := huniq y.parent y (Or.inr ⟨hy_ne, rfl⟩) (by omega) rfl
        have hy_eq : y = .aRoot i0 := hpair2.2.trans hpair1.2.symm
        have hd3 := (hL3_mem y).mp hy
        rw [hy_eq] at hd3; simp [H3Vertex.depth] at hd3
    let gDiff : H3Vertex T → Nat := fun y => ((f y).val - (f y.parent).val) - 1
    have hDiff_lt : ∀ y ∈ L3, gDiff y < A₀.numL3 := fun y hy => by
      have ⟨h1, h2⟩ := hdiff_bounds y hy; dsimp [gDiff]; omega
    have hDiff_inj : ∀ x ∈ L3, ∀ y ∈ L3, gDiff x = gDiff y → x = y := by
      intro x hx y hy hEq
      have ⟨hx1, hx2⟩ := hdiff_bounds x hx
      have ⟨hy1, hy2⟩ := hdiff_bounds y hy
      dsimp [gDiff] at hEq
      let d := (f x).val - (f x.parent).val
      obtain ⟨u0, v0, _, _, _, huniq⟩ := hf.2 d (by omega) (by omega)
      have hxne : x ≠ .center := fun h => by subst h; have := (hL3_mem .center).mp hx; simp [H3Vertex.depth] at this
      have hyne : y ≠ .center := fun h => by subst h; have := (hL3_mem .center).mp hy; simp [H3Vertex.depth] at this
      have hp1 := huniq x.parent x (Or.inr ⟨hxne, rfl⟩) (by omega) rfl
      have hp2 := huniq y.parent y (Or.inr ⟨hyne, rfl⟩) (by omega) (by omega)
      exact hp1.2.trans hp2.2.symm
    have hDiff_surj : ∀ j : Nat, j < A₀.numL3 → ∃ y ∈ L3, gDiff y = j := by
      intro j hj
      obtain ⟨u, v, hadj, hlt_uv, hsub_uv, _⟩ := hf.2 (j + 1) (by omega) (by omega)
      have hv_odd : v.depth % 2 = 1 := by
        have h := hlam u v hadj
        by_cases h1 : v.depth % 2 = 1
        · exact h1
        · have := (hdir v).1 (by omega); omega
      have hu_ev : u.depth % 2 = 0 := by
        have h := hlam u v hadj
        by_cases h0 : u.depth % 2 = 0
        · exact h0
        · have := (hdir u).2 (by omega); omega
      cases v with
      | center => simp [H3Vertex.depth] at hv_odd
      | bLeaf _ _ => simp [H3Vertex.depth] at hv_odd
      | aL2Leaf _ _ => simp [H3Vertex.depth] at hv_odd
      | aL2Star _ _ => simp [H3Vertex.depth] at hv_odd
      | l1Leaf idx => exact absurd idx.isLt (by omega)
      | bRoot idx => exact absurd idx.isLt (by omega)
      | aRoot i =>
        have hi := hi_uniq i; subst hi
        have hu_le : (f u).val ≤ A₀.numL2 := by have := (hdir u).1 hu_ev; omega
        omega
      | aL3Leaf i j' k =>
        have hu_par : u = (H3Vertex.aL3Leaf i j' k).parent := by
          rcases hadj with ⟨_, hpu⟩ | ⟨_, rfl⟩
          · cases u <;> simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpu
          · rfl
        subst hu_par
        refine ⟨.aL3Leaf i j' k, (hL3_mem _).mpr rfl, ?_⟩
        dsimp [gDiff]; omega
    have hL3_sum_diff := (list_bij_range_props A₀.numL3 L3 gDiff
      (fun j => 1 + j) hL3_nd hDiff_lt hDiff_inj hDiff_surj).2
    have hsum_diff : (L3.map (fun y => (f y).val - (f y.parent).val)).sum =
        1 * A₀.numL3 + (List.range A₀.numL3).sum := by
      have hcongr : L3.map (fun y => (f y).val - (f y.parent).val) = L3.map (fun y => 1 + gDiff y) := by
        apply List.map_congr_left
        intro y hy
        have ⟨h1, _⟩ := hdiff_bounds y hy; dsimp [gDiff]; omega
      rw [hcongr, hL3_sum_diff, sum_range_shift_add]
    -- 6. Combine `∑ f(y) = ∑ f(y.parent) + ∑ (f(y) - f(y.parent))` → `∑ f(y.parent) = m₀ * S`.
    have hsplit_sum : (L3.map (fun y => (f y).val)).sum =
        (L3.map (fun y => (f y.parent).val)).sum +
        (L3.map (fun y => (f y).val - (f y.parent).val)).sum := by
      rw [← list_sum_map_add]
      congr 1; apply List.map_congr_left; intro y hy
      have ⟨h1, _⟩ := hL3_val_bounds y hy
      have hple := hpar_le y hy
      omega
    have hpar_sum : (L3.map (fun y => (f y.parent).val)).sum = A₀.numL2 * L3.length := by
      rw [hL3_len]
      rw [hsum_fy, hsum_diff] at hsplit_sum
      have hmul : (A₀.numL2 + 1) * A₀.numL3 = A₀.numL2 * A₀.numL3 + 1 * A₀.numL3 := Nat.add_mul _ _ _
      omega
    -- 7. Every `y ∈ L₃` satisfies `f(y.parent) = m₀`, forcing all `aL2Star` to coincide → `stars.length = 1`.
    have hall_eq := list_all_eq_of_sum_eq_mul L3 (fun y => (f y.parent).val) A₀.numL2 hpar_le hpar_sum
    have hstar_all : ∀ j₁ j₂ : Fin (T.branchesA[i0]).stars.length, j₁ = j₂ := by
      intro j₁ j₂
      have hk1 : 0 < (T.branchesA[i0]).stars[j₁] := (T.branchesA[i0]).stars_pos _ (List.getElem_mem _)
      have hk2 : 0 < (T.branchesA[i0]).stars[j₂] := (T.branchesA[i0]).stars_pos _ (List.getElem_mem _)
      have heq1 := hall_eq (.aL3Leaf i0 j₁ ⟨0, hk1⟩) ((hL3_mem _).mpr rfl)
      have heq2 := hall_eq (.aL3Leaf i0 j₂ ⟨0, hk2⟩) ((hL3_mem _).mpr rfl)
      simp only [H3Vertex.parent] at heq1 heq2
      have hveq : (H3Vertex.aL2Star i0 j₁ : H3Vertex T) = .aL2Star i0 j₂ :=
        hf.1.1 (Fin.ext (heq1.trans heq2.symm))
      cases hveq; rfl
    have hlen_pos : 0 < A₀.stars.length := list_length_pos_of_ne_nil A₀.stars_ne
    by_cases h1 : A₀.stars.length = 1
    · exact h1
    · exfalso
      have h01 := hstar_all ⟨0, by omega⟩ ⟨1, by omega⟩
      have hv := congrArg Fin.val h01
      dsimp at hv; omega
  · -- Sufficiency: `A₀.stars.length = 1` admits an explicit 0-centered α-labeling.
    intro hlen1
    let ℓ := (T.branchesA[i0]).p
    let j0 : Fin (T.branchesA[i0]).stars.length := ⟨0, by omega⟩
    let s := (T.branchesA[i0]).stars[j0]
    have hℓ_eq : ℓ = A₀.p := hAi0_p
    have hj_uniq : ∀ j : Fin (T.branchesA[i0]).stars.length, j = j0 := fun j =>
      Fin.ext (by have := j.isLt; dsimp [j0]; omega)
    have hs_eq : (T.branchesA[i0]).stars = [s] :=
      list_eq_singleton_of_length_one (T.branchesA[i0]).stars (by omega)
    have hs_pos : s ≥ 1 := (T.branchesA[i0]).stars_pos s (by rw [hs_eq]; exact List.mem_cons_self)
    have hn_cat : T.numEdges = ℓ + s + 2 := by
      have hAs : A₀.stars = [s] := by rw [← hAi0]; exact hs_eq
      rw [hn]; unfold BranchA.numL2 BranchA.numL3; rw [hAs]; simp; omega
    let f : H3Vertex T → Fin (T.numEdges + 1)
      | .center => ⟨0, by omega⟩
      | .aRoot _ => ⟨ℓ + s + 2, by omega⟩
      | .aL2Leaf i k => ⟨k.val + 1, by
          have hi := hi_uniq i
          have hklt : k.val < ℓ := by subst hi; exact k.isLt
          omega⟩
      | .aL2Star _ _ => ⟨ℓ + 1, by omega⟩
      | .aL3Leaf i j k => ⟨ℓ + 2 + k.val, by
          have hi := hi_uniq i; subst hi
          have hj := hj_uniq j; subst hj
          have hklt : k.val < s := k.isLt
          omega⟩
      | .l1Leaf idx => absurd idx.isLt (by omega)
      | .bRoot j => absurd j.isLt (by omega)
      | .bLeaf j _ => absurd j.isLt (by omega)
    have hinj : Function.Injective f := by
      intro u v huv
      have hv := congrArg Fin.val huv
      cases u with
      | l1Leaf idx => exact absurd idx.isLt (by omega)
      | bRoot j => exact absurd j.isLt (by omega)
      | bLeaf j _ => exact absurd j.isLt (by omega)
      | center =>
        cases v with
        | center => rfl
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf j _ => exact absurd j.isLt (by omega)
        | aRoot _ => dsimp [f] at hv; omega
        | aL2Leaf _ _ => dsimp [f] at hv; omega
        | aL2Star _ _ => dsimp [f] at hv; omega
        | aL3Leaf _ _ _ => dsimp [f] at hv; omega
      | aRoot i1 =>
        have := hi_uniq i1; subst this
        cases v with
        | aRoot i2 => rw [hi_uniq i2]
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf j _ => exact absurd j.isLt (by omega)
        | center => dsimp [f] at hv; omega
        | aL2Star _ _ => dsimp [f] at hv; omega
        | aL2Leaf i2 k2 =>
          have := hi_uniq i2; subst this; have hk : k2.val < ℓ := k2.isLt
          dsimp [f] at hv; omega
        | aL3Leaf i2 j2 k2 =>
          have := hi_uniq i2; subst this; have := hj_uniq j2; subst this
          have hk : k2.val < s := k2.isLt; dsimp [f] at hv; omega
      | aL2Leaf i1 k1 =>
        have := hi_uniq i1; subst this
        have hk1 : k1.val < ℓ := k1.isLt
        cases v with
        | aL2Leaf i2 k2 =>
          have := hi_uniq i2; subst this
          dsimp [f] at hv; exact congrArg (H3Vertex.aL2Leaf i0) (Fin.ext (by omega))
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf j _ => exact absurd j.isLt (by omega)
        | center => dsimp [f] at hv; omega
        | aRoot _ => dsimp [f] at hv; omega
        | aL2Star _ _ => dsimp [f] at hv; omega
        | aL3Leaf _ _ _ => dsimp [f] at hv; omega
      | aL2Star i1 j1 =>
        have := hi_uniq i1; subst this; have := hj_uniq j1; subst this
        cases v with
        | aL2Star i2 j2 =>
          have := hi_uniq i2; subst this; have := hj_uniq j2; subst this; rfl
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf j _ => exact absurd j.isLt (by omega)
        | center => dsimp [f] at hv; omega
        | aRoot _ => dsimp [f] at hv; omega
        | aL2Leaf i2 k2 =>
          have := hi_uniq i2; subst this; have hk : k2.val < ℓ := k2.isLt
          dsimp [f] at hv; omega
        | aL3Leaf _ _ _ => dsimp [f] at hv; omega
      | aL3Leaf i1 j1 k1 =>
        have := hi_uniq i1; subst this; have := hj_uniq j1; subst this
        have hk1 : k1.val < s := k1.isLt
        cases v with
        | aL3Leaf i2 j2 k2 =>
          have := hi_uniq i2; subst this; have := hj_uniq j2; subst this
          dsimp [f] at hv; exact congrArg (H3Vertex.aL3Leaf i0 j0) (Fin.ext (by omega))
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf j _ => exact absurd j.isLt (by omega)
        | center => dsimp [f] at hv; omega
        | aRoot _ => dsimp [f] at hv; omega
        | aL2Star _ _ => dsimp [f] at hv; omega
        | aL2Leaf i2 k2 =>
          have := hi_uniq i2; subst this; have hk : k2.val < ℓ := k2.isLt
          dsimp [f] at hv; omega
    have hbij : Bijective f := bijective_of_injective_equiv T.vertexEquiv hinj
    have hclass_edge : ∀ u v : H3Vertex T, T.toGraph.adj u v → (f u).val < (f v).val →
        (∃ k : Fin ((T.branchesA[i0]).stars[j0]), u = .aL2Star i0 j0 ∧ v = .aL3Leaf i0 j0 k ∧
          (f v).val - (f u).val = 1 + k.val) ∨
        (u = .aL2Star i0 j0 ∧ v = .aRoot i0 ∧ (f v).val - (f u).val = s + 1) ∨
        (∃ k : Fin (T.branchesA[i0]).p, u = .aL2Leaf i0 k ∧ v = .aRoot i0 ∧
          (f v).val - (f u).val = ℓ + s + 1 - k.val) ∨
        (u = .center ∧ v = .aRoot i0 ∧ (f v).val - (f u).val = ℓ + s + 2) := by
      have hdir_e : ∀ x : H3Vertex T, x ≠ .center →
          (∃ k : Fin ((T.branchesA[i0]).stars[j0]), x = .aL3Leaf i0 j0 k ∧ x.parent = .aL2Star i0 j0 ∧
            (f (.aL2Star i0 j0)).val < (f x).val ∧ (f x).val - (f (.aL2Star i0 j0)).val = 1 + k.val) ∨
          (x = .aL2Star i0 j0 ∧ x.parent = .aRoot i0 ∧
            (f x).val < (f (.aRoot i0)).val ∧ (f (.aRoot i0)).val - (f x).val = s + 1) ∨
          (∃ k : Fin (T.branchesA[i0]).p, x = .aL2Leaf i0 k ∧ x.parent = .aRoot i0 ∧
            (f x).val < (f (.aRoot i0)).val ∧ (f (.aRoot i0)).val - (f x).val = ℓ + s + 1 - k.val) ∨
          (x = .aRoot i0 ∧ x.parent = .center ∧
            (f .center).val < (f x).val ∧ (f x).val - (f .center).val = ℓ + s + 2) := by
        intro x hx
        cases x with
        | center => exact absurd rfl hx
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf j _ => exact absurd j.isLt (by omega)
        | aRoot i =>
          have := hi_uniq i; subst this
          right; right; right; exact ⟨rfl, rfl, by dsimp [f]; omega, by dsimp [f]⟩
        | aL2Leaf i k =>
          have := hi_uniq i; subst this; have hk : k.val < ℓ := k.isLt
          right; right; left; exact ⟨k, rfl, rfl, by dsimp [f]; omega, by dsimp [f]; omega⟩
        | aL2Star i j =>
          have := hi_uniq i; subst this; have := hj_uniq j; subst this
          right; left; exact ⟨rfl, rfl, by dsimp [f]; omega, by dsimp [f]; omega⟩
        | aL3Leaf i j k =>
          have := hi_uniq i; subst this; have := hj_uniq j; subst this
          left; exact ⟨k, rfl, rfl, by dsimp [f]; omega, by dsimp [f]; omega⟩
      intro u v hadj hlt
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
        rcases hdir_e u hu with ⟨k, rfl, hp, hlt', _⟩ | ⟨rfl, hp, _, hd'⟩ |
          ⟨k, rfl, hp, _, hd'⟩ | ⟨rfl, hp, hlt', _⟩
        · rw [hp] at hlt; omega
        · right; left; rw [hp]; exact ⟨rfl, rfl, hd'⟩
        · right; right; left; rw [hp]; exact ⟨k, rfl, rfl, hd'⟩
        · rw [hp] at hlt; omega
      · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
        rcases hdir_e v hv with ⟨k, rfl, hp, _, hd'⟩ | ⟨rfl, hp, hlt', _⟩ |
          ⟨k, rfl, hp, hlt', _⟩ | ⟨rfl, hp, _, hd'⟩
        · left; rw [hp]; exact ⟨k, rfl, rfl, hd'⟩
        · rw [hp] at hlt; omega
        · rw [hp] at hlt; omega
        · right; right; right; rw [hp]; exact ⟨rfl, rfl, hd'⟩
    refine ⟨f, ⟨⟨hbij, ?_⟩, ℓ + 1, by omega, ?_⟩, rfl⟩
    · intro d hd1 hdn
      by_cases h1 : d ≤ s
      · let k : Fin ((T.branchesA[i0]).stars[j0]) := ⟨d - 1, by change d - 1 < s; omega⟩
        refine ⟨.aL2Star i0 j0, .aL3Leaf i0 j0 k,
          Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
          by dsimp [f, k]; omega, by dsimp [f, k]; omega, ?_⟩
        intro u' v' hadj' hlt' heq'
        rcases hclass_edge u' v' hadj' hlt' with ⟨k', rfl, rfl, hd'⟩ | ⟨_, _, hd'⟩ | ⟨k', _, _, hd'⟩ | ⟨_, _, hd'⟩
        · exact ⟨rfl, congrArg (H3Vertex.aL3Leaf i0 j0) (Fin.ext (by dsimp [k]; omega))⟩
        · omega
        · have hk' : k'.val < ℓ := k'.isLt; omega
        · omega
      · by_cases h2 : d = s + 1
        · refine ⟨.aL2Star i0 j0, .aRoot i0,
            Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
            by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
          intro u' v' hadj' hlt' heq'
          rcases hclass_edge u' v' hadj' hlt' with ⟨k', _, _, hd'⟩ | ⟨rfl, rfl, _⟩ | ⟨k', _, _, hd'⟩ | ⟨_, _, hd'⟩
          · have hk' : k'.val < s := k'.isLt; omega
          · exact ⟨rfl, rfl⟩
          · have hk' : k'.val < ℓ := k'.isLt; omega
          · omega
        · by_cases h3 : d ≤ ℓ + s + 1
          · let k : Fin (T.branchesA[i0]).p := ⟨ℓ + s + 1 - d, by change ℓ + s + 1 - d < ℓ; omega⟩
            refine ⟨.aL2Leaf i0 k, .aRoot i0,
              Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
              by dsimp [f, k]; omega, by dsimp [f, k]; omega, ?_⟩
            intro u' v' hadj' hlt' heq'
            rcases hclass_edge u' v' hadj' hlt' with ⟨k', _, _, hd'⟩ | ⟨_, _, hd'⟩ | ⟨k', rfl, rfl, hd'⟩ | ⟨_, _, hd'⟩
            · have hk' : k'.val < s := k'.isLt; omega
            · omega
            · have hk' : k'.val < ℓ := k'.isLt
              exact ⟨congrArg (H3Vertex.aL2Leaf i0) (Fin.ext (by dsimp [k]; omega)), rfl⟩
            · omega
          · refine ⟨.center, .aRoot i0,
              Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
              by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
            intro u' v' hadj' hlt' heq'
            rcases hclass_edge u' v' hadj' hlt' with ⟨k', _, _, hd'⟩ | ⟨_, _, hd'⟩ | ⟨k', _, _, hd'⟩ | ⟨rfl, rfl, _⟩
            · have hk' : k'.val < s := k'.isLt; omega
            · omega
            · omega
            · exact ⟨rfl, rfl⟩
    · intro u v hadj
      have hpar_lam : ∀ x : H3Vertex T, x ≠ .center →
          min (f x).val (f x.parent).val ≤ ℓ + 1 ∧ ℓ + 1 < max (f x).val (f x.parent).val := by
        intro x hx
        cases x with
        | center => exact absurd rfl hx
        | l1Leaf idx => exact absurd idx.isLt (by omega)
        | bRoot j => exact absurd j.isLt (by omega)
        | bLeaf j _ => exact absurd j.isLt (by omega)
        | aRoot _ => simp [f, H3Vertex.parent]; omega
        | aL2Leaf i k =>
          have := hi_uniq i; subst this; have hk : k.val < ℓ := k.isLt
          simp [f, H3Vertex.parent]; omega
        | aL2Star _ _ => simp [f, H3Vertex.parent]; omega
        | aL3Leaf _ _ _ => simp [f, H3Vertex.parent]; omega
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact hpar_lam u hu
      · dsimp only [RootedH3Tree.toParentTree]
        have h := hpar_lam v hv
        have ⟨hm1, hm2⟩ := min_max_symm (f v.parent).val (f v).val
        rw [hm1, hm2]; exact h

/-! ## 5. Proposition 3: Zero-Centered Contiguous Stage-1 Balance Obstruction -/

/-- A zero-hole contiguous interval Type-1 transfer walk on `BagState n`, recording the exact
    cumulative counts `wL` (left deposits into `W_L`) and `wR` (right deposits into `W_R`). -/
inductive ContiguousTransferWalk (n : Nat) : BagState n → BagState n → Nat → Nat → Prop where
  | nil (st : BagState n) : ContiguousTransferWalk n st st 0 0
  | cons {st stEnd : BagState n} (v : Fin (n + 1)) (L' R' : Nat)
      (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
      (hsum : L' + R' = st.cur.val + v.val)
      (hv_out : v.val < L' ∨ R' < v.val)
      {wL' wR' : Nat}
      (rest : ContiguousTransferWalk n (st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out) stEnd wL' wR') :
      ContiguousTransferWalk n st stEnd ((L' - st.L) + wL') ((st.R - R') + wR')

theorem ContiguousTransferWalk.append {n : Nat} {st₁ st₂ st₃ : BagState n} {wL₁ wR₁ wL₂ wR₂ : Nat}
    (w₁ : ContiguousTransferWalk n st₁ st₂ wL₁ wR₁)
    (w₂ : ContiguousTransferWalk n st₂ st₃ wL₂ wR₂) :
    ContiguousTransferWalk n st₁ st₃ (wL₁ + wL₂) (wR₁ + wR₂) := by
  induction w₁ with
  | nil _ => simpa using w₂
  | cons v L' R' hLL' hL'R' hR'R hsum hv_out _ ih =>
    rw [Nat.add_assoc, Nat.add_assoc]
    exact ContiguousTransferWalk.cons v L' R' hLL' hL'R' hR'R hsum hv_out (ih w₂)

/-- **Exact Telescoping Balance Identity** along any contiguous Type-1 transfer walk. -/
theorem ContiguousTransferWalk.telescoping {n : Nat} {st₁ st₂ : BagState n} {wL wR : Nat}
    (walk : ContiguousTransferWalk n st₁ st₂ wL wR) :
    (wL : Int) - (wR : Int) = ((st₂.L : Int) + (st₂.R : Int)) - ((st₁.L : Int) + (st₁.R : Int)) ∧
    st₂.L = st₁.L + wL ∧
    st₂.R + wR = st₁.R := by
  induction walk with
  | nil st => exact ⟨by omega, by omega, by omega⟩
  | @cons st stEnd v L' R' hLL' hL'R' hR'R hsum hv_out wL' wR' _ ih =>
    dsimp [BagState.stepRaw] at ih
    refine ⟨by omega, by omega, by omega⟩

/-- **Proposition 3 (Zero-Centered Contiguous Stage-1 Balance Obstruction)**:
    Any zero-hole contiguous interval Type-1 transfer walk starting from `K_{1, n}` (`c = 0`)
    via `BagState.initStar n x₁ p₀ q₀` (leaving `L₁ = [1, p₀] ∪ [n - q₀ + 1, n]` on `0`) and
    ending Stage 1 with the final transfer `u_last → w₁ ∈ L₂` (`u_last ∈ L₁`, `w₁ ∈ [p₀ + 1, n - q₀]`)
    satisfies:
    1. Exact balance identity `|W_L| - |W_R| = u_last + w₁ - x₁`,
    2. Sign dichotomy & non-vanishing: `|W_L| - |W_R| ≥ 1` if `u_last ∈ [n - q₀ + 1, n]`,
       `|W_L| - |W_R| ≤ -1` if `u_last ∈ [1, p₀]`, hence `|W_L| - |W_R| ≠ 0`,
    3. Parity amplification: whenever `M = |W_L| + |W_R|` is even, `||W_L| - |W_R|| ≥ 2`. -/
theorem proposition3_contiguous_stage1_balance
    {n : Nat} (x₁ : Fin (n + 1)) (p₀ q₀ : Nat)
    (hsum₀ : (1 + p₀) + (n - q₀) = x₁.val)
    (hLR₀ : 1 + p₀ ≤ n - q₀)
    (hx₁_out : x₁.val < 1 + p₀ ∨ n - q₀ < x₁.val)
    {stPrev : BagState n} {wL_pre wR_pre : Nat}
    (walkPre : ContiguousTransferWalk n
      (BagState.initStar n x₁ p₀ q₀ hsum₀ hLR₀ hx₁_out) stPrev wL_pre wR_pre)
    (w₁ : Fin (n + 1)) (L_end R_end : Nat)
    (hLL' : stPrev.L ≤ L_end) (hL'R' : L_end ≤ R_end) (hR'R : R_end ≤ stPrev.R)
    (hsumEnd : L_end + R_end = stPrev.cur.val + w₁.val)
    (hw₁_out : w₁.val < L_end ∨ R_end < w₁.val)
    (hu_L1 : (1 ≤ stPrev.cur.val ∧ stPrev.cur.val ≤ p₀) ∨
             (n - q₀ + 1 ≤ stPrev.cur.val ∧ stPrev.cur.val ≤ n))
    (hw₁_L2 : p₀ + 1 ≤ w₁.val ∧ w₁.val ≤ n - q₀) :
    let wL := wL_pre + (L_end - stPrev.L)
    let wR := wR_pre + (stPrev.R - R_end)
    (wL : Int) - (wR : Int) = (stPrev.cur.val : Int) + (w₁.val : Int) - (x₁.val : Int) ∧
    (n - q₀ + 1 ≤ stPrev.cur.val → (wL : Int) - (wR : Int) ≥ 1) ∧
    (stPrev.cur.val ≤ p₀ → (wL : Int) - (wR : Int) ≤ -1) ∧
    (wL : Int) - (wR : Int) ≠ 0 ∧
    ((wL + wR) % 2 = 0 → natDist wL wR ≥ 2) := by
  let stEnd := stPrev.stepRaw w₁ L_end R_end hLL' hL'R' hR'R hsumEnd hw₁_out
  have hwalkFull : ContiguousTransferWalk n
      (BagState.initStar n x₁ p₀ q₀ hsum₀ hLR₀ hx₁_out) stEnd
      (wL_pre + (L_end - stPrev.L)) (wR_pre + (stPrev.R - R_end)) := by
    have hlast : ContiguousTransferWalk n stPrev stEnd (L_end - stPrev.L) (stPrev.R - R_end) := by
      simpa using ContiguousTransferWalk.cons w₁ L_end R_end hLL' hL'R' hR'R hsumEnd hw₁_out
        (ContiguousTransferWalk.nil stEnd)
    exact walkPre.append hlast
  have htel := hwalkFull.telescoping.1
  have hinitL : (BagState.initStar n x₁ p₀ q₀ hsum₀ hLR₀ hx₁_out).L = 1 + p₀ := rfl
  have hinitR : (BagState.initStar n x₁ p₀ q₀ hsum₀ hLR₀ hx₁_out).R = n - q₀ := rfl
  have hendL : stEnd.L = L_end := rfl
  have hendR : stEnd.R = R_end := rfl
  rw [hinitL, hinitR, hendL, hendR] at htel
  have hbal : ((wL_pre + (L_end - stPrev.L) : Nat) : Int) -
      ((wR_pre + (stPrev.R - R_end) : Nat) : Int) =
      (stPrev.cur.val : Int) + (w₁.val : Int) - (x₁.val : Int) := by
    omega
  have hhi : n - q₀ + 1 ≤ stPrev.cur.val →
      ((wL_pre + (L_end - stPrev.L) : Nat) : Int) -
      ((wR_pre + (stPrev.R - R_end) : Nat) : Int) ≥ 1 := by
    intro h; omega
  have hlo : stPrev.cur.val ≤ p₀ →
      ((wL_pre + (L_end - stPrev.L) : Nat) : Int) -
      ((wR_pre + (stPrev.R - R_end) : Nat) : Int) ≤ -1 := by
    intro h; omega
  have hne : ((wL_pre + (L_end - stPrev.L) : Nat) : Int) -
      ((wR_pre + (stPrev.R - R_end) : Nat) : Int) ≠ 0 := by
    rcases hu_L1 with ⟨_, h1⟩ | ⟨h1, _⟩
    · have := hlo h1; omega
    · have := hhi h1; omega
  refine ⟨hbal, hhi, hlo, hne, ?_⟩
  intro hev
  unfold natDist
  split <;> omega

end GracefulDiam6
