import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Obstructions
import GracefulDiam6.Stage2
import GracefulDiam6.Theorems1
import GracefulDiam6.Automaton

namespace GracefulDiam6

/-!
# Section 4 Main Theorems (Continued): Theorem 2C (+ Corollaries 2C-1 & 2C-2)
# and Theorem 2D (+ Corollary 2D)

Every theorem in this module concludes genuine `HasZeroCenteredGraceful` or `HasGracefulLabeling`
on the faithful `RootedH3Tree` / `Diam6Tree` types from `Basic.lean`, with zero `sorry`, zero
custom axioms, and zero non-standard escape hatches.
-/

private theorem list_getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

/-- Any `Nodup` list `l₁` whose elements all lie in `l₂` satisfies `l₁.length ≤ l₂.length`. -/
private theorem list_length_le_of_nodup_sub {α : Type} :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd1, hsub => by
    rw [List.nodup_cons] at hnd1
    obtain ⟨idx, hidx, ha_eq⟩ := List.getElem_of_mem (hsub a List.mem_cons_self)
    let l₂' := l₂.take idx ++ l₂.drop (idx + 1)
    have hsp : l₂ = l₂.take idx ++ a :: l₂.drop (idx + 1) := by
      have h1 := List.take_append_drop idx l₂
      have h2 : l₂.drop idx = l₂[idx]'hidx :: l₂.drop (idx + 1) := List.drop_eq_getElem_cons hidx
      rw [h2, ha_eq] at h1; exact h1.symm
    have hlen' : l₂'.length + 1 = l₂.length := by
      dsimp [l₂']; simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hsub' : ∀ x ∈ t, x ∈ l₂' := by
      intro x hx
      have hm := hsub x (List.mem_cons_of_mem _ hx)
      rw [hsp] at hm; simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with h1 | rfl | h2
      · exact List.mem_append_left _ h1
      · exact absurd hx hnd1.1
      · exact List.mem_append_right _ h2
    have ih := list_length_le_of_nodup_sub t l₂' hnd1.2 hsub'
    simp only [List.length_cons]; omega

private theorem list_nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, list_nodup_map_on hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)⟩
    rw [List.mem_map] at hm; obtain ⟨y, hy, hfy⟩ := hm
    have hay : y = a := hinj y (List.mem_cons_of_mem _ hy) a List.mem_cons_self hfy
    exact hnd.1 (hay ▸ hy)

/-! ## 1. Universal Child Re-Rooting on `GracefulParentTree` -/

/-- Re-root a `GracefulParentTree n` at a direct child `c` of `G.root` (flipping only the single
    edge `c — G.root`). Preserves the underlying unrooted tree and its edge-difference bijection. -/
def GracefulParentTree.rerootAtChild {n : Nat} (G : GracefulParentTree n)
    (c : Fin (n + 1)) (hc_ne : c ≠ G.root) (hc_par : G.par c = G.root) :
    GracefulParentTree n where
  root := c
  par x := if x = c then c else if x = G.root then c else G.par x
  par_root := by simp
  rank x := if x = c then 0 else if x = G.root then 1 else G.rank x + 2
  rank_lt x hx := by
    by_cases hxr : x = G.root
    · subst hxr; simp [hc_ne.symm]
    · simp only [ite_eq_right hx, ite_eq_right hxr]
      by_cases hpc : G.par x = c
      · simp [hpc]
      · by_cases hpr : G.par x = G.root
        · simp [hpr, hc_ne.symm]
        · simp only [ite_eq_right hpc, ite_eq_right hpr]
          have := G.rank_lt x hxr; omega
  edge_diff_bij d hd1 hdn := by
    let ψ : Fin (n + 1) → Fin (n + 1) := fun x =>
      if x = G.root then c else if x = c then G.root else x
    have hψ_inv : ∀ x, ψ (ψ x) = x := fun x => by
      dsimp [ψ]
      by_cases h1 : x = G.root
      · subst h1; simp [hc_ne]
      · by_cases h2 : x = c
        · subst h2; simp
        · simp [h1, h2]
    have hψ_ne : ∀ x, x ≠ G.root → ψ x ≠ c := fun x hx h => by
      dsimp [ψ] at h
      by_cases h1 : x = G.root
      · exact hx h1
      · by_cases h2 : x = c
        · rw [ite_eq_right h1, ite_eq_left h2] at h; exact hc_ne h.symm
        · rw [ite_eq_right h1, ite_eq_right h2] at h; exact h2 h
    have hψ_dist : ∀ x, x ≠ G.root →
        natDist (ψ x).val (if ψ x = c then c else if ψ x = G.root then c else G.par (ψ x)).val =
        natDist x.val (G.par x).val := fun x hx => by
      have hne_c : ψ x ≠ c := hψ_ne x hx
      rw [ite_eq_right hne_c]
      by_cases hxc : x = c
      · rw [hxc]
        have hψc : ψ c = G.root := by dsimp [ψ]; simp [hc_ne]
        rw [hψc, ite_eq_left rfl, hc_par, natDist_symm]
      · have hψx : ψ x = x := by dsimp [ψ]; simp [hx, hxc]
        rw [hψx, ite_eq_right hx]
    obtain ⟨x, hx_ne, hx_dist, hx_uniq⟩ := G.edge_diff_bij d hd1 hdn
    refine ⟨ψ x, hψ_ne x hx_ne, ?_, ?_⟩
    · rw [hψ_dist x hx_ne]; exact hx_dist
    · intro y hy_ne hy_dist
      have hψy_ne : ψ y ≠ G.root := by
        intro h; have := congrArg ψ h; rw [hψ_inv] at this
        have hψr : ψ G.root = c := by dsimp [ψ]; simp
        rw [hψr] at this; exact hy_ne this
      have hψy_dist : natDist (ψ y).val (G.par (ψ y)).val = d := by
        have h := hψ_dist (ψ y) hψy_ne
        rw [hψ_inv] at h; rw [← h]; exact hy_dist
      have heq : ψ y = x := hx_uniq (ψ y) hψy_ne hψy_dist
      have := congrArg ψ heq; simpa [hψ_inv] using this

theorem GracefulParentTree.rerootAtChild_root {n : Nat} (G : GracefulParentTree n)
    (c : Fin (n + 1)) (hc_ne : c ≠ G.root) (hc_par : G.par c = G.root) :
    (G.rerootAtChild c hc_ne hc_par).root = c := rfl

theorem GracefulParentTree.rerootAtChild_par_oldRoot {n : Nat} (G : GracefulParentTree n)
    (c : Fin (n + 1)) (hc_ne : c ≠ G.root) (hc_par : G.par c = G.root) :
    (G.rerootAtChild c hc_ne hc_par).par G.root = c := by
  simp [rerootAtChild, hc_ne.symm]

theorem GracefulParentTree.rerootAtChild_par_other {n : Nat} (G : GracefulParentTree n)
    (c : Fin (n + 1)) (hc_ne : c ≠ G.root) (hc_par : G.par c = G.root)
    (x : Fin (n + 1)) (hxc : x ≠ c) (hxr : x ≠ G.root) :
    (G.rerootAtChild c hc_ne hc_par).par x = G.par x := by
  simp [rerootAtChild, hxc, hxr]

/-! ## 2. Symmetric Prefix-Split Subset Construction for Theorem 2C -/

/-- Lower representatives `1, 2, ..., ⌊(a - 1)/2⌋` of reflection pairs `{x, a - x} ⊆ [1, a - 1]`. -/
def mirrorPairs (a : Nat) : List Nat := List.range' 1 ((a - 1) / 2)

/-- Type-2 reflection pairs: both `x` and `a - x` lie in `[1, L_pre]`. -/
def mirrorType2 (a L_pre : Nat) : List Nat :=
  (mirrorPairs a).filter (fun x => decide (a - x ≤ L_pre))

/-- Type-1 reflection pairs: `x ≤ L_pre < a - x`. -/
def mirrorType1 (a L_pre : Nat) : List Nat :=
  (mirrorPairs a).filter (fun x => decide (x ≤ L_pre ∧ L_pre < a - x))

/-- Type-0 reflection pairs: `L_pre < x < a - x`. -/
def mirrorType0 (a L_pre : Nat) : List Nat :=
  (mirrorPairs a).filter (fun x => decide (L_pre < x))

/-- Expand a list `xs` of lower representatives into `xs ++ xs.map (a - ·)`. -/
def expandMirrorPairs (a : Nat) (xs : List Nat) : List Nat :=
  xs ++ xs.map (fun x => a - x)

private theorem mem_mirrorPairs {a x : Nat} :
    x ∈ mirrorPairs a ↔ 1 ≤ x ∧ x ≤ (a - 1) / 2 := by
  simp only [mirrorPairs, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

private theorem mirrorPairs_nodup (a : Nat) : (mirrorPairs a).Nodup :=
  List.nodup_range'

private theorem expandMirrorPairs_nodup {a : Nat} {xs : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ (a - 1) / 2) :
    (expandMirrorPairs a xs).Nodup := by
  dsimp [expandMirrorPairs]
  rw [List.nodup_append]
  refine ⟨hnd, ?_, ?_⟩
  · apply list_nodup_map_on hnd
    intro x hx y hy hxy
    have hx' := hsub x hx; have hy' := hsub y hy; omega
  · intro x hx y hy hxy
    subst hxy
    rw [List.mem_map] at hy; obtain ⟨z, hz, hzx⟩ := hy
    have hx' := hsub x hx; have hz' := hsub z hz; omega

private theorem expandMirrorPairs_sym {a : Nat} {xs : List Nat}
    (hsub : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ (a - 1) / 2) :
    ∀ y ∈ expandMirrorPairs a xs, 1 ≤ y ∧ y ≤ a - 1 ∧ a - y ∈ expandMirrorPairs a xs := by
  intro y hy
  simp only [expandMirrorPairs, List.mem_append, List.mem_map] at hy ⊢
  rcases hy with hy | ⟨z, hz, rfl⟩
  · have h := hsub y hy
    exact ⟨by omega, by omega, Or.inr ⟨y, hy, rfl⟩⟩
  · have h := hsub z hz
    refine ⟨by omega, by omega, Or.inl ?_⟩
    have : a - (a - z) = z := by omega
    rw [this]; exact hz

private theorem expandMirrorPairs_disj_mid {a : Nat} {xs : List Nat}
    (ha_ev : a % 2 = 0) (hsub : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ (a - 1) / 2) :
    a / 2 ∉ expandMirrorPairs a xs := by
  intro hm
  simp only [expandMirrorPairs, List.mem_append, List.mem_map] at hm
  rcases hm with h | ⟨z, hz, hza⟩
  · have := hsub _ h; omega
  · have := hsub z hz; omega

private theorem expandMirrorPairs_disj {a : Nat} {xs ys : List Nat}
    (hx : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ (a - 1) / 2) (hy : ∀ y ∈ ys, 1 ≤ y ∧ y ≤ (a - 1) / 2)
    (hdisj : ∀ z, z ∈ xs → z ∉ ys) :
    ∀ u ∈ expandMirrorPairs a xs, ∀ v ∈ expandMirrorPairs a ys, u ≠ v := by
  intro u hu v hv huv; subst huv
  simp only [expandMirrorPairs, List.mem_append, List.mem_map] at hu hv
  rcases hu with h1 | ⟨z1, hz1, rfl⟩ <;> rcases hv with h2 | ⟨z2, hz2, hEq⟩
  · exact hdisj u h1 h2
  · have := hx u h1; have := hy z2 hz2; omega
  · have := hx z1 hz1; have := hy _ h2; omega
  · have := hx z1 hz1; have := hy z2 hz2
    have : z1 = z2 := by omega
    subst this; exact hdisj z1 hz1 hz2

/-- Construct an explicit symmetric subset `S ⊆ [1, a - 1]` with `a - S = S`, `|S| = m2`,
    and `|S ∩ [1, L_pre]| = o2` whenever Theorem 2C's hypotheses (1)–(2) hold. -/
theorem exists_mirror_split_subset (a m2 o2 L_pre : Nat)
    (ha_ge2 : 2 ≤ a)
    (h1 : m2 % 2 = 0 ∨ a % 2 = 0)
    (hmid_le : (if m2 % 2 = 1 ∧ a / 2 ≤ L_pre then 1 else 0) ≤ o2)
    (h2 :
      let rem := m2 / 2
      let need := o2 - (if m2 % 2 = 1 ∧ a / 2 ≤ L_pre then 1 else 0)
      let n2 := (mirrorType2 a L_pre).length
      let n1 := (mirrorType1 a L_pre).length
      let n0 := (mirrorType0 a L_pre).length
      let c2 := max ((need - n1 + 1) / 2) (need - rem)
      c2 ≤ n2 ∧ 2 * c2 ≤ need ∧ rem + c2 ≤ n0 + need) :
    ∃ S : List Nat,
      S.Nodup ∧ S.length = m2 ∧
      (∀ y ∈ S, 1 ≤ y ∧ y ≤ a - 1 ∧ a - y ∈ S) ∧
      (S.filter (fun y => decide (y ≤ L_pre))).length = o2 := by
  let rem := m2 / 2
  let midIn := if m2 % 2 = 1 ∧ a / 2 ≤ L_pre then 1 else 0
  let need := o2 - midIn
  let T2 := mirrorType2 a L_pre; let T1 := mirrorType1 a L_pre; let T0 := mirrorType0 a L_pre
  let c2 := max ((need - T1.length + 1) / 2) (need - rem)
  let c1 := need - 2 * c2
  let c0 := rem + c2 - need
  have hc2_n2 : c2 ≤ T2.length := h2.1
  have hc2_half : 2 * c2 ≤ need := h2.2.1
  have hc2_n0 : rem + c2 ≤ T0.length + need := h2.2.2
  have hc2_ge1 : (need - T1.length + 1) / 2 ≤ c2 := Nat.le_max_left _ _
  have hc2_ge2 : need - rem ≤ c2 := Nat.le_max_right _ _
  have hc1_n1 : c1 ≤ T1.length := by dsimp [c1]; omega
  have hc0_n0 : c0 ≤ T0.length := by dsimp [c0]; omega
  have hcsum : c2 + c1 + c0 = rem := by dsimp [c1, c0]; omega
  have hneed_eq : 2 * c2 + c1 = need := by dsimp [c1]; omega
  let X2 := T2.take c2; let X1 := T1.take c1; let X0 := T0.take c0
  have hX2_len : X2.length = c2 := by dsimp [X2]; rw [List.length_take]; omega
  have hX1_len : X1.length = c1 := by dsimp [X1]; rw [List.length_take]; omega
  have hX0_len : X0.length = c0 := by dsimp [X0]; rw [List.length_take]; omega
  have hX2_nd : X2.Nodup := ((mirrorPairs_nodup a).filter _).sublist (List.take_sublist _ _)
  have hX1_nd : X1.Nodup := ((mirrorPairs_nodup a).filter _).sublist (List.take_sublist _ _)
  have hX0_nd : X0.Nodup := ((mirrorPairs_nodup a).filter _).sublist (List.take_sublist _ _)
  have hX2_mem : ∀ x ∈ X2, (1 ≤ x ∧ x ≤ (a - 1) / 2) ∧ a - x ≤ L_pre := fun x hx => by
    have h := List.mem_filter.mp (List.mem_of_mem_take hx)
    exact ⟨mem_mirrorPairs.mp h.1, of_decide_eq_true h.2⟩
  have hX1_mem : ∀ x ∈ X1, (1 ≤ x ∧ x ≤ (a - 1) / 2) ∧ x ≤ L_pre ∧ L_pre < a - x := fun x hx => by
    have h := List.mem_filter.mp (List.mem_of_mem_take hx)
    exact ⟨mem_mirrorPairs.mp h.1, of_decide_eq_true h.2⟩
  have hX0_mem : ∀ x ∈ X0, (1 ≤ x ∧ x ≤ (a - 1) / 2) ∧ L_pre < x := fun x hx => by
    have h := List.mem_filter.mp (List.mem_of_mem_take hx)
    exact ⟨mem_mirrorPairs.mp h.1, of_decide_eq_true h.2⟩
  let E2 := expandMirrorPairs a X2
  let E1 := expandMirrorPairs a X1
  let E0 := expandMirrorPairs a X0
  let Smid : List Nat := if m2 % 2 = 1 then [a / 2] else []
  let S := Smid ++ E2 ++ E1 ++ E0
  have hE2_nd : E2.Nodup := expandMirrorPairs_nodup hX2_nd (fun x hx => (hX2_mem x hx).1)
  have hE1_nd : E1.Nodup := expandMirrorPairs_nodup hX1_nd (fun x hx => (hX1_mem x hx).1)
  have hE0_nd : E0.Nodup := expandMirrorPairs_nodup hX0_nd (fun x hx => (hX0_mem x hx).1)
  have hD21 := expandMirrorPairs_disj (fun x hx => (hX2_mem x hx).1) (fun x hx => (hX1_mem x hx).1)
    (fun z h2 h1 => by have := (hX2_mem z h2).2; have := (hX1_mem z h1).2; omega)
  have hD20 := expandMirrorPairs_disj (fun x hx => (hX2_mem x hx).1) (fun x hx => (hX0_mem x hx).1)
    (fun z h2 h0 => by have := (hX2_mem z h2).1; have := (hX2_mem z h2).2; have := (hX0_mem z h0).2; omega)
  have hD10 := expandMirrorPairs_disj (fun x hx => (hX1_mem x hx).1) (fun x hx => (hX0_mem x hx).1)
    (fun z h1 h0 => by have := (hX1_mem z h1).2; have := (hX0_mem z h0).2; omega)
  have hSmid_nd : Smid.Nodup := by dsimp [Smid]; split <;> simp
  have hSmid_mem : ∀ y ∈ Smid, m2 % 2 = 1 ∧ y = a / 2 := fun y hy => by
    dsimp [Smid] at hy; split at hy
    · rename_i hm; simp at hy; exact ⟨hm, hy⟩
    · simp at hy
  have hS_nd : S.Nodup := by
    dsimp [S]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hSmid_nd, hE2_nd, fun u hu v hv huv => by
        subst huv; have hm := hSmid_mem u hu
        exact expandMirrorPairs_disj_mid (h1.resolve_left (by omega)) (fun x hx => (hX2_mem x hx).1) (hm.2 ▸ hv)⟩,
      hE1_nd, fun u hu v hv huv => by
        subst huv; rw [List.mem_append] at hu
        rcases hu with h | h
        · have hm := hSmid_mem u h
          exact expandMirrorPairs_disj_mid (h1.resolve_left (by omega)) (fun x hx => (hX1_mem x hx).1) (hm.2 ▸ hv)
        · exact hD21 u h u hv rfl⟩,
      hE0_nd, fun u hu v hv huv => by
        subst huv; rw [List.mem_append, List.mem_append] at hu
        rcases hu with (h | h) | h
        · have hm := hSmid_mem u h
          exact expandMirrorPairs_disj_mid (h1.resolve_left (by omega)) (fun x hx => (hX0_mem x hx).1) (hm.2 ▸ hv)
        · exact hD20 u h u hv rfl
        · exact hD10 u h u hv rfl⟩
  have hS_len : S.length = m2 := by
    have hsm : Smid.length = m2 % 2 := by dsimp [Smid]; split <;> simp <;> omega
    simp only [S, E2, E1, E0, expandMirrorPairs, List.length_append, List.length_map, hsm, hX2_len, hX1_len, hX0_len]
    dsimp [rem] at hcsum; omega
  have hS_sym : ∀ y ∈ S, 1 ≤ y ∧ y ≤ a - 1 ∧ a - y ∈ S := by
    intro y hy
    simp only [S, List.mem_append] at hy ⊢
    rcases hy with ((h | h) | h) | h
    · obtain ⟨hm1, rfl⟩ := hSmid_mem y h
      have ha_ev : a % 2 = 0 := h1.resolve_left (by omega)
      have hhalf : a - a / 2 = a / 2 := by omega
      exact ⟨by omega, by omega, Or.inl (Or.inl (Or.inl (by rw [hhalf]; exact h)))⟩
    · have p := expandMirrorPairs_sym (fun x hx => (hX2_mem x hx).1) y h
      exact ⟨p.1, p.2.1, Or.inl (Or.inl (Or.inr p.2.2))⟩
    · have p := expandMirrorPairs_sym (fun x hx => (hX1_mem x hx).1) y h
      exact ⟨p.1, p.2.1, Or.inl (Or.inr p.2.2)⟩
    · have p := expandMirrorPairs_sym (fun x hx => (hX0_mem x hx).1) y h
      exact ⟨p.1, p.2.1, Or.inr p.2.2⟩
  have hE2_cnt : (E2.filter (fun y => decide (y ≤ L_pre))).length = 2 * c2 := by
    have hall : E2.filter (fun y => decide (y ≤ L_pre)) = E2 :=
      List.filter_eq_self.mpr (fun y hy => by
        simp only [E2, expandMirrorPairs, List.mem_append, List.mem_map] at hy
        rcases hy with h | ⟨z, hz, rfl⟩
        · have p := hX2_mem y h; exact decide_eq_true (by omega)
        · have p := hX2_mem z hz; exact decide_eq_true p.2)
    rw [hall]; simp [E2, expandMirrorPairs, hX2_len]; omega
  have hE1_cnt : (E1.filter (fun y => decide (y ≤ L_pre))).length = c1 := by
    dsimp [E1, expandMirrorPairs]; rw [List.filter_append, List.length_append]
    have hL : X1.filter (fun y => decide (y ≤ L_pre)) = X1 :=
      List.filter_eq_self.mpr (fun y hy => decide_eq_true (hX1_mem y hy).2.1)
    have hR : (X1.map (fun x => a - x)).filter (fun y => decide (y ≤ L_pre)) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy
      rw [List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy
      have := (hX1_mem z hz).2.2; simp; omega
    rw [hL, hR, hX1_len]; simp
  have hE0_cnt : (E0.filter (fun y => decide (y ≤ L_pre))).length = 0 := by
    have hnil : E0.filter (fun y => decide (y ≤ L_pre)) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy
      simp only [E0, expandMirrorPairs, List.mem_append, List.mem_map] at hy
      rcases hy with h | ⟨z, hz, rfl⟩
      · have := (hX0_mem y h).2; simp; omega
      · have p := hX0_mem z hz; simp; omega
    rw [hnil]; rfl
  have hSmid_cnt : (Smid.filter (fun y => decide (y ≤ L_pre))).length = midIn := by
    dsimp [Smid, midIn]
    by_cases h1 : m2 % 2 = 1 <;> by_cases h2 : a / 2 ≤ L_pre <;> simp [h1, h2]
  have hS_cnt : (S.filter (fun y => decide (y ≤ L_pre))).length = o2 := by
    simp only [S, List.filter_append, List.length_append, hSmid_cnt, hE2_cnt, hE1_cnt, hE0_cnt]
    dsimp [need, midIn] at hneed_eq hmid_le ⊢; omega
  exact ⟨S, hS_nd, hS_len, hS_sym, hS_cnt⟩

/-! ## 3. Theorem 2C (Mixed-Parity Mirror-Split Theorem for `deg(c) = 2`) -/

/-- Number of odd star sizes in a `BranchA`. -/
def BranchA.numOddStars (b : BranchA) : Nat :=
  (b.stars.filter (fun s => !(s % 2 == 0))).length

/-- Core `r = 0`, odd-first-sorted Theorem 2C builder. -/
private theorem theorem2C_core (T0 : RootedH3Tree) (A1 A2 : BranchA)
    (hA_eq : T0.branchesA = [A1, A2]) (hk : T0.starsB = []) (hr : T0.centerLeaves = 0)
    (hp2 : A2.p = 0) (hp1 : A1.p ≤ 1) (hm_le : A2.numL2 ≤ A1.numL2)
    (hM_ev : (A1.numL2 + A2.numL2) % 2 = 0)
    (hA1_sorted : ∀ s ∈ A1.stars.take A1.numOddStars, 1 ≤ s ∧ s % 2 = 1)
    (hA1_ev : ∀ s ∈ A1.stars.drop A1.numOddStars, 2 ≤ s ∧ s % 2 = 0)
    (hA2_sorted : ∀ s ∈ A2.stars.take A2.numOddStars, 1 ≤ s ∧ s % 2 = 1)
    (hA2_ev : ∀ s ∈ A2.stars.drop A2.numOddStars, 2 ≤ s ∧ s % 2 = 0)
    (h1 : A2.numL2 % 2 = 0 ∨ ((A1.numL2 + A2.numL2) / 2 + 1) % 2 = 0)
    (hmid_le :
      let M := A1.numL2 + A2.numL2
      let a := M / 2 + 1
      let L_pre := (A1.numOddStars + A2.numOddStars + 1) / 2
      (if A2.numL2 % 2 = 1 ∧ a / 2 ≤ L_pre then 1 else 0) ≤ A2.numOddStars)
    (h2 :
      let M := A1.numL2 + A2.numL2
      let a := M / 2 + 1
      let L_pre := (A1.numOddStars + A2.numOddStars + 1) / 2
      let rem := A2.numL2 / 2
      let need := A2.numOddStars - (if A2.numL2 % 2 = 1 ∧ a / 2 ≤ L_pre then 1 else 0)
      let n2 := (mirrorType2 a L_pre).length
      let n1 := (mirrorType1 a L_pre).length
      let n0 := (mirrorType0 a L_pre).length
      let c2 := max ((need - n1 + 1) / 2) (need - rem)
      c2 ≤ n2 ∧ 2 * c2 ≤ need ∧ rem + c2 ≤ n0 + need) :
    HasZeroCenteredGraceful T0.numEdges T0.toGraph .center := by
  let M := A1.numL2 + A2.numL2
  let a := M / 2 + 1
  let o1 := A1.numOddStars; let o2 := A2.numOddStars; let O_tot := o1 + o2
  let L_pre := (O_tot + 1) / 2
  have hm1_eq : A1.numL2 = A1.p + A1.stars.length := rfl
  have hm2_eq : A2.numL2 = A2.stars.length := by unfold BranchA.numL2; omega
  have hA1_pos : 1 ≤ A1.stars.length := list_length_pos_of_ne_nil A1.stars_ne
  have hA2_pos : 1 ≤ A2.stars.length := list_length_pos_of_ne_nil A2.stars_ne
  have ho1_le : o1 ≤ A1.stars.length := List.length_filter_le _ _
  have ho2_le : o2 ≤ A2.stars.length := List.length_filter_le _ _
  have hM_ge2 : 2 ≤ M := by dsimp [M]; omega
  have ha_ge2 : 2 ≤ a := by dsimp [a]; omega
  have hS1_pos : 1 ≤ A1.stars.sum := by
    have := list_sum_ge_mul 1 A1.stars (fun s hs => A1.stars_pos s hs); omega
  have hS2_pos : 1 ≤ A2.stars.sum := by
    have := list_sum_ge_mul 1 A2.stars (fun s hs => A2.stars_pos s hs); omega
  have hn_eq : T0.numEdges = 2 + M + A1.stars.sum + A2.stars.sum := by
    unfold RootedH3Tree.numEdges; rw [hA_eq, hk, hr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold BranchA.numEdges BranchA.numL3; dsimp [M]; omega
  -- Step 1: Symmetric subset S ⊆ [1, a - 1]
  obtain ⟨S_list, hS_nd, hS_len, hS_sym, hS_cnt⟩ :=
    exists_mirror_split_subset a A2.numL2 o2 L_pre ha_ge2 h1 hmid_le h2
  -- Step 2: Three Lemma 1 transfers starting from K_{1, n} rooted at 0 (= a_1)
  let v0 : Fin (T0.numEdges + 1) := ⟨0, by omega⟩
  let v1 : Fin (T0.numEdges + 1) := ⟨1, by omega⟩
  let vA : Fin (T0.numEdges + 1) := ⟨a, by dsimp [a]; omega⟩
  let vN : Fin (T0.numEdges + 1) := ⟨T0.numEdges, by omega⟩
  let G0 := GracefulParentTree.star T0.numEdges
  -- Transfer 1: 0 → n on [a, n - a]
  let S1 : Fin (T0.numEdges + 1) → Prop := fun x => a ≤ x.val ∧ x.val ≤ T0.numEdges - a
  have hleaf1 : ∀ x, S1 x → x ≠ G0.root ∧ G0.par x = v0 ∧ (∀ y, y ≠ G0.root → G0.par y ≠ x) := by
    intro x ⟨h1, h2⟩
    refine ⟨fun h => by have := congrArg Fin.val h; dsimp [G0, GracefulParentTree.star] at this; omega,
            rfl, fun y _ hpy => by have := congrArg Fin.val hpy; dsimp [G0, GracefulParentTree.star] at this; omega⟩
  let G1 := G0.type1Transfer v0 vN S1 hleaf1
    (fun ⟨_, h2⟩ => by dsimp [vN] at h2; omega)
    (fun x ⟨h1, h2⟩ => ⟨⟨T0.numEdges - x.val, by omega⟩, by dsimp [v0, vN]; omega, by dsimp [S1]; omega⟩)
  -- Transfer 2: 0 → a on S_list ⊆ [1, a - 1]
  let S2 : Fin (T0.numEdges + 1) → Prop := fun x => x.val ∈ S_list
  have hleaf2 : ∀ x, S2 x → x ≠ G1.root ∧ G1.par x = v0 ∧ (∀ y, y ≠ G1.root → G1.par y ≠ x) := by
    intro x hx
    have hxb := hS_sym x.val hx
    have hnot1 : ¬ S1 x := fun ⟨h1, _⟩ => by omega
    refine ⟨fun h => by have := congrArg Fin.val h; dsimp [G1, G0, GracefulParentTree.type1Transfer, GracefulParentTree.star] at this; omega,
      by rw [GracefulParentTree.type1Transfer_par, ite_eq_right hnot1]; rfl,
      fun y _ hpy => by
        rw [GracefulParentTree.type1Transfer_par] at hpy
        by_cases hy1 : S1 y
        · rw [ite_eq_left hy1] at hpy; have := congrArg Fin.val hpy; dsimp [vN] at this; omega
        · rw [ite_eq_right hy1] at hpy; have := congrArg Fin.val hpy; dsimp [G0, GracefulParentTree.star] at this; omega⟩
  let G2 := G1.type1Transfer v0 vA S2 hleaf2
    (fun h => by have := (hS_sym a h).2.1; omega)
    (fun x hx => by
      have p := hS_sym x.val hx
      exact ⟨⟨a - x.val, by dsimp [a]; omega⟩, by dsimp [v0, vA]; omega, p.2.2⟩)
  -- Transfer 3: n → 1 on [a + 1, n - a]
  let S3 : Fin (T0.numEdges + 1) → Prop := fun x => a + 1 ≤ x.val ∧ x.val ≤ T0.numEdges - a
  have hleaf3 : ∀ x, S3 x → x ≠ G2.root ∧ G2.par x = vN ∧ (∀ y, y ≠ G2.root → G2.par y ≠ x) := by
    intro x ⟨h1, h2⟩
    have hnot2 : ¬ S2 x := fun h => by have := (hS_sym x.val h).2.1; omega
    have h1x : S1 x := ⟨by omega, h2⟩
    have hp1 := G0.type1Transfer_remains_leaf v0 vN S1 hleaf1
      (fun ⟨_, h2'⟩ => by dsimp [vN] at h2'; omega)
      (fun z ⟨hz1, hz2⟩ => ⟨⟨T0.numEdges - z.val, by omega⟩, by dsimp [v0, vN]; omega, by dsimp [S1]; omega⟩) x h1x
    refine ⟨hp1.1, by rw [GracefulParentTree.type1Transfer_par, ite_eq_right hnot2]; exact hp1.2.1,
      fun y hy hpy => by
        rw [GracefulParentTree.type1Transfer_par] at hpy
        by_cases hy2 : S2 y
        · rw [ite_eq_left hy2] at hpy; have := congrArg Fin.val hpy; dsimp [vA] at this; omega
        · rw [ite_eq_right hy2] at hpy; exact hp1.2.2 y hy hpy⟩
  let G3 := G2.type1Transfer vN v1 S3 hleaf3
    (fun ⟨h1, _⟩ => by dsimp [v1] at h1; omega)
    (fun x ⟨h1, h2⟩ => ⟨⟨T0.numEdges + 1 - x.val, by omega⟩, by dsimp [vN, v1]; omega, by dsimp [S3]; omega⟩)
  -- Wrap G3 into BagState st3 (cur = 1, L = a + 1, R = n - a)
  let st3 : BagState T0.numEdges :=
    { tree := G3, cur := v1, L := a + 1, R := T0.numEdges - a,
      hLR := by dsimp [a]; omega,
      hRn := by omega,
      hcur_out := Or.inl (by dsimp [v1]; omega),
      hbag_leaf := fun x h1 h2 =>
        G2.type1Transfer_remains_leaf vN v1 S3 hleaf3
          (fun ⟨h1', _⟩ => by dsimp [v1] at h1'; omega)
          (fun z ⟨hz1, hz2⟩ => ⟨⟨T0.numEdges + 1 - z.val, by omega⟩, by dsimp [vN, v1]; omega, by dsimp [S3]; omega⟩)
          x ⟨h1, h2⟩ }
  -- Record key parent pointers of G3 outside [a + 1, n - a]
  have hG3_root : G3.root = v0 := rfl
  have hG3_parN : G3.par vN = v0 := by
    have h3 : ¬ S3 vN := fun ⟨_, h⟩ => by dsimp [vN] at h; omega
    have h2 : ¬ S2 vN := fun h => by have := (hS_sym T0.numEdges h).2.1; dsimp [a] at *; omega
    have h1 : ¬ S1 vN := fun ⟨_, h⟩ => by dsimp [vN] at h; omega
    dsimp [G3, G2, G1]
    rw [GracefulParentTree.type1Transfer_par, ite_eq_right h3,
        GracefulParentTree.type1Transfer_par, ite_eq_right h2,
        GracefulParentTree.type1Transfer_par, ite_eq_right h1]; rfl
  have hG3_parA : G3.par vA = vN := by
    have h3 : ¬ S3 vA := fun ⟨h, _⟩ => by dsimp [vA] at h; omega
    have h2 : ¬ S2 vA := fun h => by have := (hS_sym a h).2.1; omega
    have h1 : S1 vA := ⟨Nat.le_refl _, by dsimp [vA, a]; omega⟩
    dsimp [G3, G2, G1]
    rw [GracefulParentTree.type1Transfer_par, ite_eq_right h3,
        GracefulParentTree.type1Transfer_par, ite_eq_right h2,
        GracefulParentTree.type1Transfer_par, ite_eq_left h1]
  have hG3_parW : ∀ x : Fin (T0.numEdges + 1),
      ((1 ≤ x.val ∧ x.val < a) ∨ (T0.numEdges - a + 1 ≤ x.val ∧ x.val ≤ T0.numEdges - 1)) →
      G3.par x = if x.val ∈ S_list then vA else v0 := fun x hx => by
    have h3 : ¬ S3 x := fun ⟨h1, h2⟩ => by rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h1 : ¬ S1 x := fun ⟨h1', h2'⟩ => by rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    dsimp [G3, G2, G1]
    rw [GracefulParentTree.type1Transfer_par, ite_eq_right h3, GracefulParentTree.type1Transfer_par]
    by_cases h2 : S2 x
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, GracefulParentTree.type1Transfer_par, ite_eq_right h1]; rfl
  -- Step 3: Canonical alternating chain C_act = altChainL n 1 (n - 1) (M - A1.p)
  let lenAct := M - A1.p
  have hlenAct_eq : lenAct = A1.stars.length + A2.stars.length := by dsimp [lenAct, M]; omega
  let C_act := altChainL T0.numEdges 1 (T0.numEdges - 1) lenAct (by dsimp [lenAct, M]; omega) (by omega)
  have hC_nd : C_act.Nodup :=
    altChainL_nodup T0.numEdges lenAct 1 (T0.numEdges - 1) _ _ (by dsimp [lenAct, M]; omega) (by dsimp [lenAct, M]; omega)
  have hC_mem_iff : ∀ w : Fin (T0.numEdges + 1), w ∈ C_act ↔
      (1 ≤ w.val ∧ w.val < 1 + (lenAct + 1) / 2) ∨
      (T0.numEdges - lenAct / 2 ≤ w.val ∧ w.val ≤ T0.numEdges - 1) := fun w => by
    have h := mem_altChainL_iff T0.numEdges 1 (T0.numEdges - 1) lenAct (by dsimp [lenAct, M]; omega) (by omega)
      (by dsimp [lenAct, M]; omega) (by dsimp [lenAct, M]; omega) w
    rw [h]; constructor <;> (intro hp; rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩; left; omega; right; omega)
  have hC_in_W : ∀ w ∈ C_act,
      (1 ≤ w.val ∧ w.val < a) ∨ (T0.numEdges - a + 1 ≤ w.val ∧ w.val ≤ T0.numEdges - 1) := fun w hw => by
    rw [hC_mem_iff] at hw; dsimp [lenAct, a] at hw ⊢; omega
  -- Split C_act into A2's children (in S_list) and A1's children (outside S_list)
  let isA2 : Fin (T0.numEdges + 1) → Bool := fun w => decide (w.val ∈ S_list)
  let kidsA2 := C_act.filter isA2
  let kidsA1 := C_act.filter (fun w => !isA2 w)
  -- Show kidsA2 is a permutation of S_list.map Fin
  let S_fin : List (Fin (T0.numEdges + 1)) := S_list.map (fun y => ⟨y % (T0.numEdges + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  have hS_fin_mem : ∀ w : Fin (T0.numEdges + 1), w ∈ S_fin ↔ w.val ∈ S_list := fun w => by
    dsimp [S_fin]; rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, hwy⟩
      have hyb := hS_sym y hy
      have hmod : y % (T0.numEdges + 1) = y := Nat.mod_eq_of_lt (by dsimp [a] at *; omega)
      have hv : y = w.val := by have := congrArg Fin.val hwy; dsimp at this; omega
      rw [← hv]; exact hy
    · intro hw; have hwb := hS_sym w.val hw
      refine ⟨w.val, hw, Fin.ext ?_⟩; dsimp; exact Nat.mod_eq_of_lt (by omega)
  have hS_fin_nd : S_fin.Nodup := by
    dsimp [S_fin]; apply list_nodup_map_on hS_nd
    intro x hx y hy hxy
    have hxb := hS_sym x hx; have hyb := hS_sym y hy
    have hv := congrArg Fin.val hxy; dsimp at hv
    rw [Nat.mod_eq_of_lt (by dsimp [a] at *; omega), Nat.mod_eq_of_lt (by dsimp [a] at *; omega)] at hv
    exact hv
  have hkidsA2_iff : ∀ w : Fin (T0.numEdges + 1), w ∈ kidsA2 ↔ w ∈ S_fin := fun w => by
    rw [hS_fin_mem]; dsimp [kidsA2]; rw [List.mem_filter]
    constructor
    · intro ⟨_, h⟩; exact of_decide_eq_true h
    · intro hw; have hwb := hS_sym w.val hw
      exact ⟨(hC_mem_iff w).mpr (Or.inl (by dsimp [lenAct, a] at *; omega)), decide_eq_true hw⟩
  have hkidsA2_len : kidsA2.length = A2.stars.length := by
    have h1 := list_length_le_of_nodup_sub kidsA2 S_fin (hC_nd.filter _) (fun w hw => (hkidsA2_iff w).mp hw)
    have h2 := list_length_le_of_nodup_sub S_fin kidsA2 hS_fin_nd (fun w hw => (hkidsA2_iff w).mpr hw)
    have hSf_len : S_fin.length = A2.stars.length := by dsimp [S_fin]; rw [List.length_map, hS_len, hm2_eq]
    omega
  have hkidsA1_len : kidsA1.length = A1.stars.length := by
    have h := listFilterPartition_length C_act isA2
    dsimp [listFilterPartition] at h; rw [List.length_append, altChainL_length] at h
    change kidsA2.length + kidsA1.length = lenAct at h; omega
  -- Exact prefix split at O_tot = o1 + o2
  have hC_take_eq : C_act.take O_tot =
      altChainL T0.numEdges 1 (T0.numEdges - 1) O_tot (by dsimp [O_tot, M]; omega) (by omega) :=
    altChainL_take T0.numEdges O_tot lenAct 1 (T0.numEdges - 1) (by dsimp [lenAct, O_tot, M]; omega)
      (by dsimp [lenAct, M]; omega) (by omega)
  have hpre_iff : ∀ w : Fin (T0.numEdges + 1), w ∈ C_act.take O_tot ↔
      (1 ≤ w.val ∧ w.val ≤ L_pre) ∨ (T0.numEdges - O_tot / 2 ≤ w.val ∧ w.val ≤ T0.numEdges - 1) := fun w => by
    rw [hC_take_eq, mem_altChainL_iff T0.numEdges 1 (T0.numEdges - 1) O_tot (by dsimp [O_tot, M]; omega) (by omega)
      (by dsimp [O_tot, M]; omega) (by dsimp [O_tot, M]; omega)]
    dsimp [L_pre]; constructor <;> (intro hp; rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩; left; omega; right; omega)
  have hpreA2_len : ((C_act.take O_tot).filter isA2).length = o2 := by
    let P_fin := S_fin.filter (fun w => decide (w.val ≤ L_pre))
    have hP_len : P_fin.length = o2 := by
      dsimp [P_fin, S_fin]; rw [List.filter_map, List.length_map, ← hS_cnt]
      congr 1; apply List.filter_congr; intro y hy
      have hyb := hS_sym y hy
      have hmod : y % (T0.numEdges + 1) = y := Nat.mod_eq_of_lt (by dsimp [a] at *; omega)
      simp [hmod]
    have hiff : ∀ w, w ∈ (C_act.take O_tot).filter isA2 ↔ w ∈ P_fin := fun w => by
      simp only [P_fin, List.mem_filter, hpre_iff, hS_fin_mem, isA2, decide_eq_true_eq]
      constructor
      · rintro ⟨h1 | h1, hS⟩
        · exact ⟨hS, h1.2⟩
        · have hwb := hS_sym w.val hS; dsimp [O_tot, a, M] at *; omega
      · rintro ⟨hS, hL⟩
        have hwb := hS_sym w.val hS; exact ⟨Or.inl ⟨hwb.1, hL⟩, hS⟩
    have h1 := list_length_le_of_nodup_sub ((C_act.take O_tot).filter isA2) P_fin ((hC_nd.sublist (List.take_sublist _ _)).filter _) (fun w hw => (hiff w).mp hw)
    have h2 := list_length_le_of_nodup_sub P_fin ((C_act.take O_tot).filter isA2) (hS_fin_nd.filter _) (fun w hw => (hiff w).mpr hw)
    omega
  have hpreA1_len : ((C_act.take O_tot).filter (fun w => !isA2 w)).length = o1 := by
    have h := listFilterPartition_length (C_act.take O_tot) isA2
    dsimp [listFilterPartition] at h; rw [List.length_append, List.length_take, altChainL_length] at h
    have hmin : min O_tot lenAct = O_tot := Nat.min_eq_left (by dsimp [O_tot, lenAct, M]; omega)
    rw [hmin] at h; omega
  have hkidsA2_sp : kidsA2 = (C_act.take O_tot).filter isA2 ++ (C_act.drop O_tot).filter isA2 := by
    dsimp [kidsA2]; rw [← List.filter_append, List.take_append_drop]
  have hkidsA1_sp : kidsA1 = (C_act.take O_tot).filter (fun w => !isA2 w) ++ (C_act.drop O_tot).filter (fun w => !isA2 w) := by
    dsimp [kidsA1]; rw [← List.filter_append, List.take_append_drop]
  -- Define sFun on kidsA1 ++ kidsA2
  let sFun : Fin (T0.numEdges + 1) → Nat := listLookup (kidsA1 ++ kidsA2) (A1.stars ++ A2.stars)
  have h12_nd : (kidsA1 ++ kidsA2).Nodup := by
    rw [List.nodup_append]; refine ⟨hC_nd.filter _, hC_nd.filter _, fun u hu v hv huv => ?_⟩
    subst huv; rw [List.mem_filter] at hu hv; simp [hv.2] at hu
  have h12_len : (kidsA1 ++ kidsA2).length = (A1.stars ++ A2.stars).length := by
    simp only [List.length_append, hkidsA1_len, hkidsA2_len]
  have h12_perm := list_perm_props_of_sub_eq_len C_act (kidsA1 ++ kidsA2) hC_nd h12_nd
    (by rw [altChainL_length, List.length_append, hkidsA1_len, hkidsA2_len, hlenAct_eq])
    (fun w hw => by
      rw [List.mem_append]; by_cases ha2 : isA2 w = true
      · exact Or.inr (List.mem_filter.mpr ⟨hw, ha2⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨hw, by simp [ha2]⟩))
  have hs_sum : (C_act.map sFun).sum = st3.R - st3.L + 1 := by
    rw [h12_perm.2 sFun, listLookup_map_eq _ _ h12_nd h12_len, List.sum_append]
    dsimp [st3, a]; omega
  -- Verify sFun is odd on C_act.take O_tot and even on C_act.drop O_tot!
  have hs_odd : ∀ w ∈ C_act.take O_tot, 1 ≤ sFun w ∧ sFun w % 2 = 1 := by
    intro w hw
    by_cases ha2 : isA2 w = true
    · have hw2 : w ∈ (C_act.take O_tot).filter isA2 := List.mem_filter.mpr ⟨hw, ha2⟩
      have hw_not1 : w ∉ kidsA1 := fun hm => by rw [List.mem_filter] at hm; simp [ha2] at hm
      have hlook : sFun w = listLookup kidsA2 A2.stars w :=
        listLookup_append_right kidsA1 kidsA2 A1.stars A2.stars hkidsA1_len w hw_not1
      rw [hlook]; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw2
      have hj2 : j < kidsA2.length := by rw [hkidsA2_sp, List.length_append]; omega
      have hget : kidsA2[j]'hj2 = ((C_act.take O_tot).filter isA2)[j]'hj := by
        have h := list_getElem_eq_of_eq hkidsA2_sp j hj2 (by rw [← hkidsA2_sp]; exact hj2)
        rw [List.getElem_append_left hj] at h; exact h
      rw [← hget, listLookup_getElem kidsA2 A2.stars (hC_nd.filter _) hkidsA2_len j hj2]
      have hmem_tk : A2.stars[j]'(by omega) ∈ A2.stars.take o2 := by
        have hjt : j < (A2.stars.take o2).length := by rw [List.length_take]; omega
        have h := List.getElem_mem hjt; rw [List.getElem_take] at h; exact h
      exact hA2_sorted _ hmem_tk
    · have hw1 : w ∈ (C_act.take O_tot).filter (fun x => !isA2 x) := List.mem_filter.mpr ⟨hw, by simp [ha2]⟩
      have hlook : sFun w = listLookup kidsA1 A1.stars w :=
        listLookup_append_left kidsA1 kidsA2 A1.stars A2.stars hkidsA1_len w (by rw [hkidsA1_sp]; exact List.mem_append_left _ hw1)
      rw [hlook]; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw1
      have hj1 : j < kidsA1.length := by rw [hkidsA1_sp, List.length_append]; omega
      have hget : kidsA1[j]'hj1 = ((C_act.take O_tot).filter (fun x => !isA2 x))[j]'hj := by
        have h := list_getElem_eq_of_eq hkidsA1_sp j hj1 (by rw [← hkidsA1_sp]; exact hj1)
        rw [List.getElem_append_left hj] at h; exact h
      rw [← hget, listLookup_getElem kidsA1 A1.stars (hC_nd.filter _) hkidsA1_len j hj1]
      have hmem_tk : A1.stars[j]'(by omega) ∈ A1.stars.take o1 := by
        have hjt : j < (A1.stars.take o1).length := by rw [List.length_take]; omega
        have h := List.getElem_mem hjt; rw [List.getElem_take] at h; exact h
      exact hA1_sorted _ hmem_tk
  have hs_ev : ∀ w ∈ C_act.drop O_tot, 2 ≤ sFun w ∧ sFun w % 2 = 0 := by
    intro w hw
    by_cases ha2 : isA2 w = true
    · have hw2 : w ∈ (C_act.drop O_tot).filter isA2 := List.mem_filter.mpr ⟨hw, ha2⟩
      have hw_not1 : w ∉ kidsA1 := fun hm => by rw [List.mem_filter] at hm; simp [ha2] at hm
      have hlook : sFun w = listLookup kidsA2 A2.stars w :=
        listLookup_append_right kidsA1 kidsA2 A1.stars A2.stars hkidsA1_len w hw_not1
      rw [hlook]; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw2
      have hj2 : o2 + j < kidsA2.length := by rw [hkidsA2_sp, List.length_append, hpreA2_len]; omega
      have hget : kidsA2[o2 + j]'hj2 = ((C_act.drop O_tot).filter isA2)[j]'hj := by
        have h := list_getElem_eq_of_eq hkidsA2_sp (o2 + j) hj2 (by rw [← hkidsA2_sp]; exact hj2)
        rw [List.getElem_append_right (by rw [hpreA2_len]; omega)] at h
        have hsub : o2 + j - ((C_act.take O_tot).filter isA2).length = j := by rw [hpreA2_len]; omega
        simpa [hsub] using h
      rw [← hget, listLookup_getElem kidsA2 A2.stars (hC_nd.filter _) hkidsA2_len (o2 + j) hj2]
      have hmem_dr : A2.stars[o2 + j]'(by omega) ∈ A2.stars.drop o2 := by
        have h := List.getElem_drop (xs := A2.stars) (i := o2) (j := j) (h := by rw [List.length_drop]; omega)
        rw [← h]; exact List.getElem_mem _
      exact hA2_ev _ hmem_dr
    · have hw1 : w ∈ (C_act.drop O_tot).filter (fun x => !isA2 x) := List.mem_filter.mpr ⟨hw, by simp [ha2]⟩
      have hlook : sFun w = listLookup kidsA1 A1.stars w :=
        listLookup_append_left kidsA1 kidsA2 A1.stars A2.stars hkidsA1_len w (by rw [hkidsA1_sp]; exact List.mem_append_right _ hw1)
      rw [hlook]; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw1
      have hj1 : o1 + j < kidsA1.length := by rw [hkidsA1_sp, List.length_append, hpreA1_len]; omega
      have hget : kidsA1[o1 + j]'hj1 = ((C_act.drop O_tot).filter (fun x => !isA2 x))[j]'hj := by
        have h := list_getElem_eq_of_eq hkidsA1_sp (o1 + j) hj1 (by rw [← hkidsA1_sp]; exact hj1)
        rw [List.getElem_append_right (by rw [hpreA1_len]; omega)] at h
        have hsub : o1 + j - ((C_act.take O_tot).filter (fun x => !isA2 x)).length = j := by rw [hpreA1_len]; omega
        simpa [hsub] using h
      rw [← hget, listLookup_getElem kidsA1 A1.stars (hC_nd.filter _) hkidsA1_len (o1 + j) hj1]
      have hmem_dr : A1.stars[o1 + j]'(by omega) ∈ A1.stars.drop o1 := by
        have h := List.getElem_drop (xs := A1.stars) (i := o1) (j := j) (h := by rw [List.length_drop]; omega)
        rw [← h]; exact List.getElem_mem _
      exact hA1_ev _ hmem_dr
  -- Step 4: Execute Lemma 5a (Left start) from st3 on C_act!
  obtain ⟨G, hext3G, hch⟩ := stage2Left st3 1 (T0.numEdges - 1) lenAct O_tot sFun
    (by dsimp [lenAct, M]; omega) (by dsimp [O_tot, lenAct, M]; omega)
    (by dsimp [st3, lenAct, a, M]; omega) (by dsimp [st3, lenAct, a, M]; omega) (by omega)
    rfl (by dsimp [st3]; omega) hs_odd hs_ev hs_sum.symm
  -- Step 5: Re-root G at c = vN (= n)!
  have hG_root : G.root = v0 := hext3G.root_eq.trans hG3_root
  have hvN_ne : vN ≠ G.root := fun h => by have := congrArg Fin.val (h.trans hG_root); dsimp [vN, v0] at this; omega
  have hvN_par : G.par vN = G.root := by
    rw [hext3G.par_out vN (Or.inr (by dsimp [st3, vN]; omega)), hG_root]; exact hG3_parN
  let G' := G.rerootAtChild vN hvN_ne hvN_par
  have hG'_root : G'.root = vN := rfl
  have hG'_par_other : ∀ x : Fin (T0.numEdges + 1), x ≠ vN → x ≠ v0 → G'.par x = G.par x :=
    fun x h1 h2 => G.rerootAtChild_par_other vN hvN_ne hvN_par x h1 (by rw [hG_root]; exact h2)
  -- Assemble via zeroCentered_of_children (with Or.inr: G'.root.val = n)!
  let vLast : Fin (T0.numEdges + 1) := ⟨T0.numEdges - a + 1, by dsimp [a]; omega⟩
  have hA_len : T0.branchesA.length = 2 := by rw [hA_eq]; rfl
  have hB_len0 : T0.starsB.length = 0 := by rw [hk]; rfl
  have hA_get0 : ∀ i : Fin T0.branchesA.length, i.val = 0 → T0.branchesA[i] = A1 := fun i hi0 => by
    have h1 : T0.branchesA[i.val]'i.isLt = T0.branchesA[0]'(by omega) := by simp only [hi0]
    exact h1.trans (list_getElem_eq_of_eq hA_eq 0 (by omega) (by simp))
  have hA_get1 : ∀ i : Fin T0.branchesA.length, i.val ≠ 0 → T0.branchesA[i] = A2 := fun i hine => by
    have hi1 : i.val = 1 := by have := i.isLt; omega
    have h1 : T0.branchesA[i.val]'i.isLt = T0.branchesA[1]'(by omega) := by simp only [hi1]
    exact h1.trans (list_getElem_eq_of_eq hA_eq 1 (by omega) (by simp))
  let aLbl : Fin T0.branchesA.length → Fin (T0.numEdges + 1) := fun i => if i.val = 0 then v0 else vA
  let aLeaf : Fin T0.branchesA.length → List (Fin (T0.numEdges + 1)) := fun i =>
    if i.val = 0 ∧ A1.p = 1 then [vLast] else []
  let aStar : Fin T0.branchesA.length → List (Fin (T0.numEdges + 1)) := fun i =>
    if i.val = 0 then kidsA1 else kidsA2
  apply T0.zeroCentered_of_children hr rfl G' (Or.inr (by rfl)) aLbl
    (fun i1 i2 heq => by
      dsimp only [aLbl] at heq
      have h1 := i1.isLt; have h2 := i2.isLt
      by_cases z1 : i1.val = 0 <;> by_cases z2 : i2.val = 0
      · exact Fin.ext (by omega)
      · simp [z1, z2] at heq; have := congrArg Fin.val heq; dsimp [v0, vA] at this; omega
      · simp [z1, z2] at heq; have := congrArg Fin.val heq; dsimp [v0, vA] at this; omega
      · exact Fin.ext (by omega))
    (fun i => by
      dsimp only [aLbl]; by_cases zi : i.val = 0
      · rw [ite_eq_left zi]; refine ⟨fun h => by have := congrArg Fin.val h; dsimp [v0, G', vN] at this; omega, ?_⟩
        rw [← hG_root]; exact G.rerootAtChild_par_oldRoot vN hvN_ne hvN_par
      · rw [ite_eq_right zi]
        have hneN : vA ≠ vN := fun h => by have := congrArg Fin.val h; dsimp [vA, vN, a] at this; omega
        have hne0 : vA ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [vA, v0] at this; omega
        refine ⟨hneN, ?_⟩
        rw [hG'_par_other vA hneN hne0, hext3G.par_out vA (Or.inl (by dsimp [st3, vA]; omega))]
        exact hG3_parA)
    (fun j => absurd j.isLt (by omega))
    (fun j => absurd j.isLt (by omega))
    (fun j => absurd j.isLt (by omega))
    (fun _ j => absurd j.isLt (by omega))
    (fun j => absurd j.isLt (by omega))
    aLeaf
    (fun i => by
      dsimp only [aLeaf]
      by_cases zi : i.val = 0
      · rw [hA_get0 i zi]; by_cases hp : A1.p = 1 <;> simp [zi, hp] <;> omega
      · rw [hA_get1 i zi]; simp [zi, hp2])
    (fun i => by dsimp only [aLeaf]; split <;> simp)
    (fun i x hx => by
      dsimp only [aLeaf, aLbl] at hx ⊢
      split at hx
      · rename_i hcond; simp at hx; subst hx
        rw [ite_eq_left hcond.1]
        have hneN : vLast ≠ vN := fun h => by have := congrArg Fin.val h; dsimp [vLast, vN] at this; omega
        have hne0 : vLast ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [vLast, v0, a] at this; omega
        refine ⟨hneN, ?_⟩
        rw [hG'_par_other vLast hneN hne0, hext3G.par_out vLast (Or.inr (by dsimp [st3, vLast]; omega))]
        have hnotS : vLast.val ∉ S_list := fun hm => by have := (hS_sym _ hm).2.1; dsimp [vLast, a] at *; omega
        rw [hG3_parW vLast (Or.inr (by dsimp [vLast, a]; omega)), ite_eq_right hnotS]
      · simp at hx)
    aStar
    (fun i => by
      dsimp only [aStar]
      by_cases zi : i.val = 0
      · rw [ite_eq_left zi, hA_get0 i zi]; exact hkidsA1_len
      · rw [ite_eq_right zi, hA_get1 i zi]; exact hkidsA2_len)
    (fun i => by dsimp only [aStar]; split <;> exact hC_nd.filter _)
    (fun i x hx => by
      dsimp only [aStar, aLbl] at hx ⊢
      by_cases zi : i.val = 0
      · rw [ite_eq_left zi] at hx ⊢
        have hmem := List.mem_filter.mp hx
        have hW := hC_in_W x hmem.1
        have hneN : x ≠ vN := fun h => by subst h; dsimp [vN, a] at hW; omega
        have hne0 : x ≠ v0 := fun h => by subst h; dsimp [v0, a] at hW; omega
        have hnotS : x.val ∉ S_list := fun hm => by have := hmem.2; simp [isA2, hm] at this
        refine ⟨hneN, ?_⟩
        rw [hG'_par_other x hneN hne0, hext3G.par_out x (by rcases hW with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [st3] <;> omega),
            hG3_parW x hW, ite_eq_right hnotS]
      · rw [ite_eq_right zi] at hx ⊢
        have hmem := List.mem_filter.mp hx
        have hW := hC_in_W x hmem.1
        have hneN : x ≠ vN := fun h => by subst h; dsimp [vN, a] at hW; omega
        have hne0 : x ≠ v0 := fun h => by subst h; dsimp [v0, a] at hW; omega
        have hinS : x.val ∈ S_list := of_decide_eq_true hmem.2
        refine ⟨hneN, ?_⟩
        rw [hG'_par_other x hneN hne0, hext3G.par_out x (by rcases hW with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [st3] <;> omega),
            hG3_parW x hW, ite_eq_left hinS])
    (fun i x hx => by
      dsimp only [aLeaf, aStar] at hx ⊢
      split at hx
      · rename_i hcond; simp at hx; subst hx
        rw [ite_eq_left hcond.1]; intro hm
        have hC := (List.mem_filter.mp hm).1
        rw [hC_mem_iff] at hC; dsimp [vLast, lenAct, a, M] at hC; omega
      · simp at hx)
    (fun i j => by
      by_cases zi : i.val = 0
      · have hgi : T0.branchesA[i] = A1 := hA_get0 i zi
        let w := (aStar i)[j.val]'(by dsimp [aStar]; rw [ite_eq_left zi, hkidsA1_len, ← hgi]; exact j.isLt)
        have hw_eq : w = kidsA1[j.val]'(by rw [hkidsA1_len, ← hgi]; exact j.isLt) := by
          dsimp [w, aStar]; simp [zi]
        have hw_in1 : w ∈ kidsA1 := by rw [hw_eq]; exact List.getElem_mem _
        have hw_inC : w ∈ C_act := (List.mem_filter.mp hw_in1).1
        have hsw : sFun w = (T0.branchesA[i]).stars[j] := by
          have hlook : sFun w = listLookup kidsA1 A1.stars w :=
            listLookup_append_left kidsA1 kidsA2 A1.stars A2.stars hkidsA1_len w hw_in1
          rw [hlook, hw_eq, listLookup_getElem kidsA1 A1.stars (hC_nd.filter _) hkidsA1_len j.val (by rw [hkidsA1_len, ← hgi]; exact j.isLt)]
          exact list_getElem_eq_of_eq (congrArg BranchA.stars hgi.symm) j.val _ j.isLt
        obtain ⟨ls, hl, hnd, hp⟩ := hch w hw_inC
        refine ⟨ls, hl.trans hsw, hnd, fun x hx => ?_⟩
        have p := hp x hx
        have hneN : x ≠ vN := fun h => by subst h; dsimp [vN, st3] at p; omega
        have hne0 : x ≠ v0 := fun h => by subst h; dsimp [v0, st3] at p; omega
        exact ⟨hneN, by rw [hG'_par_other x hneN hne0]; exact p.2.2.2⟩
      · have hgi : T0.branchesA[i] = A2 := hA_get1 i zi
        let w := (aStar i)[j.val]'(by dsimp [aStar]; rw [ite_eq_right zi, hkidsA2_len, ← hgi]; exact j.isLt)
        have hw_eq : w = kidsA2[j.val]'(by rw [hkidsA2_len, ← hgi]; exact j.isLt) := by
          dsimp [w, aStar]; simp [zi]
        have hw_in2 : w ∈ kidsA2 := by rw [hw_eq]; exact List.getElem_mem _
        have hw_inC : w ∈ C_act := (List.mem_filter.mp hw_in2).1
        have hw_not1 : w ∉ kidsA1 := fun hm => by
          rw [List.mem_filter] at hm hw_in2; simp [hw_in2.2] at hm
        have hsw : sFun w = (T0.branchesA[i]).stars[j] := by
          have hlook : sFun w = listLookup kidsA2 A2.stars w :=
            listLookup_append_right kidsA1 kidsA2 A1.stars A2.stars hkidsA1_len w hw_not1
          rw [hlook, hw_eq, listLookup_getElem kidsA2 A2.stars (hC_nd.filter _) hkidsA2_len j.val (by rw [hkidsA2_len, ← hgi]; exact j.isLt)]
          exact list_getElem_eq_of_eq (congrArg BranchA.stars hgi.symm) j.val _ j.isLt
        obtain ⟨ls, hl, hnd, hp⟩ := hch w hw_inC
        refine ⟨ls, hl.trans hsw, hnd, fun x hx => ?_⟩
        have p := hp x hx
        have hneN : x ≠ vN := fun h => by subst h; dsimp [vN, st3] at p; omega
        have hne0 : x ≠ v0 := fun h => by subst h; dsimp [v0, st3] at p; omega
        exact ⟨hneN, by rw [hG'_par_other x hneN hne0]; exact p.2.2.2⟩)

/-- **Theorem 2C (Mixed-Parity Mirror-Split Theorem for `deg(c) = 2`)**:
    Every diameter-6 tree `T = (c; A1, A2; ∅; ℓ_1, ..., ℓ_r)` with `p_2 = 0`, `p_1 ≤ 1`,
    `m_2 ≤ m_1`, even `M = m_1 + m_2`, arbitrary `r ≥ 0`, satisfying reflection-pair hypotheses
    (1) and (2) of Section 4, admits a 0-centered graceful labeling. -/
theorem theorem2C_mirror_split (T : RootedH3Tree) (A1 A2 : BranchA)
    (hA_eq : T.branchesA = [A1, A2]) (hk : T.starsB = [])
    (hp2 : A2.p = 0) (hp1 : A1.p ≤ 1) (hm_le : A2.numL2 ≤ A1.numL2)
    (hM_ev : (A1.numL2 + A2.numL2) % 2 = 0)
    (h1 : A2.numL2 % 2 = 0 ∨ ((A1.numL2 + A2.numL2) / 2 + 1) % 2 = 0)
    (hmid_le :
      let M := A1.numL2 + A2.numL2
      let a := M / 2 + 1
      let L_pre := (A1.numOddStars + A2.numOddStars + 1) / 2
      (if A2.numL2 % 2 = 1 ∧ a / 2 ≤ L_pre then 1 else 0) ≤ A2.numOddStars)
    (h2 :
      let M := A1.numL2 + A2.numL2
      let a := M / 2 + 1
      let L_pre := (A1.numOddStars + A2.numOddStars + 1) / 2
      let rem := A2.numL2 / 2
      let need := A2.numOddStars - (if A2.numL2 % 2 = 1 ∧ a / 2 ≤ L_pre then 1 else 0)
      let n2 := (mirrorType2 a L_pre).length
      let n1 := (mirrorType1 a L_pre).length
      let n0 := (mirrorType0 a L_pre).length
      let c2 := max ((need - n1 + 1) / 2) (need - rem)
      c2 ≤ n2 ∧ 2 * c2 ≤ need ∧ rem + c2 ≤ n0 + need) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply lemma2_free_leaf_peeling T
  let T0 := T.stripCenterLeaves
  apply T0.zeroCentered_of_sortAllBranchStars
  let A1' := sortBranchStarsOddFirst A1
  let A2' := sortBranchStarsOddFirst A2
  have hnumL2_sort : ∀ b, (sortBranchStarsOddFirst b).numL2 = b.numL2 := fun b => by
    unfold BranchA.numL2; rw [sortBranchStarsOddFirst_length]; rfl
  have hnumOdd_sort : ∀ b, (sortBranchStarsOddFirst b).numOddStars = b.numOddStars := fun b => by
    unfold BranchA.numOddStars sortBranchStarsOddFirst listFilterPartition
    rw [List.filter_append]
    have hL : (b.stars.filter (fun s => !(s % 2 == 0))).filter (fun s => !(s % 2 == 0)) =
        b.stars.filter (fun s => !(s % 2 == 0)) :=
      List.filter_eq_self.mpr (fun s hs => (List.mem_filter.mp hs).2)
    have hR : (b.stars.filter (fun s => !(!(s % 2 == 0)))).filter (fun s => !(s % 2 == 0)) = [] := by
      rw [List.filter_eq_nil_iff]; intro s hs; have := (List.mem_filter.mp hs).2; simp at this ⊢; exact this
    rw [hL, hR, List.append_nil]
  have hsort_odd : ∀ b, ∀ s ∈ (sortBranchStarsOddFirst b).stars.take (sortBranchStarsOddFirst b).numOddStars,
      1 ≤ s ∧ s % 2 = 1 := fun b s hs => by
    rw [hnumOdd_sort] at hs
    dsimp [sortBranchStarsOddFirst, listFilterPartition, BranchA.numOddStars] at hs
    rw [List.take_left] at hs
    have hm := List.mem_filter.mp hs
    exact ⟨b.stars_pos s hm.1, by simp at hm; exact hm.2⟩
  have hsort_ev : ∀ b, ∀ s ∈ (sortBranchStarsOddFirst b).stars.drop (sortBranchStarsOddFirst b).numOddStars,
      2 ≤ s ∧ s % 2 = 0 := fun b s hs => by
    rw [hnumOdd_sort] at hs
    dsimp [sortBranchStarsOddFirst, listFilterPartition, BranchA.numOddStars] at hs
    rw [List.drop_left] at hs
    have hm := List.mem_filter.mp hs
    have hp := b.stars_pos s hm.1; simp at hm; exact ⟨by omega, hm.2⟩
  refine theorem2C_core
    { branchesA := T0.branchesA.map sortBranchStarsOddFirst, starsB := T0.starsB,
      starsB_pos := T0.starsB_pos, centerLeaves := T0.centerLeaves }
    A1' A2' (by dsimp [T0, RootedH3Tree.stripCenterLeaves]; rw [hA_eq]; rfl) hk rfl
    hp2 hp1 (by rw [hnumL2_sort, hnumL2_sort]; exact hm_le)
    (by rw [hnumL2_sort, hnumL2_sort]; exact hM_ev)
    (hsort_odd A1) (hsort_ev A1) (hsort_odd A2) (hsort_ev A2)
    (by rw [hnumL2_sort, hnumL2_sort]; exact h1)
    (by rw [hnumL2_sort, hnumL2_sort, hnumOdd_sort, hnumOdd_sort]; exact hmid_le)
    (by rw [hnumL2_sort, hnumL2_sort, hnumOdd_sort, hnumOdd_sort]; exact h2)

/-- **Corollary 2C-1 (Uniform-Parity Mirror-Split)**:
    Every `deg(c) = 2` diameter-6 tree `T = (c; A1, A2; ∅; ℓ_1, ..., ℓ_r)` with `p_2 = 0`,
    `p_1 ≤ 1`, `m_2 ≤ m_1`, even `M = m_1 + m_2`, NOT (`M % 4 = 0` and `m_2` odd), arbitrary `r ≥ 0`,
    and either all `s(w)` odd OR all `s(w)` even admits a 0-centered graceful labeling. -/
theorem corollary2C1_uniform_mirror_split (T : RootedH3Tree) (A1 A2 : BranchA)
    (hA_eq : T.branchesA = [A1, A2]) (hk : T.starsB = [])
    (hp2 : A2.p = 0) (hp1 : A1.p ≤ 1) (hm_le : A2.numL2 ≤ A1.numL2)
    (hM_ev : (A1.numL2 + A2.numL2) % 2 = 0)
    (hnot_mod4 : A2.numL2 % 2 = 0 ∨ (A1.numL2 + A2.numL2) % 4 = 2)
    (hs_unif : (∀ s ∈ A1.stars, 1 ≤ s ∧ s % 2 = 1) ∧ (∀ s ∈ A2.stars, 1 ≤ s ∧ s % 2 = 1) ∨
               (∀ s ∈ A1.stars, 2 ≤ s ∧ s % 2 = 0) ∧ (∀ s ∈ A2.stars, 2 ≤ s ∧ s % 2 = 0)) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let M := A1.numL2 + A2.numL2
  let a := M / 2 + 1
  have hm1_eq : A1.numL2 = A1.p + A1.stars.length := rfl
  have hm2_eq : A2.numL2 = A2.stars.length := by unfold BranchA.numL2; omega
  have hA1_pos : 1 ≤ A1.stars.length := list_length_pos_of_ne_nil A1.stars_ne
  have hA2_pos : 1 ≤ A2.stars.length := list_length_pos_of_ne_nil A2.stars_ne
  have ha_ge2 : 2 ≤ a := by dsimp [a, M]; omega
  have h1 : A2.numL2 % 2 = 0 ∨ a % 2 = 0 := hnot_mod4.elim Or.inl (fun h => Or.inr (by dsimp [a, M]; omega))
  have hm2_le_a : A2.numL2 ≤ a - 1 := by dsimp [a, M]; omega
  rcases hs_unif with ⟨hodd1, hodd2⟩ | ⟨hev1, hev2⟩
  · -- All-odd s(w): o1 = A1.stars.length, o2 = A2.stars.length = m2, L_pre = a - 1
    have ho1 : A1.numOddStars = A1.stars.length := by
      unfold BranchA.numOddStars
      rw [List.filter_eq_self.mpr (fun s hs => by simp [(hodd1 s hs).2])]
    have ho2 : A2.numOddStars = A2.numL2 := by
      unfold BranchA.numOddStars
      rw [List.filter_eq_self.mpr (fun s hs => by simp [(hodd2 s hs).2]), hm2_eq]
    have hL_eq : (A1.numOddStars + A2.numOddStars + 1) / 2 = a - 1 := by
      rw [ho1, ho2]; dsimp [a, M]; omega
    have hT2 : (mirrorType2 a (a - 1)).length = (a - 1) / 2 := by
      dsimp [mirrorType2]
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (by have := mem_mirrorPairs.mp hx; omega))]
      simp [mirrorPairs]
    have hT1 : (mirrorType1 a (a - 1)).length = 0 := by
      dsimp [mirrorType1]
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := mem_mirrorPairs.mp hx; simp; omega)]; rfl
    have hT0 : (mirrorType0 a (a - 1)).length = 0 := by
      dsimp [mirrorType0]
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := mem_mirrorPairs.mp hx; simp; omega)]; rfl
    refine theorem2C_mirror_split T A1 A2 hA_eq hk hp2 hp1 hm_le hM_ev h1 ?_ ?_
    · dsimp only; rw [ho2]; split <;> omega
    · dsimp only; rw [hL_eq, hT2, hT1, hT0, ho2]
      have hhalf : a / 2 ≤ a - 1 := by omega
      by_cases hm2_odd : A2.numL2 % 2 = 1
      · rw [ite_eq_left ⟨hm2_odd, hhalf⟩]; omega
      · rw [ite_eq_right (fun h => hm2_odd h.1)]; omega
  · -- All-even s(w): o1 = 0, o2 = 0, L_pre = 0
    have ho1 : A1.numOddStars = 0 := by
      unfold BranchA.numOddStars
      rw [List.filter_eq_nil_iff.mpr (fun s hs => by simp [(hev1 s hs).2])]; rfl
    have ho2 : A2.numOddStars = 0 := by
      unfold BranchA.numOddStars
      rw [List.filter_eq_nil_iff.mpr (fun s hs => by simp [(hev2 s hs).2])]; rfl
    have hL_eq : (A1.numOddStars + A2.numOddStars + 1) / 2 = 0 := by rw [ho1, ho2]
    have hT2 : (mirrorType2 a 0).length = 0 := by
      dsimp [mirrorType2]
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := mem_mirrorPairs.mp hx; simp; omega)]; rfl
    have hT1 : (mirrorType1 a 0).length = 0 := by
      dsimp [mirrorType1]
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := mem_mirrorPairs.mp hx; simp; omega)]; rfl
    have hT0 : (mirrorType0 a 0).length = (a - 1) / 2 := by
      dsimp [mirrorType0]
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (by have := mem_mirrorPairs.mp hx; omega))]
      simp [mirrorPairs]
    have hnot_half : ¬ (((A1.numL2 + A2.numL2) / 2 + 1) / 2 ≤ 0) := by dsimp [a, M] at ha_ge2; omega
    refine theorem2C_mirror_split T A1 A2 hA_eq hk hp2 hp1 hm_le hM_ev h1 ?_ ?_
    · dsimp only; rw [hL_eq, ho2, ite_eq_right (fun h => hnot_half h.2)]; omega
    · dsimp only; rw [hL_eq, hT2, hT1, hT0, ho2, ite_eq_right (fun h => hnot_half h.2)]; omega

/-- **Corollary 2C-2 (Infinite Non-α Family Resolution)**:
    Every `deg(c) = 2` diameter-6 tree with `k = r = p_1 = p_2 = 0`, even `m_1, m_2 ≥ 2`,
    `m_1 + m_2 ≡ 2 (mod 4)`, and all odd `s(w) ≥ 1` admits NO α-labeling (Proposition 1),
    yet admits a 0-centered graceful labeling (Corollary 2C-1). -/
theorem corollary2C2_non_alpha_deg2 (T : Diam6Tree)
    (hm2 : T.branchesA.length = 2)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ A ∈ T.branchesA, A.p = 0)
    (hmi_ev : ∀ A ∈ T.branchesA, A.stars.length % 2 = 0)
    (hs_odd : ∀ A ∈ T.branchesA, ∀ s ∈ A.stars, 1 ≤ s ∧ s % 2 = 1)
    (hL2_mod4 : T.toRootedH3Tree.numL2 % 4 = 2) :
    (∀ f : H3Vertex T.toRootedH3Tree → Fin (T.toRootedH3Tree.numEdges + 1),
      ¬ IsAlphaLabeling T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph f) ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  constructor
  · exact proposition1_no_alpha_labeling T hk hr hp (by omega) hmi_ev
      (fun A hA s hs => (hs_odd A hA s hs).2) hL2_mod4
  · rcases hA : T.branchesA with _ | ⟨A1, _ | ⟨A2, _ | _⟩⟩
    · rw [hA] at hm2; simp at hm2
    · rw [hA] at hm2; simp at hm2
    · have hp1 : A1.p = 0 := hp A1 (by rw [hA]; simp)
      have hp2 : A2.p = 0 := hp A2 (by rw [hA]; simp)
      have hm1_ev : A1.numL2 % 2 = 0 := by unfold BranchA.numL2; have := hmi_ev A1 (by rw [hA]; simp); omega
      have hm2_ev : A2.numL2 % 2 = 0 := by unfold BranchA.numL2; have := hmi_ev A2 (by rw [hA]; simp); omega
      have hM_mod4 : (A1.numL2 + A2.numL2) % 4 = 2 := by
        have hL2_eq : T.toRootedH3Tree.numL2 = A1.numL2 + A2.numL2 := by
          unfold RootedH3Tree.numL2; change T.starsB.sum + (T.branchesA.map BranchA.numL2).sum = _
          rw [hA, hk]; simp
        omega
      have hs1 := hs_odd A1 (by rw [hA]; simp)
      have hs2 := hs_odd A2 (by rw [hA]; simp)
      by_cases hle : A2.numL2 ≤ A1.numL2
      · exact corollary2C1_uniform_mirror_split T.toRootedH3Tree A1 A2 hA hk hp2 (by omega) hle
          (by omega) (Or.inl hm2_ev) (Or.inl ⟨hs1, hs2⟩)
      · -- Swap [A1, A2] ↔ [A2, A1] via isoOfReindexA
        let Tswap : RootedH3Tree := { branchesA := [A2, A1], starsB := T.starsB,
                                      starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
        let eSwap : Equiv (Fin T.toRootedH3Tree.branchesA.length) (Fin Tswap.branchesA.length) :=
          { toFun := fun i => ⟨1 - i.val, by dsimp [Tswap]; omega⟩
            invFun := fun j => ⟨1 - j.val, by change _ < T.branchesA.length; omega⟩
            left_inv := fun i => Fin.ext (by have := i.isLt; change i.val < T.branchesA.length at this; dsimp; omega)
            right_inv := fun j => Fin.ext (by have := j.isLt; dsimp [Tswap] at this ⊢; omega) }
        apply T.toRootedH3Tree.zeroCentered_of_reindexA Tswap eSwap
          (fun i => by
            have hi : i.val < 2 := by have := i.isLt; change i.val < T.branchesA.length at this; omega
            have hgetT : T.toRootedH3Tree.branchesA[i] = ([A1, A2])[i.val]'hi :=
              list_getElem_eq_of_eq hA i.val i.isLt hi
            rw [hgetT]
            by_cases hz : i.val = 0
            · have h1 : ([A1, A2])[i.val]'hi = A1 := by simp only [hz]; rfl
              have h2 : Tswap.branchesA[eSwap.toFun i] = A1 := by dsimp [Tswap, eSwap]; simp only [hz]; rfl
              rw [h1, h2]
            · have hv1 : i.val = 1 := by omega
              have h1 : ([A1, A2])[i.val]'hi = A2 := by simp only [hv1]; rfl
              have h2 : Tswap.branchesA[eSwap.toFun i] = A2 := by dsimp [Tswap, eSwap]; simp only [hv1]; rfl
              rw [h1, h2])
          rfl rfl (by dsimp [Tswap]; change (T.branchesA.map BranchA.numEdges).sum = _; rw [hA]; simp; omega)
        exact corollary2C1_uniform_mirror_split Tswap A2 A1 rfl hk hp1 (by omega) (by omega)
          (by omega) (Or.inl hm1_ev) (Or.inl ⟨hs2, hs1⟩)
    · rw [hA] at hm2; simp at hm2

/-! ## 4. Theorem 2D (General α-Wrapping Extension) & Corollary 2D (Mixed-Parity Lobster) -/

/-- **Theorem 2D (Part 1 — α-Wrapping a Caterpillar Height-3 Branch at Arbitrary Index `idx`)**:
    Removing ANY caterpillar branch `A_idx` (`stars.length = 1`) together with all `r` center
    leaves leaves a core `T'`. If `T'` admits a 0-centered graceful labeling, then `T` is graceful. -/
theorem theorem2D_alpha_wrap_caterpillar (T : RootedH3Tree) (idx : Fin T.branchesA.length)
    (hcat : (T.branchesA[idx]).stars.length = 1)
    (hcore :
      let T' : RootedH3Tree :=
        { branchesA := T.branchesA.take idx.val ++ T.branchesA.drop (idx.val + 1),
          starsB := T.starsB, starsB_pos := T.starsB_pos, centerLeaves := 0 }
      HasZeroCenteredGraceful T'.numEdges T'.toGraph .center) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  let A₀ := T.branchesA[idx]
  rcases hs : A₀.stars with _ | ⟨s, _ | _⟩
  · exact absurd hs A₀.stars_ne
  · have hs_pos : s ≥ 1 := A₀.stars_pos s (by rw [hs]; simp)
    let T' : RootedH3Tree :=
      { branchesA := T.branchesA.take idx.val ++ T.branchesA.drop (idx.val + 1),
        starsB := T.starsB, starsB_pos := T.starsB_pos, centerLeaves := 0 }
    let A₀_canon : BranchA :=
      { p := A₀.p, stars := [s], stars_ne := by simp, stars_pos := fun x hx => by simp at hx; omega }
    have hA₀_eq : A₀ = A₀_canon := by
      rcases hA₀_def : A₀ with ⟨p, st, sne, spos⟩
      have hst : st = [s] := by rw [← hs, hA₀_def]
      subst hst
      dsimp [A₀_canon]; simp only [hA₀_def]
    let Tw := T'.wrapBranchA A₀_canon T.centerLeaves
    have hTw_branches : Tw.branchesA = listMoveToFront T.branchesA idx := by
      dsimp [Tw, RootedH3Tree.wrapBranchA, T', listMoveToFront]
      rw [← hA₀_eq]; rfl
    have hTw_CL : Tw.centerLeaves = T.centerLeaves := by
      dsimp [Tw, RootedH3Tree.wrapBranchA, T']; omega
    have hne : T.numEdges = Tw.numEdges := by
      unfold RootedH3Tree.numEdges; rw [hTw_CL, hTw_branches]
      dsimp [Tw, RootedH3Tree.wrapBranchA, T']
      rw [listMoveToFront_sum T.branchesA idx BranchA.numEdges]
    let eA : Equiv (Fin T.branchesA.length) (Fin Tw.branchesA.length) :=
      let eqv := listMoveToFrontEquiv T.branchesA idx
      { toFun := fun i => ⟨(eqv.toFun i).val, by rw [hTw_branches]; exact (eqv.toFun i).isLt⟩
        invFun := fun j => eqv.invFun ⟨j.val, by rw [← hTw_branches]; exact j.isLt⟩
        left_inv := fun i => eqv.left_inv i
        right_inv := fun j => Fin.ext (congrArg Fin.val (eqv.right_inv ⟨j.val, by rw [← hTw_branches]; exact j.isLt⟩)) }
    have hA_map : ∀ i : Fin T.branchesA.length, Tw.branchesA[eA.toFun i] = T.branchesA[i] := fun i => by
      have h1 := list_getElem_eq_of_eq hTw_branches (eA.toFun i).val (eA.toFun i).isLt
        (by rw [← hTw_branches]; exact (eA.toFun i).isLt)
      exact h1.trans (listMoveToFront_getElem T.branchesA idx i)
    obtain ⟨iso, _⟩ := T.isoOfReindexA Tw eA hA_map rfl hTw_CL.symm
    rw [hne]
    exact iso.preserves_hasGraceful (lemma3_alpha_wrap_caterpillar T' A₀.p s T.centerLeaves hs_pos hcore)
  · rw [hs] at hcat; simp at hcat

/-- **Theorem 2D (Part 2 — α-Wrapping a Height-2 Star `B_idx` at Arbitrary Index `idx`)**:
    Removing ANY height-2 star `B_idx` together with all `r` center leaves leaves a core `T'`.
    If `T'` admits a 0-centered graceful labeling, then `T` is graceful. -/
theorem theorem2D_alpha_wrap_starB (T : RootedH3Tree) (idx : Fin T.starsB.length)
    (hcore :
      let T' : RootedH3Tree :=
        { branchesA := T.branchesA,
          starsB := T.starsB.take idx.val ++ T.starsB.drop (idx.val + 1),
          starsB_pos := fun t ht => by
            rw [List.mem_append] at ht
            rcases ht with h | h
            · exact T.starsB_pos t (List.mem_of_mem_take h)
            · exact T.starsB_pos t (List.mem_of_mem_drop h),
          centerLeaves := 0 }
      HasZeroCenteredGraceful T'.numEdges T'.toGraph .center) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  let t := T.starsB[idx]
  have ht : t ≥ 1 := T.starsB_pos t (List.getElem_mem _)
  let T' : RootedH3Tree :=
    { branchesA := T.branchesA,
      starsB := T.starsB.take idx.val ++ T.starsB.drop (idx.val + 1),
      starsB_pos := fun x hx => by
        rw [List.mem_append] at hx
        rcases hx with h | h
        · exact T.starsB_pos x (List.mem_of_mem_take h)
        · exact T.starsB_pos x (List.mem_of_mem_drop h),
      centerLeaves := 0 }
  let Tw := T'.wrapStarB t ht T.centerLeaves
  have hTw_starsB : Tw.starsB = listMoveToFront T.starsB idx := rfl
  have hTw_CL : Tw.centerLeaves = T.centerLeaves := by
    dsimp [Tw, RootedH3Tree.wrapStarB, T']; omega
  have hne : T.numEdges = Tw.numEdges := by
    unfold RootedH3Tree.numEdges; rw [hTw_CL, hTw_starsB]
    dsimp [Tw, RootedH3Tree.wrapStarB, T']
    rw [listMoveToFront_sum T.starsB idx (fun x => 1 + x)]
  let eB : Equiv (Fin T.starsB.length) (Fin Tw.starsB.length) :=
    let eqv := listMoveToFrontEquiv T.starsB idx
    { toFun := fun j => ⟨(eqv.toFun j).val, by rw [hTw_starsB]; exact (eqv.toFun j).isLt⟩
      invFun := fun j => eqv.invFun ⟨j.val, by rw [← hTw_starsB]; exact j.isLt⟩
      left_inv := fun j => eqv.left_inv j
      right_inv := fun j => Fin.ext (congrArg Fin.val (eqv.right_inv ⟨j.val, by rw [← hTw_starsB]; exact j.isLt⟩)) }
  have hB_map : ∀ j : Fin T.starsB.length, Tw.starsB[eB.toFun j] = T.starsB[j] := fun j => by
    have h1 := list_getElem_eq_of_eq hTw_starsB (eB.toFun j).val (eB.toFun j).isLt
      (by rw [← hTw_starsB]; exact (eB.toFun j).isLt)
    exact h1.trans (listMoveToFront_getElem T.starsB idx j)
  obtain ⟨iso, _⟩ := T.isoOfReindexB Tw eB hB_map rfl hTw_CL.symm
  rw [hne]
  exact iso.preserves_hasGraceful (lemma3_alpha_wrap_starB T' t T.centerLeaves ht hcore)

/-- **Corollary 2D (Infinite Mixed-Parity, Mixed-Depth Diameter-6 Lobster Family)**:
    Every diameter-6 lobster `T = (c; A1, A2; ∅; ℓ_1, ..., ℓ_r)` where `A2` is a caterpillar
    branch (`A2.stars.length = 1`, arbitrary odd/even `s_2 ≥ 1`, arbitrary `A2.p ≥ 0`), `A1` has
    odd total child count `A1.numL2 % 2 = 1` (arbitrary mixed odd/even `s(w)` and arbitrary `A1.p`),
    and `r ≥ 0` is arbitrary, is graceful. -/
theorem corollary2D_mixed_lobster (T : RootedH3Tree) (A1 A2 : BranchA)
    (hA_eq : T.branchesA = [A1, A2]) (hk : T.starsB = [])
    (hA2_cat : A2.stars.length = 1) (hA1_odd : A1.numL2 % 2 = 1) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  let idx : Fin T.branchesA.length := ⟨1, by rw [hA_eq]; simp⟩
  have hget1 : T.branchesA[idx] = A2 := list_getElem_eq_of_eq hA_eq 1 idx.isLt (by simp)
  apply theorem2D_alpha_wrap_caterpillar T idx (by rw [hget1]; exact hA2_cat)
  have hT'_eq :
      ({ branchesA := T.branchesA.take idx.val ++ T.branchesA.drop (idx.val + 1),
         starsB := T.starsB, starsB_pos := T.starsB_pos, centerLeaves := 0 } : RootedH3Tree) =
      singleBranchTree A1 := by
    have hbr : T.branchesA.take idx.val ++ T.branchesA.drop (idx.val + 1) = [A1] := by
      dsimp [idx]; rw [hA_eq]; rfl
    cases T with
    | mk br sb sbp cl =>
      dsimp [singleBranchTree] at hbr hk ⊢
      subst hk; simp [hbr]
  rw [hT'_eq]
  exact lemma6_odd A1 hA1_odd

end GracefulDiam6
