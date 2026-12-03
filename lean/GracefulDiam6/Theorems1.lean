/-
  GracefulDiam6.Theorems1
  =======================
  Zero-sorry Lean 4 formalization of Section 3 of `proofs/main_proof.md`:
  - Combinatorial pigeonhole & flat-list assignment bridges + `RootedH3Tree` reindexing wrappers
  - `AssignedSlice` Stage-1 transfer abstraction & the 4 zero-balance Stage-1 loops (RL/LR)
  - Proposition 3.1: Unified Odd-Block Engine for All-Even `s(w) ≥ 2` (all 5 subcases including Shell-Bounce)
  - Theorem 1A: Complete Odd-`m` All-Even-`s(w)` Diameter-6 Theorem (+ `Diam6Tree` wrapper)
  - Theorem 1B: Arbitrary Height-2 Stars with All-Even `s(w) ≥ 2` (Cases B1–B4 + reusable Stage-1 B-star engines)
  - Theorem 1C: Zero-Hole Opening Reductions for Even `m ≥ 4` with All-Even `s(w) ≥ 2` (Cases 1–3)
-/

import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Stage2

namespace GracefulDiam6

/-! ## 1. Combinatorial List Bridges & `RootedH3Tree` Reindexing Helpers -/

theorem list_sum_ge_mul (c : Nat) : ∀ (l : List Nat), (∀ x ∈ l, c ≤ x) → c * l.length ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have ht := list_sum_ge_mul c t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem list_sum_half_eq_half_sum :
    ∀ (l : List Nat), (∀ x ∈ l, x % 2 = 0) → 2 * (l.map (· / 2)).sum = l.sum
  | [], _ => by simp
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have ht := list_sum_half_eq_half_sum t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem list_sum_map_mod2_const (l : List Nat) (b : Nat) (h : ∀ x ∈ l, x % 2 = b % 2) :
    l.sum % 2 = (l.length * b) % 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem list_exists_matching_half_parity_odd (l : List Nat) (hodd : l.length % 2 = 1) :
    ∃ idx : Fin l.length, (l[idx] / 2) % 2 = (l.map (· / 2)).sum % 2 := by
  have hpos : 0 < l.length := by omega
  let b := l[0] / 2
  by_cases hall : ∀ x ∈ l, (x / 2) % 2 = b % 2
  · refine ⟨⟨0, hpos⟩, ?_⟩
    have hsum : (l.map (· / 2)).sum % 2 = ((l.map (· / 2)).length * b) % 2 :=
      list_sum_map_mod2_const (l.map (· / 2)) b (fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hall x hx)
    rw [List.length_map] at hsum
    have hmod : (l.length * b) % 2 = b % 2 := by
      have : l.length = 2 * (l.length / 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    rw [hsum, hmod]; rfl
  · have hex : ∃ idx : Fin l.length, (l[idx] / 2) % 2 ≠ b % 2 := by
      have hnot : ∀ (xs : List Nat), ¬ (∀ x ∈ xs, (x / 2) % 2 = b % 2) →
          ∃ idx : Fin xs.length, (xs[idx] / 2) % 2 ≠ b % 2 := by
        intro xs
        induction xs with
        | nil => intro h; exfalso; exact h (fun _ hx => by simp at hx)
        | cons a t ih =>
          intro h
          by_cases ha : (a / 2) % 2 = b % 2
          · have ht : ¬ (∀ x ∈ t, (x / 2) % 2 = b % 2) := fun ht =>
              h (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact ht x hx')
            obtain ⟨⟨k, hk⟩, hne⟩ := ih ht
            exact ⟨⟨k + 1, by simp; omega⟩, hne⟩
          · exact ⟨⟨0, by simp⟩, ha⟩
      exact hnot l hall
    obtain ⟨idx, hne⟩ := hex
    simp only [Fin.getElem_fin] at hne
    by_cases h0 : (l[0] / 2) % 2 = (l.map (· / 2)).sum % 2
    · exact ⟨⟨0, hpos⟩, h0⟩
    · exact ⟨idx, by simp only [Fin.getElem_fin]; dsimp [b] at hne; omega⟩

theorem list_exists_matching_half_parity_of_zero (l : List Nat)
    (h0 : ∃ idx0 : Fin l.length, (l[idx0] / 2) % 2 = 0) :
    ∃ idx : Fin l.length, (l[idx] / 2) % 2 = (l.map (· / 2)).sum % 2 := by
  obtain ⟨idx0, hidx0⟩ := h0
  by_cases hall : ∀ x ∈ l, (x / 2) % 2 = 0
  · refine ⟨idx0, ?_⟩
    have hsum : (l.map (· / 2)).sum % 2 = ((l.map (· / 2)).length * 0) % 2 :=
      list_sum_map_mod2_const (l.map (· / 2)) 0 (fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hall x hx)
    simp at hsum; omega
  · have hex : ∃ idx : Fin l.length, (l[idx] / 2) % 2 ≠ 0 := by
      have hnot : ∀ (xs : List Nat), ¬ (∀ x ∈ xs, (x / 2) % 2 = 0) →
          ∃ idx : Fin xs.length, (xs[idx] / 2) % 2 ≠ 0 := by
        intro xs
        induction xs with
        | nil => intro h; exfalso; exact h (fun _ hx => by simp at hx)
        | cons a t ih =>
          intro h
          by_cases ha : (a / 2) % 2 = 0
          · have ht : ¬ (∀ x ∈ t, (x / 2) % 2 = 0) := fun ht =>
              h (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact ht x hx')
            obtain ⟨⟨k, hk⟩, hne⟩ := ih ht
            exact ⟨⟨k + 1, by simp; omega⟩, hne⟩
          · exact ⟨⟨0, by simp⟩, ha⟩
      exact hnot l hall
    obtain ⟨idx1, hne1⟩ := hex
    by_cases hs : (l.map (· / 2)).sum % 2 = 0
    · exact ⟨idx0, by omega⟩
    · exact ⟨idx1, by omega⟩

private theorem list_removeAt_props {α : Type} (l : List α) (hnd : l.Nodup) (idx : Fin l.length) :
    let l' := l.take idx.val ++ l.drop (idx.val + 1)
    l'.length + 1 = l.length ∧
    l'.Nodup ∧
    l[idx] ∉ l' ∧
    (∀ x, x ∈ l ↔ x = l[idx] ∨ x ∈ l') ∧
    (∀ f : α → Nat, (l.map f).sum = f l[idx] + (l'.map f).sum) := by
  have hsplit : l = l.take idx.val ++ l[idx] :: l.drop (idx.val + 1) := by
    have h1 := List.take_append_drop idx.val l
    have h2 : l.drop idx.val = l[idx] :: l.drop (idx.val + 1) := List.drop_eq_getElem_cons idx.isLt
    rw [h2] at h1; exact h1.symm
  have hnd_sp : (l.take idx.val ++ l[idx] :: l.drop (idx.val + 1)).Nodup := hsplit ▸ hnd
  rw [List.nodup_append] at hnd_sp
  have hnd_cons := List.nodup_cons.mp hnd_sp.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop]; have := idx.isLt; omega
  · rw [List.nodup_append]
    exact ⟨hnd_sp.1, hnd_cons.2, fun a ha b hb => hnd_sp.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
  · intro hmem; rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hnd_sp.2.2 l[idx] h1 l[idx] List.mem_cons_self rfl
    · exact hnd_cons.1 h2
  · intro x
    constructor
    · intro hx; rw [hsplit] at hx; simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h1 | rfl | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)
    · intro hx; rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with rfl | h1 | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
  · intro f
    have hmap := congrArg (fun xs => (xs.map f).sum) hsplit
    rw [hmap]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

/-- **Finite-Pigeonhole Permutation Bridge**: Any two `Nodup` lists of equal length with
    `l1 ⊆ l2` contain the exact same elements and have identical `map f` sums. -/
theorem list_perm_props_of_sub_eq_len {α : Type} :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → l1.length = l2.length →
      (∀ x ∈ l1, x ∈ l2) →
      (∀ x ∈ l2, x ∈ l1) ∧ ∀ f : α → Nat, (l1.map f).sum = (l2.map f).sum
  | [], l2, _, _, hlen, _ => by
    have hl2 : l2 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst hl2; exact ⟨fun _ hx => hx, fun _ => rfl⟩
  | a :: t, l2, hnd1, hnd2, hlen, hsub => by
    rw [List.nodup_cons] at hnd1
    obtain ⟨idx, hidx, ha_eq⟩ := List.getElem_of_mem (hsub a List.mem_cons_self)
    have hrem := list_removeAt_props l2 hnd2 ⟨idx, hidx⟩
    dsimp only at hrem
    simp only [Fin.getElem_fin] at hrem
    let l2' := l2.take idx ++ l2.drop (idx + 1)
    have hsub' : ∀ x ∈ t, x ∈ l2' := by
      intro x hx
      have hmem2 := hsub x (List.mem_cons_of_mem _ hx)
      rw [hrem.2.2.2.1] at hmem2
      rcases hmem2 with heq | hmem'
      · exfalso; exact hnd1.1 (by rw [← ha_eq, ← heq]; exact hx)
      · exact hmem'
    have ⟨hback, hsum⟩ := list_perm_props_of_sub_eq_len t l2' hnd1.2 hrem.2.1
      (by have := hrem.1; dsimp [l2']; simp at hlen; omega) hsub'
    refine ⟨fun x hx => ?_, fun f => ?_⟩
    · rw [hrem.2.2.2.1] at hx
      rcases hx with rfl | hx'
      · rw [ha_eq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hback x hx')
    · simp only [List.map_cons, List.sum_cons]
      rw [hrem.2.2.2.2 f, ← ha_eq, hsum f]

theorem flatten_getElem_eq {α β : Type} :
    ∀ (xs : List (List α)) (ys : List (List β))
      (hlen : xs.length = ys.length)
      (hinner : ∀ (i : Nat) (hi : i < xs.length), (xs[i]'hi).length = (ys[i]'(hlen ▸ hi)).length)
      (i : Nat) (hi : i < xs.length) (j : Nat) (hj : j < (xs[i]'hi).length),
      ∃ (k : Nat) (hkx : k < xs.flatten.length) (hky : k < ys.flatten.length),
        xs.flatten[k]'hkx = (xs[i]'hi)[j]'hj ∧
        ys.flatten[k]'hky = (ys[i]'(hlen ▸ hi))[j]'(by rw [← hinner i hi]; exact hj)
  | [], [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen
  | x :: xs', y :: ys', hlen, hinner, i, hi, j, hj => by
    have hxy : x.length = y.length := hinner 0 (by simp)
    cases i with
    | zero =>
      refine ⟨j, by simp only [List.flatten_cons, List.length_append]; simp at hj; omega,
        by simp only [List.flatten_cons, List.length_append]; simp at hj; omega, ?_, ?_⟩
      · simp only [List.flatten_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp at hj; exact hj)]
      · simp only [List.flatten_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp at hj; omega)]
    | succ i' =>
      have hi' : i' < xs'.length := by simp at hi; omega
      have hlen' : xs'.length = ys'.length := by simp at hlen; omega
      have hinner' : ∀ (t : Nat) (ht : t < xs'.length),
          (xs'[t]'ht).length = (ys'[t]'(hlen' ▸ ht)).length := fun t ht =>
        hinner (t + 1) (by simp; omega)
      have hj' : j < (xs'[i']'hi').length := hj
      obtain ⟨k', hkx', hky', heqx', heqy'⟩ :=
        flatten_getElem_eq xs' ys' hlen' hinner' i' hi' j hj'
      refine ⟨x.length + k',
        by simp only [List.flatten_cons, List.length_append]; omega,
        by simp only [List.flatten_cons, List.length_append]; omega, ?_, ?_⟩
      · simp only [List.flatten_cons, List.getElem_cons_succ, List.getElem_append_right (Nat.le_add_right _ _)]
        have hsub : x.length + k' - x.length = k' := by omega
        simpa only [hsub] using heqx'
      · simp only [List.flatten_cons, List.getElem_cons_succ, List.getElem_append_right (by omega : y.length ≤ x.length + k')]
        have hsub : x.length + k' - y.length = k' := by omega
        simpa only [hsub] using heqy'

theorem list_flatten_length_eq_sum_map {α : Type} :
    ∀ (l : List (List α)), l.flatten.length = (l.map List.length).sum
  | [] => rfl
  | a :: t => by simp [list_flatten_length_eq_sum_map t]

theorem list_flatten_nodup_of_pairwise {α : Type} :
    ∀ (l : List (List α)),
      (∀ i (hi : i < l.length), (l[i]'hi).Nodup) →
      (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
        ∀ x, x ∈ l[i]'hi → x ∉ l[j]'hj) →
      l.flatten.Nodup
  | [], _, _ => by simp
  | a :: t, hnd, hdisj => by
    rw [List.flatten_cons, List.nodup_append]
    refine ⟨hnd 0 (by simp),
      list_flatten_nodup_of_pairwise t (fun i hi => hnd (i + 1) (by simp; omega))
        (fun i j hi hj hne => hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)),
      fun x hx y hy hxy => ?_⟩
    subst hxy
    rw [List.mem_flatten] at hy
    obtain ⟨b, hb_mem, hxb⟩ := hy
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb_mem
    exact hdisj 0 (idx + 1) (by simp) (by simp; omega) (by omega) x hx hxb

theorem list_finRange_map_getElem {α : Type} (m : Nat) (f : Fin m → α) (i : Nat) (hi : i < m) :
    ((List.finRange m).map f)[i]'(by simp; omega) = f ⟨i, hi⟩ := by
  simp [List.getElem_finRange]

/-- Helper to transport `HasZeroCenteredGraceful` across `listFilterPartition` on `branchesA`. -/
theorem RootedH3Tree.zeroCentered_of_partitionA (T : RootedH3Tree) (P : BranchA → Bool)
    (h : HasZeroCenteredGraceful
      ({ branchesA := listFilterPartition T.branchesA P, starsB := T.starsB,
         starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves } : RootedH3Tree).numEdges
      ({ branchesA := listFilterPartition T.branchesA P, starsB := T.starsB,
         starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves } : RootedH3Tree).toGraph
      .center) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let T' : RootedH3Tree := { branchesA := listFilterPartition T.branchesA P, starsB := T.starsB,
                             starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
  let ⟨eA, heA⟩ := listFilterPartitionEquiv T.branchesA P
  exact T.zeroCentered_of_reindexA T' eA heA rfl rfl
    (listFilterPartition_sum T.branchesA P BranchA.numEdges).symm h

/-- Helper to transport `HasZeroCenteredGraceful` across `listMoveToFront` on `branchesA`. -/
theorem RootedH3Tree.zeroCentered_of_moveToFrontA (T : RootedH3Tree) (idx : Fin T.branchesA.length)
    (h : HasZeroCenteredGraceful
      ({ branchesA := listMoveToFront T.branchesA idx, starsB := T.starsB,
         starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves } : RootedH3Tree).numEdges
      ({ branchesA := listMoveToFront T.branchesA idx, starsB := T.starsB,
         starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves } : RootedH3Tree).toGraph
      .center) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let T' : RootedH3Tree := { branchesA := listMoveToFront T.branchesA idx, starsB := T.starsB,
                             starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
  exact T.zeroCentered_of_reindexA T' (listMoveToFrontEquiv T.branchesA idx)
    (listMoveToFront_getElem T.branchesA idx) rfl rfl
    (listMoveToFront_sum T.branchesA idx BranchA.numEdges).symm h

/-- Helper to transport `HasZeroCenteredGraceful` across `listMoveToBack` on `branchesA`. -/
theorem RootedH3Tree.zeroCentered_of_moveToBackA (T : RootedH3Tree) (idx : Fin T.branchesA.length)
    (h : HasZeroCenteredGraceful
      ({ branchesA := listMoveToBack T.branchesA idx, starsB := T.starsB,
         starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves } : RootedH3Tree).numEdges
      ({ branchesA := listMoveToBack T.branchesA idx, starsB := T.starsB,
         starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves } : RootedH3Tree).toGraph
      .center) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let T' : RootedH3Tree := { branchesA := listMoveToBack T.branchesA idx, starsB := T.starsB,
                             starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
  exact T.zeroCentered_of_reindexA T' (listMoveToBackEquiv T.branchesA idx)
    (listMoveToBack_getElem T.branchesA idx) rfl rfl
    (listMoveToBack_sum T.branchesA idx BranchA.numEdges).symm h

/-- Helper to transport `HasZeroCenteredGraceful` across `listFilterPartition` on `starsB`. -/
theorem RootedH3Tree.zeroCentered_of_partitionB (T : RootedH3Tree) (P : Nat → Bool) :
    let starsB' := listFilterPartition T.starsB P
    let hpos' : ∀ t ∈ starsB', 1 ≤ t := fun t ht => by
      dsimp [starsB', listFilterPartition] at ht
      rw [List.mem_append, List.mem_filter, List.mem_filter] at ht
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> exact T.starsB_pos t h
    HasZeroCenteredGraceful
      ({ branchesA := T.branchesA, starsB := starsB',
         starsB_pos := hpos', centerLeaves := T.centerLeaves } : RootedH3Tree).numEdges
      ({ branchesA := T.branchesA, starsB := starsB',
         starsB_pos := hpos', centerLeaves := T.centerLeaves } : RootedH3Tree).toGraph
      .center →
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  intro starsB' hpos' h
  let T' : RootedH3Tree := { branchesA := T.branchesA, starsB := starsB',
                             starsB_pos := hpos', centerLeaves := T.centerLeaves }
  let ⟨eB, heB⟩ := listFilterPartitionEquiv T.starsB P
  exact T.zeroCentered_of_reindexB T' eB heB rfl rfl
    (listFilterPartition_sum T.starsB P (fun t => 1 + t)).symm h

theorem RootedH3Tree.numEdges_pure_eq (T : RootedH3Tree) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0) :
    T.numEdges = T.branchesA.length + T.starsB.length +
      (T.branchesA.map (fun b => b.stars.length)).sum +
      T.starsB.sum +
      (T.branchesA.map (fun b => b.stars.sum)).sum := by
  unfold RootedH3Tree.numEdges
  rw [hr]
  have hA : (T.branchesA.map BranchA.numEdges).sum =
      T.branchesA.length + (T.branchesA.map (fun b => b.stars.length)).sum +
      (T.branchesA.map (fun b => b.stars.sum)).sum := by
    have hgen : ∀ (bs : List BranchA), (∀ b ∈ bs, b.p = 0) →
        (bs.map BranchA.numEdges).sum =
          bs.length + (bs.map (fun b => b.stars.length)).sum + (bs.map (fun b => b.stars.sum)).sum := by
      intro bs hbs; induction bs with
      | nil => simp
      | cons b rest ih =>
        have hb := hbs b List.mem_cons_self
        have hr' := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, BranchA.numEdges,
          BranchA.numL2, BranchA.numL3]
        omega
    exact hgen T.branchesA hp
  have hB : (T.starsB.map (fun t => 1 + t)).sum = T.starsB.length + T.starsB.sum := by
    induction T.starsB with
    | nil => simp
    | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  rw [hA, hB]; omega

/-! ## 2. `AssignedSlice` Stage-1 Transfer Engine & The 4 Zero-Balance Loops -/

/-- `AssignedSlice st0 st1 ds P` certifies that transfers from `st0` to `st1` assigned
    `ds.length` distinct `L₁` vertices satisfying `P`, giving `lbls i` exactly `ds[i]`
    distinct children inside `[st0.L, st0.R] \ [st1.L, st1.R]`. -/
def AssignedSlice {n : Nat} (st0 st1 : BagState n) (ds : List Nat)
    (P : Fin (n + 1) → Prop) : Prop :=
  BagExtends st0 st1 ∧
  ∃ (lbls : Fin ds.length → Fin (n + 1)) (kids : Fin ds.length → List (Fin (n + 1))),
    (∀ i1 i2, lbls i1 = lbls i2 → i1 = i2) ∧
    (∀ i, P (lbls i)) ∧
    (∀ i, (kids i).length = ds[i]) ∧
    (∀ i, (kids i).Nodup) ∧
    (∀ i x, x ∈ kids i →
      st0.L ≤ x.val ∧ x.val ≤ st0.R ∧ (x.val < st1.L ∨ st1.R < x.val) ∧
      x ≠ st1.tree.root ∧ st1.tree.par x = lbls i)

theorem AssignedSlice.nil {n : Nat} (st : BagState n) (P : Fin (n + 1) → Prop) :
    AssignedSlice st st [] P :=
  ⟨BagExtends.refl st,
   fun i => absurd i.isLt (Nat.not_lt_zero _),
   fun i => absurd i.isLt (Nat.not_lt_zero _),
   fun i => absurd i.isLt (Nat.not_lt_zero _),
   fun i => absurd i.isLt (Nat.not_lt_zero _),
   fun i => absurd i.isLt (Nat.not_lt_zero _),
   fun i => absurd i.isLt (Nat.not_lt_zero _),
   fun i => absurd i.isLt (Nat.not_lt_zero _)⟩

theorem AssignedSlice.weaken {n : Nat} {st0 st1 : BagState n} {ds : List Nat}
    {P1 P2 : Fin (n + 1) → Prop} (h : AssignedSlice st0 st1 ds P1)
    (himp : ∀ x, P1 x → P2 x) : AssignedSlice st0 st1 ds P2 := by
  obtain ⟨hext, lbls, kids, hinj, hP, hlen, hnd, hpar⟩ := h
  exact ⟨hext, lbls, kids, hinj, fun i => himp _ (hP i), hlen, hnd, hpar⟩

theorem AssignedSlice.append {n : Nat} {st0 st1 st2 : BagState n} {ds1 ds2 : List Nat}
    {P1 P2 P : Fin (n + 1) → Prop}
    (h1 : AssignedSlice st0 st1 ds1 P1)
    (h2 : AssignedSlice st1 st2 ds2 P2)
    (hdisj : ∀ x, P1 x → ¬ P2 x)
    (hsub1 : ∀ x, P1 x → P x)
    (hsub2 : ∀ x, P2 x → P x) :
    AssignedSlice st0 st2 (ds1 ++ ds2) P := by
  obtain ⟨hext01, lbls1, kids1, hinj1, hP1, hlen1, hnd1, hpar1⟩ := h1
  obtain ⟨hext12, lbls2, kids2, hinj2, hP2, hlen2, hnd2, hpar2⟩ := h2
  let lbls : Fin (ds1 ++ ds2).length → Fin (n + 1) := fun i =>
    if hi : i.val < ds1.length then lbls1 ⟨i.val, hi⟩
    else lbls2 ⟨i.val - ds1.length, by have h := List.length_append (as := ds1) (bs := ds2); have := i.isLt; omega⟩
  let kids : Fin (ds1 ++ ds2).length → List (Fin (n + 1)) := fun i =>
    if hi : i.val < ds1.length then kids1 ⟨i.val, hi⟩
    else kids2 ⟨i.val - ds1.length, by have h := List.length_append (as := ds1) (bs := ds2); have := i.isLt; omega⟩
  refine ⟨hext01.trans hext12, lbls, kids, ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 heq
    dsimp only [lbls] at heq
    by_cases c1 : i1.val < ds1.length <;> by_cases c2 : i2.val < ds1.length
    · rw [dite_eq_left c1, dite_eq_left c2] at heq
      have hv := congrArg Fin.val (hinj1 _ _ heq); exact Fin.ext hv
    · rw [dite_eq_left c1, dite_eq_right c2] at heq
      exact absurd (heq ▸ hP1 ⟨i1.val, c1⟩) (fun h => hdisj _ h (hP2 _))
    · rw [dite_eq_right c1, dite_eq_left c2] at heq
      exact absurd (hP1 ⟨i2.val, c2⟩) (fun h => hdisj _ h (heq ▸ hP2 _))
    · rw [dite_eq_right c1, dite_eq_right c2] at heq
      have hv := congrArg Fin.val (hinj2 _ _ heq); dsimp at hv; exact Fin.ext (by omega)
  · intro i; dsimp only [lbls]
    by_cases c : i.val < ds1.length
    · rw [dite_eq_left c]; exact hsub1 _ (hP1 _)
    · rw [dite_eq_right c]; exact hsub2 _ (hP2 _)
  · intro i; dsimp only [kids]
    by_cases c : i.val < ds1.length
    · rw [dite_eq_left c, hlen1 ⟨i.val, c⟩]
      exact (List.getElem_append_left c).symm
    · rw [dite_eq_right c, hlen2 _]
      exact (List.getElem_append_right (by omega : ds1.length ≤ i.val)).symm
  · intro i; dsimp only [kids]
    by_cases c : i.val < ds1.length
    · rw [dite_eq_left c]; exact hnd1 _
    · rw [dite_eq_right c]; exact hnd2 _
  · intro i x hx; dsimp only [kids, lbls] at hx ⊢
    by_cases c : i.val < ds1.length
    · rw [dite_eq_left c] at hx ⊢
      have p := hpar1 ⟨i.val, c⟩ x hx
      exact ⟨p.1, p.2.1,
        p.2.2.1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext12.L_le))
                     (fun h => Or.inr (Nat.lt_of_le_of_lt hext12.R_le h)),
        by rw [hext12.root_eq]; exact p.2.2.2.1,
        by rw [hext12.par_out x p.2.2.1]; exact p.2.2.2.2⟩
    · rw [dite_eq_right c] at hx ⊢
      have p := hpar2 _ x hx
      exact ⟨Nat.le_trans hext01.L_le p.1, Nat.le_trans p.2.1 hext01.R_le, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

theorem AssignedSlice.singleton {n : Nat} {st0 st1 : BagState n} {d : Nat}
    {P : Fin (n + 1) → Prop} (hext : BagExtends st0 st1)
    (u : Fin (n + 1)) (hu : P u) (ks : List (Fin (n + 1)))
    (hlen : ks.length = d) (hnd : ks.Nodup)
    (hpar : ∀ x ∈ ks, st0.L ≤ x.val ∧ x.val ≤ st0.R ∧ (x.val < st1.L ∨ st1.R < x.val) ∧
      x ≠ st1.tree.root ∧ st1.tree.par x = u) :
    AssignedSlice st0 st1 [d] P :=
  ⟨hext, fun _ => u, fun _ => ks,
   fun i1 i2 _ => Fin.ext (by have h1 : i1.val < 1 := i1.isLt; have h2 : i2.val < 1 := i2.isLt; omega),
   fun _ => hu,
   fun i => by have h0 : i.val = 0 := by have h1 : i.val < 1 := i.isLt; omega
               simp only [Fin.getElem_fin, h0, List.getElem_cons_zero]; exact hlen,
   fun _ => hnd,
   fun _ x hx => hpar x hx⟩

private theorem evenPairRL_le_bundle {n : Nat} (st : BagState n) (v z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (huv : st.cur.val + v.val = st.L + st.R + 1)
    (huz : st.cur.val + z.val = st.L + st.R + 2)
    (hv_out : v.val < st.L ∨ st.R < v.val)
    (hz_out : z.val ≤ st.L ∨ st.R < z.val) :
    ∃ (st' : BagState n) (k1 k2 : List (Fin (n + 1))),
      BagExtends st st' ∧
      st'.cur = z ∧
      st'.L = st.L + (d1 + d2) / 2 + 1 ∧
      st'.R = st.R - (d1 + d2) / 2 + 1 ∧
      k1.length = d1 ∧ k1.Nodup ∧
      (∀ x ∈ k1, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = st.cur) ∧
      k2.length = d2 ∧ k2.Nodup ∧
      (∀ x ∈ k2, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = v) := by
  have hLR := st.hLR; have hRn := st.hRn; have hcur_out := st.hcur_out
  let st1 := st.stepRaw v (st.L + 1) st.R (by omega) (by omega) (Nat.le_refl _) (by omega)
    (hv_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr h))
  let st2 := st1.stepRaw st.cur (st.L + 1 + d2 / 2) (st.R - d2 / 2)
    (by dsimp [st1, BagState.stepRaw]; omega) (by omega)
    (by dsimp [st1, BagState.stepRaw]; omega) (by dsimp [st1, BagState.stepRaw]; omega)
    (hcur_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  let st3 := st2.stepRaw z (st.L + (d1 + d2) / 2 + 1) (st.R - (d1 + d2) / 2 + 1)
    (by dsimp [st2, BagState.stepRaw]; omega) (by omega)
    (by dsimp [st2, BagState.stepRaw]; omega) (by dsimp [st2, BagState.stepRaw]; omega)
    (hz_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  let k1 := [⟨st.L, by omega⟩] ++
    finInterval n (st.L + 1 + d2 / 2) (d1 / 2) (by omega) ++
    finInterval n (st.R - (d1 + d2) / 2 + 2) (d1 / 2 - 1) (by omega)
  let k2 := finInterval n (st.L + 1) (d2 / 2) (by omega) ++
    finInterval n (st.R - d2 / 2 + 1) (d2 / 2) (by omega)
  have hext : BagExtends st st3 :=
    ((BagExtends.of_stepRaw st _ _ _ _ _ _ _ _).trans
     (BagExtends.of_stepRaw st1 _ _ _ _ _ _ _ _)).trans
    (BagExtends.of_stepRaw st2 _ _ _ _ _ _ _ _)
  refine ⟨st3, k1, k2, hext, rfl, rfl, rfl,
    by simp [k1, finInterval_length]; omega, ?_, ?_,
    by simp [k2, finInterval_length]; omega, ?_, ?_⟩
  · dsimp [k1]; rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    · intro h; simp only [List.mem_append, mem_finInterval] at h; omega
    · rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [k1, List.mem_append, List.mem_singleton, mem_finInterval] at hx
    rcases hx with (rfl | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · refine ⟨by dsimp; omega, by dsimp; omega, Or.inl (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf _ (by dsimp; omega) (by dsimp; omega)).1, ?_⟩
      dsimp only [st3, st2, st1]
      rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)),
          BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)),
          BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    · refine ⟨by omega, by omega, Or.inl (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3]
      exact st2.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [st2, BagState.stepRaw]; omega) (by omega)
    · refine ⟨by omega, by omega, Or.inr (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3]
      exact st2.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by omega) (by dsimp [st2, BagState.stepRaw]; omega)
  · dsimp [k2]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [k2, List.mem_append, mem_finInterval] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by omega, by omega, Or.inl (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3, st2]
      rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by omega)),
          BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [st1, BagState.stepRaw]; omega) (by omega)]
      rfl
    · refine ⟨by omega, by omega, Or.inr (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3, st2]
      rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by omega)),
          BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by omega) (by dsimp [st1, BagState.stepRaw]; omega)]
      rfl

private theorem evenPairLR_ge_bundle {n : Nat} (st : BagState n) (u z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (hvu : st.cur.val + u.val + 1 = st.L + st.R)
    (hvz : st.cur.val + z.val + 2 = st.L + st.R)
    (hu_out : u.val < st.L ∨ st.R < u.val)
    (hz_out : z.val < st.L ∨ st.R ≤ z.val) :
    ∃ (st' : BagState n) (k1 k2 : List (Fin (n + 1))),
      BagExtends st st' ∧
      st'.cur = z ∧
      st'.L = st.L + (d1 + d2) / 2 - 1 ∧
      st'.R = st.R - (d1 + d2) / 2 - 1 ∧
      k1.length = d1 ∧ k1.Nodup ∧
      (∀ x ∈ k1, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = st.cur) ∧
      k2.length = d2 ∧ k2.Nodup ∧
      (∀ x ∈ k2, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = u) := by
  have hLR := st.hLR; have hRn := st.hRn; have hcur_out := st.hcur_out
  let st1 := st.stepRaw u st.L (st.R - 1) (Nat.le_refl _) (by omega) (by omega) (by omega)
    (hu_out.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
  let st2 := st1.stepRaw st.cur (st.L + d2 / 2) (st.R - 1 - d2 / 2)
    (by dsimp [st1, BagState.stepRaw]; omega) (by omega)
    (by dsimp [st1, BagState.stepRaw]; omega) (by dsimp [st1, BagState.stepRaw]; omega)
    (hcur_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  let st3 := st2.stepRaw z (st.L + (d1 + d2) / 2 - 1) (st.R - (d1 + d2) / 2 - 1)
    (by dsimp [st2, BagState.stepRaw]; omega) (by omega)
    (by dsimp [st2, BagState.stepRaw]; omega) (by dsimp [st2, BagState.stepRaw]; omega)
    (hz_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  let k1 := [⟨st.R, by omega⟩] ++
    finInterval n (st.L + d2 / 2) (d1 / 2 - 1) (by omega) ++
    finInterval n (st.R - (d1 + d2) / 2) (d1 / 2) (by omega)
  let k2 := finInterval n st.L (d2 / 2) (by omega) ++
    finInterval n (st.R - d2 / 2) (d2 / 2) (by omega)
  have hext : BagExtends st st3 :=
    ((BagExtends.of_stepRaw st _ _ _ _ _ _ _ _).trans
     (BagExtends.of_stepRaw st1 _ _ _ _ _ _ _ _)).trans
    (BagExtends.of_stepRaw st2 _ _ _ _ _ _ _ _)
  refine ⟨st3, k1, k2, hext, rfl, rfl, rfl,
    by simp [k1, finInterval_length]; omega, ?_, ?_,
    by simp [k2, finInterval_length]; omega, ?_, ?_⟩
  · dsimp [k1]; rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    · intro h; simp only [List.mem_append, mem_finInterval] at h; omega
    · rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [k1, List.mem_append, List.mem_singleton, mem_finInterval] at hx
    rcases hx with (rfl | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · refine ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf _ (by dsimp; omega) (by dsimp; omega)).1, ?_⟩
      dsimp only [st3, st2, st1]
      rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)),
          BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)),
          BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    · refine ⟨by omega, by omega, Or.inl (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3]
      exact st2.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [st2, BagState.stepRaw]; omega) (by omega)
    · refine ⟨by omega, by omega, Or.inr (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3]
      exact st2.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by omega) (by dsimp [st2, BagState.stepRaw]; omega)
  · dsimp [k2]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [k2, List.mem_append, mem_finInterval] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by omega, by omega, Or.inl (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3, st2]
      rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by omega)),
          BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [st1, BagState.stepRaw]; omega) (by omega)]
      rfl
    · refine ⟨by omega, by omega, Or.inr (by dsimp [st3, BagState.stepRaw]; omega),
        (st.hbag_leaf x (by omega) (by omega)).1, ?_⟩
      dsimp only [st3, st2]
      rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by omega)),
          BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by omega) (by dsimp [st1, BagState.stepRaw]; omega)]
      rfl

/-- Single odd step RL: `cur = u` (`L + R = S`, `u + v = S + 1`), odd `d ≥ 1`, lands at `v`
    with `L' = L + (d + 1)/2`, `R' = R - (d - 1)/2`, `L' + R' = S + 1`. -/
theorem stage1StepOddRL {n : Nat} (st : BagState n) (v : Fin (n + 1)) (d S : Nat)
    (hd_pos : 1 ≤ d) (hd_odd : d % 2 = 1) (hfit : d < st.R - st.L + 1)
    (hsum : st.L + st.R = S) (huv : st.cur.val + v.val = S + 1)
    (hv_out : v.val ≤ st.L ∨ st.R < v.val) :
    ∃ st' : BagState n,
      st'.cur = v ∧
      st'.L = st.L + (d + 1) / 2 ∧
      st'.R = st.R - (d - 1) / 2 ∧
      st'.L + st'.R = S + 1 ∧
      AssignedSlice st st' [d] (fun x => x = st.cur) := by
  have hLR := st.hLR
  obtain ⟨st', ks, hext, hcur', hL', hR', hlen, hnd, hpar⟩ :=
    stepRaw_bundle st v (st.L + (d + 1) / 2) (st.R - (d - 1) / 2)
      (by omega) (by omega) (by omega) (by omega)
      (hv_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  refine ⟨st', hcur', hL', hR', by omega,
    AssignedSlice.singleton hext st.cur rfl ks (by omega) hnd (fun x hx => ?_)⟩
  have p := hpar x hx
  exact ⟨p.1, p.2.1, by rw [hL', hR']; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- Single odd step LR: `cur = v` (`L + R = S + 1`, `v + u = S`), odd `d ≥ 1`, lands at `u`
    with `L' = L + (d - 1)/2`, `R' = R - (d + 1)/2`, `L' + R' = S`. -/
theorem stage1StepOddLR {n : Nat} (st : BagState n) (u : Fin (n + 1)) (d S : Nat)
    (hd_pos : 1 ≤ d) (hd_odd : d % 2 = 1) (hfit : d < st.R - st.L + 1)
    (hsum : st.L + st.R = S + 1) (hvu : st.cur.val + u.val = S)
    (hu_out : u.val < st.L ∨ st.R ≤ u.val) :
    ∃ st' : BagState n,
      st'.cur = u ∧
      st'.L = st.L + (d - 1) / 2 ∧
      st'.R = st.R - (d + 1) / 2 ∧
      st'.L + st'.R = S ∧
      AssignedSlice st st' [d] (fun x => x = st.cur) := by
  have hLR := st.hLR
  obtain ⟨st', ks, hext, hcur', hL', hR', hlen, hnd, hpar⟩ :=
    stepRaw_bundle st u (st.L + (d - 1) / 2) (st.R - (d + 1) / 2)
      (by omega) (by omega) (by omega) (by omega)
      (hu_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  refine ⟨st', hcur', hL', hR', by omega,
    AssignedSlice.singleton hext st.cur rfl ks (by omega) hnd (fun x hx => ?_)⟩
  have p := hpar x hx
  exact ⟨p.1, p.2.1, by rw [hL', hR']; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- Lemma 4(1) even pair RL bundled into `AssignedSlice st st' [d1, d2]`.
    Allows `z.val ≤ st.L ∨ st.R < z.val` (handling `z = st.L` cleanly when `k = 0, r_prev = 0`). -/
theorem stage1StepEvenPairRL {n : Nat} (st : BagState n) (v z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (huv : st.cur.val + v.val = st.L + st.R + 1)
    (huz : st.cur.val + z.val = st.L + st.R + 2)
    (hv_out : v.val < st.L ∨ st.R < v.val)
    (hz_out : z.val ≤ st.L ∨ st.R < z.val)
    (hne : st.cur ≠ v) :
    ∃ st' : BagState n,
      st'.cur = z ∧
      st'.L = st.L + (d1 + d2) / 2 + 1 ∧
      st'.R = st.R - (d1 + d2) / 2 + 1 ∧
      st'.L + st'.R = st.L + st.R + 2 ∧
      AssignedSlice st st' [d1, d2] (fun x => x = st.cur ∨ x = v) := by
  have hLR := st.hLR
  obtain ⟨st', k1, k2, hext, hcur', hL', hR', h1len, h1nd, h1par, h2len, h2nd, h2par⟩ :=
    evenPairRL_le_bundle st v z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit huv huz hv_out hz_out
  refine ⟨st', hcur', hL', hR', by omega, hext,
    fun i => if i.val = 0 then st.cur else v,
    fun i => if i.val = 0 then k1 else k2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 h
    have hi1 : i1.val < 2 := i1.isLt; have hi2 : i2.val < 2 := i2.isLt
    by_cases c1 : i1.val = 0 <;> by_cases c2 : i2.val = 0
    · exact Fin.ext (by omega)
    · simp [c1, c2] at h; exact absurd h hne
    · simp [c1, c2] at h; exact absurd h.symm hne
    · exact Fin.ext (by omega)
  · intro i; by_cases c : i.val = 0 <;> simp [c]
  · intro i; have hi : i.val < 2 := i.isLt
    by_cases c : i.val = 0
    · simp [c, h1len]
    · have h1 : i.val = 1 := by omega
      simp [h1, h2len]
  · intro i; by_cases c : i.val = 0 <;> simp [c, h1nd, h2nd]
  · intro i x hx; by_cases c : i.val = 0 <;> simp [c] at hx ⊢
    · exact h1par x hx
    · exact h2par x hx

/-- Lemma 4(2) even pair LR bundled into `AssignedSlice st st' [d1, d2]`.
    Allows `z.val < st.L ∨ st.R ≤ z.val` (handling `z = st.R` cleanly when `k = 0`). -/
theorem stage1StepEvenPairLR {n : Nat} (st : BagState n) (u z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (hvu : st.cur.val + u.val + 1 = st.L + st.R)
    (hvz : st.cur.val + z.val + 2 = st.L + st.R)
    (hu_out : u.val < st.L ∨ st.R < u.val)
    (hz_out : z.val < st.L ∨ st.R ≤ z.val)
    (hne : st.cur ≠ u) :
    ∃ st' : BagState n,
      st'.cur = z ∧
      st'.L = st.L + (d1 + d2) / 2 - 1 ∧
      st'.R = st.R - (d1 + d2) / 2 - 1 ∧
      st'.L + st'.R + 2 = st.L + st.R ∧
      AssignedSlice st st' [d1, d2] (fun x => x = st.cur ∨ x = u) := by
  have hLR := st.hLR
  obtain ⟨st', k1, k2, hext, hcur', hL', hR', h1len, h1nd, h1par, h2len, h2nd, h2par⟩ :=
    evenPairLR_ge_bundle st u z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit hvu hvz hu_out hz_out
  refine ⟨st', hcur', hL', hR', by omega, hext,
    fun i => if i.val = 0 then st.cur else u,
    fun i => if i.val = 0 then k1 else k2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 h
    have hi1 : i1.val < 2 := i1.isLt; have hi2 : i2.val < 2 := i2.isLt
    by_cases c1 : i1.val = 0 <;> by_cases c2 : i2.val = 0
    · exact Fin.ext (by omega)
    · simp [c1, c2] at h; exact absurd h hne
    · simp [c1, c2] at h; exact absurd h.symm hne
    · exact Fin.ext (by omega)
  · intro i; by_cases c : i.val = 0 <;> simp [c]
  · intro i; have hi : i.val < 2 := i.isLt
    by_cases c : i.val = 0
    · simp [c, h1len]
    · have h1 : i.val = 1 := by omega
      simp [h1, h2len]
  · intro i; by_cases c : i.val = 0 <;> simp [c, h1nd, h2nd]
  · intro i x hx; by_cases c : i.val = 0 <;> simp [c] at hx ⊢
    · exact h1par x hx
    · exact h2par x hx

/-- **Zero-Balance Loop 1 (RL Even 4-Tuples)**: Consumes `4 * k` even degrees starting from
    `cur = r0` (`r0 + l0 = S + 1`, `L + R = S`), ending at `cur = r0 - 2*k` with sum `S`. -/
theorem stage1Even4TuplesRL {n : Nat} :
    ∀ (k : Nat) (st : BagState n) (l0 r0 S : Nat) (ds : List Nat),
      ds.length = 4 * k →
      (∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0) →
      ds.sum < st.R - st.L + 1 →
      l0 + 2 * k ≤ st.L → st.R < r0 + 1 - 2 * k → r0 ≤ n →
      st.cur.val = r0 → st.L + st.R = S → r0 + l0 = S + 1 →
      ∃ st' : BagState n,
        st'.cur.val = r0 - 2 * k ∧
        st'.L = st.L + ds.sum / 2 ∧
        st'.R = st.R - ds.sum / 2 ∧
        st'.L + st'.R = S ∧
        AssignedSlice st st' ds
          (fun x => (l0 ≤ x.val ∧ x.val < l0 + 2 * k) ∨ (r0 + 1 - 2 * k ≤ x.val ∧ x.val ≤ r0))
  | 0, st, l0, r0, S, ds, hlen, _, _, _, _, _, hcur, hsum, _ => by
    have hnil : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨st, by omega, by simp, by simp, hsum, AssignedSlice.nil st _⟩
  | k + 1, st, l0, r0, S, ds, hlen, hev, hfit, hL, hR, hrn, hcur, hsum, hrl => by
    rcases ds with _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    · have hLR := st.hLR; have hRn := st.hRn
      have hd1 := hev d1 (by simp)
      have hd2 := hev d2 (by simp)
      have hd3 := hev d3 (by simp)
      have hd4 := hev d4 (by simp)
      have hrest_ev : ∀ d ∈ rest, 2 ≤ d ∧ d % 2 = 0 := fun d hd => hev d (by simp [hd])
      have hrest_len : rest.length = 4 * k := by simp at hlen; omega
      have hds_sum : (d1 :: d2 :: d3 :: d4 :: rest).sum = d1 + d2 + d3 + d4 + rest.sum := by
        simp; omega
      have hrest_sum_ev : rest.sum % 2 = 0 := by
        have := list_sum_half_eq_half_sum rest (fun d hd => (hrest_ev d hd).2); omega
      let vl0 : Fin (n + 1) := ⟨l0, by omega⟩
      let vl1 : Fin (n + 1) := ⟨l0 + 1, by omega⟩
      let vr1 : Fin (n + 1) := ⟨r0 - 1, by omega⟩
      let vr2 : Fin (n + 1) := ⟨r0 - 2, by omega⟩
      obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
        stage1StepEvenPairRL st vl0 vl1 d1 d2 hd1.1 hd1.2 hd2.1 hd2.2 (by omega)
          (by rw [hcur]; dsimp [vl0]; omega) (by rw [hcur]; dsimp [vl1]; omega)
          (Or.inl (by dsimp [vl0]; omega)) (Or.inl (by dsimp [vl1]; omega))
          (by intro h; have := congrArg Fin.val h; rw [hcur] at this; dsimp [vl0] at this; omega)
      have hLR1 := st1.hLR
      obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
        stage1StepEvenPairLR st1 vr1 vr2 d3 d4 hd3.1 hd3.2 hd4.1 hd4.2 (by omega)
          (by rw [hcur1]; dsimp [vl1, vr1]; omega) (by rw [hcur1]; dsimp [vl1, vr2]; omega)
          (Or.inr (by dsimp [vr1]; omega)) (Or.inr (by dsimp [vr2]; omega))
          (by intro h; have := congrArg Fin.val h; rw [hcur1] at this; dsimp [vl1, vr1] at this; omega)
      have hsl12 : AssignedSlice st st2 [d1, d2, d3, d4]
          (fun x => (l0 ≤ x.val ∧ x.val < l0 + 2) ∨ (r0 - 1 ≤ x.val ∧ x.val ≤ r0)) :=
        hsl1.append hsl2
          (fun x hx1 hx2 => by
            rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2
            · have := congrArg Fin.val h2; rw [hcur, hcur1] at this; dsimp [vl1] at this; omega
            · have := congrArg Fin.val h2; rw [hcur] at this; dsimp [vr1] at this; omega
            · have := congrArg Fin.val h2; rw [hcur1] at this; dsimp [vl0, vl1] at this; omega
            · have := congrArg Fin.val h2; dsimp [vl0, vr1] at this; omega)
          (fun x hx => by
            rcases hx with rfl | rfl
            · right; rw [hcur]; omega
            · left; dsimp [vl0]; omega)
          (fun x hx => by
            rcases hx with rfl | rfl
            · left; rw [hcur1]; dsimp [vl1]; omega
            · right; dsimp [vr1]; omega)
      obtain ⟨st', hcur', hL', hR', hsum', hsl_rest⟩ :=
        stage1Even4TuplesRL k st2 (l0 + 2) (r0 - 2) S rest hrest_len hrest_ev (by omega)
          (by omega) (by omega) (by omega) (by rw [hcur2]) (by omega) (by omega)
      refine ⟨st', by omega, by omega, by omega, hsum', ?_⟩
      exact hsl12.append hsl_rest
        (fun x hx1 hx2 => by omega)
        (fun x hx => by omega)
        (fun x hx => by omega)

/-- **Zero-Balance Loop 2 (LR Even 4-Tuples)**: Consumes `4 * k` even degrees starting from
    `cur = l0` (`l0 + r0 = S - 1`, `L + R = S`), ending at `cur = l0 + 2*k` with sum `S`. -/
theorem stage1Even4TuplesLR {n : Nat} :
    ∀ (k : Nat) (st : BagState n) (l0 r0 S : Nat) (ds : List Nat),
      ds.length = 4 * k →
      (∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0) →
      ds.sum < st.R - st.L + 1 →
      l0 + 2 * k ≤ st.L → st.R < r0 + 1 - 2 * k → r0 ≤ n →
      st.cur.val = l0 → st.L + st.R = S → l0 + r0 + 1 = S →
      ∃ st' : BagState n,
        st'.cur.val = l0 + 2 * k ∧
        st'.L = st.L + ds.sum / 2 ∧
        st'.R = st.R - ds.sum / 2 ∧
        st'.L + st'.R = S ∧
        AssignedSlice st st' ds
          (fun x => (l0 ≤ x.val ∧ x.val < l0 + 2 * k) ∨ (r0 + 1 - 2 * k ≤ x.val ∧ x.val ≤ r0))
  | 0, st, l0, r0, S, ds, hlen, _, _, _, _, _, hcur, hsum, _ => by
    have hnil : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨st, by omega, by simp, by simp, hsum, AssignedSlice.nil st _⟩
  | k + 1, st, l0, r0, S, ds, hlen, hev, hfit, hL, hR, hrn, hcur, hsum, hlr => by
    rcases ds with _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    · have hLR := st.hLR; have hRn := st.hRn
      have hd1 := hev d1 (by simp)
      have hd2 := hev d2 (by simp)
      have hd3 := hev d3 (by simp)
      have hd4 := hev d4 (by simp)
      have hrest_ev : ∀ d ∈ rest, 2 ≤ d ∧ d % 2 = 0 := fun d hd => hev d (by simp [hd])
      have hrest_len : rest.length = 4 * k := by simp at hlen; omega
      have hds_sum : (d1 :: d2 :: d3 :: d4 :: rest).sum = d1 + d2 + d3 + d4 + rest.sum := by
        simp; omega
      have hrest_sum_ev : rest.sum % 2 = 0 := by
        have := list_sum_half_eq_half_sum rest (fun d hd => (hrest_ev d hd).2); omega
      let vr0 : Fin (n + 1) := ⟨r0, by omega⟩
      let vr1 : Fin (n + 1) := ⟨r0 - 1, by omega⟩
      let vl1 : Fin (n + 1) := ⟨l0 + 1, by omega⟩
      let vl2 : Fin (n + 1) := ⟨l0 + 2, by omega⟩
      obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
        stage1StepEvenPairLR st vr0 vr1 d1 d2 hd1.1 hd1.2 hd2.1 hd2.2 (by omega)
          (by rw [hcur]; dsimp [vr0]; omega) (by rw [hcur]; dsimp [vr1]; omega)
          (Or.inr (by dsimp [vr0]; omega)) (Or.inr (by dsimp [vr1]; omega))
          (by intro h; have := congrArg Fin.val h; rw [hcur] at this; dsimp [vr0] at this; omega)
      have hLR1 := st1.hLR
      obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
        stage1StepEvenPairRL st1 vl1 vl2 d3 d4 hd3.1 hd3.2 hd4.1 hd4.2 (by omega)
          (by rw [hcur1]; dsimp [vr1, vl1]; omega) (by rw [hcur1]; dsimp [vr1, vl2]; omega)
          (Or.inl (by dsimp [vl1]; omega)) (Or.inl (by dsimp [vl2]; omega))
          (by intro h; have := congrArg Fin.val h; rw [hcur1] at this; dsimp [vr1, vl1] at this; omega)
      have hsl12 : AssignedSlice st st2 [d1, d2, d3, d4]
          (fun x => (l0 ≤ x.val ∧ x.val < l0 + 2) ∨ (r0 - 1 ≤ x.val ∧ x.val ≤ r0)) :=
        hsl1.append hsl2
          (fun x hx1 hx2 => by
            rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2
            · have := congrArg Fin.val h2; rw [hcur, hcur1] at this; dsimp [vr1] at this; omega
            · have := congrArg Fin.val h2; rw [hcur] at this; dsimp [vl1] at this; omega
            · have := congrArg Fin.val h2; rw [hcur1] at this; dsimp [vr0, vr1] at this; omega
            · have := congrArg Fin.val h2; dsimp [vr0, vl1] at this; omega)
          (fun x hx => by
            rcases hx with rfl | rfl
            · left; rw [hcur]; omega
            · right; dsimp [vr0]; omega)
          (fun x hx => by
            rcases hx with rfl | rfl
            · right; rw [hcur1]; dsimp [vr1]; omega
            · left; dsimp [vl1]; omega)
      obtain ⟨st', hcur', hL', hR', hsum', hsl_rest⟩ :=
        stage1Even4TuplesLR k st2 (l0 + 2) (r0 - 2) S rest hrest_len hrest_ev (by omega)
          (by omega) (by omega) (by omega) (by rw [hcur2]) (by omega) (by omega)
      refine ⟨st', by omega, by omega, by omega, hsum', ?_⟩
      exact hsl12.append hsl_rest
        (fun x hx1 hx2 => by omega)
        (fun x hx => by omega)
        (fun x hx => by omega)

/-- **Zero-Balance Loop 3 (RL Odd Pairs)**: Consumes `2 * k` odd degrees starting from
    `cur = r0` (`r0 + l0 = S + 1`, `L + R = S`), ending at `cur = r0 - k` with sum `S`. -/
theorem stage1OddPairsRL {n : Nat} :
    ∀ (k : Nat) (st : BagState n) (l0 r0 S : Nat) (ds : List Nat),
      ds.length = 2 * k →
      (∀ d ∈ ds, 1 ≤ d ∧ d % 2 = 1) →
      ds.sum < st.R - st.L + 1 →
      l0 + k ≤ st.L → st.R < r0 + 1 - k → r0 ≤ n →
      st.cur.val = r0 → st.L + st.R = S → r0 + l0 = S + 1 →
      ∃ st' : BagState n,
        st'.cur.val = r0 - k ∧
        st'.L = st.L + ds.sum / 2 ∧
        st'.R = st.R - ds.sum / 2 ∧
        st'.L + st'.R = S ∧
        AssignedSlice st st' ds
          (fun x => (l0 ≤ x.val ∧ x.val < l0 + k) ∨ (r0 + 1 - k ≤ x.val ∧ x.val ≤ r0))
  | 0, st, l0, r0, S, ds, hlen, _, _, _, _, _, hcur, hsum, _ => by
    have hnil : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨st, by omega, by simp, by simp, hsum, AssignedSlice.nil st _⟩
  | k + 1, st, l0, r0, S, ds, hlen, hodd, hfit, hL, hR, hrn, hcur, hsum, hrl => by
    rcases ds with _ | ⟨d1, _ | ⟨d2, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hLR := st.hLR; have hRn := st.hRn
      have hd1 := hodd d1 (by simp)
      have hd2 := hodd d2 (by simp)
      have hrest_odd : ∀ d ∈ rest, 1 ≤ d ∧ d % 2 = 1 := fun d hd => hodd d (by simp [hd])
      have hrest_len : rest.length = 2 * k := by simp at hlen; omega
      have hrest_sum_ev : rest.sum % 2 = 0 := by
        have := list_sum_map_mod2_const rest 1 (fun d hd => (hrest_odd d hd).2); omega
      have hds_sum : (d1 :: d2 :: rest).sum = d1 + d2 + rest.sum := by simp; omega
      let vl0 : Fin (n + 1) := ⟨l0, by omega⟩
      let vr1 : Fin (n + 1) := ⟨r0 - 1, by omega⟩
      obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
        stage1StepOddRL st vl0 d1 S hd1.1 hd1.2 (by omega) hsum
          (by rw [hcur]; dsimp [vl0]; omega) (Or.inl (by dsimp [vl0]; omega))
      have hLR1 := st1.hLR
      obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
        stage1StepOddLR st1 vr1 d2 S hd2.1 hd2.2 (by omega) hsum1
          (by rw [hcur1]; dsimp [vl0, vr1]; omega) (Or.inr (by dsimp [vr1]; omega))
      have hsl12 : AssignedSlice st st2 [d1, d2] (fun x => x.val = l0 ∨ x.val = r0) :=
        hsl1.append hsl2
          (fun x hx1 hx2 => by
            subst hx1; have := congrArg Fin.val hx2; rw [hcur, hcur1] at this; dsimp [vl0] at this; omega)
          (fun x hx => by subst hx; right; exact hcur)
          (fun x hx => by subst hx; left; rw [hcur1])
      obtain ⟨st', hcur', hL', hR', hsum', hsl_rest⟩ :=
        stage1OddPairsRL k st2 (l0 + 1) (r0 - 1) S rest hrest_len hrest_odd (by omega)
          (by omega) (by omega) (by omega) (by rw [hcur2]) hsum2 (by omega)
      refine ⟨st', by omega, by omega, by omega, hsum', ?_⟩
      exact hsl12.append hsl_rest
        (fun x hx1 hx2 => by omega)
        (fun x hx => by omega)
        (fun x hx => by omega)

/-- **Zero-Balance Loop 4 (LR Odd Pairs)**: Consumes `2 * k` odd degrees starting from
    `cur = l0` (`l0 + r0 = S - 1`, `L + R = S`), ending at `cur = l0 + k` with sum `S`. -/
theorem stage1OddPairsLR {n : Nat} :
    ∀ (k : Nat) (st : BagState n) (l0 r0 S : Nat) (ds : List Nat),
      ds.length = 2 * k →
      (∀ d ∈ ds, 1 ≤ d ∧ d % 2 = 1) →
      ds.sum < st.R - st.L + 1 →
      l0 + k ≤ st.L → st.R < r0 + 1 - k → r0 ≤ n →
      st.cur.val = l0 → st.L + st.R = S → l0 + r0 + 1 = S →
      ∃ st' : BagState n,
        st'.cur.val = l0 + k ∧
        st'.L = st.L + ds.sum / 2 ∧
        st'.R = st.R - ds.sum / 2 ∧
        st'.L + st'.R = S ∧
        AssignedSlice st st' ds
          (fun x => (l0 ≤ x.val ∧ x.val < l0 + k) ∨ (r0 + 1 - k ≤ x.val ∧ x.val ≤ r0))
  | 0, st, l0, r0, S, ds, hlen, _, _, _, _, _, hcur, hsum, _ => by
    have hnil : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨st, by omega, by simp, by simp, hsum, AssignedSlice.nil st _⟩
  | k + 1, st, l0, r0, S, ds, hlen, hodd, hfit, hL, hR, hrn, hcur, hsum, hlr => by
    rcases ds with _ | ⟨d1, _ | ⟨d2, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hLR := st.hLR; have hRn := st.hRn
      have hd1 := hodd d1 (by simp)
      have hd2 := hodd d2 (by simp)
      have hrest_odd : ∀ d ∈ rest, 1 ≤ d ∧ d % 2 = 1 := fun d hd => hodd d (by simp [hd])
      have hrest_len : rest.length = 2 * k := by simp at hlen; omega
      have hrest_sum_ev : rest.sum % 2 = 0 := by
        have := list_sum_map_mod2_const rest 1 (fun d hd => (hrest_odd d hd).2); omega
      have hds_sum : (d1 :: d2 :: rest).sum = d1 + d2 + rest.sum := by simp; omega
      let vr0 : Fin (n + 1) := ⟨r0, by omega⟩
      let vl1 : Fin (n + 1) := ⟨l0 + 1, by omega⟩
      obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
        stage1StepOddLR st vr0 d1 (S - 1) hd1.1 hd1.2 (by omega) (by omega)
          (by rw [hcur]; dsimp [vr0]; omega) (Or.inr (by dsimp [vr0]; omega))
      have hLR1 := st1.hLR
      obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
        stage1StepOddRL st1 vl1 d2 (S - 1) hd2.1 hd2.2 (by omega) hsum1
          (by rw [hcur1]; dsimp [vr0, vl1]; omega) (Or.inl (by dsimp [vl1]; omega))
      have hsl12 : AssignedSlice st st2 [d1, d2] (fun x => x.val = l0 ∨ x.val = r0) :=
        hsl1.append hsl2
          (fun x hx1 hx2 => by
            subst hx1; have := congrArg Fin.val hx2; rw [hcur, hcur1] at this; dsimp [vr0] at this; omega)
          (fun x hx => by subst hx; left; exact hcur)
          (fun x hx => by subst hx; right; rw [hcur1])
      obtain ⟨st', hcur', hL', hR', hsum', hsl_rest⟩ :=
        stage1OddPairsLR k st2 (l0 + 1) (r0 - 1) S rest hrest_len hrest_odd (by omega)
          (by omega) (by omega) (by omega) (by rw [hcur2]) (by omega) (by omega)
      refine ⟨st', by omega, by omega, by omega, hsum', ?_⟩
      exact hsl12.append hsl_rest
        (fun x hx1 hx2 => by omega)
        (fun x hx => by omega)
        (fun x hx => by omega)

/-- Odd number `t = 2*k + 1` of alternating Lemma 4 pairs starting RL: consumes `4*k + 2`
    even degrees from `cur = r0` (`r0 + l0 = S + 1`, `L + R = S`), landing at `cur = l0 + 2*k + 1`
    with `L' = L + sum/2 + 1`, `R' = R - sum/2 + 1`, `L' + R' = S + 2`. -/
theorem stage1EvenAltOddCountRL {n : Nat} (k : Nat) (st : BagState n) (l0 r0 S : Nat) (ds : List Nat)
    (hlen : ds.length = 4 * k + 2)
    (hev : ∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0)
    (hfit : ds.sum < st.R - st.L + 1)
    (hL : l0 + (2 * k + 1) ≤ st.L)
    (_hR : st.R < r0 + 1 - (2 * k + 1)) (hrn : r0 ≤ n)
    (hcur : st.cur.val = r0) (hsum : st.L + st.R = S) (hrl : r0 + l0 = S + 1) :
    ∃ st' : BagState n,
      st'.cur.val = l0 + 2 * k + 1 ∧
      st'.L = st.L + ds.sum / 2 + 1 ∧
      st'.R = st.R - ds.sum / 2 + 1 ∧
      st'.L + st'.R = S + 2 ∧
      AssignedSlice st st' ds
        (fun x => (l0 ≤ x.val ∧ x.val < l0 + (2 * k + 1)) ∨ (r0 + 1 - (2 * k + 1) ≤ x.val ∧ x.val ≤ r0)) := by
  have hLR := st.hLR; have hRn := st.hRn
  let ds1 := ds.take (4 * k)
  let ds2 := ds.drop (4 * k)
  have hsplit : ds1 ++ ds2 = ds := List.take_append_drop _ _
  have hlen1 : ds1.length = 4 * k := by dsimp [ds1]; rw [List.length_take]; omega
  have hlen2 : ds2.length = 2 := by dsimp [ds2]; rw [List.length_drop]; omega
  have hev1 : ∀ d ∈ ds1, 2 ≤ d ∧ d % 2 = 0 := fun d hd => hev d (hsplit ▸ List.mem_append_left _ hd)
  have hev2 : ∀ d ∈ ds2, 2 ≤ d ∧ d % 2 = 0 := fun d hd => hev d (hsplit ▸ List.mem_append_right _ hd)
  have hsum_sp : ds1.sum + ds2.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  have hs1_ev : ds1.sum % 2 = 0 := by have := list_sum_half_eq_half_sum ds1 (fun d hd => (hev1 d hd).2); omega
  rcases hds2_eq : ds2 with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hds2_eq] at hlen2; simp at hlen2
  · rw [hds2_eq] at hlen2; simp at hlen2
  · have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by
      rw [hds2_eq] at hlen2; simp only [List.length_cons] at hlen2; omega)
    subst hrest_nil
    have ha := hev2 a (by rw [hds2_eq]; simp)
    have hb := hev2 b (by rw [hds2_eq]; simp)
    have hds2_sum : ds2.sum = a + b := by rw [hds2_eq]; simp
    obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
      stage1Even4TuplesRL k st l0 r0 S ds1 hlen1 hev1 (by omega)
        (by omega) (by omega) hrn hcur hsum hrl
    have hLR1 := st1.hLR
    let v : Fin (n + 1) := ⟨l0 + 2 * k, by omega⟩
    let z : Fin (n + 1) := ⟨l0 + 2 * k + 1, by omega⟩
    obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
      stage1StepEvenPairRL st1 v z a b ha.1 ha.2 hb.1 hb.2 (by omega)
        (by rw [hcur1]; dsimp [v]; omega) (by rw [hcur1]; dsimp [z]; omega)
        (Or.inl (by dsimp [v]; omega)) (Or.inl (by dsimp [z]; omega))
        (by intro h; have := congrArg Fin.val h; rw [hcur1] at this; dsimp [v] at this; omega)
    refine ⟨st2, by rw [hcur2], by omega, by omega, by omega, ?_⟩
    rw [← hsplit, hds2_eq]
    exact hsl1.append hsl2
      (fun x hx1 hx2 => by
        rcases hx2 with rfl | rfl
        · rw [hcur1] at hx1; omega
        · dsimp [v] at hx1; omega)
      (fun x hx => by omega)
      (fun x hx => by
        rcases hx with rfl | rfl
        · right; rw [hcur1]; omega
        · left; dsimp [v]; omega)

/-- Odd number `t = 2*k + 1` of alternating Lemma 4 pairs starting LR: consumes `4*k + 2`
    even degrees from `cur = l0` (`l0 + r0 = S - 1`, `L + R = S`), landing at `cur = r0 - 2*k - 1`
    with `L' = L + sum/2 - 1`, `R' = R - sum/2 - 1`, `L' + R' = S - 2`. -/
theorem stage1EvenAltOddCountLR {n : Nat} (k : Nat) (st : BagState n) (l0 r0 S : Nat) (ds : List Nat)
    (hlen : ds.length = 4 * k + 2)
    (hev : ∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0)
    (hfit : ds.sum < st.R - st.L + 1)
    (hL : l0 + (2 * k + 1) ≤ st.L)
    (_hR : st.R ≤ r0 - (2 * k + 1)) (hrn : r0 ≤ n)
    (hcur : st.cur.val = l0) (hsum : st.L + st.R = S) (hlr : l0 + r0 + 1 = S) :
    ∃ st' : BagState n,
      st'.cur.val = r0 - (2 * k + 1) ∧
      st'.L = st.L + ds.sum / 2 - 1 ∧
      st'.R = st.R - ds.sum / 2 - 1 ∧
      st'.L + st'.R + 2 = S ∧
      AssignedSlice st st' ds
        (fun x => (l0 ≤ x.val ∧ x.val < l0 + (2 * k + 1)) ∨ (r0 + 1 - (2 * k + 1) ≤ x.val ∧ x.val ≤ r0)) := by
  have hLR := st.hLR; have hRn := st.hRn
  let ds1 := ds.take (4 * k)
  let ds2 := ds.drop (4 * k)
  have hsplit : ds1 ++ ds2 = ds := List.take_append_drop _ _
  have hlen1 : ds1.length = 4 * k := by dsimp [ds1]; rw [List.length_take]; omega
  have hlen2 : ds2.length = 2 := by dsimp [ds2]; rw [List.length_drop]; omega
  have hev1 : ∀ d ∈ ds1, 2 ≤ d ∧ d % 2 = 0 := fun d hd => hev d (hsplit ▸ List.mem_append_left _ hd)
  have hev2 : ∀ d ∈ ds2, 2 ≤ d ∧ d % 2 = 0 := fun d hd => hev d (hsplit ▸ List.mem_append_right _ hd)
  have hsum_sp : ds1.sum + ds2.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  have hs1_ev : ds1.sum % 2 = 0 := by have := list_sum_half_eq_half_sum ds1 (fun d hd => (hev1 d hd).2); omega
  rcases hds2_eq : ds2 with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hds2_eq] at hlen2; simp at hlen2
  · rw [hds2_eq] at hlen2; simp at hlen2
  · have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by
      rw [hds2_eq] at hlen2; simp only [List.length_cons] at hlen2; omega)
    subst hrest_nil
    have ha := hev2 a (by rw [hds2_eq]; simp)
    have hb := hev2 b (by rw [hds2_eq]; simp)
    have hds2_sum : ds2.sum = a + b := by rw [hds2_eq]; simp
    obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
      stage1Even4TuplesLR k st l0 r0 S ds1 hlen1 hev1 (by omega)
        (by omega) (by omega) hrn hcur hsum hlr
    have hLR1 := st1.hLR
    let u : Fin (n + 1) := ⟨r0 - 2 * k, by omega⟩
    let z : Fin (n + 1) := ⟨r0 - (2 * k + 1), by omega⟩
    obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
      stage1StepEvenPairLR st1 u z a b ha.1 ha.2 hb.1 hb.2 (by omega)
        (by rw [hcur1]; dsimp [u]; omega) (by rw [hcur1]; dsimp [z]; omega)
        (Or.inr (by dsimp [u]; omega)) (Or.inr (by dsimp [z]; omega))
        (by intro h; have := congrArg Fin.val h; rw [hcur1] at this; dsimp [u] at this; omega)
    refine ⟨st2, by rw [hcur2], by omega, by omega, by omega, ?_⟩
    rw [← hsplit, hds2_eq]
    exact hsl1.append hsl2
      (fun x hx1 hx2 => by
        rcases hx2 with rfl | rfl
        · rw [hcur1] at hx1; omega
        · dsimp [u] at hx1; omega)
      (fun x hx => by omega)
      (fun x hx => by
        rcases hx with rfl | rfl
        · left; rw [hcur1]; omega
        · right; dsimp [u]; omega)

/-! ## 3. Master Pigeonhole Bridge & Proposition 3.1 (Unified Odd-Block Engine) -/

theorem list_sum_finRange_map {α : Type} (l : List α) (f : α → Nat) :
    ((List.finRange l.length).map (fun i => f l[i])).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change ((List.finRange (t.length + 1)).map (fun i : Fin (t.length + 1) => f (a :: t)[i])).sum =
      (List.map f (a :: t)).sum
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, List.map_cons, List.sum_cons]
    have hcomp : ((fun i : Fin (t.length + 1) => f (a :: t)[i]) ∘ Fin.succ) =
        (fun i : Fin t.length => f t[i]) := by
      funext i; rfl
    rw [hcomp, ih]; rfl

theorem list_flatten_sum_eq_sum_map :
    ∀ (l : List (List Nat)), l.flatten.sum = (l.map List.sum).sum
  | [] => rfl
  | a :: t => by simp [list_flatten_sum_eq_sum_map t]

/-- **Master Pigeonhole Assignment Bridge**: Given distinct `L₁` vertices `lbls` whose
    child lists `kids i` (lengths matching `(remA[i]).stars.length`) all land in a `Nodup`
    target list `U` of size `∑ (remA[i]).stars.length` with `par x = lbls i`, builds
    `sRem : Fin (n + 1) → Nat` matching `(remA[i]).stars[j]` on every `(kids i)[j]`,
    preserving total `L₃`-sum on `U`, and inheriting any predicate `P` from `remA`. -/
theorem assignedSlice_pigeonhole {n : Nat} (remA : List BranchA)
    (par : Fin (n + 1) → Fin (n + 1))
    (lbls : Fin remA.length → Fin (n + 1))
    (kids : Fin remA.length → List (Fin (n + 1)))
    (U : List (Fin (n + 1)))
    (hU_nd : U.Nodup)
    (hU_len : U.length = (remA.map (fun b => b.stars.length)).sum)
    (hinj : ∀ i1 i2, lbls i1 = lbls i2 → i1 = i2)
    (hk_len : ∀ i, (kids i).length = (remA[i]).stars.length)
    (hk_nd : ∀ i, (kids i).Nodup)
    (hk_mem : ∀ i x, x ∈ kids i → x ∈ U ∧ par x = lbls i) :
    ∃ sRem : Fin (n + 1) → Nat,
      (U.map sRem).sum = (remA.map (fun b => b.stars.sum)).sum ∧
      (∀ P : Nat → Prop, (∀ b ∈ remA, ∀ s ∈ b.stars, P s) → ∀ w ∈ U, P (sRem w)) ∧
      (∀ (i : Fin remA.length) (j : Fin (remA[i]).stars.length) (hj : j.val < (kids i).length),
        sRem ((kids i)[j.val]'hj) = (remA[i]).stars[j]) := by
  let xs : List (List (Fin (n + 1))) := (List.finRange remA.length).map kids
  let ys : List (List Nat) := (List.finRange remA.length).map (fun i => (remA[i]).stars)
  let W_all := xs.flatten
  let S_all := ys.flatten
  have hxs_len : xs.length = remA.length := by simp [xs]
  have hys_len : ys.length = remA.length := by simp [ys]
  have hinner : ∀ (i : Nat) (hi : i < xs.length),
      (xs[i]'hi).length = (ys[i]'(by omega)).length := fun i hi => by
    have hi' : i < remA.length := by omega
    simp only [xs, ys, list_finRange_map_getElem remA.length _ i hi']
    exact hk_len ⟨i, hi'⟩
  have hW_len : W_all.length = (remA.map (fun b => b.stars.length)).sum := by
    dsimp [W_all, xs]
    rw [list_flatten_length_eq_sum_map, List.map_map]
    have hcomp : (List.length ∘ kids) = (fun i : Fin remA.length => (remA[i]).stars.length) := by
      funext i; exact hk_len i
    rw [hcomp]; exact list_sum_finRange_map remA (fun b => b.stars.length)
  have hS_len : S_all.length = (remA.map (fun b => b.stars.length)).sum := by
    dsimp [S_all, ys]
    rw [list_flatten_length_eq_sum_map, List.map_map]
    exact list_sum_finRange_map remA (fun b => b.stars.length)
  have hS_sum : S_all.sum = (remA.map (fun b => b.stars.sum)).sum := by
    dsimp [S_all, ys]
    rw [list_flatten_sum_eq_sum_map, List.map_map]
    exact list_sum_finRange_map remA (fun b => b.stars.sum)
  have hW_nd : W_all.Nodup := by
    apply list_flatten_nodup_of_pairwise xs
    · intro i hi; have hi' : i < remA.length := by omega
      simp only [xs, list_finRange_map_getElem remA.length _ i hi']; exact hk_nd ⟨i, hi'⟩
    · intro i j hi hj hne x hxi hxj
      have hi' : i < remA.length := by omega
      have hj' : j < remA.length := by omega
      simp only [xs, list_finRange_map_getElem remA.length _ i hi'] at hxi
      simp only [xs, list_finRange_map_getElem remA.length _ j hj'] at hxj
      have hp1 := (hk_mem ⟨i, hi'⟩ x hxi).2
      have hp2 := (hk_mem ⟨j, hj'⟩ x hxj).2
      have := congrArg Fin.val (hinj ⟨i, hi'⟩ ⟨j, hj'⟩ (hp1.symm.trans hp2))
      dsimp at this; omega
  have hW_sub : ∀ x ∈ W_all, x ∈ U := by
    intro x hx; dsimp [W_all, xs] at hx
    rw [List.mem_flatten] at hx
    obtain ⟨ks, hks_mem, hxks⟩ := hx
    rw [List.mem_map] at hks_mem
    obtain ⟨i, _, rfl⟩ := hks_mem
    exact (hk_mem i x hxks).1
  have ⟨hU_sub_W, hperm_sum⟩ := list_perm_props_of_sub_eq_len W_all U hW_nd hU_nd (by omega) hW_sub
  let sRem := assignList W_all S_all
  refine ⟨sRem, ?_, ?_, ?_⟩
  · rw [← hperm_sum sRem]
    dsimp [sRem]; rw [assignList_sum W_all S_all hW_nd (by omega), hS_sum]
  · intro P hP w hw
    have hPall : ∀ s ∈ S_all, P s := by
      intro s hs; dsimp [S_all, ys] at hs
      rw [List.mem_flatten] at hs
      obtain ⟨ss, hss_mem, hsss⟩ := hs
      rw [List.mem_map] at hss_mem
      obtain ⟨i, _, rfl⟩ := hss_mem
      exact hP (remA[i]) (List.getElem_mem _) s hsss
    exact assignList_forall W_all S_all hW_nd (by omega) hPall w (hU_sub_W w hw)
  · intro i j hj
    have hi_xs : i.val < xs.length := by omega
    have hj_xs : j.val < (xs[i.val]'hi_xs).length := by
      simp only [xs, list_finRange_map_getElem remA.length _ i.val i.isLt]; exact hj
    obtain ⟨k, hkx, hky, heqx, heqy⟩ :=
      flatten_getElem_eq xs ys (by omega) hinner i.val hi_xs j.val hj_xs
    have heqx' : W_all[k]'hkx = (kids i)[j.val]'hj := by
      simpa only [W_all, xs, list_finRange_map_getElem remA.length _ i.val i.isLt] using heqx
    have heqy' : S_all[k]'hky = (remA[i]).stars[j] := by
      simpa only [S_all, ys, list_finRange_map_getElem remA.length _ i.val i.isLt, Fin.eta, Fin.getElem_fin] using heqy
    rw [← heqx']; dsimp [sRem]
    rw [assignList_getElem W_all S_all hW_nd (by omega) k hkx]
    exact heqy'

/-- Postcondition of Proposition 3.1 (Unified Odd-Block Engine). -/
def Prop31Result {n : Nat} (st : BagState n) (wL0 wR0 L_start R_end r_prev : Nat)
    (hL_prev : wL0 + r_prev ≤ n + 1) (hR_prev : wR0 + 1 - r_prev + r_prev ≤ n + 1)
    (prevS : Fin (n + 1) → Nat) (remA : List BranchA) : Prop :=
  ∃ (G : GracefulParentTree n)
    (lbls : Fin remA.length → Fin (n + 1))
    (kids : Fin remA.length → List (Fin (n + 1))),
    TreeExtendsBag st G ∧
    (∀ i1 i2, lbls i1 = lbls i2 → i1 = i2) ∧
    (∀ i, (L_start ≤ (lbls i).val ∧ (lbls i).val < wL0) ∨
          (wR0 + 1 ≤ (lbls i).val ∧ (lbls i).val ≤ R_end)) ∧
    (∀ i, (kids i).length = (remA[i]).stars.length) ∧
    (∀ i, (kids i).Nodup) ∧
    (∀ i x, x ∈ kids i → st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = lbls i) ∧
    (∀ (i : Fin remA.length) (j : Fin (remA[i]).stars.length) (hj : j.val < (kids i).length),
      HasChildren G ((kids i)[j.val]'hj) ((remA[i]).stars[j])) ∧
    (∀ w ∈ finInterval n wL0 r_prev hL_prev ++ finInterval n (wR0 + 1 - r_prev) r_prev hR_prev,
      HasChildren G w (prevS w))

private theorem list_getElem_eq_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

theorem Prop31Result.reindex {n : Nat} {st : BagState n} {wL0 wR0 L_start R_end r_prev : Nat}
    {hL_prev : wL0 + r_prev ≤ n + 1} {hR_prev : wR0 + 1 - r_prev + r_prev ≤ n + 1}
    {prevS : Fin (n + 1) → Nat}
    {remA remA' : List BranchA}
    (e : Equiv (Fin remA.length) (Fin remA'.length))
    (hA : ∀ i, remA'[e.toFun i] = remA[i])
    (h : Prop31Result st wL0 wR0 L_start R_end r_prev hL_prev hR_prev prevS remA') :
    Prop31Result st wL0 wR0 L_start R_end r_prev hL_prev hR_prev prevS remA := by
  obtain ⟨G, lbls', kids', hext, hinj', hL1', hlen', hnd', hpar', hch', hprev'⟩ := h
  refine ⟨G, fun i => lbls' (e.toFun i), fun i => kids' (e.toFun i), hext,
    fun i1 i2 heq => e.bijective.1 (hinj' _ _ heq),
    fun i => hL1' (e.toFun i),
    fun i => by rw [hlen' (e.toFun i), hA i],
    fun i => hnd' (e.toFun i),
    fun i x hx => hpar' (e.toFun i) x hx,
    fun i j hj => ?_, hprev'⟩
  have heq_b : remA'[e.toFun i] = remA[i] := hA i
  have hj' : j.val < (remA'[e.toFun i]).stars.length := by rw [heq_b]; exact j.isLt
  have hstar_eq : (remA'[e.toFun i]).stars[j.val]'hj' = (remA[i]).stars[j] :=
    list_getElem_eq_of_eq (congrArg BranchA.stars heq_b) j.val hj' j.isLt
  rw [← hstar_eq]
  exact hch' (e.toFun i) ⟨j.val, hj'⟩ hj

/-- Reusable helper: combine a zero-hole Stage-1 `AssignedSlice` on `remA` with a
    `Stage2Spec` covering `U_prev ∪ U_rem` into `Prop31Result`. -/
private theorem prop31_from_stage1_stage2 {n : Nat} {st stEnd : BagState n}
    {wL0 wR0 L_start R_end r_prev : Nat}
    {hL_prev : wL0 + r_prev ≤ n + 1} {hR_prev : wR0 + 1 - r_prev + r_prev ≤ n + 1}
    {prevS sRem : Fin (n + 1) → Nat} {remA : List BranchA}
    {U_all : List (Fin (n + 1))}
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hext : BagExtends st stEnd)
    (lbls : Fin remA.length → Fin (n + 1))
    (kids : Fin remA.length → List (Fin (n + 1)))
    (hinj : ∀ i1 i2, lbls i1 = lbls i2 → i1 = i2)
    (hL1 : ∀ i, (L_start ≤ (lbls i).val ∧ (lbls i).val < wL0) ∨
                (wR0 + 1 ≤ (lbls i).val ∧ (lbls i).val ≤ R_end))
    (hk_len : ∀ i, (kids i).length = (remA[i]).stars.length)
    (hk_nd : ∀ i, (kids i).Nodup)
    (hk_par : ∀ i x, x ∈ kids i → st.L ≤ x.val ∧ x.val ≤ st.R ∧
      (x.val < stEnd.L ∨ stEnd.R < x.val) ∧ x ≠ stEnd.tree.root ∧ stEnd.tree.par x = lbls i)
    (hsRem_get : ∀ (i : Fin remA.length) (j : Fin (remA[i]).stars.length) (hj : j.val < (kids i).length),
      sRem ((kids i)[j.val]'hj) = (remA[i]).stars[j])
    (hU_cov_prev : ∀ w ∈ finInterval n wL0 r_prev hL_prev ++ finInterval n (wR0 + 1 - r_prev) r_prev hR_prev, w ∈ U_all)
    (hU_cov_rem : ∀ x : Fin (n + 1), st.L ≤ x.val → x.val ≤ st.R → (x.val < stEnd.L ∨ stEnd.R < x.val) → x ∈ U_all)
    (hspec : Stage2Spec stEnd U_all (fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w)) :
    Prop31Result st wL0 wR0 L_start R_end r_prev hL_prev hR_prev prevS remA := by
  obtain ⟨G, hextG, hch⟩ := hspec
  refine ⟨G, lbls, kids, hextG.trans_bag hext, hinj, hL1, hk_len, hk_nd, ?_, ?_, ?_⟩
  · intro i x hx
    have p := hk_par i x hx
    exact ⟨p.1, p.2.1, by rw [hextG.root_eq]; exact p.2.2.2.1, by rw [hextG.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · intro i j hj
    have hmem : (kids i)[j.val]'hj ∈ kids i := List.getElem_mem hj
    have p := hk_par i _ hmem
    obtain ⟨ls, hlen, hnd, hpar⟩ := hch _ (hU_cov_rem _ p.1 p.2.1 p.2.2.1)
    dsimp only at hlen
    have hnot : ¬ (((kids i)[j.val]'hj).val < st.L ∨ st.R < ((kids i)[j.val]'hj).val) := by omega
    rw [ite_eq_right hnot, hsRem_get i j hj] at hlen
    exact ⟨ls, hlen, hnd, fun x hx => ⟨(hpar x hx).2.2.1, (hpar x hx).2.2.2⟩⟩
  · intro w hw
    obtain ⟨ls, hlen, hnd, hpar⟩ := hch w (hU_cov_prev w hw)
    dsimp only at hlen
    have hout : w.val < st.L ∨ st.R < w.val := by
      simp only [List.mem_append, mem_finInterval] at hw; omega
    rw [ite_eq_left hout] at hlen
    exact ⟨ls, hlen, hnd, fun x hx => ⟨(hpar x hx).2.2.1, (hpar x hx).2.2.2⟩⟩

/-- Helper: extract `(lbls, kids)` indexed by `Fin remA.length` from `AssignedSlice` on `remA.map ...`. -/
private theorem assignedSlice_map_unpack {n : Nat} {st0 st1 : BagState n}
    {remA : List BranchA} {P : Fin (n + 1) → Prop}
    (h : AssignedSlice st0 st1 (remA.map (fun b => b.stars.length)) P) :
    BagExtends st0 st1 ∧
    ∃ (lbls : Fin remA.length → Fin (n + 1)) (kids : Fin remA.length → List (Fin (n + 1))),
      (∀ i1 i2, lbls i1 = lbls i2 → i1 = i2) ∧
      (∀ i, P (lbls i)) ∧
      (∀ i, (kids i).length = (remA[i]).stars.length) ∧
      (∀ i, (kids i).Nodup) ∧
      (∀ i x, x ∈ kids i → st0.L ≤ x.val ∧ x.val ≤ st0.R ∧ (x.val < st1.L ∨ st1.R < x.val) ∧
        x ≠ st1.tree.root ∧ st1.tree.par x = lbls i) := by
  obtain ⟨hext, lbls0, kids0, hinj0, hP0, hlen0, hnd0, hpar0⟩ := h
  let castF : Fin remA.length → Fin (remA.map (fun b => b.stars.length)).length :=
    fun i => ⟨i.val, by simp⟩
  refine ⟨hext, fun i => lbls0 (castF i), fun i => kids0 (castF i),
    fun i1 i2 heq => by have hv := congrArg Fin.val (hinj0 (castF i1) (castF i2) heq); exact Fin.ext hv,
    fun i => hP0 (castF i),
    fun i => by have h1 := hlen0 (castF i); simp [castF] at h1; exact h1,
    fun i => hnd0 (castF i),
    fun i x hx => hpar0 (castF i) x hx⟩

/-- Helper: build `sAll` and compute its sum on two zero-hole intervals covering `U_prev ∪ U_rem`. -/
private theorem sAll_intervals_sum {n : Nat} (st stEnd : BagState n)
    (wL0 wR0 r_prev : Nat)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hext : BagExtends st stEnd) (hRn : wR0 ≤ n)
    (prevS sRem : Fin (n + 1) → Nat) :
    let sAll : Fin (n + 1) → Nat := fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w
    let kL := stEnd.L - wL0
    let kR := wR0 - stEnd.R
    have hLR' := stEnd.hLR; have hRn' := stEnd.hRn; have hLle := hext.L_le; have hRle := hext.R_le
    ((finInterval n wL0 kL (by omega)).map sAll).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map sAll).sum =
    ((finInterval n wL0 r_prev (by omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by omega)).map prevS).sum +
    ((finInterval n st.L (stEnd.L - st.L) (by omega)).map sRem).sum +
      ((finInterval n (stEnd.R + 1) (st.R - stEnd.R) (by omega)).map sRem).sum := by
  intro sAll kL kR hLR' hRn' hLle hRle
  have hmap_eq : ∀ (l : List (Fin (n + 1))) (f g : Fin (n + 1) → Nat),
      (∀ x ∈ l, f x = g x) → (l.map f).sum = (l.map g).sum := by
    intro l f g h; congr 1; exact List.map_congr_left h
  have hL_sp : finInterval n wL0 kL (by omega) =
      finInterval n wL0 r_prev (by omega) ++ finInterval n st.L (stEnd.L - st.L) (by omega) := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kL = r_prev + (stEnd.L - st.L) by dsimp [kL]; omega),
        finInterval_append (by omega)]
    congr 1; exact finInterval_eq_of_eq (by omega) (by omega) (by omega) rfl
  have hR_sp : finInterval n (wR0 + 1 - kR) kR (by omega) =
      finInterval n (stEnd.R + 1) (st.R - stEnd.R) (by omega) ++
      finInterval n (wR0 + 1 - r_prev) r_prev (by omega) := by
    rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 + 1 - kR = stEnd.R + 1 by dsimp [kR]; omega)
          (show kR = (st.R - stEnd.R) + r_prev by dsimp [kR]; omega),
        finInterval_append (by omega)]
    congr 1; exact finInterval_eq_of_eq (by omega) (by omega) (by omega) rfl
  rw [hL_sp, hR_sp]
  simp only [List.map_append, List.sum_append]
  rw [hmap_eq (finInterval n wL0 r_prev _) sAll prevS (fun x hx => by
        rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_left (Or.inl (by omega))),
      hmap_eq (finInterval n st.L (stEnd.L - st.L) _) sAll sRem (fun x hx => by
        rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_right (by omega)),
      hmap_eq (finInterval n (stEnd.R + 1) (st.R - stEnd.R) _) sAll sRem (fun x hx => by
        rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_right (by omega)),
      hmap_eq (finInterval n (wR0 + 1 - r_prev) r_prev _) sAll prevS (fun x hx => by
        rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_left (Or.inr (by omega)))]
  omega

/-- Generic Stage-2 finisher for Proposition 3.1: `stage2Left` (`cur = wL0`, sum `S + 1`, `kL = kR + 1`). -/
private theorem prop31_finish_altL {n : Nat} (st stEnd : BagState n)
    (wL0 wR0 L_start R_end r_prev : Nat)
    (prevS : Fin (n + 1) → Nat) (remA : List BranchA)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev) (hRn : wR0 ≤ n)
    (hcurEnd : stEnd.cur.val = wL0) (hsumEnd : stEnd.L + stEnd.R = wL0 + wR0 + 1)
    (hcons : (stEnd.L - st.L) + (st.R - stEnd.R) = (remA.map (fun b => b.stars.length)).sum)
    (hbal : stEnd.L - wL0 = (wR0 - stEnd.R) + 1)
    (hs_ev : ∀ b ∈ remA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hszEnd : stEnd.R - stEnd.L + 1 =
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      (remA.map (fun b => b.stars.sum)).sum)
    (hsl : AssignedSlice st stEnd (remA.map (fun b => b.stars.length))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end))) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS remA := by
  obtain ⟨hext, lbls, kids, hinj, hL1_p, hk_len, hk_nd, hk_par⟩ := assignedSlice_map_unpack hsl
  have hLR := st.hLR; have hRn0 := st.hRn; have hLR3 := stEnd.hLR; have hRn3 := stEnd.hRn
  have hLle := hext.L_le; have hRle := hext.R_le
  let U_rem := finInterval n st.L (stEnd.L - st.L) (by omega) ++
               finInterval n (stEnd.R + 1) (st.R - stEnd.R) (by omega)
  have hU_nd : U_rem.Nodup := by
    dsimp [U_rem]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  obtain ⟨sRem, hsRem_sum, hsRem_P, hsRem_get⟩ :=
    assignedSlice_pigeonhole remA stEnd.tree.par lbls kids U_rem hU_nd
      (by simp [U_rem, finInterval_length]; omega) hinj hk_len hk_nd
      (fun i x hx => let p := hk_par i x hx; ⟨by simp only [U_rem, List.mem_append, mem_finInterval]; omega, p.2.2.2.2⟩)
  let sAll : Fin (n + 1) → Nat := fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w
  let M_tot := (stEnd.L - wL0) + (wR0 - stEnd.R)
  have hM_pos : 1 ≤ M_tot := by dsimp [M_tot]; omega
  let C := altChainL n wL0 wR0 M_tot (by omega) hRn
  have hC_perm := list_perm_props_of_sub_eq_len C
    (finInterval n wL0 (stEnd.L - wL0) (by omega) ++ finInterval n (wR0 + 1 - (wR0 - stEnd.R)) (wR0 - stEnd.R) (by omega))
    (altChainL_nodup n M_tot wL0 wR0 _ _ (by dsimp [M_tot]; omega) (by dsimp [M_tot]; omega))
    (by rw [List.nodup_append]; refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
        rw [mem_finInterval] at ha hb; subst hab; omega)
    (by rw [altChainL_length, List.length_append, finInterval_length, finInterval_length])
    (fun x hx => by
      rw [mem_altChainL n M_tot wL0 wR0 _ _ (by dsimp [M_tot]; omega)] at hx
      simp only [List.mem_append, mem_finInterval]; dsimp [M_tot] at hx; omega)
  have hsAll_sum : (C.map sAll).sum = stEnd.R - stEnd.L + 1 := by
    rw [hC_perm.2 sAll, List.map_append, List.sum_append]
    have hsp := sAll_intervals_sum st stEnd wL0 wR0 r_prev hL_st hR_st hext hRn prevS sRem
    dsimp only at hsp; rw [hsp]
    simp only [U_rem, List.map_append, List.sum_append] at hsRem_sum
    omega
  have hspec : Stage2Spec stEnd C sAll :=
    stage2Left stEnd wL0 wR0 M_tot 0 sAll hM_pos (Nat.zero_le _)
      (by dsimp [M_tot]; omega) (by dsimp [M_tot]; omega) hRn hcurEnd hsumEnd
      (fun w hw => by simp at hw)
      (fun w hw => by
        rw [List.drop_zero, mem_altChainL n M_tot wL0 wR0 _ _ (by dsimp [M_tot]; omega)] at hw
        dsimp [sAll]
        by_cases hout : w.val < st.L ∨ st.R < w.val
        · rw [ite_eq_left hout]; exact hprev_ev w (by simp only [List.mem_append, mem_finInterval]; dsimp [M_tot] at hw; omega)
        · rw [ite_eq_right hout]
          exact hsRem_P (fun s => 2 ≤ s ∧ s % 2 = 0) hs_ev w
            (by simp only [U_rem, List.mem_append, mem_finInterval]; dsimp [M_tot] at hw; omega))
      hsAll_sum.symm
  exact prop31_from_stage1_stage2 hL_st hR_st hext lbls kids hinj hL1_p hk_len hk_nd hk_par hsRem_get
    (fun w hw => by
      rw [mem_altChainL n M_tot wL0 wR0 _ _ (by dsimp [M_tot]; omega)]
      simp only [List.mem_append, mem_finInterval] at hw; dsimp [M_tot]; omega)
    (fun x h1 h2 h3 => by rw [mem_altChainL n M_tot wL0 wR0 _ _ (by dsimp [M_tot]; omega)]; dsimp [M_tot]; omega)
    hspec

/-- Generic Stage-2 finisher for Proposition 3.1: `stage2Right` (`cur = wR0`, sum `S - 1`, `kR = kL + 1`). -/
private theorem prop31_finish_altR {n : Nat} (st stEnd : BagState n)
    (wL0 wR0 L_start R_end r_prev : Nat)
    (prevS : Fin (n + 1) → Nat) (remA : List BranchA)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev) (hRn : wR0 ≤ n)
    (hcurEnd : stEnd.cur.val = wR0) (hsumEnd : stEnd.L + stEnd.R + 1 = wL0 + wR0)
    (hcons : (stEnd.L - st.L) + (st.R - stEnd.R) = (remA.map (fun b => b.stars.length)).sum)
    (hbal : wR0 - stEnd.R = (stEnd.L - wL0) + 1)
    (hs_ev : ∀ b ∈ remA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hszEnd : stEnd.R - stEnd.L + 1 =
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      (remA.map (fun b => b.stars.sum)).sum)
    (hsl : AssignedSlice st stEnd (remA.map (fun b => b.stars.length))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end))) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS remA := by
  obtain ⟨hext, lbls, kids, hinj, hL1_p, hk_len, hk_nd, hk_par⟩ := assignedSlice_map_unpack hsl
  have hLR := st.hLR; have hRn0 := st.hRn; have hLR3 := stEnd.hLR; have hRn3 := stEnd.hRn
  have hLle := hext.L_le; have hRle := hext.R_le
  let U_rem := finInterval n st.L (stEnd.L - st.L) (by omega) ++
               finInterval n (stEnd.R + 1) (st.R - stEnd.R) (by omega)
  have hU_nd : U_rem.Nodup := by
    dsimp [U_rem]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  obtain ⟨sRem, hsRem_sum, hsRem_P, hsRem_get⟩ :=
    assignedSlice_pigeonhole remA stEnd.tree.par lbls kids U_rem hU_nd
      (by simp [U_rem, finInterval_length]; omega) hinj hk_len hk_nd
      (fun i x hx => let p := hk_par i x hx; ⟨by simp only [U_rem, List.mem_append, mem_finInterval]; omega, p.2.2.2.2⟩)
  let sAll : Fin (n + 1) → Nat := fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w
  let M_tot := (stEnd.L - wL0) + (wR0 - stEnd.R)
  have hM_pos : 1 ≤ M_tot := by dsimp [M_tot]; omega
  let C := altChainR n wL0 wR0 M_tot (by omega) hRn
  have hC_perm := list_perm_props_of_sub_eq_len C
    (finInterval n wL0 (stEnd.L - wL0) (by omega) ++ finInterval n (wR0 + 1 - (wR0 - stEnd.R)) (wR0 - stEnd.R) (by omega))
    (altChainR_nodup n wL0 wR0 M_tot _ _ (by dsimp [M_tot]; omega) (by dsimp [M_tot]; omega))
    (by rw [List.nodup_append]; refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
        rw [mem_finInterval] at ha hb; subst hab; omega)
    (by rw [altChainR_length, List.length_append, finInterval_length, finInterval_length])
    (fun x hx => by
      rw [mem_altChainR n wL0 wR0 M_tot _ _ (by dsimp [M_tot]; omega)] at hx
      simp only [List.mem_append, mem_finInterval]; dsimp [M_tot] at hx; omega)
  have hsAll_sum : (C.map sAll).sum = stEnd.R - stEnd.L + 1 := by
    rw [hC_perm.2 sAll, List.map_append, List.sum_append]
    have hsp := sAll_intervals_sum st stEnd wL0 wR0 r_prev hL_st hR_st hext hRn prevS sRem
    dsimp only at hsp; rw [hsp]
    simp only [U_rem, List.map_append, List.sum_append] at hsRem_sum
    omega
  have hspec : Stage2Spec stEnd C sAll :=
    stage2Right stEnd wL0 wR0 M_tot 0 sAll hM_pos (Nat.zero_le _)
      (by dsimp [M_tot]; omega) (by dsimp [M_tot]; omega) hRn hcurEnd hsumEnd
      (fun w hw => by simp at hw)
      (fun w hw => by
        rw [List.drop_zero, mem_altChainR n wL0 wR0 M_tot _ _ (by dsimp [M_tot]; omega)] at hw
        dsimp [sAll]
        by_cases hout : w.val < st.L ∨ st.R < w.val
        · rw [ite_eq_left hout]; exact hprev_ev w (by simp only [List.mem_append, mem_finInterval]; dsimp [M_tot] at hw; omega)
        · rw [ite_eq_right hout]
          exact hsRem_P (fun s => 2 ≤ s ∧ s % 2 = 0) hs_ev w
            (by simp only [U_rem, List.mem_append, mem_finInterval]; dsimp [M_tot] at hw; omega))
      hsAll_sum.symm
  exact prop31_from_stage1_stage2 hL_st hR_st hext lbls kids hinj hL1_p hk_len hk_nd hk_par hsRem_get
    (fun w hw => by
      rw [mem_altChainR n wL0 wR0 M_tot _ _ (by dsimp [M_tot]; omega)]
      simp only [List.mem_append, mem_finInterval] at hw; dsimp [M_tot]; omega)
    (fun x h1 h2 h3 => by rw [mem_altChainR n wL0 wR0 M_tot _ _ (by dsimp [M_tot]; omega)]; dsimp [M_tot]; omega)
    hspec

/-- Generic Stage-2 finisher for Proposition 3.1: `stage2FromLeftPlus2` (`kR ≥ 2, kL = kR + 2`). -/
private theorem prop31_finish_plus2 {n : Nat} (st stEnd : BagState n)
    (wL0 wR0 L_start R_end r_prev : Nat)
    (prevS : Fin (n + 1) → Nat) (remA : List BranchA)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev) (hRn : wR0 ≤ n)
    (hcurEnd : stEnd.cur.val = wL0 + 1) (hsumEnd : stEnd.L + stEnd.R = wL0 + wR0 + 2)
    (hcons : (stEnd.L - st.L) + (st.R - stEnd.R) = (remA.map (fun b => b.stars.length)).sum)
    (hbal : stEnd.L - wL0 = (wR0 - stEnd.R) + 2 ∧ 2 ≤ wR0 - stEnd.R)
    (hs_ev : ∀ b ∈ remA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hszEnd : stEnd.R - stEnd.L + 1 =
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      (remA.map (fun b => b.stars.sum)).sum)
    (hsl : AssignedSlice st stEnd (remA.map (fun b => b.stars.length))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end))) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS remA := by
  obtain ⟨hext, lbls, kids, hinj, hL1_p, hk_len, hk_nd, hk_par⟩ := assignedSlice_map_unpack hsl
  have hLR := st.hLR; have hRn0 := st.hRn; have hLR3 := stEnd.hLR; have hRn3 := stEnd.hRn
  have hLle := hext.L_le; have hRle := hext.R_le
  let U_rem := finInterval n st.L (stEnd.L - st.L) (by omega) ++
               finInterval n (stEnd.R + 1) (st.R - stEnd.R) (by omega)
  have hU_nd : U_rem.Nodup := by
    dsimp [U_rem]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  obtain ⟨sRem, hsRem_sum, hsRem_P, hsRem_get⟩ :=
    assignedSlice_pigeonhole remA stEnd.tree.par lbls kids U_rem hU_nd
      (by simp [U_rem, finInterval_length]; omega) hinj hk_len hk_nd
      (fun i x hx => let p := hk_par i x hx; ⟨by simp only [U_rem, List.mem_append, mem_finInterval]; omega, p.2.2.2.2⟩)
  let sAll : Fin (n + 1) → Nat := fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w
  let kL := stEnd.L - wL0
  let kR := wR0 - stEnd.R
  have hsAll_sum : ((finInterval n wL0 kL (by omega)).map sAll).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map sAll).sum = stEnd.R - stEnd.L + 1 := by
    have hsp := sAll_intervals_sum st stEnd wL0 wR0 r_prev hL_st hR_st hext hRn prevS sRem
    dsimp only at hsp; rw [hsp]
    simp only [U_rem, List.map_append, List.sum_append] at hsRem_sum
    omega
  have hspec : Stage2Spec stEnd
      (finInterval n wL0 kL (by omega) ++ finInterval n (wR0 + 1 - kR) kR (by omega)) sAll :=
    stage2FromLeftPlus2 stEnd wL0 wR0 kL kR sAll (by dsimp [kL]; omega) (by dsimp [kR]; omega)
      (by dsimp [kL, kR]; omega) (by dsimp [kL]; omega) (by dsimp [kR]; omega) hRn hcurEnd hsumEnd
      (fun w hw => by
        simp only [List.mem_append, mem_finInterval] at hw
        dsimp [sAll]
        by_cases hout : w.val < st.L ∨ st.R < w.val
        · rw [ite_eq_left hout]; exact hprev_ev w (by simp only [List.mem_append, mem_finInterval]; dsimp [kL, kR] at hw; omega)
        · rw [ite_eq_right hout]
          exact hsRem_P (fun s => 2 ≤ s ∧ s % 2 = 0) hs_ev w
            (by simp only [U_rem, List.mem_append, mem_finInterval]; dsimp [kL, kR] at hw; omega))
      hsAll_sum.symm (fun _ h1 => by dsimp [kR] at h1; omega)
  exact prop31_from_stage1_stage2 hL_st hR_st hext lbls kids hinj hL1_p hk_len hk_nd hk_par hsRem_get
    (fun w hw => by simp only [List.mem_append, mem_finInterval] at hw ⊢; dsimp [kL, kR]; omega)
    (fun x h1 h2 h3 => by simp only [List.mem_append, mem_finInterval]; dsimp [kL, kR]; omega)
    hspec

/-- Generic Stage-2 finisher for Proposition 3.1: `stage2FromRightMinus2` (`kL ≥ 2, kR = kL + 2`). -/
private theorem prop31_finish_minus2 {n : Nat} (st stEnd : BagState n)
    (wL0 wR0 L_start R_end r_prev : Nat)
    (prevS : Fin (n + 1) → Nat) (remA : List BranchA)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev) (hRn : wR0 ≤ n)
    (hcurEnd : stEnd.cur.val = wR0 - 1) (hsumEnd : stEnd.L + stEnd.R + 2 = wL0 + wR0)
    (hcons : (stEnd.L - st.L) + (st.R - stEnd.R) = (remA.map (fun b => b.stars.length)).sum)
    (hbal : wR0 - stEnd.R = (stEnd.L - wL0) + 2 ∧ 2 ≤ stEnd.L - wL0)
    (hs_ev : ∀ b ∈ remA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hszEnd : stEnd.R - stEnd.L + 1 =
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      (remA.map (fun b => b.stars.sum)).sum)
    (hsl : AssignedSlice st stEnd (remA.map (fun b => b.stars.length))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end))) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS remA := by
  obtain ⟨hext, lbls, kids, hinj, hL1_p, hk_len, hk_nd, hk_par⟩ := assignedSlice_map_unpack hsl
  have hLR := st.hLR; have hRn0 := st.hRn; have hLR3 := stEnd.hLR; have hRn3 := stEnd.hRn
  have hLle := hext.L_le; have hRle := hext.R_le
  let U_rem := finInterval n st.L (stEnd.L - st.L) (by omega) ++
               finInterval n (stEnd.R + 1) (st.R - stEnd.R) (by omega)
  have hU_nd : U_rem.Nodup := by
    dsimp [U_rem]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  obtain ⟨sRem, hsRem_sum, hsRem_P, hsRem_get⟩ :=
    assignedSlice_pigeonhole remA stEnd.tree.par lbls kids U_rem hU_nd
      (by simp [U_rem, finInterval_length]; omega) hinj hk_len hk_nd
      (fun i x hx => let p := hk_par i x hx; ⟨by simp only [U_rem, List.mem_append, mem_finInterval]; omega, p.2.2.2.2⟩)
  let sAll : Fin (n + 1) → Nat := fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w
  let kL := stEnd.L - wL0
  let kR := wR0 - stEnd.R
  have hsAll_sum : ((finInterval n wL0 kL (by omega)).map sAll).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map sAll).sum = stEnd.R - stEnd.L + 1 := by
    have hsp := sAll_intervals_sum st stEnd wL0 wR0 r_prev hL_st hR_st hext hRn prevS sRem
    dsimp only at hsp; rw [hsp]
    simp only [U_rem, List.map_append, List.sum_append] at hsRem_sum
    omega
  have hspec : Stage2Spec stEnd
      (finInterval n wL0 kL (by omega) ++ finInterval n (wR0 + 1 - kR) kR (by omega)) sAll :=
    stage2FromRightMinus2 stEnd wL0 wR0 kL kR sAll (by dsimp [kL]; omega) (by dsimp [kR]; omega)
      (by dsimp [kL, kR]; omega) (by dsimp [kL]; omega) (by dsimp [kR]; omega) hRn hcurEnd hsumEnd
      (fun w hw => by
        simp only [List.mem_append, mem_finInterval] at hw
        dsimp [sAll]
        by_cases hout : w.val < st.L ∨ st.R < w.val
        · rw [ite_eq_left hout]; exact hprev_ev w (by simp only [List.mem_append, mem_finInterval]; dsimp [kL, kR] at hw; omega)
        · rw [ite_eq_right hout]
          exact hsRem_P (fun s => 2 ≤ s ∧ s % 2 = 0) hs_ev w
            (by simp only [U_rem, List.mem_append, mem_finInterval]; dsimp [kL, kR] at hw; omega))
      hsAll_sum.symm (fun h1 _ => by dsimp [kL] at h1; omega)
  exact prop31_from_stage1_stage2 hL_st hR_st hext lbls kids hinj hL1_p hk_len hk_nd hk_par hsRem_get
    (fun w hw => by simp only [List.mem_append, mem_finInterval] at hw ⊢; dsimp [kL, kR]; omega)
    (fun x h1 h2 h3 => by simp only [List.mem_append, mem_finInterval]; dsimp [kL, kR]; omega)
    hspec

/-- Reusable Stage-1 odd-block engine (`E % 4 = 0`): processes `dsE ++ dsO1 ++ [mLast]`
    (with `dsE.length = 4 * k`, `dsO1.length = 2 * j`, `2 * d + 1 = 4 * k + 2 * j + 1`),
    ending at `cur = wL0`, `L + R = wL0 + wR0 + 1`, `L' - L = (sum + 1)/2`, `R - R' = (sum - 1)/2`. -/
theorem stage1_oddBlock_E0 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d k j : Nat)
    (dsE dsO1 : List Nat) (mLast : Nat)
    (heLen : dsE.length = 4 * k) (hoLen : dsO1.length = 2 * j)
    (hd_eq : 2 * d + 1 = 4 * k + 2 * j + 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (ho_odd : ∀ x ∈ dsO1, 1 ≤ x ∧ x % 2 = 1)
    (hmLast : 1 ≤ mLast ∧ mLast % 2 = 1)
    (hfit : dsE.sum + dsO1.sum + mLast < st.R - st.L + 1)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = R_end) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wL0 ∧
      stEnd.L = st.L + (dsE.sum + dsO1.sum + mLast + 1) / 2 ∧
      stEnd.R = st.R - (dsE.sum + dsO1.sum + mLast - 1) / 2 ∧
      stEnd.L + stEnd.R = wL0 + wR0 + 1 ∧
      AssignedSlice st stEnd (dsE ++ dsO1 ++ [mLast])
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO1_ev : dsO1.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO1 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1Even4TuplesRL k st L_start R_end (wL0 + wR0) dsE heLen he_ev (by omega)
      (by omega) (by omega) hRn hcur hsum (by omega)
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1OddPairsRL j st1 (L_start + 2 * k) (R_end - 2 * k) (wL0 + wR0) dsO1 hoLen ho_odd (by omega)
      (by omega) (by omega) (by omega) hcur1 hsum1 (by omega)
  have hLR2 := st2.hLR
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl3⟩ :=
    stage1StepOddRL st2 ⟨wL0, by omega⟩ mLast (wL0 + wR0) hmLast.1 hmLast.2 (by omega) hsum2
      (by rw [hcur2]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hsl12 : AssignedSlice st st2 (dsE ++ dsO1)
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 2 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl_all : AssignedSlice st st3 (dsE ++ dsO1 ++ [mLast])
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by subst hx2; rw [hcur2] at hx1; rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => by subst hx; right; rw [hcur2]; omega)
  exact ⟨st3, by rw [hcur3], by omega, by omega, hsum3, hsl_all⟩

/-- Reusable Stage-1 odd-block engine (`E % 4 = 2`): processes `o0 :: (dsE ++ dsO)`
    (with `dsE.length = 4 * k + 2`, `dsO.length = 2 * j`, `2 * d + 1 = 1 + (4 * k + 2) + 2 * j`),
    ending at `cur = wR0`, `L + R = wL0 + wR0 - 1`, `L' - L = (sum - 1)/2`, `R - R' = (sum + 1)/2`. -/
theorem stage1_oddBlock_E2 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d k j : Nat)
    (m0 : Nat) (dsE dsO : List Nat)
    (heLen : dsE.length = 4 * k + 2) (hoLen : dsO.length = 2 * j)
    (hd_eq : 2 * d + 1 = 1 + (4 * k + 2) + 2 * j)
    (hm0 : 1 ≤ m0 ∧ m0 % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (hfit : m0 + dsE.sum + dsO.sum < st.R - st.L + 1)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = R_end) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wR0 ∧
      stEnd.L = st.L + (m0 + dsE.sum + dsO.sum - 1) / 2 ∧
      stEnd.R = st.R - (m0 + dsE.sum + dsO.sum + 1) / 2 ∧
      stEnd.L + stEnd.R + 1 = wL0 + wR0 ∧
      AssignedSlice st stEnd (m0 :: (dsE ++ dsO))
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1StepOddRL st ⟨L_start, by omega⟩ m0 (wL0 + wR0) hm0.1 hm0.2 (by omega)
      hsum (by rw [hcur]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1EvenAltOddCountLR k st1 L_start (R_end - 1) (wL0 + wR0 + 1) dsE heLen he_ev (by omega)
      (by omega) (by omega) (by omega) (by rw [hcur1]) hsum1 (by omega)
  have hLR2 := st2.hLR
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl3⟩ :=
    stage1OddPairsRL j st2 (L_start + (2 * k + 1)) (R_end - 1 - (2 * k + 1)) (wL0 + wR0 - 1) dsO hoLen ho_odd (by omega)
      (by omega) (by omega) (by omega) hcur2 (by omega) (by omega)
  have hsl12 : AssignedSlice st st2 (m0 :: dsE)
      (fun x => (L_start ≤ x.val ∧ x.val < L_start + (2 * k + 1)) ∨ (R_end - (2 * k + 1) ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by subst hx1; rw [hcur] at hx2; rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => by subst hx; right; rw [hcur]; omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl_all : AssignedSlice st st3 (m0 :: (dsE ++ dsO))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st3, by omega, by omega, by omega, by omega, hsl_all⟩

/-- Reusable Stage-1 odd-block engine (`E % 4 = 1`): processes `dsO ++ dsE ++ [mL]`
    (with `dsO.length = 2 * j`, `dsE.length = 4 * k`, `2 * d + 1 = 2 * j + 4 * k + 1`),
    ending at `cur = wL0 + 1`, `L + R = wL0 + wR0 + 2`, `L' - L = sum/2 + 1`, `R - R' = sum/2 - 1`. -/
theorem stage1_oddBlock_E1 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d k j : Nat)
    (dsO dsE : List Nat) (mL : Nat)
    (hoLen : dsO.length = 2 * j) (heLen : dsE.length = 4 * k)
    (hd_eq : 2 * d + 1 = 2 * j + 4 * k + 1)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (hmL : 2 ≤ mL ∧ mL % 2 = 0)
    (hfit : dsO.sum + dsE.sum + mL < st.R - st.L + 1)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = R_end) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wL0 + 1 ∧
      stEnd.L = st.L + (dsO.sum + dsE.sum + mL) / 2 + 1 ∧
      stEnd.R = st.R - ((dsO.sum + dsE.sum + mL) / 2 - 1) ∧
      stEnd.L + stEnd.R = wL0 + wR0 + 2 ∧
      AssignedSlice st stEnd (dsO ++ dsE ++ [mL])
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1OddPairsRL j st L_start R_end (wL0 + wR0) dsO hoLen ho_odd (by omega)
      (by omega) (by omega) hRn hcur hsum (by omega)
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1Even4TuplesRL k st1 (L_start + j) (R_end - j) (wL0 + wR0) dsE heLen he_ev (by omega)
      (by omega) (by omega) (by omega) hcur1 hsum1 (by omega)
  have hLR2 := st2.hLR
  obtain ⟨st3, kLast, hext23, hcur3, hL3, hR3, hkL_len, hkL_nd, hkL_par⟩ :=
    stepRaw_bundle st2 ⟨wL0 + 1, by omega⟩ (st2.L + (mL / 2 + 1)) (st2.R - (mL / 2 - 1))
      (by omega) (by omega) (by omega) (by rw [hcur2]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hsl3 : AssignedSlice st2 st3 [mL] (fun x => x = st2.cur) :=
    AssignedSlice.singleton hext23 st2.cur rfl kLast (by omega) hkL_nd (fun x hx => by
      have p := hkL_par x hx; exact ⟨p.1, p.2.1, by rw [hL3, hR3]; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)
  have hsl12 : AssignedSlice st st2 (dsO ++ dsE)
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 2 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl_all : AssignedSlice st st3 (dsO ++ dsE ++ [mL])
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by subst hx2; rw [hcur2] at hx1; rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => by subst hx; right; rw [hcur2]; omega)
  exact ⟨st3, by rw [hcur3], by omega, by omega, by omega, hsl_all⟩

private theorem stage1_oddBlock_E3_O2_tail {n : Nat} (st3 : BagState n)
    (wL0 wR0 moL meL : Nat)
    (hmoL : 1 ≤ moL ∧ moL % 2 = 1) (hmeL : 2 ≤ meL ∧ meL % 2 = 0)
    (hfit : moL + meL < st3.R - st3.L + 1)
    (hwL0_pos : 1 ≤ wL0) (hRn : wR0 + 1 ≤ n)
    (hL_ge : wL0 ≤ st3.L) (_hR_le : st3.R ≤ wR0)
    (hsum3 : st3.L + st3.R + 1 = wL0 + wR0) (hcur3 : st3.cur.val = wR0 + 1) :
    ∃ st5 : BagState n,
      st5.cur.val = wR0 - 1 ∧
      st5.L = st3.L + (moL + meL - 1) / 2 ∧
      st5.R = st3.R - (moL + meL + 1) / 2 ∧
      st5.L + st5.R + 2 = wL0 + wR0 ∧
      AssignedSlice st3 st5 [moL, meL] (fun x => x.val = wR0 + 1 ∨ x.val = wL0 - 1) := by
  have hLR3 := st3.hLR; have hRn3 := st3.hRn
  obtain ⟨st4, hcur4, hL4, hR4, hsum4, hsl4⟩ :=
    stage1StepOddRL st3 ⟨wL0 - 1, by omega⟩ moL (wL0 + wR0 - 1) hmoL.1 hmoL.2 (by omega)
      (by omega) (by rw [hcur3]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hLR4 := st4.hLR
  obtain ⟨st5, kLast, hext45, hcur5, hL5, hR5, hkL_len, hkL_nd, hkL_par⟩ :=
    stepRaw_bundle st4 ⟨wR0 - 1, by omega⟩ (st4.L + (meL / 2 - 1)) (st4.R - (meL / 2 + 1))
      (by omega) (by omega) (by omega) (by rw [hcur4]; dsimp; omega) (Or.inr (by dsimp; omega))
  have hsl5 : AssignedSlice st4 st5 [meL] (fun x => x = st4.cur) :=
    AssignedSlice.singleton hext45 st4.cur rfl kLast (by omega) hkL_nd (fun x hx => by
      have p := hkL_par x hx; exact ⟨p.1, p.2.1, by rw [hL5, hR5]; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)
  have hsl45 : AssignedSlice st3 st5 [moL, meL] (fun x => x.val = wR0 + 1 ∨ x.val = wL0 - 1) :=
    hsl4.append hsl5
      (fun x hx1 hx2 => by subst hx1; have := congrArg Fin.val hx2; rw [hcur3, hcur4] at this; dsimp at this; omega)
      (fun x hx => by subst hx; left; omega)
      (fun x hx => by subst hx; right; rw [hcur4])
  exact ⟨st5, by rw [hcur5], by omega, by omega, by omega, hsl45⟩

/-- Reusable Stage-1 odd-block engine (`E % 4 = 3, O ≥ 2`): processes `m0 :: dsE ++ dsO ++ [moL, meL]`
    (with `dsE.length = 4 * k + 2`, `dsO.length = 2 * j`, `2 * d + 1 = 1 + (4 * k + 2) + 2 * j + 2`),
    ending at `cur = wR0 - 1`, `L + R + 2 = wL0 + wR0`, `L' - L = sum/2 - 1`, `R - R' = sum/2 + 1`. -/
theorem stage1_oddBlock_E3_O2 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d k j : Nat)
    (m0 : Nat) (dsE dsO : List Nat) (moL meL : Nat)
    (heLen : dsE.length = 4 * k + 2) (hoLen : dsO.length = 2 * j)
    (hd_eq : 2 * d + 1 = 1 + (4 * k + 2) + 2 * j + 2)
    (hm0 : 1 ≤ m0 ∧ m0 % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (hmoL : 1 ≤ moL ∧ moL % 2 = 1)
    (hmeL : 2 ≤ meL ∧ meL % 2 = 0)
    (hfit : m0 + dsE.sum + dsO.sum + moL + meL < st.R - st.L + 1)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (_hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = R_end) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wR0 - 1 ∧
      stEnd.L = st.L + ((m0 + dsE.sum + dsO.sum + moL + meL) / 2 - 1) ∧
      stEnd.R = st.R - ((m0 + dsE.sum + dsO.sum + moL + meL) / 2 + 1) ∧
      stEnd.L + stEnd.R + 2 = wL0 + wR0 ∧
      AssignedSlice st stEnd (m0 :: dsE ++ dsO ++ [moL, meL])
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ge : 4 ≤ dsE.sum := by have := list_sum_ge_mul 2 dsE (fun x hx => (he_ev x hx).1); omega
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl13⟩ :=
    stage1_oddBlock_E2 st (wL0 - 1) (wR0 + 1) L_start R_end (d - 1) k j m0 dsE dsO
      heLen hoLen (by omega) hm0 he_ev ho_odd (by omega)
      (by omega) (by omega) hRn (by omega) (by omega) (by omega) hcur
  obtain ⟨st5, hcur5, hL5, hR5, hsum5, hsl45⟩ :=
    stage1_oddBlock_E3_O2_tail st3 wL0 wR0 moL meL hmoL hmeL (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hcur3
  have hsl_all : AssignedSlice st st5 (m0 :: dsE ++ dsO ++ [moL, meL])
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl13.append hsl45
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with h | h <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
  exact ⟨st5, hcur5, by omega, by omega, hsum5, hsl_all⟩

/-- Proposition 3.1 Case 1 (`E % 4 = 0`): `remA = evens ++ odds` with `evens.length = 4 * k`
    and `odds.length = 2 * j + 1`. -/
private theorem prop31_case0 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d r_prev k j : Nat)
    (prevS : Fin (n + 1) → Nat) (evens odds : List BranchA)
    (heLen : evens.length = 4 * k) (hoLen : odds.length = 2 * j + 1)
    (hd_eq : 2 * d + 1 = 4 * k + (2 * j + 1))
    (he_ev : ∀ b ∈ evens, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0)
    (ho_odd : ∀ b ∈ odds, 1 ≤ b.stars.length ∧ b.stars.length % 2 = 1)
    (hs_ev : ∀ b ∈ evens ++ odds, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hcur : st.cur.val = R_end)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hsz : st.R - st.L + 1 =
      ((evens ++ odds).map (fun b => b.stars.length)).sum +
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((evens ++ odds).map (fun b => b.stars.sum)).sum) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS (evens ++ odds) := by
  have hLR := st.hLR; have hRn' := st.hRn
  let dsE := evens.map (fun b => b.stars.length)
  let dsO := odds.map (fun b => b.stars.length)
  have hdsE_len : dsE.length = 4 * k := by simp [dsE, heLen]
  have hdsO_len : dsO.length = 2 * j + 1 := by simp [dsO, hoLen]
  have hdsE_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact he_ev b hb
  have hdsO_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact ho_odd b hb
  have hL3_pos : 2 ≤ ((evens ++ odds).map (fun b => b.stars.sum)).sum := by
    cases h : evens ++ odds with
    | nil => have h0 : (evens ++ odds).length = 0 := by rw [h]; rfl
             rw [List.length_append] at h0; omega
    | cons b0 rest =>
      simp only [List.map_cons, List.sum_cons]
      have hb0 : b0 ∈ evens ++ odds := by rw [h]; exact List.mem_cons_self
      have hge := list_sum_ge_mul 2 b0.stars (fun s hs => (hs_ev b0 hb0 s hs).1)
      have hpos := list_length_pos_of_ne_nil b0.stars_ne
      omega
  let dsO1 := dsO.take (2 * j)
  let dsO2 := dsO.drop (2 * j)
  have hO_sp : dsO1 ++ dsO2 = dsO := List.take_append_drop _ _
  have hO1_len : dsO1.length = 2 * j := by dsimp [dsO1]; rw [List.length_take]; omega
  have hO2_len : dsO2.length = 1 := by dsimp [dsO2]; rw [List.length_drop]; omega
  have hO1_odd : ∀ x ∈ dsO1, 1 ≤ x ∧ x % 2 = 1 := fun x hx => hdsO_odd x (hO_sp ▸ List.mem_append_left _ hx)
  rcases hO2_eq : dsO2 with _ | ⟨mLast, rO⟩
  · rw [hO2_eq] at hO2_len; simp at hO2_len
  · have hrO : rO = [] := by rw [hO2_eq] at hO2_len; simpa using hO2_len
    subst hrO
    have hmLast := hdsO_odd mLast (hO_sp ▸ List.mem_append_right _ (by rw [hO2_eq]; simp))
    have hds_eq : dsE ++ dsO1 ++ [mLast] = (evens ++ odds).map (fun b => b.stars.length) := by
      rw [List.append_assoc, ← hO2_eq, hO_sp]; simp [dsE, dsO]
    have hsum_all : ((evens ++ odds).map (fun b => b.stars.length)).sum = dsE.sum + dsO1.sum + mLast := by
      rw [← hds_eq]; simp; omega
    have hdsE_sum_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (hdsE_ev x hx).2); omega
    have hO1_ev : dsO1.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO1 1 (fun x hx => (hO1_odd x hx).2); omega
    obtain ⟨stEnd, hcurE, hLE, hRE, hsumE, hslE⟩ :=
      stage1_oddBlock_E0 st wL0 wR0 L_start R_end d k j dsE dsO1 mLast
        hdsE_len hO1_len (by omega) hdsE_ev hO1_odd hmLast (by omega)
        hL_start hR_end hRn (by omega) (by omega) (by omega) hcur
    rw [hds_eq] at hslE
    exact prop31_finish_altL st stEnd wL0 wR0 L_start R_end r_prev prevS (evens ++ odds)
      hL_st hR_st (by omega) hcurE hsumE (by omega) (by omega) hs_ev hprev_ev (by omega) hslE

/-- Proposition 3.1 Case 2 (`E % 4 = 2`): `remA = o0 :: (evens ++ odds)` with `evens.length = 4 * k + 2`
    and `odds.length = 2 * j`. -/
private theorem prop31_case2 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d r_prev k j : Nat)
    (prevS : Fin (n + 1) → Nat) (o0 : BranchA) (evens odds : List BranchA)
    (heLen : evens.length = 4 * k + 2) (hoLen : odds.length = 2 * j)
    (hd_eq : 2 * d + 1 = 1 + (4 * k + 2) + 2 * j)
    (ho0_odd : 1 ≤ o0.stars.length ∧ o0.stars.length % 2 = 1)
    (he_ev : ∀ b ∈ evens, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0)
    (ho_odd : ∀ b ∈ odds, 1 ≤ b.stars.length ∧ b.stars.length % 2 = 1)
    (hs_ev : ∀ b ∈ o0 :: (evens ++ odds), ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hcur : st.cur.val = R_end)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hsz : st.R - st.L + 1 =
      ((o0 :: (evens ++ odds)).map (fun b => b.stars.length)).sum +
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((o0 :: (evens ++ odds)).map (fun b => b.stars.sum)).sum) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS (o0 :: (evens ++ odds)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  let dsE := evens.map (fun b => b.stars.length)
  let dsO := odds.map (fun b => b.stars.length)
  have hdsE_len : dsE.length = 4 * k + 2 := by simp [dsE, heLen]
  have hdsO_len : dsO.length = 2 * j := by simp [dsO, hoLen]
  have hdsE_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact he_ev b hb
  have hdsO_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact ho_odd b hb
  have hL3_pos : 2 ≤ ((o0 :: (evens ++ odds)).map (fun b => b.stars.sum)).sum := by
    simp only [List.map_cons, List.sum_cons]
    have := list_sum_ge_mul 2 o0.stars (fun s hs => (hs_ev o0 List.mem_cons_self s hs).1); omega
  have hds_eq : o0.stars.length :: (dsE ++ dsO) = (o0 :: (evens ++ odds)).map (fun b => b.stars.length) := by
    simp [dsE, dsO]
  have hsum_all : ((o0 :: (evens ++ odds)).map (fun b => b.stars.length)).sum =
      o0.stars.length + dsE.sum + dsO.sum := by simp [dsE, dsO]; omega
  have hdsE_ev_sum : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (hdsE_ev x hx).2); omega
  have hdsO_ev_sum : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (hdsO_odd x hx).2); omega
  obtain ⟨stEnd, hcurE, hLE, hRE, hsumE, hslE⟩ :=
    stage1_oddBlock_E2 st wL0 wR0 L_start R_end d k j o0.stars.length dsE dsO
      hdsE_len hdsO_len hd_eq ho0_odd hdsE_ev hdsO_odd (by omega)
      hL_start hR_end hRn (by omega) (by omega) (by omega) hcur
  rw [hds_eq] at hslE
  exact prop31_finish_altR st stEnd wL0 wR0 L_start R_end r_prev prevS (o0 :: (evens ++ odds))
    hL_st hR_st (by omega) hcurE hsumE (by omega) (by omega) hs_ev hprev_ev (by omega) hslE

/-- Proposition 3.1 Case 3 (`E % 4 = 1`, `M_tot ≥ 6`): `remA = odds ++ evens ++ [eLast]` with
    `odds.length = 2 * j`, `evens.length = 4 * k`, and `2 * r_prev + M_rem ≥ 6`. -/
private theorem prop31_case1_ge6 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d r_prev k j : Nat)
    (prevS : Fin (n + 1) → Nat) (odds evens : List BranchA) (eLast : BranchA)
    (hoLen : odds.length = 2 * j) (heLen : evens.length = 4 * k)
    (hd_eq : 2 * d + 1 = 2 * j + 4 * k + 1)
    (ho_odd : ∀ b ∈ odds, 1 ≤ b.stars.length ∧ b.stars.length % 2 = 1)
    (he_ev : ∀ b ∈ evens, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0)
    (heLast : 2 ≤ eLast.stars.length ∧ eLast.stars.length % 2 = 0)
    (hs_ev : ∀ b ∈ odds ++ evens ++ [eLast], ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hM_ge6 : 6 ≤ 2 * r_prev + ((odds ++ evens ++ [eLast]).map (fun b => b.stars.length)).sum)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hcur : st.cur.val = R_end)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hsz : st.R - st.L + 1 =
      ((odds ++ evens ++ [eLast]).map (fun b => b.stars.length)).sum +
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((odds ++ evens ++ [eLast]).map (fun b => b.stars.sum)).sum) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS (odds ++ evens ++ [eLast]) := by
  have hLR := st.hLR; have hRn' := st.hRn
  let dsO := odds.map (fun b => b.stars.length)
  let dsE := evens.map (fun b => b.stars.length)
  have hdsO_len : dsO.length = 2 * j := by simp [dsO, hoLen]
  have hdsE_len : dsE.length = 4 * k := by simp [dsE, heLen]
  have hdsO_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact ho_odd b hb
  have hdsE_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact he_ev b hb
  have hL3_pos : 4 ≤ ((odds ++ evens ++ [eLast]).map (fun b => b.stars.sum)).sum := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have := list_sum_ge_mul 2 eLast.stars (fun s hs => (hs_ev eLast (by simp) s hs).1); omega
  have hds_eq : dsO ++ dsE ++ [eLast.stars.length] = (odds ++ evens ++ [eLast]).map (fun b => b.stars.length) := by
    simp [dsO, dsE]
  have hsum_all : ((odds ++ evens ++ [eLast]).map (fun b => b.stars.length)).sum =
      dsO.sum + dsE.sum + eLast.stars.length := by simp [dsO, dsE]; omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (hdsO_odd x hx).2); omega
  have hdsE_ev_sum : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (hdsE_ev x hx).2); omega
  obtain ⟨stEnd, hcurE, hLE, hRE, hsumE, hslE⟩ :=
    stage1_oddBlock_E1 st wL0 wR0 L_start R_end d k j dsO dsE eLast.stars.length
      hdsO_len hdsE_len hd_eq hdsO_odd hdsE_ev heLast (by omega)
      hL_start hR_end hRn (by omega) (by omega) (by omega) hcur
  rw [hds_eq] at hslE
  exact prop31_finish_plus2 st stEnd wL0 wR0 L_start R_end r_prev prevS (odds ++ evens ++ [eLast])
    hL_st hR_st (by omega) hcurE hsumE (by omega) (by omega) hs_ev hprev_ev (by omega) hslE

/-- Proposition 3.1 Case 4(a) (`E % 4 = 3, O ≥ 2`): `remA = o0 :: evens ++ odds ++ [oLast, eLast]`
    with `evens.length = 4 * k + 2`, `odds.length = 2 * j`. -/
private theorem prop31_case3_O2 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d r_prev k j : Nat)
    (prevS : Fin (n + 1) → Nat) (o0 : BranchA) (evens odds : List BranchA) (oLast eLast : BranchA)
    (heLen : evens.length = 4 * k + 2) (hoLen : odds.length = 2 * j)
    (hd_eq : 2 * d + 1 = 1 + (4 * k + 2) + 2 * j + 2)
    (ho0_odd : 1 ≤ o0.stars.length ∧ o0.stars.length % 2 = 1)
    (he_ev : ∀ b ∈ evens, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0)
    (ho_odd : ∀ b ∈ odds, 1 ≤ b.stars.length ∧ b.stars.length % 2 = 1)
    (hoLast : 1 ≤ oLast.stars.length ∧ oLast.stars.length % 2 = 1)
    (heLast : 2 ≤ eLast.stars.length ∧ eLast.stars.length % 2 = 0)
    (hs_ev : ∀ b ∈ o0 :: evens ++ odds ++ [oLast, eLast], ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hcur : st.cur.val = R_end)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hsz : st.R - st.L + 1 =
      ((o0 :: evens ++ odds ++ [oLast, eLast]).map (fun b => b.stars.length)).sum +
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((o0 :: evens ++ odds ++ [oLast, eLast]).map (fun b => b.stars.sum)).sum) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS (o0 :: evens ++ odds ++ [oLast, eLast]) := by
  have hLR := st.hLR; have hRn' := st.hRn
  let dsE := evens.map (fun b => b.stars.length)
  let dsO := odds.map (fun b => b.stars.length)
  have hdsE_len : dsE.length = 4 * k + 2 := by simp [dsE, heLen]
  have hdsO_len : dsO.length = 2 * j := by simp [dsO, hoLen]
  have hdsE_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact he_ev b hb
  have hdsO_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact ho_odd b hb
  have hdsE_ge : 4 ≤ dsE.sum := by have := list_sum_ge_mul 2 dsE (fun x hx => (hdsE_ev x hx).1); omega
  have hL3_pos : 4 ≤ ((o0 :: evens ++ odds ++ [oLast, eLast]).map (fun b => b.stars.sum)).sum := by
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
      List.sum_cons, List.sum_append, List.sum_nil]
    have := list_sum_ge_mul 2 eLast.stars (fun s hs => (hs_ev eLast (by simp) s hs).1); omega
  have hds_eq : o0.stars.length :: dsE ++ dsO ++ [oLast.stars.length, eLast.stars.length] =
      (o0 :: evens ++ odds ++ [oLast, eLast]).map (fun b => b.stars.length) := by
    simp [dsE, dsO]
  have hsum_all : ((o0 :: evens ++ odds ++ [oLast, eLast]).map (fun b => b.stars.length)).sum =
      o0.stars.length + dsE.sum + dsO.sum + oLast.stars.length + eLast.stars.length := by
    simp [dsE, dsO]; omega
  have hdsE_ev_sum : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (hdsE_ev x hx).2); omega
  have hdsO_ev_sum : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (hdsO_odd x hx).2); omega
  obtain ⟨stEnd, hcurE, hLE, hRE, hsumE, hslE⟩ :=
    stage1_oddBlock_E3_O2 st wL0 wR0 L_start R_end d k j o0.stars.length dsE dsO
      oLast.stars.length eLast.stars.length hdsE_len hdsO_len hd_eq
      ho0_odd hdsE_ev hdsO_odd hoLast heLast (by omega)
      hL_start hR_end hRn (by omega) (by omega) (by omega) hcur
  rw [hds_eq] at hslE
  exact prop31_finish_minus2 st stEnd wL0 wR0 L_start R_end r_prev prevS (o0 :: evens ++ odds ++ [oLast, eLast])
    hL_st hR_st (by omega) hcurE hsumE (by omega) (by omega) hs_ev hprev_ev (by omega) hslE

private theorem shellBounce_sAll_sum {n : Nat} (st stPre stB2 : BagState n)
    (wL0 wR0 r_prev h1 h2 : Nat)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev) (hRn : wR0 ≤ n)
    (hLpre : st.L ≤ stPre.L) (hRpre : stPre.R ≤ st.R)
    (hLB2 : stB2.L = stPre.L + h2) (hRB2 : stB2.R = stPre.R - 1 - h2)
    (hsumPre : stPre.L + stPre.R = wL0 + wR0 + 2)
    (hh1 : h1 = wR0 - stPre.R) (hh1_pos : 1 ≤ h1) (hh2_pos : 1 ≤ h2)
    (hLRB2 : stB2.L ≤ stB2.R)
    (prevS sRem : Fin (n + 1) → Nat) :
    let sAll : Fin (n + 1) → Nat := fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w
    have hLR := st.hLR; have hRn0 := st.hRn
    sAll ⟨wL0, by omega⟩ +
      ((finInterval n (wL0 + 1) (h1 + h2 + 1) (by omega)).map sAll).sum +
      ((finInterval n (wR0 + 1 - h1) h1 (by omega)).map sAll).sum +
      ((finInterval n (wR0 - h1 - h2) h2 (by omega)).map sAll).sum =
    ((finInterval n wL0 r_prev (by omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by omega)).map prevS).sum +
    ((finInterval n st.L (stB2.L - st.L) (by omega)).map sRem).sum +
      ((finInterval n (stPre.R + 1) (st.R - stPre.R) (by omega)).map sRem).sum +
      ((finInterval n (stB2.R + 1) h2 (by omega)).map sRem).sum := by
  intro sAll hLR hRn0
  have hmap_eq : ∀ (l : List (Fin (n + 1))) (f g : Fin (n + 1) → Nat),
      (∀ x ∈ l, f x = g x) → (l.map f).sum = (l.map g).sum := by
    intro l f g h; congr 1; exact List.map_congr_left h
  have hWL_full : finInterval n wL0 (h1 + h2 + 2) (by omega) =
      ⟨wL0, by omega⟩ :: finInterval n (wL0 + 1) (h1 + h2 + 1) (by omega) := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show h1 + h2 + 2 = (h1 + h2 + 1) + 1 by omega),
        finInterval_succ_left (by omega)]
  have hWL_sp : finInterval n wL0 (h1 + h2 + 2) (by omega) =
      finInterval n wL0 r_prev (by omega) ++ finInterval n st.L (stB2.L - st.L) (by omega) := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show h1 + h2 + 2 = r_prev + (stB2.L - st.L) by omega),
        finInterval_append (by omega)]
    congr 1; exact finInterval_eq_of_eq (by omega) (by omega) (by omega) rfl
  have hWRhi_sp : finInterval n (wR0 + 1 - h1) h1 (by omega) =
      finInterval n (stPre.R + 1) (st.R - stPre.R) (by omega) ++
      finInterval n (wR0 + 1 - r_prev) r_prev (by omega) := by
    rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 + 1 - h1 = stPre.R + 1 by omega)
          (show h1 = (st.R - stPre.R) + r_prev by omega),
        finInterval_append (by omega)]
    congr 1; exact finInterval_eq_of_eq (by omega) (by omega) (by omega) rfl
  have hWRlo_eq : finInterval n (wR0 - h1 - h2) h2 (by omega) =
      finInterval n (stB2.R + 1) h2 (by omega) :=
    finInterval_eq_of_eq (by omega) (by omega) (by omega) rfl
  have hLsum : sAll ⟨wL0, by omega⟩ + ((finInterval n (wL0 + 1) (h1 + h2 + 1) (by omega)).map sAll).sum =
      ((finInterval n wL0 r_prev (by omega)).map prevS).sum +
      ((finInterval n st.L (stB2.L - st.L) (by omega)).map sRem).sum := by
    have h1' := congrArg (fun xs => (xs.map sAll).sum) (hWL_full.symm.trans hWL_sp)
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at h1'
    rw [hmap_eq (finInterval n wL0 r_prev _) sAll prevS (fun x hx => by
          rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_left (Or.inl (by omega))),
        hmap_eq (finInterval n st.L (stB2.L - st.L) _) sAll sRem (fun x hx => by
          rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_right (by omega))] at h1'
    exact h1'
  rw [hLsum, hWRhi_sp, hWRlo_eq, List.map_append, List.sum_append]
  rw [hmap_eq (finInterval n (stPre.R + 1) (st.R - stPre.R) _) sAll sRem (fun x hx => by
        rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_right (by omega)),
      hmap_eq (finInterval n (wR0 + 1 - r_prev) r_prev _) sAll prevS (fun x hx => by
        rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_left (Or.inr (by omega))),
      hmap_eq (finInterval n (stB2.R + 1) h2 _) sAll sRem (fun x hx => by
        rw [mem_finInterval] at hx; dsimp [sAll]; exact ite_eq_right (by omega))]
  omega

/-- First two steps of Shell-Bounce (`wL0 --1--> wR0+1 --m--> wL0`), cleanly separated so
    `shellBounce_finish_prop31` stays small and fast. -/
private theorem shellBounce_twoSteps {n : Nat} (stPre : BagState n)
    (wL0 wR0 m : Nat)
    (hm : 2 ≤ m ∧ m % 2 = 0) (hRn : wR0 + 1 ≤ n)
    (hcurPre : stPre.cur.val = wL0)
    (hsumPre : stPre.L + stPre.R = wL0 + wR0 + 2)
    (hRpre_le : stPre.R ≤ wR0) (hLpre_gt : wL0 < stPre.L)
    (hfit : m + 1 < stPre.R - stPre.L + 1) :
    ∃ (stB2 : BagState n),
      stB2.cur.val = wL0 ∧
      stB2.L = stPre.L + m / 2 ∧
      stB2.R = stPre.R - 1 - m / 2 ∧
      stB2.tree.par ⟨stPre.R, by have := stPre.hRn; omega⟩ = ⟨wL0, by omega⟩ ∧
      (⟨stPre.R, by have := stPre.hRn; omega⟩ : Fin (n + 1)) ≠ stB2.tree.root ∧
      AssignedSlice stPre stB2 [m] (fun x => x.val = wR0 + 1) := by
  have hLRp := stPre.hLR; have hRnp := stPre.hRn
  let h2 := m / 2
  let vRlo : Fin (n + 1) := ⟨wR0 + 1, by omega⟩
  let vWL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let stB1 := stPre.stepRaw vRlo stPre.L (stPre.R - 1) (Nat.le_refl _) (by omega) (by omega)
    (by rw [hcurPre]; dsimp [vRlo]; omega) (Or.inr (by dsimp [vRlo]; omega))
  let stB2 := stB1.stepRaw vWL0 (stB1.L + h2) (stB1.R - h2)
    (by dsimp [stB1, BagState.stepRaw]; omega)
    (by dsimp [stB1, BagState.stepRaw, h2]; omega)
    (by dsimp [stB1, BagState.stepRaw]; omega)
    (by dsimp [stB1, BagState.stepRaw, vRlo, vWL0]; omega)
    (Or.inl (by dsimp [stB1, BagState.stepRaw, vWL0]; omega))
  have hext : BagExtends stPre stB2 :=
    { root_eq := rfl
      L_le := by dsimp [stB2, stB1, BagState.stepRaw]; omega
      R_le := by dsimp [stB2, stB1, BagState.stepRaw]; omega
      par_out := fun x hx => by
        dsimp [stB2, stB1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [BagState.stepRaw]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega)] }
  let kB2 := finInterval n stPre.L h2 (by dsimp [h2]; omega) ++
             finInterval n (stPre.R - h2) h2 (by dsimp [h2]; omega)
  have hk_nd : kB2.Nodup := by
    dsimp [kB2]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; dsimp [h2] at *; omega
  have hhole_par : stB2.tree.par ⟨stPre.R, by omega⟩ = vWL0 := by
    dsimp [stB2, stB1]
    rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp [BagState.stepRaw]; omega)),
        BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ _ (by dsimp; omega) (Nat.le_refl _)]
    exact Fin.ext hcurPre
  refine ⟨stB2, rfl, by dsimp [stB2, stB1, BagState.stepRaw, h2],
    by dsimp [stB2, stB1, BagState.stepRaw, h2], hhole_par,
    (stPre.hbag_leaf ⟨stPre.R, by omega⟩ (by omega) (Nat.le_refl _)).1,
    AssignedSlice.singleton hext vRlo rfl kB2 (by simp [kB2, finInterval_length, h2]; omega) hk_nd (fun x hx => ?_)⟩
  simp only [kB2, List.mem_append, mem_finInterval] at hx
  rcases hx with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · refine ⟨by omega, by dsimp [h2] at *; omega, Or.inl (by dsimp [stB2, stB1, BagState.stepRaw, h2] at *; omega),
      (stPre.hbag_leaf x (by omega) (by dsimp [h2] at *; omega)).1, ?_⟩
    dsimp [stB2]
    exact stB1.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw, h2] at *; omega)
  · refine ⟨by dsimp [h2] at *; omega, by dsimp [h2] at *; omega, Or.inr (by dsimp [stB2, stB1, BagState.stepRaw, h2] at *; omega),
      (stPre.hbag_leaf x (by dsimp [h2] at *; omega) (by dsimp [h2] at *; omega)).1, ?_⟩
    dsimp [stB2]
    exact stB1.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by dsimp [stB1, BagState.stepRaw, h2] at *; omega) (by dsimp [stB1, BagState.stepRaw]; omega)

private theorem shellBounce_wL0_hasChildren {n : Nat} (stB2 stB3 : BagState n) (G : GracefulParentTree n)
    (wL0 holeIdx s0 : Nat) (kB3 : List (Fin (n + 1)))
    (hwL0_n : wL0 ≤ n) (hhole_n : holeIdx ≤ n)
    (hhole_gt : stB2.R < holeIdx)
    (hcurB2 : stB2.cur.val = wL0)
    (hLB3 : stB3.L = stB2.L + (s0 - 2) / 2) (hRB3 : stB3.R = stB2.R - s0 / 2)
    (hs0 : 2 ≤ s0 ∧ s0 % 2 = 0) (hL2_pos : 1 ≤ stB2.L) (hLRB3 : stB3.L ≤ stB3.R)
    (hextB3 : BagExtends stB2 stB3) (hext3G : TreeExtendsBag stB3 G)
    (hhole_par : stB2.tree.par ⟨holeIdx, by omega⟩ = ⟨wL0, by omega⟩)
    (hhole_neroot : (⟨holeIdx, by omega⟩ : Fin (n + 1)) ≠ stB2.tree.root)
    (hkB3_len : kB3.length = stB2.L + (s0 - 2) / 2 - stB2.L + (stB2.R - (stB2.R - s0 / 2)))
    (hkB3_nd : kB3.Nodup)
    (hkB3_par : ∀ x ∈ kB3, stB2.L ≤ x.val ∧ x.val ≤ stB2.R ∧
      (x.val < stB2.L + (s0 - 2) / 2 ∨ stB2.R - s0 / 2 < x.val) ∧
      x ≠ stB3.tree.root ∧ stB3.tree.par x = stB2.cur) :
    HasChildren G ⟨wL0, by omega⟩ s0 := by
  have hextB2G := hext3G.trans_bag hextB3
  have hLR2 := stB2.hLR
  let vHole : Fin (n + 1) := ⟨holeIdx, by omega⟩
  refine ⟨vHole :: kB3, by simp only [List.length_cons, hkB3_len]; omega, ?_, ?_⟩
  · rw [List.nodup_cons]; refine ⟨fun hmem => ?_, hkB3_nd⟩
    have p3 := hkB3_par vHole hmem; dsimp [vHole] at p3; omega
  · intro x hx; rw [List.mem_cons] at hx
    rcases hx with rfl | hx3
    · have hout2 : vHole.val < stB2.L ∨ stB2.R < vHole.val := Or.inr hhole_gt
      exact ⟨by rw [hextB2G.root_eq]; exact hhole_neroot,
        by rw [hextB2G.par_out vHole hout2]; exact hhole_par⟩
    · have p := hkB3_par x hx3
      have hout3 : x.val < stB3.L ∨ stB3.R < x.val := by rw [hLB3, hRB3]; exact p.2.2.1
      exact ⟨by rw [hext3G.root_eq]; exact p.2.2.2.1,
        by rw [hext3G.par_out x hout3, p.2.2.2.2]; exact Fin.ext hcurB2⟩

/-- Final step (`wL0 --(s0-1)--> wR0`) + `stage2H1OddHoleCross` for Shell-Bounce,
    factored out to keep `shellBounce_finish_prop31` fast. -/
private theorem shellBounce_stage2 {n : Nat} (stB2 : BagState n)
    (wL0 wR0 h1 h2 holeIdx : Nat) (sAll : Fin (n + 1) → Nat)
    (hh1_pos : 1 ≤ h1) (hh1_odd : h1 % 2 = 1) (hh2_pos : 1 ≤ h2)
    (hRn : wR0 ≤ n) (hhole_n : holeIdx ≤ n)
    (hhole_eq : holeIdx = wR0 - h1)
    (hLB2 : stB2.L = wL0 + h1 + h2 + 2) (hRB2 : stB2.R = wR0 - h1 - h2 - 1)
    (hcurB2 : stB2.cur.val = wL0)
    (hhole_par : stB2.tree.par ⟨holeIdx, by omega⟩ = ⟨wL0, by omega⟩)
    (hhole_neroot : (⟨holeIdx, by omega⟩ : Fin (n + 1)) ≠ stB2.tree.root)
    (hsWL0 : 2 ≤ sAll ⟨wL0, by omega⟩ ∧ sAll ⟨wL0, by omega⟩ % 2 = 0)
    (hs_rest : ∀ w ∈ finInterval n (wL0 + 1) (h1 + h2 + 1) (by have := stB2.hLR; have := stB2.hRn; omega) ++
                     finInterval n (wR0 + 1 - h1) h1 (by have := stB2.hLR; omega) ++
                     finInterval n (wR0 - h1 - h2) h2 (by have := stB2.hLR; omega),
                     2 ≤ sAll w ∧ sAll w % 2 = 0)
    (hsum : sAll ⟨wL0, by omega⟩ +
      ((finInterval n (wL0 + 1) (h1 + h2 + 1) (by have := stB2.hLR; have := stB2.hRn; omega)).map sAll).sum +
      ((finInterval n (wR0 + 1 - h1) h1 (by have := stB2.hLR; omega)).map sAll).sum +
      ((finInterval n (wR0 - h1 - h2) h2 (by have := stB2.hLR; omega)).map sAll).sum = stB2.R - stB2.L + 2) :
    ∃ G : GracefulParentTree n,
      TreeExtendsBag stB2 G ∧
      (∀ w : Fin (n + 1),
        (w.val = wL0 ∨
         (wL0 + 1 ≤ w.val ∧ w.val < wL0 + h1 + h2 + 2) ∨
         (wR0 + 1 - h1 ≤ w.val ∧ w.val ≤ wR0) ∨
         (wR0 - h1 - h2 ≤ w.val ∧ w.val < wR0 - h1)) →
        HasChildren G w (sAll w)) := by
  have hLRB2 := stB2.hLR; have hRnB2 := stB2.hRn
  let s0 := sAll ⟨wL0, by omega⟩
  have hrem_pos : 2 ≤ ((finInterval n (wR0 - h1 - h2) h2 (by omega)).map sAll).sum := by
    have hsp : finInterval n (wR0 - h1 - h2) h2 (by omega) =
        ⟨wR0 - h1 - h2, by omega⟩ :: finInterval n (wR0 - h1 - h2 + 1) (h2 - 1) (by omega) := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show h2 = (h2 - 1) + 1 by omega),
          finInterval_succ_left (by omega)]
    rw [hsp]; simp only [List.map_cons, List.sum_cons]
    have hge2 := (hs_rest ⟨wR0 - h1 - h2, by omega⟩ (by simp only [List.mem_append, mem_finInterval]; omega)).1
    omega
  obtain ⟨stB3, kB3, hextB3, hcurB3, hLB3, hRB3, hkB3_len, hkB3_nd, hkB3_par⟩ :=
    stepRaw_bundle stB2 ⟨wR0, by omega⟩ (stB2.L + (s0 - 2) / 2) (stB2.R - s0 / 2)
      (by omega) (by omega) (by omega) (by rw [hcurB2]; dsimp; omega) (Or.inr (by dsimp; omega))
  obtain ⟨G, hext3G, hch3⟩ :=
    stage2H1OddHoleCross stB3 (wL0 + 1) wR0 h1 h2 sAll hh1_pos hh1_odd hh2_pos
      (by omega) (by omega) hRn (by rw [hcurB3]) (by omega) hs_rest (by omega)
  refine ⟨G, hext3G.trans_bag hextB3, fun w hw => ?_⟩
  by_cases hw0 : w.val = wL0
  · rw [show w = ⟨wL0, by omega⟩ from Fin.ext hw0]
    exact shellBounce_wL0_hasChildren stB2 stB3 G wL0 holeIdx s0 kB3 (by omega) hhole_n (by omega)
      hcurB2 hLB3 hRB3 hsWL0 (by omega) stB3.hLR hextB3 hext3G hhole_par hhole_neroot hkB3_len hkB3_nd hkB3_par
  · have hmem_ch : w ∈ finInterval n (wL0 + 1) (h1 + h2 + 1) (by omega) ++
        finInterval n (wR0 + 1 - h1) h1 (by omega) ++
        finInterval n (wR0 - h1 - h2) h2 (by omega) := by
      simp only [List.mem_append, mem_finInterval]
      rcases hw with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact absurd h hw0
      · exact Or.inl (Or.inl ⟨h1', by omega⟩)
      · exact Or.inl (Or.inr ⟨h1', by omega⟩)
      · exact Or.inr ⟨h1', by omega⟩
    obtain ⟨ls, hlen, hnd, hpar⟩ := hch3 w hmem_ch
    exact ⟨ls, hlen, hnd, fun x hx => ⟨(hpar x hx).2.2.1, (hpar x hx).2.2.2⟩⟩

private theorem shellBounce_pack_result {n : Nat} (st stB2 : BagState n) (G : GracefulParentTree n)
    (wL0 wR0 L_start R_end r_prev h1 h2 stPreR : Nat)
    (hL_prev : wL0 + r_prev ≤ n + 1) (hR_prev : wR0 + 1 - r_prev + r_prev ≤ n + 1)
    (prevS sRem : Fin (n + 1) → Nat) (remA : List BranchA)
    (lbls : Fin remA.length → Fin (n + 1)) (kids : Fin remA.length → List (Fin (n + 1)))
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hLB2 : stB2.L = wL0 + h1 + h2 + 2) (hRB2 : stB2.R = wR0 - h1 - h2 - 1)
    (hh1 : h1 = wR0 - stPreR) (hRpre_le : stPreR ≤ st.R) (hL_le : st.L ≤ stB2.L)
    (hext0B2 : BagExtends st stB2) (hextB2G : TreeExtendsBag stB2 G)
    (hinj : ∀ i1 i2, lbls i1 = lbls i2 → i1 = i2)
    (hL1_p : ∀ i, (L_start ≤ (lbls i).val ∧ (lbls i).val < wL0) ∨ (wR0 + 1 ≤ (lbls i).val ∧ (lbls i).val ≤ R_end))
    (hk_len : ∀ i, (kids i).length = (remA[i]).stars.length)
    (hk_nd : ∀ i, (kids i).Nodup)
    (hk_par : ∀ i x, x ∈ kids i → st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < stB2.L ∨ stB2.R < x.val) ∧
      x ≠ stB2.tree.root ∧ stB2.tree.par x = lbls i)
    (hk_ne_hole : ∀ i x, x ∈ kids i → x.val ≠ stPreR)
    (hsRem_get : ∀ (i : Fin remA.length) (j : Fin (remA[i]).stars.length) (hj : j.val < (kids i).length),
      sRem ((kids i)[j.val]'hj) = (remA[i]).stars[j])
    (hAll_ch : ∀ w : Fin (n + 1),
      (w.val = wL0 ∨ (wL0 + 1 ≤ w.val ∧ w.val < wL0 + h1 + h2 + 2) ∨
       (wR0 + 1 - h1 ≤ w.val ∧ w.val ≤ wR0) ∨ (wR0 - h1 - h2 ≤ w.val ∧ w.val < wR0 - h1)) →
      HasChildren G w (if w.val < st.L ∨ st.R < w.val then prevS w else sRem w)) :
    Prop31Result st wL0 wR0 L_start R_end r_prev hL_prev hR_prev prevS remA := by
  have hLRB2 := stB2.hLR
  refine ⟨G, lbls, kids, hextB2G.trans_bag hext0B2, hinj, hL1_p, hk_len, hk_nd, ?_, ?_, ?_⟩
  · intro i x hx
    have p := hk_par i x hx
    exact ⟨p.1, p.2.1, by rw [hextB2G.root_eq]; exact p.2.2.2.1, by rw [hextB2G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · intro i j hj
    have hmem : (kids i)[j.val]'hj ∈ kids i := List.getElem_mem hj
    have p := hk_par i _ hmem
    have hne := hk_ne_hole i _ hmem
    have hcov : ((kids i)[j.val]'hj).val = wL0 ∨
        (wL0 + 1 ≤ ((kids i)[j.val]'hj).val ∧ ((kids i)[j.val]'hj).val < wL0 + h1 + h2 + 2) ∨
        (wR0 + 1 - h1 ≤ ((kids i)[j.val]'hj).val ∧ ((kids i)[j.val]'hj).val ≤ wR0) ∨
        (wR0 - h1 - h2 ≤ ((kids i)[j.val]'hj).val ∧ ((kids i)[j.val]'hj).val < wR0 - h1) := by
      rcases p.2.2.1 with hlt | hgt
      · by_cases hw0 : ((kids i)[j.val]'hj).val = wL0
        · exact Or.inl hw0
        · exact Or.inr (Or.inl (by omega))
      · by_cases hhi : stPreR < ((kids i)[j.val]'hj).val
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
    have hch_w := hAll_ch _ hcov
    have hnot : ¬ (((kids i)[j.val]'hj).val < st.L ∨ st.R < ((kids i)[j.val]'hj).val) := by omega
    rw [ite_eq_right hnot, hsRem_get i j hj] at hch_w
    exact hch_w
  · intro w hw
    simp only [List.mem_append, mem_finInterval] at hw
    have hcov : w.val = wL0 ∨ (wL0 + 1 ≤ w.val ∧ w.val < wL0 + h1 + h2 + 2) ∨
        (wR0 + 1 - h1 ≤ w.val ∧ w.val ≤ wR0) ∨ (wR0 - h1 - h2 ≤ w.val ∧ w.val < wR0 - h1) := by
      rcases hw with ⟨_, _⟩ | ⟨_, _⟩
      · by_cases hw0 : w.val = wL0
        · exact Or.inl hw0
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    have hch_w := hAll_ch w hcov
    have hout : w.val < st.L ∨ st.R < w.val := by rcases hw with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [ite_eq_left hout] at hch_w
    exact hch_w

/-- Shared Shell-Bounce + Lemma 5c finisher (used by BOTH Proposition 3.1 Case 4b AND Theorem 1C Case 3!). -/
theorem shellBounce_finish_prop31 {n : Nat} (st stPre : BagState n)
    (wL0 wR0 L_start R_end r_prev : Nat)
    (prevS : Fin (n + 1) → Nat) (preA : List BranchA) (eStar : BranchA)
    (heStar : 2 ≤ eStar.stars.length ∧ eStar.stars.length % 2 = 0)
    (hs_ev : ∀ b ∈ preA ++ [eStar], ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hRn : R_end ≤ n) (hR_lo_le : wR0 + 1 ≤ R_end)
    (hextPre : BagExtends st stPre)
    (hcurPre : stPre.cur.val = wL0)
    (hsumPre : stPre.L + stPre.R = wL0 + wR0 + 2)
    (hPre_bal : (stPre.L - st.L) + (st.R - stPre.R) = (preA.map (fun b => b.stars.length)).sum)
    (hh1_pos : 1 ≤ wR0 - stPre.R) (hh1_odd : (wR0 - stPre.R) % 2 = 1)
    (hRpre_le : stPre.R ≤ st.R) (hLpre_gt : wL0 < stPre.L)
    (hslPre : AssignedSlice st stPre (preA.map (fun b => b.stars.length))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 2 ≤ x.val ∧ x.val ≤ R_end)))
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hszPre : stPre.R - stPre.L + 1 = eStar.stars.length +
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((preA ++ [eStar]).map (fun b => b.stars.sum)).sum) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS (preA ++ [eStar]) := by
  have hLR := st.hLR; have hRn' := st.hRn; have hLRp := stPre.hLR; have hRnp := stPre.hRn
  have hLpre_ge := hextPre.L_le
  let h1 := wR0 - stPre.R
  let h2 := eStar.stars.length / 2
  have hh2_pos : 1 ≤ h2 := by dsimp [h2]; omega
  have hL3_ge : 4 ≤ ((preA ++ [eStar]).map (fun b => b.stars.sum)).sum := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have := list_sum_ge_mul 2 eStar.stars (fun s hs => (hs_ev eStar (by simp) s hs).1); omega
  obtain ⟨stB2, hcurB2, hLB2, hRB2, hhole_par, hhole_neroot, hslStar⟩ :=
    shellBounce_twoSteps stPre wL0 wR0 eStar.stars.length heStar (by omega)
      hcurPre hsumPre (by omega) hLpre_gt (by omega)
  have hslAll : AssignedSlice st stB2 ((preA ++ [eStar]).map (fun b => b.stars.length))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
    rw [List.map_append, List.map_singleton]
    exact hslPre.append hslStar
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => by right; omega)
  obtain ⟨hext0B2, lbls, kids, hinj, hL1_p, hk_len, hk_nd, hk_par⟩ := assignedSlice_map_unpack hslAll
  have hLRB2 := stB2.hLR; have hRnB2 := stB2.hRn
  let U_rem := finInterval n st.L (stB2.L - st.L) (by omega) ++
               finInterval n (stPre.R + 1) (st.R - stPre.R) (by omega) ++
               finInterval n (stB2.R + 1) h2 (by dsimp [h2]; omega)
  have hU_nd : U_rem.Nodup := by
    dsimp [U_rem]; rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩,
            finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    · rw [mem_finInterval] at ha hb; subst hab; omega
    · simp only [List.mem_append, mem_finInterval] at ha hb; subst hab; dsimp [h2] at *; omega
  have hk_in_U : ∀ i x, x ∈ kids i → x ∈ U_rem ∧ stB2.tree.par x = lbls i := by
    intro i x hx
    have p := hk_par i x hx
    have hne_hole : x.val ≠ stPre.R := by
      intro heq
      have hx_eq : x = ⟨stPre.R, by omega⟩ := Fin.ext heq
      rw [hx_eq, hhole_par] at p
      have hl := hL1_p i; rw [← p.2.2.2.2] at hl; dsimp at hl; omega
    refine ⟨?_, p.2.2.2.2⟩
    simp only [U_rem, List.mem_append, mem_finInterval]; dsimp [h2]; omega
  obtain ⟨sRem, hsRem_sum, hsRem_P, hsRem_get⟩ :=
    assignedSlice_pigeonhole (preA ++ [eStar]) stB2.tree.par lbls kids U_rem hU_nd
      (by simp [U_rem, finInterval_length]; dsimp [h2]; omega) hinj hk_len hk_nd hk_in_U
  let sAll : Fin (n + 1) → Nat := fun w => if w.val < st.L ∨ st.R < w.val then prevS w else sRem w
  have hsAll_ev : ∀ w : Fin (n + 1),
      (w.val = wL0 ∨ (wL0 + 1 ≤ w.val ∧ w.val < wL0 + h1 + h2 + 2) ∨
       (wR0 + 1 - h1 ≤ w.val ∧ w.val ≤ wR0) ∨ (wR0 - h1 - h2 ≤ w.val ∧ w.val < wR0 - h1)) →
      2 ≤ sAll w ∧ sAll w % 2 = 0 := by
    intro w hw; dsimp [sAll]
    by_cases hout : w.val < st.L ∨ st.R < w.val
    · rw [ite_eq_left hout]
      exact hprev_ev w (by simp only [List.mem_append, mem_finInterval]; dsimp [h1, h2] at hw; rcases hw with h | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    · rw [ite_eq_right hout]
      exact hsRem_P (fun s => 2 ≤ s ∧ s % 2 = 0) hs_ev w
        (by simp only [U_rem, List.mem_append, mem_finInterval]; dsimp [h1, h2] at hw ⊢; rcases hw with h | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have hsum_sAll_full :
      sAll ⟨wL0, by omega⟩ + ((finInterval n (wL0 + 1) (h1 + h2 + 1) (by dsimp [h1, h2]; omega)).map sAll).sum +
      ((finInterval n (wR0 + 1 - h1) h1 (by dsimp [h1]; omega)).map sAll).sum +
      ((finInterval n (wR0 - h1 - h2) h2 (by dsimp [h1, h2]; omega)).map sAll).sum = stB2.R - stB2.L + 2 := by
    have hsp := shellBounce_sAll_sum st stPre stB2 wL0 wR0 r_prev h1 h2 hL_st hR_st (by omega)
      hLpre_ge hRpre_le hLB2 hRB2 hsumPre rfl hh1_pos hh2_pos hLRB2 prevS sRem
    change sAll ⟨wL0, by omega⟩ + ((finInterval n (wL0 + 1) (h1 + h2 + 1) _).map sAll).sum +
      ((finInterval n (wR0 + 1 - h1) h1 _).map sAll).sum +
      ((finInterval n (wR0 - h1 - h2) h2 _).map sAll).sum =
      ((finInterval n wL0 r_prev _).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev _).map prevS).sum +
      ((finInterval n st.L (stB2.L - st.L) _).map sRem).sum +
      ((finInterval n (stPre.R + 1) (st.R - stPre.R) _).map sRem).sum +
      ((finInterval n (stB2.R + 1) h2 _).map sRem).sum at hsp
    simp only [U_rem, List.map_append, List.sum_append] at hsRem_sum
    simp only [List.map_append, List.sum_append] at hszPre
    omega
  obtain ⟨G, hextB2G, hAll_ch⟩ :=
    shellBounce_stage2 stB2 wL0 wR0 h1 h2 stPre.R sAll hh1_pos hh1_odd hh2_pos (by omega) hRnp
      (by dsimp [h1]; omega) (by dsimp [h1, h2]; omega) (by dsimp [h1, h2]; omega)
      hcurB2 hhole_par hhole_neroot (hsAll_ev _ (Or.inl rfl))
      (fun w hw => hsAll_ev w (by
        simp only [List.mem_append, mem_finInterval] at hw
        rcases hw with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))))
      hsum_sAll_full
  exact shellBounce_pack_result st stB2 G wL0 wR0 L_start R_end r_prev h1 h2 stPre.R
    (by omega) (by omega) prevS sRem (preA ++ [eStar]) lbls kids hL_st hR_st
    (by dsimp [h1, h2]; omega) (by dsimp [h1, h2]; omega) rfl hRpre_le hext0B2.L_le
    hext0B2 hextB2G hinj hL1_p hk_len hk_nd hk_par
    (fun i x hx heq => by
      have p := hk_par i x hx
      have hx_eq : x = ⟨stPre.R, by omega⟩ := Fin.ext heq
      rw [hx_eq, hhole_par] at p
      have hl := hL1_p i; rw [← p.2.2.2.2] at hl; dsimp at hl; omega)
    hsRem_get hAll_ch

/-- Proposition 3.1 Case 4(b) (`E % 4 = 3, O = 0`, Shell-Bounce): `remA = preA ++ [eStar]`. -/
private theorem prop31_case3_O0 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d r_prev k : Nat)
    (prevS : Fin (n + 1) → Nat) (preA : List BranchA) (eStar : BranchA)
    (hpreLen : preA.length = 4 * k + 2)
    (hd_eq : 2 * d + 1 = (4 * k + 2) + 1)
    (hpre_ev : ∀ b ∈ preA, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0)
    (heStar : 2 ≤ eStar.stars.length ∧ eStar.stars.length % 2 = 0)
    (hs_ev : ∀ b ∈ preA ++ [eStar], ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hpar_match : (eStar.stars.length / 2) % 2 =
      (r_prev + ((preA ++ [eStar]).map (fun b => b.stars.length / 2)).sum) % 2)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hcur : st.cur.val = R_end)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hsz : st.R - st.L + 1 =
      ((preA ++ [eStar]).map (fun b => b.stars.length)).sum +
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((preA ++ [eStar]).map (fun b => b.stars.sum)).sum) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS (preA ++ [eStar]) := by
  have hLR := st.hLR; have hRn' := st.hRn
  let dsPre := preA.map (fun b => b.stars.length)
  have hdsPre_len : dsPre.length = 4 * k + 2 := by simp [dsPre, hpreLen]
  have hdsPre_ev : ∀ x ∈ dsPre, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact hpre_ev b hb
  have hdsPre_ge : 4 ≤ dsPre.sum := by
    have := list_sum_ge_mul 2 dsPre (fun x hx => (hdsPre_ev x hx).1); omega
  have hdsPre_half : 2 * (preA.map (fun b => b.stars.length / 2)).sum = dsPre.sum := by
    have h := list_sum_half_eq_half_sum dsPre (fun x hx => (hdsPre_ev x hx).2)
    simpa [dsPre, List.map_map, Function.comp_def] using h
  have hsum_all : ((preA ++ [eStar]).map (fun b => b.stars.length)).sum = dsPre.sum + eStar.stars.length := by
    simp [dsPre]
  have hL3_pos : 4 ≤ ((preA ++ [eStar]).map (fun b => b.stars.sum)).sum := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have := list_sum_ge_mul 2 eStar.stars (fun s hs => (hs_ev eStar (by simp) s hs).1); omega
  obtain ⟨stPre, hcurPre, hLPre, hRPre, hsumPre, hslPre⟩ :=
    stage1EvenAltOddCountRL k st L_start R_end (wL0 + wR0) dsPre hdsPre_len hdsPre_ev (by omega)
      (by omega) (by omega) hRn hcur (by omega) (by omega)
  have hpar_pre : (r_prev + dsPre.sum / 2 - 1) % 2 = 1 := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hpar_match
    omega
  exact shellBounce_finish_prop31 st stPre wL0 wR0 L_start R_end r_prev prevS preA eStar
    heStar hs_ev hL_st hR_st hRn (by omega) hslPre.1 (by omega) hsumPre
    (by change _ = dsPre.sum; omega)
    (by omega) (by omega) (by omega) (by omega)
    (hslPre.weaken (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))) hprev_ev (by omega)

private theorem list_drop_append_cons {α : Type} (xs ys : List α) (a : α) :
    (xs ++ a :: ys).drop (xs.length + 1) = ys := by
  induction xs with
  | nil => simp
  | cons x t ih => simp [ih]

private theorem list_getElem_cons_append_last {α : Type} (o0 : α) (evens oddsTail : List α)
    (hpos : 1 ≤ evens.length) :
    (o0 :: (evens ++ oddsTail))[evens.length]'(by simp; omega) = evens[evens.length - 1]'(by omega) := by
  cases evens with
  | nil => simp at hpos
  | cons e0 es =>
    simp only [List.length_cons, List.getElem_cons_succ,
      List.getElem_append_left (by simp : es.length < (e0 :: es).length)]
    rfl

private theorem list_take_cons_append_init {α : Type} (o0 : α) (evens oddsTail : List α)
    (hpos : 1 ≤ evens.length) :
    (o0 :: (evens ++ oddsTail)).take evens.length = o0 :: evens.take (evens.length - 1) := by
  cases evens with
  | nil => simp at hpos
  | cons e0 es =>
    simp only [List.length_cons, List.take_succ_cons,
      List.take_append_of_le_length (by simp : es.length ≤ (e0 :: es).length)]
    rfl

/-- **Proposition 3.1 (Unified Odd-Block Engine for All-Even `s(w) ≥ 2`)**. -/
theorem prop31_odd_block_all_even_s {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d r_prev : Nat)
    (prevS : Fin (n + 1) → Nat) (remA : List BranchA)
    (hrem_len : remA.length = 2 * d + 1)
    (hs_ev : ∀ b ∈ remA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hL_start : L_start + d = wL0) (hR_end : R_end = wR0 + 1 + d) (hRn : R_end ≤ n)
    (hL_st : st.L = wL0 + r_prev) (hR_st : st.R = wR0 - r_prev)
    (hcur : st.cur.val = R_end)
    (hprev_ev : ∀ w ∈ finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega) ++
                     finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega),
                     2 ≤ prevS w ∧ prevS w % 2 = 0)
    (hsz : st.R - st.L + 1 =
      (remA.map (fun b => b.stars.length)).sum +
      ((finInterval n wL0 r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      ((finInterval n (wR0 + 1 - r_prev) r_prev (by have := st.hLR; have := st.hRn; omega)).map prevS).sum +
      (remA.map (fun b => b.stars.sum)).sum)
    (hE1 : (remA.filter (fun b => b.stars.length % 2 == 0)).length % 4 = 1 →
      6 ≤ 2 * r_prev + (remA.map (fun b => b.stars.length)).sum)
    (hE3_O0 : (remA.filter (fun b => b.stars.length % 2 == 0)).length % 4 = 3 →
      (remA.filter (fun b => !(b.stars.length % 2 == 0))).length = 0 →
      ∃ idx : Fin remA.length,
        ((remA[idx]).stars.length / 2) % 2 =
          (r_prev + (remA.map (fun b => b.stars.length / 2)).sum) % 2) :
    Prop31Result st wL0 wR0 L_start R_end r_prev
      (by have := st.hLR; have := st.hRn; omega) (by have := st.hLR; have := st.hRn; omega)
      prevS remA := by
  let isEvenA : BranchA → Bool := fun b => b.stars.length % 2 == 0
  let evens := remA.filter isEvenA
  let odds := remA.filter (fun b => !isEvenA b)
  have hEO_len : evens.length + odds.length = remA.length := by
    have := listFilterPartition_length remA isEvenA
    dsimp [listFilterPartition] at this; rw [List.length_append] at this; exact this
  have hpart_len_sum : ((evens ++ odds).map (fun b => b.stars.length)).sum =
      (remA.map (fun b => b.stars.length)).sum :=
    listFilterPartition_sum remA isEvenA (fun b => b.stars.length)
  have hpart_s_sum : ((evens ++ odds).map (fun b => b.stars.sum)).sum =
      (remA.map (fun b => b.stars.sum)).sum :=
    listFilterPartition_sum remA isEvenA (fun b => b.stars.sum)
  have he_ev : ∀ b ∈ evens, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0 := fun b hb => by
    rw [List.mem_filter] at hb
    have hpos := list_length_pos_of_ne_nil b.stars_ne
    have hmod : b.stars.length % 2 = 0 := beq_iff_eq.mp hb.2
    exact ⟨by omega, hmod⟩
  have ho_odd : ∀ b ∈ odds, 1 ≤ b.stars.length ∧ b.stars.length % 2 = 1 := fun b hb => by
    rw [List.mem_filter] at hb
    have hpos := list_length_pos_of_ne_nil b.stars_ne
    have hmod : b.stars.length % 2 = 1 := by have := hb.2; dsimp [isEvenA] at this; simp at this; exact this
    exact ⟨hpos, hmod⟩
  have hs_ev_part : ∀ b ∈ evens ++ odds, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0 := fun b hb => by
    rw [List.mem_append, List.mem_filter, List.mem_filter] at hb
    rcases hb with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hs_ev b h
  let ⟨eP, heP⟩ := listFilterPartitionEquiv remA isEvenA
  have hmod4 : evens.length % 4 = 0 ∨ evens.length % 4 = 1 ∨ evens.length % 4 = 2 ∨ evens.length % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · apply Prop31Result.reindex eP heP
    exact prop31_case0 st wL0 wR0 L_start R_end d r_prev (evens.length / 4) (odds.length / 2)
      prevS evens odds (by omega) (by omega) (by omega) he_ev ho_odd hs_ev_part
      hL_start hR_end hRn hL_st hR_st hcur hprev_ev (by rw [hpart_len_sum, hpart_s_sum]; exact hsz)
  · let isOddA : BranchA → Bool := fun b => !isEvenA b
    let ⟨eP2, heP2⟩ := listFilterPartitionEquiv remA isOddA
    have hodd_ev_eq : listFilterPartition remA isOddA = odds ++ evens := by
      dsimp [listFilterPartition, isOddA, odds, evens]
      congr 1; apply List.filter_congr; intro b _; simp
    let evPre := evens.take (evens.length - 1)
    let eLast := evens[evens.length - 1]'(by omega)
    have hev_sp : evPre ++ [eLast] = evens := by
      have h1' := List.take_append_drop (evens.length - 1) evens
      have h2' : evens.drop (evens.length - 1) = [eLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    have hlist_eq : odds ++ evPre ++ [eLast] = listFilterPartition remA isOddA := by
      rw [List.append_assoc, hev_sp, hodd_ev_eq]
    have hlen_sum2 : ((odds ++ evPre ++ [eLast]).map (fun b => b.stars.length)).sum =
        (remA.map (fun b => b.stars.length)).sum := by
      rw [hlist_eq]; exact listFilterPartition_sum remA isOddA (fun b => b.stars.length)
    have hs_sum2 : ((odds ++ evPre ++ [eLast]).map (fun b => b.stars.sum)).sum =
        (remA.map (fun b => b.stars.sum)).sum := by
      rw [hlist_eq]; exact listFilterPartition_sum remA isOddA (fun b => b.stars.sum)
    apply Prop31Result.reindex eP2 heP2
    rw [← hlist_eq]
    exact prop31_case1_ge6 st wL0 wR0 L_start R_end d r_prev (evens.length / 4) (odds.length / 2)
      prevS odds evPre eLast (by omega) (by dsimp [evPre]; rw [List.length_take]; omega) (by omega)
      ho_odd (fun b hb => he_ev b (hev_sp ▸ List.mem_append_left _ hb))
      (he_ev eLast (List.getElem_mem _))
      (fun b hb => by
        rw [hlist_eq, hodd_ev_eq] at hb
        rw [List.mem_append] at hb; rcases hb with h | h
        · exact hs_ev_part b (List.mem_append_right _ h)
        · exact hs_ev_part b (List.mem_append_left _ h))
      (by rw [hlen_sum2]; exact hE1 h1)
      hL_start hR_end hRn hL_st hR_st hcur hprev_ev (by rw [hlen_sum2, hs_sum2]; exact hsz)
  · apply Prop31Result.reindex eP heP
    have ho_pos : 1 ≤ odds.length := by omega
    let idxO : Fin (listFilterPartition remA isEvenA).length := ⟨evens.length, by
      rw [listFilterPartition_length]; omega⟩
    apply Prop31Result.reindex (listMoveToFrontEquiv _ idxO) (listMoveToFront_getElem _ idxO)
    rcases ho_eq : odds with _ | ⟨o0, odds'⟩
    · rw [ho_eq] at ho_pos; simp at ho_pos
    · have hmtf : listMoveToFront (listFilterPartition remA isEvenA) idxO = o0 :: (evens ++ odds') := by
        dsimp [listMoveToFront, listFilterPartition, idxO]
        have hget : (evens ++ odds)[evens.length]'(by rw [List.length_append]; omega) = o0 := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
        have htk : (evens ++ odds).take evens.length = evens := List.take_left
        have hdr : (evens ++ odds).drop (evens.length + 1) = odds' := by
          rw [ho_eq]; exact list_drop_append_cons evens odds' o0
        simp [evens, odds, hget, htk, hdr]
      have hlen_sum2 : ((o0 :: (evens ++ odds')).map (fun b => b.stars.length)).sum =
          (remA.map (fun b => b.stars.length)).sum := by
        rw [← hmtf, listMoveToFront_sum]; exact hpart_len_sum
      have hs_sum2 : ((o0 :: (evens ++ odds')).map (fun b => b.stars.sum)).sum =
          (remA.map (fun b => b.stars.sum)).sum := by
        rw [← hmtf, listMoveToFront_sum]; exact hpart_s_sum
      rw [hmtf]
      exact prop31_case2 st wL0 wR0 L_start R_end d r_prev (evens.length / 4) (odds'.length / 2)
        prevS o0 evens odds' (by omega) (by rw [ho_eq] at hEO_len; simp at hEO_len; omega)
        (by rw [ho_eq] at hEO_len; simp at hEO_len; omega)
        (ho_odd o0 (by rw [ho_eq]; simp)) he_ev (fun b hb => ho_odd b (by rw [ho_eq]; simp [hb]))
        (fun b hb => by
          simp only [List.mem_cons, List.mem_append] at hb
          rcases hb with rfl | h | h
          · exact hs_ev_part b (List.mem_append_right _ (by rw [ho_eq]; simp))
          · exact hs_ev_part b (List.mem_append_left _ h)
          · exact hs_ev_part b (List.mem_append_right _ (by rw [ho_eq]; simp [h])))
        hL_start hR_end hRn hL_st hR_st hcur hprev_ev (by rw [hlen_sum2, hs_sum2]; exact hsz)
  · by_cases ho0 : odds.length = 0
    · obtain ⟨idxS, hidxS⟩ := hE3_O0 h3 ho0
      apply Prop31Result.reindex (listMoveToBackEquiv remA idxS) (listMoveToBack_getElem remA idxS)
      let preA := remA.take idxS.val ++ remA.drop (idxS.val + 1)
      let eStar := remA[idxS]
      have hmtb : listMoveToBack remA idxS = preA ++ [eStar] := rfl
      have hlen_sum2 : ((preA ++ [eStar]).map (fun b => b.stars.length)).sum =
          (remA.map (fun b => b.stars.length)).sum := listMoveToBack_sum remA idxS _
      have hs_sum2 : ((preA ++ [eStar]).map (fun b => b.stars.sum)).sum =
          (remA.map (fun b => b.stars.sum)).sum := listMoveToBack_sum remA idxS _
      have hhalf_sum2 : ((preA ++ [eStar]).map (fun b => b.stars.length / 2)).sum =
          (remA.map (fun b => b.stars.length / 2)).sum := listMoveToBack_sum remA idxS _
      have hall_ev : ∀ b ∈ remA, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0 := fun b hb => by
        by_cases hbe : isEvenA b = true
        · exact he_ev b (List.mem_filter.mpr ⟨hb, hbe⟩)
        · exfalso
          have hmem_o : b ∈ odds := List.mem_filter.mpr ⟨hb, by simp [hbe]⟩
          have hnil_o : odds = [] := List.eq_nil_of_length_eq_zero ho0
          rw [hnil_o] at hmem_o; simp at hmem_o
      have hpre_sub : ∀ b ∈ preA ++ [eStar], b ∈ remA := fun b hb => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have hback := listMoveToBack_getElem remA idxS ((listMoveToBackEquiv remA idxS).invFun ⟨j, hj⟩)
        simp only [(listMoveToBackEquiv remA idxS).right_inv] at hback
        change (preA ++ [eStar])[j]'hj ∈ remA
        rw [show (preA ++ [eStar])[j]'hj = remA[(listMoveToBackEquiv remA idxS).invFun ⟨j, hj⟩] from hback]
        exact List.getElem_mem _
      rw [hmtb]
      exact prop31_case3_O0 st wL0 wR0 L_start R_end d r_prev (evens.length / 4) prevS preA eStar
        (by dsimp [preA]; rw [List.length_append, List.length_take, List.length_drop]; have := idxS.isLt; omega)
        (by omega)
        (fun b hb => hall_ev b (hpre_sub b (List.mem_append_left _ hb)))
        (hall_ev eStar (List.getElem_mem _))
        (fun b hb => hs_ev b (hpre_sub b hb))
        (by rw [hhalf_sum2]; exact hidxS)
        hL_start hR_end hRn hL_st hR_st hcur hprev_ev (by rw [hlen_sum2, hs_sum2]; exact hsz)
    · apply Prop31Result.reindex eP heP
      have ho_ge2 : 2 ≤ odds.length := by omega
      let idxO : Fin (listFilterPartition remA isEvenA).length := ⟨evens.length, by
        rw [listFilterPartition_length]; omega⟩
      apply Prop31Result.reindex (listMoveToFrontEquiv _ idxO) (listMoveToFront_getElem _ idxO)
      rcases ho_eq : odds with _ | ⟨o0, oddsTail⟩
      · rw [ho_eq] at ho_ge2; simp at ho_ge2
      · have hmtf : listMoveToFront (listFilterPartition remA isEvenA) idxO = o0 :: (evens ++ oddsTail) := by
          dsimp [listMoveToFront, listFilterPartition, idxO]
          have hget : (evens ++ odds)[evens.length]'(by rw [List.length_append]; omega) = o0 := by
            rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
          have htk : (evens ++ odds).take evens.length = evens := List.take_left
          have hdr : (evens ++ odds).drop (evens.length + 1) = oddsTail := by
            rw [ho_eq]; exact list_drop_append_cons evens oddsTail o0
          simp [evens, odds, hget, htk, hdr]
        rw [hmtf]
        let idxE : Fin (o0 :: (evens ++ oddsTail)).length := ⟨evens.length, by simp; omega⟩
        apply Prop31Result.reindex (listMoveToBackEquiv _ idxE) (listMoveToBack_getElem _ idxE)
        let evPre := evens.take (evens.length - 1)
        let eLast := evens[evens.length - 1]'(by omega)
        have hev_sp : evPre ++ [eLast] = evens := by
          have h1' := List.take_append_drop (evens.length - 1) evens
          have h2' : evens.drop (evens.length - 1) = [eLast] := by
            rw [List.drop_eq_getElem_cons (by omega)]
            congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
          rw [h2'] at h1'; exact h1'
        have hot_pos : 1 ≤ oddsTail.length := by rw [ho_eq] at ho_ge2; simp at ho_ge2; omega
        let oddsMid := oddsTail.take (oddsTail.length - 1)
        let oLast := oddsTail[oddsTail.length - 1]'(by omega)
        have hot_sp : oddsMid ++ [oLast] = oddsTail := by
          have h1' := List.take_append_drop (oddsTail.length - 1) oddsTail
          have h2' : oddsTail.drop (oddsTail.length - 1) = [oLast] := by
            rw [List.drop_eq_getElem_cons (by omega)]
            congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
          rw [h2'] at h1'; exact h1'
        have hmtb : listMoveToBack (o0 :: (evens ++ oddsTail)) idxE =
            o0 :: evPre ++ oddsMid ++ [oLast, eLast] := by
          dsimp [listMoveToBack, idxE]
          have hget : (o0 :: (evens ++ oddsTail))[evens.length]'(by simp; omega) = eLast :=
            list_getElem_cons_append_last o0 evens oddsTail (by omega)
          have htk : (o0 :: (evens ++ oddsTail)).take evens.length = o0 :: evPre :=
            list_take_cons_append_init o0 evens oddsTail (by omega)
          have hdr : (o0 :: (evens ++ oddsTail)).drop (evens.length + 1) = oddsTail := by
            simp only [List.drop_succ_cons]; exact List.drop_left
          rw [hget, htk, hdr, ← hot_sp]
          simp [List.append_assoc]
        have hlen_sum3 : ((o0 :: evPre ++ oddsMid ++ [oLast, eLast]).map (fun b => b.stars.length)).sum =
            (remA.map (fun b => b.stars.length)).sum := by
          rw [← hmtb, listMoveToBack_sum, ← hmtf, listMoveToFront_sum]; exact hpart_len_sum
        have hs_sum3 : ((o0 :: evPre ++ oddsMid ++ [oLast, eLast]).map (fun b => b.stars.sum)).sum =
            (remA.map (fun b => b.stars.sum)).sum := by
          rw [← hmtb, listMoveToBack_sum, ← hmtf, listMoveToFront_sum]; exact hpart_s_sum
        rw [hmtb]
        exact prop31_case3_O2 st wL0 wR0 L_start R_end d r_prev (evens.length / 4) (oddsMid.length / 2)
          prevS o0 evPre oddsMid oLast eLast
          (by dsimp [evPre]; rw [List.length_take]; omega)
          (by dsimp [oddsMid]; rw [List.length_take]; rw [ho_eq] at hEO_len; simp at hEO_len; omega)
          (by dsimp [oddsMid]; rw [List.length_take]; rw [ho_eq] at hEO_len; simp at hEO_len; omega)
          (ho_odd o0 (by rw [ho_eq]; simp))
          (fun b hb => he_ev b (hev_sp ▸ List.mem_append_left _ hb))
          (fun b hb => ho_odd b (by rw [ho_eq]; exact List.mem_cons_of_mem _ (hot_sp ▸ List.mem_append_left _ hb)))
          (ho_odd oLast (by rw [ho_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem _)))
          (he_ev eLast (List.getElem_mem _))
          (fun b hb => by
            simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | (h | h) | rfl | rfl
            · exact hs_ev_part b (List.mem_append_right _ (by rw [ho_eq]; simp))
            · exact hs_ev_part b (List.mem_append_left _ (hev_sp ▸ List.mem_append_left _ h))
            · exact hs_ev_part b (List.mem_append_right _ (by rw [ho_eq]; exact List.mem_cons_of_mem _ (hot_sp ▸ List.mem_append_left _ h)))
            · exact hs_ev_part oLast (List.mem_append_right _ (by rw [ho_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem _)))
            · exact hs_ev_part eLast (List.mem_append_left _ (List.getElem_mem _)))
          hL_start hR_end hRn hL_st hR_st hcur hprev_ev (by rw [hlen_sum3, hs_sum3]; exact hsz)

/-! ## 4. Theorem 1A: Complete Odd-`m` All-Even-`s(w)` Diameter-6 Theorem -/

private theorem branchA_eq {a b : BranchA} (hp : a.p = b.p) (hs : a.stars = b.stars) : a = b := by
  cases a; cases b; simp at hp hs; subst hp; subst hs; rfl

private theorem rootedH3Tree_eq {T1 T2 : RootedH3Tree}
    (hA : T1.branchesA = T2.branchesA) (hB : T1.starsB = T2.starsB)
    (hL : T1.centerLeaves = T2.centerLeaves) : T1 = T2 := by
  cases T1; cases T2; simp at hA hB hL; subst hA; subst hB; subst hL; rfl

private theorem hasChildren_congr_eq {n : Nat} {G : GracefulParentTree n}
    {w1 w2 : Fin (n + 1)} {d1 d2 : Nat} (hw : w1 = w2) (hd : d1 = d2)
    (h : HasChildren G w1 d1) : HasChildren G w2 d2 := by
  subst hw; subst hd; exact h

/-- Helper for Theorem 1A corner `(m = 3, M = 4)` when the second odd branch has `s2 ≥ 4`.
    Uses 3 transparent `stepRaw` steps placing `o2`'s child at `wR0 = n - 2`, then `stage2FromLeftPlus2`. -/
private theorem theorem1A_m3_M4_ge4 (T : RootedH3Tree) (o1 o2 e1 : BranchA)
    (s1 s2 sa sb : Nat)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hA : T.branchesA = [o1, o2, e1])
    (hp1 : o1.p = 0) (hp2 : o2.p = 0) (hp3 : e1.p = 0)
    (hs1 : o1.stars = [s1]) (hs2 : o2.stars = [s2]) (hs3 : e1.stars = [sa, sb])
    (h1_ev : 2 ≤ s1 ∧ s1 % 2 = 0) (h2_ev : 4 ≤ s2 ∧ s2 % 2 = 0)
    (ha_ev : 2 ≤ sa ∧ sa % 2 = 0) (hb_ev : 2 ≤ sb ∧ sb % 2 = 0) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges
  have hn_eq : n = 7 + s1 + s2 + sa + sb := by
    have hp : ∀ b ∈ T.branchesA, b.p = 0 := fun b hb => by
      rw [hA] at hb; simp at hb; rcases hb with rfl | rfl | rfl <;> assumption
    have h := T.numEdges_pure_eq hr hp
    rw [hA, hk] at h; simp [hs1, hs2, hs3] at h; dsimp [n]; omega
  let st0 := BagState.initStar n ⟨n, by omega⟩ 1 2 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst0 := BagState.initStar_props n ⟨n, by omega⟩ 1 2 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  let st1 := st0.stepRaw ⟨1, by omega⟩ 3 (n - 2) (by dsimp [st0, BagState.initStar, BagState.stepRaw]; omega)
    (by omega) (by dsimp [st0, BagState.initStar, BagState.stepRaw]; omega)
    (by dsimp [st0, BagState.initStar, BagState.stepRaw]; omega) (Or.inl (by dsimp; omega))
  let st2 := st1.stepRaw ⟨n - 1, by omega⟩ 3 (n - 3) (by dsimp [st1, BagState.stepRaw]; omega)
    (by omega) (by dsimp [st1, BagState.stepRaw]; omega)
    (by dsimp [st1, BagState.stepRaw]; omega) (Or.inr (by dsimp; omega))
  let st3 := st2.stepRaw ⟨3, by omega⟩ 5 (n - 3) (by dsimp [st2, BagState.stepRaw]; omega)
    (by omega) (by dsimp [st2, BagState.stepRaw]; omega)
    (by dsimp [st2, BagState.stepRaw]; omega) (Or.inl (by dsimp; omega))
  let sFun : Fin (n + 1) → Nat := fun w =>
    if w.val = 2 then s1 else if w.val = 3 then sa else if w.val = 4 then sb else s2
  have hI3 : finInterval n 2 3 (by omega) = [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] := by
    rw [finInterval_succ_left (by omega), finInterval_succ_left (by omega),
        finInterval_succ_left (by omega), finInterval_zero]
  have hI1 : finInterval n (n - 2 + 1 - 1) 1 (by omega) = [⟨n - 2, by omega⟩] := by
    rw [finInterval_eq_of_eq (by omega) (by omega) (show n - 2 + 1 - 1 = n - 2 by omega) rfl,
        finInterval_succ_left (by omega), finInterval_zero]
  obtain ⟨G, hext3G, hch3⟩ :=
    stage2FromLeftPlus2 st3 2 (n - 2) 3 1 sFun (by omega) (by omega) (by omega)
      (by dsimp [st3, BagState.stepRaw]; omega) (by dsimp [st3, BagState.stepRaw]; omega) (by omega)
      rfl (by dsimp [st3, BagState.stepRaw]; omega)
      (fun w hw => by
        rw [hI3, hI1] at hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (rfl | rfl | rfl) | rfl <;> dsimp [sFun] <;>
          first | exact h1_ev | exact ha_ev | exact hb_ev |
                  (rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨by omega, h2_ev.2⟩))
      (by rw [hI3, hI1]; dsimp [st3, BagState.stepRaw, sFun]
          simp [ite_eq_right (show n - 2 ≠ 2 by omega),
                ite_eq_right (show n - 2 ≠ 3 by omega),
                ite_eq_right (show n - 2 ≠ 4 by omega)]; omega)
      (fun _ _ => by dsimp [sFun]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h2_ev.1)
  have hrootG : G.root.val = 0 := by rw [hext3G.root_eq]; exact hst0.1
  let aLbl : Fin T.branchesA.length → Fin (n + 1) := fun i =>
    if i.val = 0 then ⟨n, by omega⟩ else if i.val = 1 then ⟨1, by omega⟩ else ⟨n - 1, by omega⟩
  let aStarKids : Fin T.branchesA.length → List (Fin (n + 1)) := fun i =>
    if i.val = 0 then [⟨2, by omega⟩] else if i.val = 1 then [⟨n - 2, by omega⟩] else [⟨3, by omega⟩, ⟨4, by omega⟩]
  have hlenA : T.branchesA.length = 3 := by rw [hA]; rfl
  have hparL1 : ∀ x : Fin (n + 1), (x.val = 1 ∨ x.val = n - 1 ∨ x.val = n) → x ≠ G.root ∧ G.par x = G.root := by
    intro x hx
    refine ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; omega, ?_⟩
    rw [hext3G.par_out x (by dsimp [st3, BagState.stepRaw]; omega)]
    dsimp [st3, st2, st1]
    rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega),
        BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega),
        BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega),
        hext3G.root_eq]
    rcases hx with h | h | h
    · exact hst0.2.2.2.2.2.1 x (by omega) (by omega)
    · exact hst0.2.2.2.2.2.2 x (by omega) (by omega)
    · exact hst0.2.2.2.2.2.2 x (by omega) (by omega)
  have hpar2 : G.par ⟨2, by omega⟩ = ⟨n, by omega⟩ := by
    rw [hext3G.par_out _ (Or.inl (by dsimp [st3, BagState.stepRaw]; omega))]
    dsimp [st3, st2, st1]
    rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)),
        BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp; omega)),
        BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ _ (by dsimp [st0, BagState.initStar, BagState.stepRaw]; omega) (by dsimp; omega)]
    rfl
  have hparNm2 : G.par ⟨n - 2, by omega⟩ = ⟨1, by omega⟩ := by
    rw [hext3G.par_out _ (Or.inr (by dsimp [st3, BagState.stepRaw]; omega))]
    dsimp [st3, st2]
    rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp; omega)),
        BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ _ (by dsimp; omega) (by dsimp [st1, BagState.stepRaw]; omega)]
    rfl
  have hpar34 : ∀ x : Fin (n + 1), (x.val = 3 ∨ x.val = 4) → G.par x = ⟨n - 1, by omega⟩ := by
    intro x hx
    rw [hext3G.par_out x (Or.inl (by dsimp [st3, BagState.stepRaw]; omega))]
    dsimp [st3]
    exact st2.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [st2, BagState.stepRaw]; omega) (by omega)
  have hch_of : ∀ w : Fin (n + 1), w ∈ [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨n - 2, by omega⟩] →
      HasChildren G w (sFun w) := fun w hw => by
    have hmem : w ∈ finInterval n 2 3 (by omega) ++ finInterval n (n - 2 + 1 - 1) 1 (by omega) := by
      simp only [List.mem_append, mem_finInterval]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · left; dsimp; omega
      · left; dsimp; omega
      · left; dsimp; omega
      · right; dsimp; omega
    obtain ⟨ls, hlen, hnd, hpar⟩ := hch3 w hmem
    exact ⟨ls, hlen, hnd, fun x hx => ⟨(hpar x hx).2.2.1, (hpar x hx).2.2.2⟩⟩
  have hB0 : ∀ j : Fin T.starsB.length, False := fun j =>
    Nat.not_lt_zero j.val ((show T.starsB.length = 0 by rw [hk]; rfl) ▸ j.isLt)
  apply T.zeroCentered_of_children hr rfl G (Or.inl hrootG) aLbl
    (fun i1 i2 heq => by
      have h1 : i1.val < 3 := hlenA ▸ i1.isLt; have h2 : i2.val < 3 := hlenA ▸ i2.isLt
      have hv := congrArg Fin.val heq; dsimp [aLbl] at hv
      match i1, i2 with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => simp at hv; omega | ⟨0, _⟩, ⟨2, _⟩ => simp at hv; omega
      | ⟨1, _⟩, ⟨0, _⟩ => simp at hv; omega | ⟨1, _⟩, ⟨2, _⟩ => simp at hv; omega
      | ⟨2, _⟩, ⟨0, _⟩ => simp at hv; omega | ⟨2, _⟩, ⟨1, _⟩ => simp at hv; omega)
    (fun i => by
      have hi : i.val < 3 := hlenA ▸ i.isLt
      match i with
      | ⟨0, _⟩ => exact hparL1 _ (Or.inr (Or.inr rfl))
      | ⟨1, _⟩ => exact hparL1 _ (Or.inl rfl)
      | ⟨2, _⟩ => exact hparL1 _ (Or.inr (Or.inl rfl)))
    (fun j => absurd (hB0 j) id)
    (fun j => absurd (hB0 j) id)
    (fun j => absurd (hB0 j) id)
    (fun _ j => absurd (hB0 j) id)
    (fun j => absurd (hB0 j) id)
    (fun _ => [])
    (fun i => by
      have hmem : T.branchesA[i.val]'i.isLt ∈ [o1, o2, e1] := hA ▸ List.getElem_mem i.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      change 0 = (T.branchesA[i.val]'i.isLt).p
      rcases hmem with h | h | h <;> rw [h] <;> omega)
    (fun _ => by simp)
    (fun _ _ hx => by simp at hx)
    aStarKids
    (fun i => by
      have hi : i.val < 3 := hlenA ▸ i.isLt
      match i with
      | ⟨0, h0⟩ =>
        have hget : T.branchesA[0]'h0 = o1 := list_getElem_eq_of_eq hA 0 h0 (by simp)
        simp only [aStarKids, Fin.getElem_fin, hget, hs1]; rfl
      | ⟨1, h1'⟩ =>
        have hget : T.branchesA[1]'h1' = o2 := list_getElem_eq_of_eq hA 1 h1' (by simp)
        simp only [aStarKids, Fin.getElem_fin, hget, hs2]; rfl
      | ⟨2, h2'⟩ =>
        have hget : T.branchesA[2]'h2' = e1 := list_getElem_eq_of_eq hA 2 h2' (by simp)
        simp only [aStarKids, Fin.getElem_fin, hget, hs3]; rfl)
    (fun i => by
      have hi : i.val < 3 := hlenA ▸ i.isLt
      match i with
      | ⟨0, _⟩ => simp [aStarKids]
      | ⟨1, _⟩ => simp [aStarKids]
      | ⟨2, _⟩ => simp [aStarKids])
    (fun i x hx => by
      have hi : i.val < 3 := hlenA ▸ i.isLt
      match i with
      | ⟨0, _⟩ =>
        simp [aStarKids] at hx; subst hx
        exact ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; dsimp at this; omega, hpar2⟩
      | ⟨1, _⟩ =>
        simp [aStarKids] at hx; subst hx
        exact ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; dsimp at this; omega, hparNm2⟩
      | ⟨2, _⟩ =>
        simp [aStarKids] at hx; rcases hx with rfl | rfl
        · exact ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; dsimp at this; omega, hpar34 _ (Or.inl rfl)⟩
        · exact ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; dsimp at this; omega, hpar34 _ (Or.inr rfl)⟩)
    (fun _ _ hx => by simp at hx)
    (fun i j => by
      have hi : i.val < 3 := hlenA ▸ i.isLt
      match i with
      | ⟨0, h0⟩ =>
        have hget : T.branchesA[0]'h0 = o1 := list_getElem_eq_of_eq hA 0 h0 (by simp)
        have hj0 : j.val = 0 := by have hj := j.isLt; simp only [Fin.getElem_fin, hget, hs1, List.length_cons, List.length_nil] at hj; omega
        have hstars : (T.branchesA[0]'h0).stars = [s1] := by rw [hget, hs1]
        have hval : (T.branchesA[0]'h0).stars[j] = s1 := by
          have := list_getElem_eq_of_eq hstars j.val j.isLt (by simp; omega)
          simp only [Fin.getElem_fin] at this ⊢; rw [this]; simp [hj0]
        have hkids : (aStarKids ⟨0, h0⟩)[j.val]'(by simp [aStarKids, hj0]) = ⟨2, by omega⟩ := by simp [aStarKids, hj0]
        exact hasChildren_congr_eq hkids.symm (by simp [sFun, hval]) (hch_of ⟨2, by omega⟩ (by simp))
      | ⟨1, h1'⟩ =>
        have hget : T.branchesA[1]'h1' = o2 := list_getElem_eq_of_eq hA 1 h1' (by simp)
        have hj0 : j.val = 0 := by have hj := j.isLt; simp only [Fin.getElem_fin, hget, hs2, List.length_cons, List.length_nil] at hj; omega
        have hstars : (T.branchesA[1]'h1').stars = [s2] := by rw [hget, hs2]
        have hval : (T.branchesA[1]'h1').stars[j] = s2 := by
          have := list_getElem_eq_of_eq hstars j.val j.isLt (by simp; omega)
          simp only [Fin.getElem_fin] at this ⊢; rw [this]; simp [hj0]
        have hkids : (aStarKids ⟨1, h1'⟩)[j.val]'(by simp [aStarKids, hj0]) = ⟨n - 2, by omega⟩ := by simp [aStarKids, hj0]
        have hsf : sFun ⟨n - 2, by omega⟩ = s2 := by
          dsimp [sFun]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hasChildren_congr_eq hkids.symm (hsf.trans hval.symm) (hch_of ⟨n - 2, by omega⟩ (by simp))
      | ⟨2, h2'⟩ =>
        have hget : T.branchesA[2]'h2' = e1 := list_getElem_eq_of_eq hA 2 h2' (by simp)
        have hjlt : j.val < 2 := by have hj := j.isLt; simp only [Fin.getElem_fin, hget, hs3] at hj; omega
        have hstars : (T.branchesA[2]'h2').stars = [sa, sb] := by rw [hget, hs3]
        match j with
        | ⟨0, hj0⟩ =>
          have hval : (T.branchesA[2]'h2').stars[0]'hj0 = sa :=
            (list_getElem_eq_of_eq hstars 0 hj0 (by simp)).trans rfl
          have hkids : (aStarKids ⟨2, h2'⟩)[0]'(by simp [aStarKids]) = ⟨3, by omega⟩ := by simp [aStarKids]
          have hsf : sFun ⟨3, by omega⟩ = sa := rfl
          exact hasChildren_congr_eq hkids.symm (hsf.trans hval.symm) (hch_of ⟨3, by omega⟩ (by simp))
        | ⟨1, hj1⟩ =>
          have hval : (T.branchesA[2]'h2').stars[1]'hj1 = sb :=
            (list_getElem_eq_of_eq hstars 1 hj1 (by simp)).trans rfl
          have hkids : (aStarKids ⟨2, h2'⟩)[1]'(by simp [aStarKids]) = ⟨4, by omega⟩ := by simp [aStarKids]
          have hsf : sFun ⟨4, by omega⟩ = sb := rfl
          exact hasChildren_congr_eq hkids.symm (hsf.trans hval.symm) (hch_of ⟨4, by omega⟩ (by simp)))

/-- Corner handler for Theorem 1A when `m = 3, E = 1, M_tot = 4`: routes either to
    `lemma5d_k1_s2_exact` (if both odd branches have `[2]`) or to `theorem1A_m3_M4_ge4`. -/
private theorem theorem1A_m3_M4 (T : RootedH3Tree)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm3 : T.branchesA.length = 3)
    (hE1 : (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length = 1)
    (hM4 : (T.branchesA.map (fun b => b.stars.length)).sum = 4) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let isOddA : BranchA → Bool := fun b => b.stars.length % 2 == 1
  apply T.zeroCentered_of_partitionA isOddA
  let T1 : RootedH3Tree := { branchesA := listFilterPartition T.branchesA isOddA, starsB := T.starsB,
                             starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
  change HasZeroCenteredGraceful T1.numEdges T1.toGraph .center
  have hOdds_eq : T.branchesA.filter isOddA = T.branchesA.filter (fun b => !(b.stars.length % 2 == 0)) := by
    apply List.filter_congr; intro b _; dsimp [isOddA]; cases h : b.stars.length % 2 with
    | zero => simp | succ k => cases k with | zero => simp | succ _ => omega
  have hEvens_eq : T.branchesA.filter (fun b => !isOddA b) = T.branchesA.filter (fun b => b.stars.length % 2 == 0) := by
    apply List.filter_congr; intro b _; dsimp [isOddA]; cases h : b.stars.length % 2 with
    | zero => simp | succ k => cases k with | zero => simp | succ _ => omega
  have hlen1 : T1.branchesA.length = 3 := by dsimp [T1]; rw [listFilterPartition_length]; exact hm3
  have hsum1 : (T1.branchesA.map (fun b => b.stars.length)).sum = 4 := by
    dsimp [T1]; rw [listFilterPartition_sum]; exact hM4
  have hmem1 : ∀ b ∈ T1.branchesA, b ∈ T.branchesA := fun b hb => by
    dsimp [T1, listFilterPartition] at hb; rw [List.mem_append, List.mem_filter, List.mem_filter] at hb
    rcases hb with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hO_len : (T.branchesA.filter isOddA).length = 2 := by
    have h := listFilterPartition_length T.branchesA isOddA
    dsimp [listFilterPartition] at h; rw [List.length_append, hEvens_eq] at h; omega
  have hE_len : (T.branchesA.filter (fun b => !isOddA b)).length = 1 := by rw [hEvens_eq]; exact hE1
  rcases hO_eq : T.branchesA.filter isOddA with _ | ⟨o1, _ | ⟨o2, rO⟩⟩
  · rw [hO_eq] at hO_len; simp at hO_len
  · rw [hO_eq] at hO_len; simp at hO_len
  · have hrO : rO = [] := by rw [hO_eq] at hO_len; simpa using hO_len
    subst hrO
    rcases hE_eq : T.branchesA.filter (fun b => !isOddA b) with _ | ⟨e1, rE⟩
    · rw [hE_eq] at hE_len; simp at hE_len
    · have hrE : rE = [] := by rw [hE_eq] at hE_len; simpa using hE_len
      subst hrE
      have hA1 : T1.branchesA = [o1, o2, e1] := by dsimp [T1, listFilterPartition]; rw [hO_eq, hE_eq]; rfl
      have ho1_pos := list_length_pos_of_ne_nil o1.stars_ne
      have ho2_pos := list_length_pos_of_ne_nil o2.stars_ne
      have he1_pos := list_length_pos_of_ne_nil e1.stars_ne
      have he1_ev : e1.stars.length % 2 = 0 := by
        have hm : e1 ∈ T.branchesA.filter (fun b => b.stars.length % 2 == 0) := by
          rw [← hEvens_eq, hE_eq]; exact List.mem_cons_self
        rw [List.mem_filter] at hm; exact beq_iff_eq.mp hm.2
      rw [hA1] at hsum1; simp at hsum1
      have hlen_o1 : o1.stars.length = 1 := by omega
      have hlen_o2 : o2.stars.length = 1 := by omega
      have hlen_e1 : e1.stars.length = 2 := by omega
      rcases hs1 : o1.stars with _ | ⟨s1, rs1⟩
      · rw [hs1] at hlen_o1; simp at hlen_o1
      · have hrs1 : rs1 = [] := by rw [hs1] at hlen_o1; simpa using hlen_o1
        subst hrs1
        rcases hs2 : o2.stars with _ | ⟨s2, rs2⟩
        · rw [hs2] at hlen_o2; simp at hlen_o2
        · have hrs2 : rs2 = [] := by rw [hs2] at hlen_o2; simpa using hlen_o2
          subst hrs2
          rcases hs3 : e1.stars with _ | ⟨sa, _ | ⟨sb, rs3⟩⟩
          · rw [hs3] at hlen_e1; simp at hlen_e1
          · rw [hs3] at hlen_e1; simp at hlen_e1
          · have hrs3 : rs3 = [] := by rw [hs3] at hlen_e1; simpa using hlen_e1
            subst hrs3
            have ho1_m : o1 ∈ T.branchesA := hmem1 o1 (by rw [hA1]; simp)
            have ho2_m : o2 ∈ T.branchesA := hmem1 o2 (by rw [hA1]; simp)
            have he1_m : e1 ∈ T.branchesA := hmem1 e1 (by rw [hA1]; simp)
            have h1_ev := hs_ev o1 ho1_m s1 (by rw [hs1]; simp)
            have h2_ev := hs_ev o2 ho2_m s2 (by rw [hs2]; simp)
            have ha_ev := hs_ev e1 he1_m sa (by rw [hs3]; simp)
            have hb_ev := hs_ev e1 he1_m sb (by rw [hs3]; simp)
            by_cases h2ge4 : 4 ≤ s2
            · exact theorem1A_m3_M4_ge4 T1 o1 o2 e1 s1 s2 sa sb hk hr hA1
                (hp o1 ho1_m) (hp o2 ho2_m) (hp e1 he1_m) hs1 hs2 hs3 h1_ev ⟨h2ge4, h2_ev.2⟩ ha_ev hb_ev
            · by_cases h1ge4 : 4 ≤ s1
              · apply T1.zeroCentered_of_moveToFrontA ⟨1, by omega⟩
                exact theorem1A_m3_M4_ge4 _ o2 o1 e1 s2 s1 sa sb hk hr
                  (by simp [listMoveToFront, hA1]) (hp o2 ho2_m) (hp o1 ho1_m) (hp e1 he1_m)
                  hs2 hs1 hs3 h2_ev ⟨h1ge4, h1_ev.2⟩ ha_ev hb_ev
              · have hs1_eq2 : s1 = 2 := by omega
                have hs2_eq2 : s2 = 2 := by omega
                apply T1.zeroCentered_of_moveToFrontA ⟨2, by omega⟩
                have h5d := lemma5d_k1_s2_exact (sa / 2) (sb / 2) (by omega) (by omega)
                dsimp only at h5d
                have hTeq : ({ branchesA := listMoveToFront T1.branchesA ⟨2, by omega⟩,
                               starsB := T1.starsB, starsB_pos := T1.starsB_pos,
                               centerLeaves := T1.centerLeaves } : RootedH3Tree) =
                            { branchesA :=
                                [{ p := 0, stars := [2 * (sa / 2), 2 * (sb / 2)], stars_ne := by simp,
                                   stars_pos := fun x hx => by simp at hx; omega },
                                 { p := 0, stars := [2], stars_ne := by simp,
                                   stars_pos := fun x hx => by simp at hx; omega },
                                 { p := 0, stars := [2], stars_ne := by simp,
                                   stars_pos := fun x hx => by simp at hx; omega }],
                              starsB := [], starsB_pos := fun _ h => by simp at h, centerLeaves := 0 } := by
                  apply rootedH3Tree_eq _ hk hr
                  have hmtf : listMoveToFront T1.branchesA ⟨2, by omega⟩ = [e1, o1, o2] := by
                    simp [listMoveToFront, hA1]
                  change listMoveToFront T1.branchesA ⟨2, by omega⟩ = _
                  rw [hmtf]
                  congr 1
                  · exact branchA_eq (hp e1 he1_m) (by
                      rw [hs3]
                      exact Eq.trans (congrArg (fun x => [x, sb]) (by omega : sa = 2 * (sa / 2)))
                        (congrArg (fun y => [2 * (sa / 2), y]) (by omega : sb = 2 * (sb / 2))))
                  · congr 1
                    · exact branchA_eq (hp o1 ho1_m) (by rw [hs1, hs1_eq2])
                    · congr 1
                      exact branchA_eq (hp o2 ho2_m) (by rw [hs2, hs2_eq2])
                rw [hTeq]; exact h5d

/-- **Theorem 1A Core (`r = 0`)**: Every pure odd-`m ≥ 3` all-even-`s(w) ≥ 2` tree without
    center leaves or height-2 stars admits a 0-centered graceful labeling. -/
private theorem theorem1A_core (T : RootedH3Tree)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm_ge3 : 3 ≤ T.branchesA.length) (hm_odd : T.branchesA.length % 2 = 1) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let isEvenA : BranchA → Bool := fun b => b.stars.length % 2 == 0
  let evens := T.branchesA.filter isEvenA
  let odds := T.branchesA.filter (fun b => !isEvenA b)
  by_cases hcorner : evens.length % 4 = 1 ∧ (T.branchesA.map (fun b => b.stars.length)).sum < 6
  · have hEO_len : evens.length + odds.length = T.branchesA.length := by
      have h := listFilterPartition_length T.branchesA isEvenA
      dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
    have hsum_part : (evens.map (fun b => b.stars.length)).sum + (odds.map (fun b => b.stars.length)).sum =
        (T.branchesA.map (fun b => b.stars.length)).sum := by
      rw [← List.sum_append, ← List.map_append]
      exact listFilterPartition_sum T.branchesA isEvenA (fun b => b.stars.length)
    have hE_ge : 2 * evens.length ≤ (evens.map (fun b => b.stars.length)).sum := by
      have h := list_sum_ge_mul 2 (evens.map (fun b => b.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; rw [List.mem_filter] at hb
        have hpos := list_length_pos_of_ne_nil b.stars_ne; have hm := beq_iff_eq.mp hb.2; omega)
      rw [List.length_map] at h; exact h
    have hO_ge : 1 * odds.length ≤ (odds.map (fun b => b.stars.length)).sum := by
      have h := list_sum_ge_mul 1 (odds.map (fun b => b.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact list_length_pos_of_ne_nil b.stars_ne)
      rw [List.length_map] at h; exact h
    have hE_mod2 : (evens.map (fun b => b.stars.length)).sum % 2 = 0 := by
      have h := list_sum_half_eq_half_sum (evens.map (fun b => b.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; rw [List.mem_filter] at hb; exact beq_iff_eq.mp hb.2)
      omega
    have hO_mod2 : (odds.map (fun b => b.stars.length)).sum % 2 = odds.length % 2 := by
      have h := list_sum_map_mod2_const (odds.map (fun b => b.stars.length)) 1 (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; rw [List.mem_filter] at hb
        have h2 := hb.2; dsimp [isEvenA] at h2; simp at h2; omega)
      rw [List.length_map, Nat.mul_one] at h; exact h
    exact theorem1A_m3_M4 T hk hr hp hs_ev (by omega) (by change evens.length = 1; omega) (by omega)
  · let n := T.numEdges
    let q := T.branchesA.length / 2
    have hq_ge : 1 ≤ q := by dsimp [q]; omega
    have hM_ge : 3 ≤ (T.branchesA.map (fun b => b.stars.length)).sum := by
      have h := list_sum_ge_mul 1 (T.branchesA.map (fun b => b.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx; exact list_length_pos_of_ne_nil b.stars_ne)
      rw [List.length_map] at h; omega
    have hS_ge : 6 ≤ (T.branchesA.map (fun b => b.stars.sum)).sum := by
      have h := list_sum_ge_mul 2 (T.branchesA.map (fun b => b.stars.sum)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
        have h1 := list_sum_ge_mul 2 b.stars (fun s hs => (hs_ev b hb s hs).1)
        have h2 := list_length_pos_of_ne_nil b.stars_ne; omega)
      rw [List.length_map] at h; omega
    have hn_eq : n = (2 * q + 1) + (T.branchesA.map (fun b => b.stars.length)).sum +
        (T.branchesA.map (fun b => b.stars.sum)).sum := by
      have h := T.numEdges_pure_eq hr hp; rw [hk] at h; simp at h; dsimp [n, q]; omega
    let st0 := BagState.initStar n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hst0 := BagState.initStar_props n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    obtain ⟨G, lbls, kids, hext0G, hinj, hL1_p, hk_len, hk_nd, hk_par, hk_ch, _⟩ :=
      prop31_odd_block_all_even_s st0 (q + 1) (n - q - 1) 1 n q 0 (fun _ => 0) T.branchesA
        (by dsimp [q]; omega) hs_ev (by omega) (by omega) (Nat.le_refl _)
        (by rw [hst0.2.2.1]; omega) (by rw [hst0.2.2.2.1]; omega) (by rw [hst0.2.1])
        (fun w hw => by simp [finInterval_zero] at hw)
        (by simp only [finInterval_zero, List.map_nil, List.sum_nil]
            have hL0 : st0.L = 1 + q := hst0.2.2.1
            have hR0 : st0.R = n - (q + 1) := hst0.2.2.2.1
            omega)
        (fun hE1 => by
          change evens.length % 4 = 1 at hE1
          have h6 : ¬ (T.branchesA.map (fun b => b.stars.length)).sum < 6 := fun hlt => hcorner ⟨hE1, hlt⟩
          omega)
        (fun _ _ => by
          obtain ⟨idx, hidx⟩ := list_exists_matching_half_parity_odd (T.branchesA.map (fun b => b.stars.length))
            (by rw [List.length_map]; exact hm_odd)
          refine ⟨⟨idx.val, by simpa using idx.isLt⟩, ?_⟩
          simp only [Fin.getElem_fin, List.getElem_map, List.map_map, Function.comp_def] at hidx ⊢
          omega)
    have hrootG : G.root.val = 0 := by rw [hext0G.root_eq]; exact hst0.1
    have hB0 : ∀ j : Fin T.starsB.length, False := fun j =>
      Nat.not_lt_zero j.val ((show T.starsB.length = 0 by rw [hk]; rfl) ▸ j.isLt)
    apply T.zeroCentered_of_children hr rfl G (Or.inl hrootG) lbls
      (fun i1 i2 heq => hinj i1 i2 heq)
      (fun i => by
        have hl := hL1_p i
        refine ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; omega, ?_⟩
        rw [hext0G.par_out (lbls i) (by rw [hst0.2.2.1, hst0.2.2.2.1]; omega), hext0G.root_eq]
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hst0.2.2.2.2.2.1 (lbls i) (by omega) (by omega)
        · exact hst0.2.2.2.2.2.2 (lbls i) (by omega) (by omega))
      (fun j => absurd (hB0 j) id)
      (fun j => absurd (hB0 j) id)
      (fun j => absurd (hB0 j) id)
      (fun _ j => absurd (hB0 j) id)
      (fun j => absurd (hB0 j) id)
      (fun _ => [])
      (fun i => (hp (T.branchesA[i]) (List.getElem_mem _)).symm)
      (fun _ => by simp)
      (fun _ _ hx => by simp at hx)
      kids hk_len hk_nd
      (fun i x hx => let p := hk_par i x hx; ⟨p.2.2.1, p.2.2.2⟩)
      (fun _ _ hx => by simp at hx)
      (fun i j => hk_ch i j (by rw [hk_len i]; exact j.isLt))

/-- **Theorem 1A (Complete Odd-`m` All-Even-`s(w)` Diameter-6 Theorem)**:
    Every pure height-3 tree with `k = 0`, `p_i = 0`, odd `m = 2q + 1 ≥ 3`, arbitrary
    child counts `m_i ≥ 1` (odd or even), arbitrary even `s(w) ≥ 2`, and arbitrary `r ≥ 0`
    center leaves admits a 0-centered graceful labeling. -/
theorem theorem1A_odd_m_all_even_s (T : RootedH3Tree)
    (hk : T.starsB = [])
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm_ge3 : 3 ≤ T.branchesA.length)
    (hm_odd : T.branchesA.length % 2 = 1) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center :=
  lemma2_free_leaf_peeling T (theorem1A_core T.stripCenterLeaves hk rfl hp hs_ev hm_ge3 hm_odd)

/-- **Theorem 1A (`Diam6Tree` wrapper)**: Every diameter-6 tree with `k = 0`, `p_i = 0`,
    odd `m ≥ 3`, arbitrary even `s(w) ≥ 2`, and arbitrary `r ≥ 0` center leaves admits a
    0-centered graceful labeling. -/
theorem theorem1A_diam6 (T : Diam6Tree)
    (hk : T.starsB = [])
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm_ge3 : 3 ≤ T.branchesA.length)
    (hm_odd : T.branchesA.length % 2 = 1) :
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center :=
  theorem1A_odd_m_all_even_s T.toRootedH3Tree hk hp hs_ev hm_ge3 hm_odd

/-! ## 5. Theorem 1C: Zero-Hole Opening Reductions for Even `m ≥ 4` (All-Even `s(w) ≥ 2`) -/

/-- First 5 steps of the 5-Even Opening Gadget (`n-1 --1--> 1 --1--> n --m2--> 1 --(m1-1)--> n-1 --(m0-1)--> 2`).
    Shared by BOTH Theorem 1C Case 1 (followed by `stage1StepEvenPairLR`) AND Case 3 (followed by `shellBounce_finish_prop31`). -/
private theorem opening5Even_first5 {n : Nat} (st0 : BagState n) (q m0 m1 m2 : Nat)
    (hq : 2 ≤ q)
    (hm0 : 2 ≤ m0 ∧ m0 % 2 = 0) (hm1 : 2 ≤ m1 ∧ m1 % 2 = 0) (hm2 : 2 ≤ m2 ∧ m2 % 2 = 0)
    (hL0 : st0.L = q) (hR0 : st0.R = n - q - 1) (hcur0 : st0.cur.val = n - 1)
    (hfit : m0 + m1 + m2 < st0.R - st0.L + 1) :
    ∃ st5 : BagState n,
      st5.cur.val = 2 ∧
      st5.L = q + (m0 + m1 + m2) / 2 + 1 ∧
      st5.R = n - q - 1 - (m0 + m1 + m2) / 2 + 1 ∧
      st5.L + st5.R = n + 1 ∧
      AssignedSlice st0 st5 [m0, m1, m2] (fun x => x.val = 1 ∨ x.val = n - 1 ∨ x.val = n) := by
  have hLR0 := st0.hLR; have hRn0 := st0.hRn
  let L0 := q; let R0 := n - q - 1
  let L1 := L0 + 1; let R1 := R0
  let L2 := L0 + 2; let R2 := R0
  let L3 := L0 + 2 + m2 / 2; let R3 := R0 - m2 / 2
  let L4 := L0 + 1 + (m1 + m2) / 2; let R4 := R0 - (m1 + m2) / 2
  let L5 := L0 + 1 + (m0 + m1 + m2) / 2; let R5 := R0 + 1 - (m0 + m1 + m2) / 2
  let v1 : Fin (n + 1) := ⟨1, by omega⟩
  let v2 : Fin (n + 1) := ⟨2, by omega⟩
  let vNm1 : Fin (n + 1) := ⟨n - 1, by omega⟩
  let vN : Fin (n + 1) := ⟨n, by omega⟩
  let st1 := st0.stepRaw v1 L1 R1 (by dsimp [L1, L0]; omega) (by dsimp [L1, R1, L0, R0]; omega)
    (by dsimp [R1, R0]; omega) (by rw [hcur0]; dsimp [L1, R1, L0, R0, v1]; omega) (Or.inl (by dsimp [v1, L1, L0]; omega))
  let st2 := st1.stepRaw vN L2 R2 (by dsimp [st1, BagState.stepRaw, L2, L1]; omega)
    (by dsimp [L2, R2, L0, R0]; omega) (by dsimp [st1, BagState.stepRaw, R2, R1]; omega)
    (by dsimp [st1, BagState.stepRaw, L2, R2, L0, R0, v1, vN]; omega) (Or.inr (by dsimp [vN, R2, R0]; omega))
  let st3 := st2.stepRaw v1 L3 R3 (by dsimp [st2, BagState.stepRaw, L3, L2]; omega)
    (by dsimp [L3, R3, L0, R0]; omega) (by dsimp [st2, BagState.stepRaw, R3, R2]; omega)
    (by dsimp [st2, BagState.stepRaw, L3, R3, L0, R0, vN, v1]; omega) (Or.inl (by dsimp [v1, L3, L0]; omega))
  let st4 := st3.stepRaw vNm1 L4 R4 (by dsimp [st3, BagState.stepRaw, L4, L3]; omega)
    (by dsimp [L4, R4, L0, R0]; omega) (by dsimp [st3, BagState.stepRaw, R4, R3]; omega)
    (by dsimp [st3, BagState.stepRaw, L4, R4, L0, R0, v1, vNm1]; omega) (Or.inr (by dsimp [vNm1, R4, R0]; omega))
  let st5 := st4.stepRaw v2 L5 R5 (by dsimp [st4, BagState.stepRaw, L5, L4]; omega)
    (by dsimp [L5, R5, L0, R0]; omega) (by dsimp [st4, BagState.stepRaw, R5, R4]; omega)
    (by dsimp [st4, BagState.stepRaw, L5, R5, L0, R0, vNm1, v2]; omega) (Or.inl (by dsimp [v2, L5, L0]; omega))
  have hext : BagExtends st0 st5 :=
    { root_eq := rfl
      L_le := by dsimp [st5, BagState.stepRaw, L5, L0]; omega
      R_le := by dsimp [st5, BagState.stepRaw, R5, R0]; omega
      par_out := fun x hx => by
        dsimp [st5, st4, st3, st2, st1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L5, R5, L0, R0]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L4, R4, L0, R0]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L3, R3, L0, R0]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L2, R2, L0, R0]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L1, R1, L0, R0]; omega)] }
  let k0 := ⟨L0, by dsimp [L0]; omega⟩ ::
            (finInterval n L4 (m0 / 2) (by dsimp [L4, L0]; omega) ++
             finInterval n (R5 + 1) (m0 / 2 - 1) (by dsimp [R5, R0]; omega))
  let k1 := ⟨L0 + 1, by dsimp [L0]; omega⟩ ::
            (finInterval n L3 (m1 / 2 - 1) (by dsimp [L3, L0]; omega) ++
             finInterval n (R4 + 1) (m1 / 2) (by dsimp [R4, R0]; omega))
  let k2 := finInterval n (L0 + 2) (m2 / 2) (by dsimp [L0]; omega) ++
            finInterval n (R3 + 1) (m2 / 2) (by dsimp [R3, R0]; omega)
  let lbls : Fin [m0, m1, m2].length → Fin (n + 1) := fun i =>
    if i.val = 0 then vNm1 else if i.val = 1 then v1 else vN
  let kids : Fin [m0, m1, m2].length → List (Fin (n + 1)) := fun i =>
    if i.val = 0 then k0 else if i.val = 1 then k1 else k2
  refine ⟨st5, rfl, by dsimp [st5, BagState.stepRaw, L5, L0]; omega,
    by dsimp [st5, BagState.stepRaw, R5, R0]; omega,
    by dsimp [st5, BagState.stepRaw, L5, R5, L0, R0]; omega,
    hext, lbls, kids, ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 heq
    have hv := congrArg Fin.val heq; dsimp [lbls, v1, vNm1, vN] at hv
    match i1, i2 with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => simp at hv; omega | ⟨0, _⟩, ⟨2, _⟩ => simp at hv; omega
    | ⟨1, _⟩, ⟨0, _⟩ => simp at hv; omega | ⟨1, _⟩, ⟨2, _⟩ => simp at hv; omega
    | ⟨2, _⟩, ⟨0, _⟩ => simp at hv; omega | ⟨2, _⟩, ⟨1, _⟩ => simp at hv; omega
  · intro i
    match i with
    | ⟨0, _⟩ => right; left; rfl
    | ⟨1, _⟩ => left; rfl
    | ⟨2, _⟩ => right; right; rfl
  · intro i
    match i with
    | ⟨0, _⟩ => simp [kids, k0, finInterval_length]; omega
    | ⟨1, _⟩ => simp [kids, k1, finInterval_length]; omega
    | ⟨2, _⟩ => simp [kids, k2, finInterval_length]; omega
  · intro i
    match i with
    | ⟨0, _⟩ =>
      dsimp [kids, k0]; rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun h => by simp only [List.mem_append, mem_finInterval] at h; dsimp [L4, R5, L0, R0] at h; omega,
        finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => by
          rw [mem_finInterval] at ha hb; subst hab; dsimp [L4, R5, L0, R0] at *; omega⟩
    | ⟨1, _⟩ =>
      dsimp [kids, k1]; rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun h => by simp only [List.mem_append, mem_finInterval] at h; dsimp [L3, R4, L0, R0] at h; omega,
        finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => by
          rw [mem_finInterval] at ha hb; subst hab; dsimp [L3, R4, L0, R0] at *; omega⟩
    | ⟨2, _⟩ =>
      dsimp [kids, k2]; rw [List.nodup_append]
      refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => by
        rw [mem_finInterval] at ha hb; subst hab; dsimp [R3, L0, R0] at *; omega⟩
  · intro i x hx
    match i with
    | ⟨0, _⟩ =>
      change x ∈ k0 at hx
      simp only [k0, List.mem_cons, List.mem_append, mem_finInterval] at hx
      dsimp [lbls]
      rcases hx with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by dsimp [L0]; omega, by dsimp [L0]; omega, Or.inl (by dsimp [st5, BagState.stepRaw, L5, L0]; omega),
          (st0.hbag_leaf _ (by dsimp [L0]; omega) (by dsimp [L0]; omega)).1, ?_⟩
        dsimp [st5, st4, st3, st2, st1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L5, L0]; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L4, L0]; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L3, L0]; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L2, L0]; omega)),
            BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ _ (by dsimp [L0]; omega) (by dsimp [L1, L0]; omega)]
        exact Fin.ext hcur0
      · refine ⟨by dsimp [L4, L0] at *; omega, by dsimp [L4, L0] at *; omega,
          Or.inl (by dsimp [st5, BagState.stepRaw, L5, L4, L0] at *; omega),
          (st0.hbag_leaf x (by dsimp [L4, L0] at *; omega) (by dsimp [L4, L0] at *; omega)).1, ?_⟩
        dsimp [st5]
        exact st4.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [st4, BagState.stepRaw]; omega) (by dsimp [L5, L4, L0] at *; omega)
      · refine ⟨by dsimp [R5, R0] at *; omega, by dsimp [R5, R0] at *; omega,
          Or.inr (by dsimp [st5, BagState.stepRaw, R5, R0] at *; omega),
          (st0.hbag_leaf x (by dsimp [R5, R0] at *; omega) (by dsimp [R5, R0] at *; omega)).1, ?_⟩
        dsimp [st5]
        exact st4.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by dsimp [R5, R0] at *; omega) (by dsimp [st4, BagState.stepRaw, R4, R5, R0] at *; omega)
    | ⟨1, _⟩ =>
      change x ∈ k1 at hx
      simp only [k1, List.mem_cons, List.mem_append, mem_finInterval] at hx
      dsimp [lbls]
      rcases hx with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by dsimp [L0]; omega, by dsimp [L0]; omega, Or.inl (by dsimp [st5, BagState.stepRaw, L5, L0]; omega),
          (st0.hbag_leaf _ (by dsimp [L0]; omega) (by dsimp [L0]; omega)).1, ?_⟩
        dsimp [st5, st4, st3, st2]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L5, L0]; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L4, L0]; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L3, L0]; omega)),
            BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ _ (by dsimp [st1, BagState.stepRaw, L1, L0]; omega) (by dsimp [L2, L0]; omega)]
        rfl
      · refine ⟨by dsimp [L3, L0] at *; omega, by dsimp [L3, L0] at *; omega,
          Or.inl (by dsimp [st5, BagState.stepRaw, L5, L3, L0] at *; omega),
          (st0.hbag_leaf x (by dsimp [L3, L0] at *; omega) (by dsimp [L3, L0] at *; omega)).1, ?_⟩
        dsimp [st5, st4]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by dsimp [L5, L3, L0] at *; omega)),
            BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [st3, BagState.stepRaw]; omega) (by dsimp [L4, L3, L0] at *; omega)]
        rfl
      · refine ⟨by dsimp [R4, R0] at *; omega, by dsimp [R4, R0] at *; omega,
          Or.inr (by dsimp [st5, BagState.stepRaw, R5, R4, R0] at *; omega),
          (st0.hbag_leaf x (by dsimp [R4, R0] at *; omega) (by dsimp [R4, R0] at *; omega)).1, ?_⟩
        dsimp [st5, st4]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by dsimp [R5, R4, R0] at *; omega)),
            BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by dsimp [R4, R0] at *; omega) (by dsimp [st3, BagState.stepRaw, R3, R4, R0] at *; omega)]
        rfl
    | ⟨2, _⟩ =>
      change x ∈ k2 at hx
      simp only [k2, List.mem_append, mem_finInterval] at hx
      dsimp [lbls]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by dsimp [L0] at *; omega, by dsimp [L0] at *; omega,
          Or.inl (by dsimp [st5, BagState.stepRaw, L5, L0] at *; omega),
          (st0.hbag_leaf x (by dsimp [L0] at *; omega) (by dsimp [L0] at *; omega)).1, ?_⟩
        dsimp [st5, st4, st3]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by dsimp [L5, L0] at *; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by dsimp [L4, L0] at *; omega)),
            BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [st2, BagState.stepRaw, L2, L0]; omega) (by dsimp [L3, L0] at *; omega)]
        rfl
      · refine ⟨by dsimp [R3, R0] at *; omega, by dsimp [R3, R0] at *; omega,
          Or.inr (by dsimp [st5, BagState.stepRaw, R5, R3, R0] at *; omega),
          (st0.hbag_leaf x (by dsimp [R3, R0] at *; omega) (by dsimp [R3, R0] at *; omega)).1, ?_⟩
        dsimp [st5, st4, st3]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by dsimp [R5, R3, R0] at *; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by dsimp [R4, R3, R0] at *; omega)),
            BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by dsimp [R3, R0] at *; omega) (by dsimp [st2, BagState.stepRaw, R2, R3, R0] at *; omega)]
        rfl

/-- 4-step `{O, E, O}` Opening Gadget for Theorem 1C Case 2
    (`n-1 --m0--> 1 --1--> n --me--> 1 --(m1-1)--> n-2`). -/
private theorem opening3OEO_Gadget {n : Nat} (st0 : BagState n) (q m0 m1 me : Nat)
    (hq : 2 ≤ q)
    (hm0 : 1 ≤ m0 ∧ m0 % 2 = 1) (hm1 : 3 ≤ m1 ∧ m1 % 2 = 1) (hme : 2 ≤ me ∧ me % 2 = 0)
    (hL0 : st0.L = q) (hR0 : st0.R = n - q - 1) (hcur0 : st0.cur.val = n - 1)
    (hfit : m0 + m1 + me < st0.R - st0.L + 1) :
    ∃ st4 : BagState n,
      st4.cur.val = n - 2 ∧
      st4.L = q + (m0 + m1 + me) / 2 ∧
      st4.R = n - q - 1 - (m0 + m1 + me) / 2 ∧
      st4.L + st4.R = n - 1 ∧
      AssignedSlice st0 st4 [m0, m1, me] (fun x => x.val = 1 ∨ x.val = n - 1 ∨ x.val = n) := by
  have hLR0 := st0.hLR; have hRn0 := st0.hRn
  let L0 := q; let R0 := n - q - 1
  let L1 := L0 + (m0 + 1) / 2; let R1 := R0 - (m0 - 1) / 2
  let L2 := L1 + 1; let R2 := R1
  let L3 := L2 + me / 2; let R3 := R2 - me / 2
  let L4 := L3 + (m1 - 3) / 2; let R4 := R3 - (m1 + 1) / 2
  let v1 : Fin (n + 1) := ⟨1, by omega⟩
  let vNm2 : Fin (n + 1) := ⟨n - 2, by omega⟩
  let vN : Fin (n + 1) := ⟨n, by omega⟩
  let st1 := st0.stepRaw v1 L1 R1 (by dsimp [L1, L0]; omega) (by dsimp [L1, R1, L0, R0]; omega)
    (by dsimp [R1, R0]; omega) (by rw [hcur0]; dsimp [L1, R1, L0, R0, v1]; omega) (Or.inl (by dsimp [v1, L1, L0]; omega))
  let st2 := st1.stepRaw vN L2 R2 (by dsimp [st1, BagState.stepRaw, L2, L1]; omega)
    (by dsimp [L2, R2, L1, R1, L0, R0]; omega) (by dsimp [st1, BagState.stepRaw, R2, R1]; omega)
    (by dsimp [st1, BagState.stepRaw, L2, R2, L1, R1, L0, R0, v1, vN]; omega) (Or.inr (by dsimp [vN, R2, R1, R0]; omega))
  let st3 := st2.stepRaw v1 L3 R3 (by dsimp [st2, BagState.stepRaw, L3, L2]; omega)
    (by dsimp [L3, R3, L2, R2, L1, R1, L0, R0]; omega) (by dsimp [st2, BagState.stepRaw, R3, R2]; omega)
    (by dsimp [st2, BagState.stepRaw, L3, R3, L2, R2, L1, R1, L0, R0, vN, v1]; omega) (Or.inl (by dsimp [v1, L3, L2, L1, L0]; omega))
  let st4 := st3.stepRaw vNm2 L4 R4 (by dsimp [st3, BagState.stepRaw, L4, L3]; omega)
    (by dsimp [L4, R4, L3, R3, L2, R2, L1, R1, L0, R0]; omega) (by dsimp [st3, BagState.stepRaw, R4, R3]; omega)
    (by dsimp [st3, BagState.stepRaw, L4, R4, L3, R3, L2, R2, L1, R1, L0, R0, v1, vNm2]; omega)
    (Or.inr (by dsimp [vNm2, R4, R3, R2, R1, R0]; omega))
  have hext : BagExtends st0 st4 :=
    { root_eq := rfl
      L_le := by dsimp [st4, BagState.stepRaw, L4, L3, L2, L1, L0]; omega
      R_le := by dsimp [st4, BagState.stepRaw, R4, R3, R2, R1, R0]; omega
      par_out := fun x hx => by
        dsimp [st4, st3, st2, st1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L4, R4, L3, R3, L2, R2, L1, R1, L0, R0]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L3, R3, L2, R2, L1, R1, L0, R0]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L2, R2, L1, R1, L0, R0]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [L1, R1, L0, R0]; omega)] }
  let k0 := finInterval n L0 ((m0 + 1) / 2) (by dsimp [L0]; omega) ++
            finInterval n (R1 + 1) ((m0 - 1) / 2) (by dsimp [R1, R0]; omega)
  let k1 := ⟨L1, by dsimp [L1, L0]; omega⟩ ::
            (finInterval n L3 ((m1 - 3) / 2) (by dsimp [L3, L2, L1, L0]; omega) ++
             finInterval n (R4 + 1) ((m1 + 1) / 2) (by dsimp [R4, R3, R2, R1, R0]; omega))
  let k2 := finInterval n L2 (me / 2) (by dsimp [L2, L1, L0]; omega) ++
            finInterval n (R3 + 1) (me / 2) (by dsimp [R3, R2, R1, R0]; omega)
  let lbls : Fin [m0, m1, me].length → Fin (n + 1) := fun i =>
    if i.val = 0 then ⟨n - 1, by omega⟩ else if i.val = 1 then v1 else vN
  let kids : Fin [m0, m1, me].length → List (Fin (n + 1)) := fun i =>
    if i.val = 0 then k0 else if i.val = 1 then k1 else k2
  refine ⟨st4, rfl, by dsimp [st4, BagState.stepRaw, L4, L3, L2, L1, L0]; omega,
    by dsimp [st4, BagState.stepRaw, R4, R3, R2, R1, R0]; omega,
    by dsimp [st4, BagState.stepRaw, L4, R4, L3, R3, L2, R2, L1, R1, L0, R0]; omega,
    hext, lbls, kids, ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 heq
    have hv := congrArg Fin.val heq; dsimp [lbls, v1, vN] at hv
    match i1, i2 with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => simp at hv; omega | ⟨0, _⟩, ⟨2, _⟩ => simp at hv; omega
    | ⟨1, _⟩, ⟨0, _⟩ => simp at hv; omega | ⟨1, _⟩, ⟨2, _⟩ => simp at hv; omega
    | ⟨2, _⟩, ⟨0, _⟩ => simp at hv; omega | ⟨2, _⟩, ⟨1, _⟩ => simp at hv; omega
  · intro i
    match i with
    | ⟨0, _⟩ => right; left; rfl
    | ⟨1, _⟩ => left; rfl
    | ⟨2, _⟩ => right; right; rfl
  · intro i
    match i with
    | ⟨0, _⟩ => simp [kids, k0, finInterval_length]; omega
    | ⟨1, _⟩ => simp [kids, k1, finInterval_length]; omega
    | ⟨2, _⟩ => simp [kids, k2, finInterval_length]; omega
  · intro i
    match i with
    | ⟨0, _⟩ =>
      dsimp [kids, k0]; rw [List.nodup_append]
      refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => by
        rw [mem_finInterval] at ha hb; subst hab; dsimp [R1, L0, R0] at *; omega⟩
    | ⟨1, _⟩ =>
      dsimp [kids, k1]; rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun h => by simp only [List.mem_append, mem_finInterval] at h; dsimp [L3, R4, L2, R3, R2, L1, R1, L0, R0] at h; omega,
        finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => by
          rw [mem_finInterval] at ha hb; subst hab; dsimp [L3, R4, L2, R3, R2, L1, R1, L0, R0] at *; omega⟩
    | ⟨2, _⟩ =>
      dsimp [kids, k2]; rw [List.nodup_append]
      refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => by
        rw [mem_finInterval] at ha hb; subst hab; dsimp [L2, R3, R2, L1, R1, L0, R0] at *; omega⟩
  · intro i x hx
    match i with
    | ⟨0, _⟩ =>
      change x ∈ k0 at hx
      simp only [k0, List.mem_append, mem_finInterval] at hx
      dsimp [lbls]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by dsimp [L0] at *; omega, by dsimp [L0] at *; omega,
          Or.inl (by dsimp [st4, BagState.stepRaw, L4, L3, L2, L1, L0] at *; omega),
          (st0.hbag_leaf x (by dsimp [L0] at *; omega) (by dsimp [L0] at *; omega)).1, ?_⟩
        dsimp [st4, st3, st2, st1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by dsimp [L4, L3, L2, L1, L0] at *; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by dsimp [L3, L2, L1, L0] at *; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by dsimp [L2, L1, L0] at *; omega)),
            BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [L0] at *; omega) (by dsimp [L1, L0] at *; omega)]
        exact Fin.ext hcur0
      · refine ⟨by dsimp [R1, R0] at *; omega, by dsimp [R1, R0] at *; omega,
          Or.inr (by dsimp [st4, BagState.stepRaw, R4, R3, R2, R1, R0] at *; omega),
          (st0.hbag_leaf x (by dsimp [R1, R0] at *; omega) (by dsimp [R1, R0] at *; omega)).1, ?_⟩
        dsimp [st4, st3, st2, st1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by dsimp [R4, R3, R2, R1, R0] at *; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by dsimp [R3, R2, R1, R0] at *; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by dsimp [R2, R1, R0] at *; omega)),
            BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by dsimp [R1, R0] at *; omega) (by dsimp [R1, R0] at *; omega)]
        exact Fin.ext hcur0
    | ⟨1, _⟩ =>
      change x ∈ k1 at hx
      simp only [k1, List.mem_cons, List.mem_append, mem_finInterval] at hx
      dsimp [lbls]
      rcases hx with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by dsimp [L1, L0]; omega, by dsimp [L1, L0]; omega,
          Or.inl (by dsimp [st4, BagState.stepRaw, L4, L3, L2, L1, L0]; omega),
          (st0.hbag_leaf _ (by dsimp [L1, L0]; omega) (by dsimp [L1, L0]; omega)).1, ?_⟩
        dsimp [st4, st3, st2]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L4, L3, L2, L1, L0]; omega)),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [L3, L2, L1, L0]; omega)),
            BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ _ (by dsimp [st1, BagState.stepRaw]; omega) (by dsimp [L2, L1, L0]; omega)]
        rfl
      · refine ⟨by dsimp [L3, L2, L1, L0] at *; omega, by dsimp [L3, L2, L1, L0] at *; omega,
          Or.inl (by dsimp [st4, BagState.stepRaw, L4, L3, L2, L1, L0] at *; omega),
          (st0.hbag_leaf x (by dsimp [L3, L2, L1, L0] at *; omega) (by dsimp [L3, L2, L1, L0] at *; omega)).1, ?_⟩
        dsimp [st4]
        exact st3.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [st3, BagState.stepRaw]; omega) (by dsimp [L4, L3, L2, L1, L0] at *; omega)
      · refine ⟨by dsimp [R4, R3, R2, R1, R0] at *; omega, by dsimp [R4, R3, R2, R1, R0] at *; omega,
          Or.inr (by dsimp [st4, BagState.stepRaw, R4, R3, R2, R1, R0] at *; omega),
          (st0.hbag_leaf x (by dsimp [R4, R3, R2, R1, R0] at *; omega) (by dsimp [R4, R3, R2, R1, R0] at *; omega)).1, ?_⟩
        dsimp [st4]
        exact st3.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by dsimp [R4, R3, R2, R1, R0] at *; omega) (by dsimp [st3, BagState.stepRaw, R4, R3, R2, R1, R0] at *; omega)
    | ⟨2, _⟩ =>
      change x ∈ k2 at hx
      simp only [k2, List.mem_append, mem_finInterval] at hx
      dsimp [lbls]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by dsimp [L2, L1, L0] at *; omega, by dsimp [L2, L1, L0] at *; omega,
          Or.inl (by dsimp [st4, BagState.stepRaw, L4, L3, L2, L1, L0] at *; omega),
          (st0.hbag_leaf x (by dsimp [L2, L1, L0] at *; omega) (by dsimp [L2, L1, L0] at *; omega)).1, ?_⟩
        dsimp [st4, st3]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by dsimp [L4, L3, L2, L1, L0] at *; omega)),
            BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [st2, BagState.stepRaw]; omega) (by dsimp [L3, L2, L1, L0] at *; omega)]
        rfl
      · refine ⟨by dsimp [R3, R2, R1, R0] at *; omega, by dsimp [R3, R2, R1, R0] at *; omega,
          Or.inr (by dsimp [st4, BagState.stepRaw, R4, R3, R2, R1, R0] at *; omega),
          (st0.hbag_leaf x (by dsimp [R3, R2, R1, R0] at *; omega) (by dsimp [R3, R2, R1, R0] at *; omega)).1, ?_⟩
        dsimp [st4, st3]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by dsimp [R4, R3, R2, R1, R0] at *; omega)),
            BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by dsimp [R3, R2, R1, R0] at *; omega) (by dsimp [st2, BagState.stepRaw, R3, R2, R1, R0] at *; omega)]
        rfl

/-- Packing helper for Theorem 1C Cases 1 & 2: combines `openA` and `remA` children into
    `HasZeroCenteredGraceful`, factored out to keep `theorem1C_from_opening_and_prop31` fast. -/
private theorem theorem1C_pack_result (T : RootedH3Tree)
    (q wL0 wR0 L_start R_end r_prev : Nat) (openA remA : List BranchA)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hsplit : T.branchesA = openA ++ remA)
    (hlen_sp : T.branchesA.length = openA.length + remA.length)
    (hwL0 : wL0 = q) (hwR0 : wR0 = T.numEdges - q - 1)
    (hR_le : R_end ≤ T.numEdges) (hL_pos : 1 ≤ L_start) (hLq : L_start ≤ q) (hwR_R : wR0 + 1 ≤ R_end)
    (st0 stOpen : BagState T.numEdges) (G : GracefulParentTree T.numEdges)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q - 1 → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hL_op : stOpen.L = q + r_prev) (hR_op : stOpen.R = T.numEdges - q - 1 - r_prev)
    (hext0op : BagExtends st0 stOpen) (hextOpG : TreeExtendsBag stOpen G)
    (lblsOp : Fin openA.length → Fin (T.numEdges + 1))
    (kidsOp : Fin openA.length → List (Fin (T.numEdges + 1)))
    (hinjOp : ∀ i1 i2, lblsOp i1 = lblsOp i2 → i1 = i2)
    (hL1Op : ∀ i, (1 ≤ (lblsOp i).val ∧ (lblsOp i).val < L_start) ∨ (R_end < (lblsOp i).val ∧ (lblsOp i).val ≤ T.numEdges))
    (hkOp_len : ∀ i, (kidsOp i).length = (openA[i]).stars.length)
    (hkOp_nd : ∀ i, (kidsOp i).Nodup)
    (hkOp_par : ∀ i, ∀ x ∈ kidsOp i, st0.L ≤ x.val ∧ x.val ≤ st0.R ∧
      (x.val < stOpen.L ∨ stOpen.R < x.val) ∧ x ≠ stOpen.tree.root ∧ stOpen.tree.par x = lblsOp i)
    (prevS : Fin (T.numEdges + 1) → Nat)
    (hprevS_get : ∀ (i : Fin openA.length) (j : Fin (openA[i]).stars.length) (hkj : j.val < (kidsOp i).length),
      prevS ((kidsOp i)[j.val]'hkj) = (openA[i]).stars[j])
    (lblsRem : Fin remA.length → Fin (T.numEdges + 1))
    (kidsRem : Fin remA.length → List (Fin (T.numEdges + 1)))
    (hinjRem : ∀ i1 i2, lblsRem i1 = lblsRem i2 → i1 = i2)
    (hL1Rem : ∀ i, (L_start ≤ (lblsRem i).val ∧ (lblsRem i).val < wL0) ∨ (wR0 + 1 ≤ (lblsRem i).val ∧ (lblsRem i).val ≤ R_end))
    (hkRem_len : ∀ i, (kidsRem i).length = (remA[i]).stars.length)
    (hkRem_nd : ∀ i, (kidsRem i).Nodup)
    (hkRem_par : ∀ i, ∀ x ∈ kidsRem i, stOpen.L ≤ x.val ∧ x.val ≤ stOpen.R ∧ x ≠ G.root ∧ G.par x = lblsRem i)
    (hkRem_ch : ∀ (i : Fin remA.length) (j : Fin (remA[i]).stars.length) (hkj : j.val < (kidsRem i).length),
      HasChildren G ((kidsRem i)[j.val]'hkj) ((remA[i]).stars[j]))
    (hprev_ch : ∀ w ∈ finInterval T.numEdges wL0 r_prev (by have := stOpen.hLR; have := stOpen.hRn; omega) ++
                       finInterval T.numEdges (wR0 + 1 - r_prev) r_prev (by have := stOpen.hLR; have := stOpen.hRn; omega),
                HasChildren G w (prevS w)) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRop := stOpen.hLR; have hRnop := stOpen.hRn
  have hext0G := hextOpG.trans_bag hext0op
  have hrootG : G.root.val = 0 := by rw [hext0G.root_eq]; exact hst0_root
  let aLbl : Fin T.branchesA.length → Fin (T.numEdges + 1) := fun i =>
    if hi : i.val < openA.length then lblsOp ⟨i.val, hi⟩
    else lblsRem ⟨i.val - openA.length, by have := i.isLt; omega⟩
  let aKids : Fin T.branchesA.length → List (Fin (T.numEdges + 1)) := fun i =>
    if hi : i.val < openA.length then kidsOp ⟨i.val, hi⟩
    else kidsRem ⟨i.val - openA.length, by have := i.isLt; omega⟩
  have hB0 : ∀ j : Fin T.starsB.length, False := fun j =>
    Nat.not_lt_zero j.val ((show T.starsB.length = 0 by rw [hk]; rfl) ▸ j.isLt)
  apply T.zeroCentered_of_children hr rfl G (Or.inl hrootG) aLbl
    (fun i1 i2 heq => by
      dsimp only [aLbl] at heq
      by_cases c1 : i1.val < openA.length <;> by_cases c2 : i2.val < openA.length
      · rw [dite_eq_left c1, dite_eq_left c2] at heq
        have hv := congrArg Fin.val (hinjOp ⟨i1.val, c1⟩ ⟨i2.val, c2⟩ heq)
        exact Fin.ext hv
      · rw [dite_eq_left c1, dite_eq_right c2] at heq
        have h1 := hL1Op ⟨i1.val, c1⟩; have h2 := hL1Rem ⟨i2.val - openA.length, by have := i2.isLt; omega⟩
        rw [heq] at h1; omega
      · rw [dite_eq_right c1, dite_eq_left c2] at heq
        have h1 := hL1Rem ⟨i1.val - openA.length, by have := i1.isLt; omega⟩; have h2 := hL1Op ⟨i2.val, c2⟩
        rw [heq] at h1; omega
      · rw [dite_eq_right c1, dite_eq_right c2] at heq
        have hv := congrArg Fin.val (hinjRem _ _ heq); dsimp at hv; exact Fin.ext (by omega))
    (fun i => by
      have hl : (1 ≤ (aLbl i).val ∧ (aLbl i).val ≤ q - 1) ∨ (T.numEdges - q ≤ (aLbl i).val ∧ (aLbl i).val ≤ T.numEdges) := by
        dsimp only [aLbl]
        by_cases c : i.val < openA.length
        · rw [dite_eq_left c]; have h := hL1Op ⟨i.val, c⟩; omega
        · rw [dite_eq_right c]; have h := hL1Rem ⟨i.val - openA.length, by have := i.isLt; omega⟩; omega
      refine ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; omega, ?_⟩
      rw [hext0G.par_out (aLbl i) (by omega), hext0G.root_eq]
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hst0_parL (aLbl i) h1 h2
      · exact hst0_parR (aLbl i) h1 h2)
    (fun j => absurd (hB0 j) id) (fun j => absurd (hB0 j) id) (fun j => absurd (hB0 j) id)
    (fun _ j => absurd (hB0 j) id) (fun j => absurd (hB0 j) id)
    (fun _ => [])
    (fun i => (hp (T.branchesA[i]) (List.getElem_mem _)).symm)
    (fun _ => by simp) (fun _ _ hx => by simp at hx)
    aKids
    (fun i => by
      dsimp only [aKids]
      by_cases c : i.val < openA.length
      · rw [dite_eq_left c, hkOp_len ⟨i.val, c⟩]
        have hget : openA[i.val]'c = T.branchesA[i] := by
          have h1 := list_getElem_eq_of_eq hsplit i.val i.isLt (by rw [← hsplit]; exact i.isLt)
          rw [List.getElem_append_left c] at h1; exact h1.symm
        simp only [Fin.getElem_fin, hget]
      · have hiR : i.val - openA.length < remA.length := by have := i.isLt; omega
        rw [dite_eq_right c, hkRem_len ⟨i.val - openA.length, hiR⟩]
        have hget : remA[i.val - openA.length]'hiR = T.branchesA[i] := by
          have h1 := list_getElem_eq_of_eq hsplit i.val i.isLt (by rw [← hsplit]; exact i.isLt)
          rw [List.getElem_append_right (by omega : openA.length ≤ i.val)] at h1; exact h1.symm
        simp only [Fin.getElem_fin, hget])
    (fun i => by
      dsimp only [aKids]
      by_cases c : i.val < openA.length
      · rw [dite_eq_left c]; exact hkOp_nd _
      · rw [dite_eq_right c]; exact hkRem_nd _)
    (fun i x hx => by
      dsimp only [aKids, aLbl] at hx ⊢
      by_cases c : i.val < openA.length
      · rw [dite_eq_left c] at hx ⊢
        have p := hkOp_par ⟨i.val, c⟩ x hx
        exact ⟨by rw [hextOpG.root_eq]; exact p.2.2.2.1, by rw [hextOpG.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · rw [dite_eq_right c] at hx ⊢
        have p := hkRem_par _ x hx; exact ⟨p.2.2.1, p.2.2.2⟩)
    (fun _ _ hx => by simp at hx)
    (fun i j => by
      by_cases c : i.val < openA.length
      · have hget : openA[i.val]'c = T.branchesA[i] := by
          have h1 := list_getElem_eq_of_eq hsplit i.val i.isLt (by rw [← hsplit]; exact i.isLt)
          rw [List.getElem_append_left c] at h1; exact h1.symm
        have hj' : j.val < (openA[i.val]'c).stars.length := by rw [hget]; exact j.isLt
        have hkj : j.val < (kidsOp ⟨i.val, c⟩).length := by rw [hkOp_len ⟨i.val, c⟩]; exact hj'
        have hw_eq : (aKids i)[j.val]'(by dsimp [aKids]; rw [dite_eq_left c]; exact hkj) = (kidsOp ⟨i.val, c⟩)[j.val]'hkj := by
          simp only [aKids, dite_eq_left c]
        have hstar_eq : (openA[i.val]'c).stars[j.val]'hj' = (T.branchesA[i]).stars[j] :=
          list_getElem_eq_of_eq (congrArg BranchA.stars hget) j.val hj' j.isLt
        have p := hkOp_par ⟨i.val, c⟩ _ (List.getElem_mem hkj)
        have hmem_U : (kidsOp ⟨i.val, c⟩)[j.val]'hkj ∈
            finInterval T.numEdges wL0 r_prev (by omega) ++
            finInterval T.numEdges (wR0 + 1 - r_prev) r_prev (by omega) := by
          simp only [List.mem_append, mem_finInterval]; omega
        exact hasChildren_congr_eq hw_eq.symm ((hprevS_get ⟨i.val, c⟩ ⟨j.val, hj'⟩ hkj).trans hstar_eq) (hprev_ch _ hmem_U)
      · have hiR : i.val - openA.length < remA.length := by have := i.isLt; omega
        have hget : remA[i.val - openA.length]'hiR = T.branchesA[i] := by
          have h1 := list_getElem_eq_of_eq hsplit i.val i.isLt (by rw [← hsplit]; exact i.isLt)
          rw [List.getElem_append_right (by omega : openA.length ≤ i.val)] at h1; exact h1.symm
        have hj' : j.val < (remA[i.val - openA.length]'hiR).stars.length := by rw [hget]; exact j.isLt
        have hkj : j.val < (kidsRem ⟨i.val - openA.length, hiR⟩).length := by rw [hkRem_len _]; exact hj'
        have hw_eq : (aKids i)[j.val]'(by dsimp [aKids]; rw [dite_eq_right c]; exact hkj) = (kidsRem ⟨i.val - openA.length, hiR⟩)[j.val]'hkj := by
          simp only [aKids, dite_eq_right c]
        have hstar_eq : (remA[i.val - openA.length]'hiR).stars[j.val]'hj' = (T.branchesA[i]).stars[j] :=
          list_getElem_eq_of_eq (congrArg BranchA.stars hget) j.val hj' j.isLt
        exact hasChildren_congr_eq hw_eq.symm hstar_eq (hkRem_ch ⟨i.val - openA.length, hiR⟩ ⟨j.val, hj'⟩ hkj))

/-- Shared bridge for Theorem 1C Cases 1 & 2: given `T.branchesA = openA ++ remA`, a zero-balance
    opening `AssignedSlice st0 stOpen` on `openA`, and the odd-block hypotheses for `remA`,
    runs `assignedSlice_pigeonhole` + `prop31_odd_block_all_even_s` and builds `HasZeroCenteredGraceful`. -/
private theorem theorem1C_from_opening_and_prop31 (T : RootedH3Tree)
    (q d L_start R_end r_prev : Nat) (openA remA : List BranchA)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hsplit : T.branchesA = openA ++ remA)
    (hm_eq : T.branchesA.length = 2 * q) (hq : 2 ≤ q)
    (hrem_len : remA.length = 2 * d + 1)
    (hL_start : L_start + d = q) (hR_end : R_end = (T.numEdges - q - 1) + 1 + d)
    (hR_le : R_end ≤ T.numEdges) (hL_pos : 1 ≤ L_start)
    (hr_prev_eq : 2 * r_prev = (openA.map (fun b => b.stars.length)).sum)
    (st0 stOpen : BagState T.numEdges)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q - 1 → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hL_op : stOpen.L = q + r_prev) (hR_op : stOpen.R = T.numEdges - q - 1 - r_prev)
    (hcur_op : stOpen.cur.val = R_end)
    (hslOpen : AssignedSlice st0 stOpen (openA.map (fun b => b.stars.length))
      (fun x => (1 ≤ x.val ∧ x.val < L_start) ∨ (R_end < x.val ∧ x.val ≤ T.numEdges)))
    (hE1 : (remA.filter (fun b => b.stars.length % 2 == 0)).length % 4 = 1 →
      6 ≤ 2 * r_prev + (remA.map (fun b => b.stars.length)).sum)
    (hE3_O0 : (remA.filter (fun b => b.stars.length % 2 == 0)).length % 4 = 3 →
      (remA.filter (fun b => !(b.stars.length % 2 == 0))).length = 0 →
      ∃ idx : Fin remA.length,
        ((remA[idx]).stars.length / 2) % 2 =
          (r_prev + (remA.map (fun b => b.stars.length / 2)).sum) % 2) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRop := stOpen.hLR; have hRnop := stOpen.hRn
  have hlen_sp : T.branchesA.length = openA.length + remA.length := by rw [hsplit, List.length_append]
  have hn_eq : T.numEdges = 2 * q + (openA.map (fun b => b.stars.length)).sum + (remA.map (fun b => b.stars.length)).sum +
      (openA.map (fun b => b.stars.sum)).sum + (remA.map (fun b => b.stars.sum)).sum := by
    have h := T.numEdges_pure_eq hr hp
    rw [hk, hm_eq, hsplit] at h; simp at h; omega
  obtain ⟨hext0op, lblsOp, kidsOp, hinjOp, hL1Op, hkOp_len, hkOp_nd, hkOp_par⟩ := assignedSlice_map_unpack hslOpen
  let wL0 := q; let wR0 := T.numEdges - q - 1
  let U_prev := finInterval T.numEdges wL0 r_prev (by dsimp [wL0]; omega) ++
                finInterval T.numEdges (wR0 + 1 - r_prev) r_prev (by dsimp [wR0]; omega)
  have hUp_nd : U_prev.Nodup := by
    dsimp [U_prev]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; clear hE1 hE3_O0; dsimp [wL0, wR0] at *; omega
  obtain ⟨prevS, hprevS_sum, hprevS_P, hprevS_get⟩ :=
    assignedSlice_pigeonhole openA stOpen.tree.par lblsOp kidsOp U_prev hUp_nd
      (by simp [U_prev, finInterval_length]; clear hE1 hE3_O0; omega) hinjOp hkOp_len hkOp_nd
      (fun i x hx => let p := hkOp_par i x hx; ⟨by
        simp only [U_prev, List.mem_append, mem_finInterval]
        clear hE1 hE3_O0; dsimp [wL0, wR0]; omega, p.2.2.2.2⟩)
  have hs_open : ∀ b ∈ openA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0 := fun b hb => hs_ev b (hsplit ▸ List.mem_append_left _ hb)
  have hs_rem : ∀ b ∈ remA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0 := fun b hb => hs_ev b (hsplit ▸ List.mem_append_right _ hb)
  have hprev_sum_eq : (finInterval T.numEdges wL0 r_prev (by dsimp [wL0]; omega) |>.map prevS).sum +
      (finInterval T.numEdges (wR0 + 1 - r_prev) r_prev (by dsimp [wR0]; omega) |>.map prevS).sum =
      (openA.map (fun b => b.stars.sum)).sum := by
    simpa only [U_prev, List.map_append, List.sum_append] using hprevS_sum
  obtain ⟨G, lblsRem, kidsRem, hextOpG, hinjRem, hL1Rem, hkRem_len, hkRem_nd, hkRem_par, hkRem_ch, hprev_ch⟩ :=
    prop31_odd_block_all_even_s stOpen wL0 wR0 L_start R_end d r_prev prevS remA
      hrem_len hs_rem hL_start hR_end hR_le hL_op hR_op hcur_op
      (fun w hw => hprevS_P (fun s => 2 ≤ s ∧ s % 2 = 0) hs_open w hw)
      (by have := hprev_sum_eq; clear hE1 hE3_O0; omega)
      hE1 hE3_O0
  exact theorem1C_pack_result T q wL0 wR0 L_start R_end r_prev openA remA hk hr hp hsplit hlen_sp
    rfl rfl hR_le hL_pos (by omega) (by dsimp [wR0]; omega) st0 stOpen G hst0_root hst0_L hst0_R
    hst0_parL hst0_parR hL_op hR_op hext0op hextOpG lblsOp kidsOp hinjOp hL1Op hkOp_len hkOp_nd
    hkOp_par prevS hprevS_get lblsRem kidsRem hinjRem hL1Rem hkRem_len hkRem_nd hkRem_par hkRem_ch hprev_ch

/-- Theorem 1C Case 1 Core (`r = 0`, 5-Even Opening, `E ≥ 5`). -/
private theorem theorem1C_case1_core (T : RootedH3Tree)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hmi_ge2 : ∀ b ∈ T.branchesA, 2 ≤ b.stars.length)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm_ge4 : 4 ≤ T.branchesA.length) (hm_even : T.branchesA.length % 2 = 0)
    (hE_ge5 : 5 ≤ (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length)
    (hmod4 : (T.branchesA.filter (fun b => !(b.stars.length % 2 == 0))).length = 0 →
      T.branchesA.length % 4 = 0 → ∃ b ∈ T.branchesA, b.stars.length % 4 = 0) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let isEvenA : BranchA → Bool := fun b => b.stars.length % 2 == 0
  have hrun : ∀ (T1 : RootedH3Tree),
      T1.starsB = [] → T1.centerLeaves = 0 →
      (∀ b ∈ T1.branchesA, b.p = 0) → (∀ b ∈ T1.branchesA, 2 ≤ b.stars.length) →
      (∀ b ∈ T1.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0) →
      6 ≤ T1.branchesA.length → T1.branchesA.length % 2 = 0 →
      (∀ b ∈ T1.branchesA.take 5, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0) →
      (((T1.branchesA.drop 5).filter (fun b => b.stars.length % 2 == 0)).length % 4 = 3 →
       ((T1.branchesA.drop 5).filter (fun b => !(b.stars.length % 2 == 0))).length = 0 →
       ∃ idx : Fin (T1.branchesA.drop 5).length,
         (((T1.branchesA.drop 5)[idx]).stars.length / 2) % 2 =
           (((T1.branchesA.take 5).map (fun b => b.stars.length)).sum / 2 +
           ((T1.branchesA.drop 5).map (fun b => b.stars.length / 2)).sum) % 2) →
      HasZeroCenteredGraceful T1.numEdges T1.toGraph .center := by
    intro T1 hk1 hr1 hp1 hmi1 hs1 hm6 hmev1 h5ev hwit
    let n := T1.numEdges; let q := T1.branchesA.length / 2
    let openA := T1.branchesA.take 5; let remA := T1.branchesA.drop 5
    have hsp : T1.branchesA = openA ++ remA := (List.take_append_drop 5 T1.branchesA).symm
    have hlen_op : openA.length = 5 := by dsimp [openA]; rw [List.length_take]; omega
    have hlen_rem : remA.length = 2 * (q - 3) + 1 := by dsimp [remA, q]; rw [List.length_drop]; omega
    rcases hop_eq : openA with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, r5⟩⟩⟩⟩⟩
    · rw [hop_eq] at hlen_op; simp at hlen_op
    · rw [hop_eq] at hlen_op; simp at hlen_op
    · rw [hop_eq] at hlen_op; simp at hlen_op
    · rw [hop_eq] at hlen_op; simp at hlen_op
    · rw [hop_eq] at hlen_op; simp at hlen_op
    · have hr5 : r5 = [] := by rw [hop_eq] at hlen_op; simpa using hlen_op
      subst hr5
      have hb0 := h5ev b0 (by change b0 ∈ openA; rw [hop_eq]; simp)
      have hb1 := h5ev b1 (by change b1 ∈ openA; rw [hop_eq]; simp)
      have hb2 := h5ev b2 (by change b2 ∈ openA; rw [hop_eq]; simp)
      have hb3 := h5ev b3 (by change b3 ∈ openA; rw [hop_eq]; simp)
      have hb4 := h5ev b4 (by change b4 ∈ openA; rw [hop_eq]; simp)
      have hM_ge : 12 ≤ (T1.branchesA.map (fun b => b.stars.length)).sum := by
        have h := list_sum_ge_mul 2 (T1.branchesA.map (fun b => b.stars.length)) (fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact hmi1 b hb)
        rw [List.length_map] at h; omega
      have hS_ge : 24 ≤ (T1.branchesA.map (fun b => b.stars.sum)).sum := by
        have h := list_sum_ge_mul 4 (T1.branchesA.map (fun b => b.stars.sum)) (fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
          have h1 := list_sum_ge_mul 2 b.stars (fun s hs => (hs1 b hb s hs).1); have h2 := hmi1 b hb; omega)
        rw [List.length_map] at h; omega
      have hn_eq : n = 2 * q + (T1.branchesA.map (fun b => b.stars.length)).sum +
          (T1.branchesA.map (fun b => b.stars.sum)).sum := by
        have h := T1.numEdges_pure_eq hr1 hp1; rw [hk1] at h; simp at h; dsimp [n, q]; omega
      have hsum_op : (openA.map (fun b => b.stars.length)).sum =
          b0.stars.length + b1.stars.length + b2.stars.length + b3.stars.length + b4.stars.length := by
        rw [hop_eq]; simp; omega
      have hsum_sp : (T1.branchesA.map (fun b => b.stars.length)).sum =
          (openA.map (fun b => b.stars.length)).sum + (remA.map (fun b => b.stars.length)).sum := by
        rw [hsp]; simp
      let r_prev := (openA.map (fun b => b.stars.length)).sum / 2
      let st0 := BagState.initStar n ⟨n - 1, by omega⟩ (q - 1) (q + 1)
        (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
      have hst0 := BagState.initStar_props n ⟨n - 1, by omega⟩ (q - 1) (q + 1)
        (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
      have hL0 : st0.L = q := by have := hst0.2.2.1; change st0.L = 1 + (q - 1) at this; omega
      have hR0 : st0.R = n - q - 1 := by have := hst0.2.2.2.1; change st0.R = n - (q + 1) at this; omega
      have hcur0 : st0.cur.val = n - 1 := by have := hst0.2.1; change st0.cur = ⟨n - 1, _⟩ at this; rw [this]
      obtain ⟨st5, hcur5, hL5, hR5, hsum5, hsl5⟩ :=
        opening5Even_first5 st0 q b0.stars.length b1.stars.length b2.stars.length (by dsimp [q]; omega)
          hb0 hb1 hb2 hL0 hR0 hcur0 (by omega)
      have hLR5 := st5.hLR
      obtain ⟨st8, hcur8, hL8, hR8, hsum8, hsl68⟩ :=
        stage1StepEvenPairLR st5 ⟨n - 2, by omega⟩ ⟨n - 3, by omega⟩ b3.stars.length b4.stars.length
          hb3.1 hb3.2 hb4.1 hb4.2 (by omega) (by rw [hcur5]; dsimp; omega) (by rw [hcur5]; dsimp; omega)
          (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega))
          (by intro h; have := congrArg Fin.val h; rw [hcur5] at this; dsimp at this; omega)
      have hsl_open : AssignedSlice st0 st8 (openA.map (fun b => b.stars.length))
          (fun x => (1 ≤ x.val ∧ x.val < 3) ∨ (n - 3 < x.val ∧ x.val ≤ n)) := by
        have hds : [b0.stars.length, b1.stars.length, b2.stars.length] ++ [b3.stars.length, b4.stars.length] =
            openA.map (fun b => b.stars.length) := by rw [hop_eq]; rfl
        rw [← hds]
        exact hsl5.append hsl68
          (fun x hx1 hx2 => by
            rcases hx2 with rfl | rfl
            · rw [hcur5] at hx1; omega
            · dsimp at hx1; omega)
          (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => h.elim (fun h => Or.inr (by omega)) (fun h => Or.inr (by omega))))
          (fun x hx => hx.elim (fun h => Or.inl (by subst h; rw [hcur5]; omega)) (fun h => Or.inr (by subst h; dsimp; omega)))
      exact theorem1C_from_opening_and_prop31 T1 q (q - 3) 3 (n - 3) r_prev openA remA
        hk1 hr1 hp1 hs1 hsp (by dsimp [q]; omega) (by dsimp [q]; omega) hlen_rem
        (by dsimp [q]; omega) (by dsimp [n, q]; omega) (by omega) (by omega)
        (by dsimp [r_prev]; omega) st0 st8 hst0.1 hL0 hR0
        (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2)
        (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
        (by dsimp [r_prev]; omega) (by dsimp [r_prev]; omega) (by rw [hcur8]) hsl_open
        (fun _ => by dsimp [r_prev]; omega)
        (fun hE3 hO0 => hwit hE3 hO0)
  by_cases hcase : (T.branchesA.filter (fun b => !(b.stars.length % 2 == 0))).length = 0 ∧ T.branchesA.length % 4 = 0
  · obtain ⟨hO0, hm4⟩ := hcase
    obtain ⟨b0, hb0_mem, hb0_4⟩ := hmod4 hO0 hm4
    obtain ⟨idx0, hidx0_lt, hb0_eq⟩ := List.getElem_of_mem hb0_mem
    obtain ⟨idxS, hidxS⟩ := list_exists_matching_half_parity_of_zero
      (T.branchesA.map (fun b => b.stars.length))
      ⟨⟨idx0, by rw [List.length_map]; exact hidx0_lt⟩, by simp [hb0_eq]; omega⟩
    let idxB : Fin T.branchesA.length := ⟨idxS.val, by simpa using idxS.isLt⟩
    apply T.zeroCentered_of_moveToBackA idxB
    let T1 : RootedH3Tree := { branchesA := listMoveToBack T.branchesA idxB, starsB := T.starsB,
                               starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
    have hmem1 : ∀ b ∈ T1.branchesA, b ∈ T.branchesA := fun b hb => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hback := listMoveToBack_getElem T.branchesA idxB ((listMoveToBackEquiv T.branchesA idxB).invFun ⟨j, hj⟩)
      simp only [(listMoveToBackEquiv T.branchesA idxB).right_inv] at hback
      change (listMoveToBack T.branchesA idxB)[j]'hj ∈ T.branchesA
      rw [show (listMoveToBack T.branchesA idxB)[j]'hj = T.branchesA[(listMoveToBackEquiv T.branchesA idxB).invFun ⟨j, hj⟩] from hback]
      exact List.getElem_mem _
    have hall_ev : ∀ b ∈ T.branchesA, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0 := fun b hb => by
      have hge := hmi_ge2 b hb
      by_cases he : b.stars.length % 2 = 0
      · exact ⟨hge, he⟩
      · exfalso
        have hm : b ∈ T.branchesA.filter (fun b => !(b.stars.length % 2 == 0)) := List.mem_filter.mpr ⟨hb, by simp [he]⟩
        rw [List.eq_nil_of_length_eq_zero hO0] at hm; simp at hm
    have hlen1 : T1.branchesA.length = T.branchesA.length := listMoveToBack_length T.branchesA idxB
    have hlen_ge8 : 8 ≤ T1.branchesA.length := by
      have h := List.length_filter_le (fun b : BranchA => b.stars.length % 2 == 0) T.branchesA; omega
    apply hrun T1 hk hr (fun b hb => hp b (hmem1 b hb)) (fun b hb => hmi_ge2 b (hmem1 b hb))
      (fun b hb => hs_ev b (hmem1 b hb)) (by omega) (by omega)
      (fun b hb => hall_ev b (hmem1 b (List.mem_of_mem_take hb)))
    intro _ _
    let idxLast : Fin (T1.branchesA.drop 5).length := ⟨(T1.branchesA.drop 5).length - 1, by rw [List.length_drop]; omega⟩
    refine ⟨idxLast, ?_⟩
    have hgetLast : (T1.branchesA.drop 5)[idxLast] = T.branchesA[idxB] := by
      simp only [Fin.getElem_fin, List.getElem_drop, idxLast, List.length_drop]
      have hidx_eq : 5 + (T1.branchesA.length - 5 - 1) = T1.branchesA.length - 1 := by omega
      have h1 : T1.branchesA[5 + (T1.branchesA.length - 5 - 1)]'(by omega) =
          T1.branchesA[T1.branchesA.length - 1]'(by omega) := by congr 1
      rw [h1]
      have hidx_val : ((listMoveToBackEquiv T.branchesA idxB).toFun idxB).val = T1.branchesA.length - 1 := by
        dsimp [listMoveToBackEquiv]; rw [dite_eq_left rfl]; simp [hlen1]
      have h2 := listMoveToBack_getElem T.branchesA idxB idxB
      have h2lt : ((listMoveToBackEquiv T.branchesA idxB).toFun idxB).val < T1.branchesA.length := by
        rw [hidx_val]; omega
      change T1.branchesA[((listMoveToBackEquiv T.branchesA idxB).toFun idxB).val]'h2lt = T.branchesA[idxB] at h2
      have h3 : T1.branchesA[T1.branchesA.length - 1]'(by omega) =
          T1.branchesA[((listMoveToBackEquiv T.branchesA idxB).toFun idxB).val]'h2lt := by congr 1; exact hidx_val.symm
      exact h3.trans h2
    have hsum_half : ((T1.branchesA.take 5).map (fun b => b.stars.length)).sum / 2 +
        ((T1.branchesA.drop 5).map (fun b => b.stars.length / 2)).sum =
        (T.branchesA.map (fun b => b.stars.length / 2)).sum := by
      have h1 := list_sum_half_eq_half_sum ((T1.branchesA.take 5).map (fun b => b.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact (hall_ev b (hmem1 b (List.mem_of_mem_take hb))).2)
      simp only [List.map_map, Function.comp_def] at h1
      have h2 : (T1.branchesA.map (fun b => b.stars.length / 2)).sum =
          ((T1.branchesA.take 5).map (fun b => b.stars.length / 2)).sum +
          ((T1.branchesA.drop 5).map (fun b => b.stars.length / 2)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have h3 : (T1.branchesA.map (fun b => b.stars.length / 2)).sum =
          (T.branchesA.map (fun b => b.stars.length / 2)).sum := listMoveToBack_sum T.branchesA idxB _
      omega
    rw [hgetLast, hsum_half]
    simp only [Fin.getElem_fin, List.getElem_map, List.map_map, Function.comp_def] at hidxS
    exact hidxS
  · apply T.zeroCentered_of_partitionA isEvenA
    let T1 : RootedH3Tree := { branchesA := listFilterPartition T.branchesA isEvenA, starsB := T.starsB,
                               starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
    have hmem1 : ∀ b ∈ T1.branchesA, b ∈ T.branchesA := fun b hb => by
      dsimp [T1, listFilterPartition] at hb; rw [List.mem_append, List.mem_filter, List.mem_filter] at hb
      rcases hb with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hlen1 : T1.branchesA.length = T.branchesA.length := listFilterPartition_length T.branchesA isEvenA
    have hlen_ge6 : 6 ≤ T1.branchesA.length := by
      have h := List.length_filter_le (fun b : BranchA => b.stars.length % 2 == 0) T.branchesA; omega
    have htk5 : T1.branchesA.take 5 = (T.branchesA.filter isEvenA).take 5 :=
      List.take_append_of_le_length hE_ge5
    have hdr5 : T1.branchesA.drop 5 = (T.branchesA.filter isEvenA).drop 5 ++ T.branchesA.filter (fun b => !isEvenA b) := by
      dsimp [T1, listFilterPartition]; rw [List.drop_append_of_le_length hE_ge5]
    apply hrun T1 hk hr (fun b hb => hp b (hmem1 b hb)) (fun b hb => hmi_ge2 b (hmem1 b hb))
      (fun b hb => hs_ev b (hmem1 b hb)) hlen_ge6 (by omega)
      (fun b hb => by
        rw [htk5] at hb
        have hf := List.mem_filter.mp (List.mem_of_mem_take hb)
        exact ⟨hmi_ge2 b hf.1, beq_iff_eq.mp hf.2⟩)
    intro hE3' hO0'
    exfalso
    have hO0_orig : (T.branchesA.filter (fun b => !(b.stars.length % 2 == 0))).length = 0 := by
      rw [hdr5, List.filter_append, List.length_append] at hO0'
      have hfilt : (T.branchesA.filter (fun b => !isEvenA b)).filter (fun b => !(b.stars.length % 2 == 0)) =
          T.branchesA.filter (fun b => !(b.stars.length % 2 == 0)) :=
        List.filter_eq_self.mpr (fun b hb => (List.mem_filter.mp hb).2)
      rw [hfilt] at hO0'; omega
    have hE_eq_m : (T.branchesA.filter isEvenA).length = T.branchesA.length := by
      have h := listFilterPartition_length T.branchesA isEvenA
      dsimp [listFilterPartition, isEvenA] at h ⊢; rw [List.length_append] at h; omega
    have hE'_eq : ((T1.branchesA.drop 5).filter (fun b => b.stars.length % 2 == 0)).length = T.branchesA.length - 5 := by
      rw [hdr5, List.eq_nil_of_length_eq_zero hO0_orig, List.append_nil]
      have hfilt : ((T.branchesA.filter isEvenA).drop 5).filter (fun b => b.stars.length % 2 == 0) =
          (T.branchesA.filter isEvenA).drop 5 :=
        List.filter_eq_self.mpr (fun b hb => (List.mem_filter.mp (List.mem_of_mem_drop hb)).2)
      rw [hfilt, List.length_drop, hE_eq_m]
    rw [hE'_eq] at hE3'
    exact hcase ⟨hO0_orig, by omega⟩

/-- Theorem 1C Case 2 Core (`r = 0`, 3-Vertex `{O, E, O}` Opening, `O ≥ 2, 1 ≤ E ≤ 4`). -/
private theorem theorem1C_case2_core (T : RootedH3Tree)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hmi_ge2 : ∀ b ∈ T.branchesA, 2 ≤ b.stars.length)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm_ge4 : 4 ≤ T.branchesA.length) (hm_even : T.branchesA.length % 2 = 0)
    (hO_ge2 : 2 ≤ (T.branchesA.filter (fun b => !(b.stars.length % 2 == 0))).length)
    (hE_lo : 1 ≤ (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length)
    (hE_hi : (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length ≤ 4)
    (h624 : T.branchesA.length = 6 →
      (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length = 4 →
      ∃ b ∈ T.branchesA, b.stars.length % 2 = 0 ∧
        (b.stars.length / 2) % 2 = ((T.branchesA.map (fun x => x.stars.length)).sum / 2) % 2) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let isEvenA : BranchA → Bool := fun b => b.stars.length % 2 == 0
  let isOddA : BranchA → Bool := fun b => !isEvenA b
  have hrun : ∀ (T1 : RootedH3Tree) (o0 o1 e0 : BranchA) (remA : List BranchA),
      T1.starsB = [] → T1.centerLeaves = 0 →
      (∀ b ∈ T1.branchesA, b.p = 0) → (∀ b ∈ T1.branchesA, 2 ≤ b.stars.length) →
      (∀ b ∈ T1.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0) →
      4 ≤ T1.branchesA.length → T1.branchesA.length % 2 = 0 →
      T1.branchesA = [o0, o1, e0] ++ remA →
      (3 ≤ o0.stars.length ∧ o0.stars.length % 2 = 1) →
      (3 ≤ o1.stars.length ∧ o1.stars.length % 2 = 1) →
      (2 ≤ e0.stars.length ∧ e0.stars.length % 2 = 0) →
      ((remA.filter isEvenA).length % 4 = 3 → (remA.filter isOddA).length = 0 →
        ∃ idx : Fin remA.length,
          ((remA[idx]).stars.length / 2) % 2 =
            ((o0.stars.length + o1.stars.length + e0.stars.length) / 2 +
             (remA.map (fun b => b.stars.length / 2)).sum) % 2) →
      HasZeroCenteredGraceful T1.numEdges T1.toGraph .center := by
    intro T1 o0 o1 e0 remA hk1 hr1 hp1 hmi1 hs1 hm4 hmev1 hsp ho0 ho1 he0 hwit
    let n := T1.numEdges; let q := T1.branchesA.length / 2
    have hlen_rem : remA.length = 2 * (q - 2) + 1 := by
      have h := congrArg List.length hsp; simp at h; dsimp [q]; omega
    have hM_ge : 8 ≤ (T1.branchesA.map (fun b => b.stars.length)).sum := by
      have h := list_sum_ge_mul 2 (T1.branchesA.map (fun b => b.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact hmi1 b hb)
      rw [List.length_map] at h; omega
    have hS_ge : 16 ≤ (T1.branchesA.map (fun b => b.stars.sum)).sum := by
      have h := list_sum_ge_mul 4 (T1.branchesA.map (fun b => b.stars.sum)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
        have h1 := list_sum_ge_mul 2 b.stars (fun s hs => (hs1 b hb s hs).1); have h2 := hmi1 b hb; omega)
      rw [List.length_map] at h; omega
    have hn_eq : n = 2 * q + (T1.branchesA.map (fun b => b.stars.length)).sum +
        (T1.branchesA.map (fun b => b.stars.sum)).sum := by
      have h := T1.numEdges_pure_eq hr1 hp1; rw [hk1] at h; simp at h; dsimp [n, q]; omega
    have hsum_sp : (T1.branchesA.map (fun b => b.stars.length)).sum =
        o0.stars.length + o1.stars.length + e0.stars.length + (remA.map (fun b => b.stars.length)).sum := by
      rw [hsp]; simp; omega
    let r_prev := (o0.stars.length + o1.stars.length + e0.stars.length) / 2
    let st0 := BagState.initStar n ⟨n - 1, by omega⟩ (q - 1) (q + 1)
      (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hst0 := BagState.initStar_props n ⟨n - 1, by omega⟩ (q - 1) (q + 1)
      (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hL0 : st0.L = q := by have := hst0.2.2.1; change st0.L = 1 + (q - 1) at this; omega
    have hR0 : st0.R = n - q - 1 := by have := hst0.2.2.2.1; change st0.R = n - (q + 1) at this; omega
    have hcur0 : st0.cur.val = n - 1 := by have := hst0.2.1; change st0.cur = ⟨n - 1, _⟩ at this; rw [this]
    obtain ⟨st4, hcur4, hL4, hR4, _, hsl4⟩ :=
      opening3OEO_Gadget st0 q o0.stars.length o1.stars.length e0.stars.length (by dsimp [q]; omega)
        ⟨by omega, ho0.2⟩ ho1 he0 hL0 hR0 hcur0 (by omega)
    exact theorem1C_from_opening_and_prop31 T1 q (q - 2) 2 (n - 2) r_prev [o0, o1, e0] remA
      hk1 hr1 hp1 hs1 hsp (by dsimp [q]; omega) (by dsimp [q]; omega) hlen_rem
      (by dsimp [q]; omega) (by dsimp [n, q]; omega) (by omega) (by omega)
      (by simp [r_prev]; omega) st0 st4 hst0.1 hL0 hR0
      (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2)
      (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
      (by dsimp [r_prev]; omega) (by dsimp [r_prev]; omega) hcur4
      (hsl4.weaken (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => h.elim (fun h => Or.inr (by omega)) (fun h => Or.inr (by omega)))))
      (fun _ => by dsimp [r_prev]; omega) hwit
  -- Helper: given T1 whose branchesA = odds ++ evens with odds.length ≥ 2, 1 ≤ evens.length ≤ 4,
  -- reorder [o0, o1, e0] to front and run hrun!
  have hprep : ∀ (T1 : RootedH3Tree),
      T1.starsB = [] → T1.centerLeaves = 0 →
      (∀ b ∈ T1.branchesA, b.p = 0) → (∀ b ∈ T1.branchesA, 2 ≤ b.stars.length) →
      (∀ b ∈ T1.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0) →
      4 ≤ T1.branchesA.length → T1.branchesA.length % 2 = 0 →
      2 ≤ (T1.branchesA.filter isOddA).length →
      1 ≤ (T1.branchesA.filter isEvenA).length →
      (T1.branchesA.filter isEvenA).length ≤ 4 →
      (T1.branchesA.length = 6 → (T1.branchesA.filter isEvenA).length = 4 →
        ∃ idx : Fin ((T1.branchesA.filter isEvenA).drop 1).length,
          ((((T1.branchesA.filter isEvenA).drop 1)[idx]).stars.length / 2) % 2 =
            ((T1.branchesA.map (fun b => b.stars.length)).sum / 2) % 2) →
      HasZeroCenteredGraceful T1.numEdges T1.toGraph .center := by
    intro T1 hk1 hr1 hp1 hmi1 hs1 hm4 hmev1 hO2 hE1' hE4' hwit_ev
    apply T1.zeroCentered_of_partitionA isOddA
    let odds := T1.branchesA.filter isOddA
    let evens := T1.branchesA.filter isEvenA
    change 2 ≤ odds.length at hO2
    change 1 ≤ evens.length at hE1'
    change evens.length ≤ 4 at hE4'
    have hev_filt : T1.branchesA.filter (fun b => !isOddA b) = evens :=
      List.filter_congr (fun b _ => by simp [isOddA, isEvenA])
    have hpart_eq : listFilterPartition T1.branchesA isOddA = odds ++ evens := by
      dsimp [listFilterPartition, odds]; rw [hev_filt]
    let T2 : RootedH3Tree := { branchesA := listFilterPartition T1.branchesA isOddA, starsB := T1.starsB,
                               starsB_pos := T1.starsB_pos, centerLeaves := T1.centerLeaves }
    rcases ho_eq : odds with _ | ⟨o0, _ | ⟨o1, oddsTail⟩⟩
    · rw [ho_eq] at hO2; simp at hO2
    · rw [ho_eq] at hO2; simp at hO2
    · rcases he_eq : evens with _ | ⟨e0, evensTail⟩
      · rw [he_eq] at hE1'; simp at hE1'
      · have hA2 : T2.branchesA = o0 :: o1 :: (oddsTail ++ e0 :: evensTail) := by
          dsimp [T2]; rw [hpart_eq, ho_eq, he_eq]; simp
        let idxE0 : Fin T2.branchesA.length := ⟨oddsTail.length + 2, by rw [hA2]; simp⟩
        apply T2.zeroCentered_of_moveToFrontA idxE0
        have hmtf1 : listMoveToFront T2.branchesA idxE0 = e0 :: o0 :: o1 :: (oddsTail ++ evensTail) := by
          dsimp [listMoveToFront, idxE0]
          have hget : T2.branchesA[oddsTail.length + 2]'(by rw [hA2]; simp) = e0 := by
            have h1 := list_getElem_eq_of_eq hA2 (oddsTail.length + 2) (by rw [hA2]; simp) (by simp)
            rw [h1, List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_append_right (Nat.le_refl _)]; simp
          have htk : T2.branchesA.take (oddsTail.length + 2) = o0 :: o1 :: oddsTail := by
            rw [hA2, List.take_succ_cons, List.take_succ_cons, List.take_left]
          have hdr : T2.branchesA.drop (oddsTail.length + 2 + 1) = evensTail := by
            rw [hA2]; simp only [List.drop_succ_cons]; exact list_drop_append_cons oddsTail evensTail e0
          rw [hget, htk, hdr]; simp
        let T3 : RootedH3Tree := { branchesA := listMoveToFront T2.branchesA idxE0, starsB := T2.starsB,
                                   starsB_pos := T2.starsB_pos, centerLeaves := T2.centerLeaves }
        let idxO1 : Fin T3.branchesA.length := ⟨2, by dsimp [T3]; rw [hmtf1]; simp⟩
        apply T3.zeroCentered_of_moveToFrontA idxO1
        have hmtf2 : listMoveToFront T3.branchesA idxO1 = o1 :: e0 :: o0 :: (oddsTail ++ evensTail) := by
          have h3 : T3.branchesA = e0 :: o0 :: o1 :: (oddsTail ++ evensTail) := hmtf1
          have hget : T3.branchesA[2]'(by rw [h3]; simp) = o1 := (list_getElem_eq_of_eq h3 2 (by rw [h3]; simp) (by simp)).trans rfl
          have htk : T3.branchesA.take 2 = [e0, o0] := by rw [h3]; rfl
          have hdr : T3.branchesA.drop 3 = oddsTail ++ evensTail := by rw [h3]; rfl
          change T3.branchesA[2]'(by rw [h3]; simp) :: (T3.branchesA.take 2 ++ T3.branchesA.drop 3) = _
          rw [hget, htk, hdr]; rfl
        let T4 : RootedH3Tree := { branchesA := listMoveToFront T3.branchesA idxO1, starsB := T3.starsB,
                                   starsB_pos := T3.starsB_pos, centerLeaves := T3.centerLeaves }
        let idxO0 : Fin T4.branchesA.length := ⟨2, by dsimp [T4]; rw [hmtf2]; simp⟩
        apply T4.zeroCentered_of_moveToFrontA idxO0
        have hmtf3 : listMoveToFront T4.branchesA idxO0 = [o0, o1, e0] ++ (oddsTail ++ evensTail) := by
          have h4 : T4.branchesA = o1 :: e0 :: o0 :: (oddsTail ++ evensTail) := hmtf2
          have hget : T4.branchesA[2]'(by rw [h4]; simp) = o0 := (list_getElem_eq_of_eq h4 2 (by rw [h4]; simp) (by simp)).trans rfl
          have htk : T4.branchesA.take 2 = [o1, e0] := by rw [h4]; rfl
          have hdr : T4.branchesA.drop 3 = oddsTail ++ evensTail := by rw [h4]; rfl
          change T4.branchesA[2]'(by rw [h4]; simp) :: (T4.branchesA.take 2 ++ T4.branchesA.drop 3) = _
          rw [hget, htk, hdr]; rfl
        let T5 : RootedH3Tree := { branchesA := listMoveToFront T4.branchesA idxO0, starsB := T4.starsB,
                                   starsB_pos := T4.starsB_pos, centerLeaves := T4.centerLeaves }
        have hmem_T5 : ∀ b ∈ T5.branchesA, b ∈ T1.branchesA := fun b hb => by
          dsimp [T5] at hb; rw [hmtf3] at hb
          have hb2 : b ∈ T2.branchesA := by
            rw [hA2]; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb ⊢
            rcases hb with (rfl | rfl | rfl) | (h | h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          dsimp [T2, listFilterPartition] at hb2; rw [List.mem_append, List.mem_filter, List.mem_filter] at hb2
          rcases hb2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hlen5 : T5.branchesA.length = T1.branchesA.length := by
          dsimp [T5]; rw [hmtf3]
          have h := listFilterPartition_length T1.branchesA isOddA
          rw [hpart_eq, ho_eq, he_eq] at h; simp at h ⊢; omega
        have ho0_mem : o0 ∈ odds := by rw [ho_eq]; exact List.mem_cons_self
        have ho1_mem : o1 ∈ odds := by rw [ho_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have he0_mem : e0 ∈ evens := by rw [he_eq]; exact List.mem_cons_self
        have ho0_p : 3 ≤ o0.stars.length ∧ o0.stars.length % 2 = 1 := by
          have hf := List.mem_filter.mp ho0_mem; have hge := hmi1 o0 hf.1
          have h2 := hf.2; dsimp [isOddA, isEvenA] at h2; simp at h2; exact ⟨by omega, h2⟩
        have ho1_p : 3 ≤ o1.stars.length ∧ o1.stars.length % 2 = 1 := by
          have hf := List.mem_filter.mp ho1_mem; have hge := hmi1 o1 hf.1
          have h2 := hf.2; dsimp [isOddA, isEvenA] at h2; simp at h2; exact ⟨by omega, h2⟩
        have he0_p : 2 ≤ e0.stars.length ∧ e0.stars.length % 2 = 0 := by
          have hf := List.mem_filter.mp he0_mem; exact ⟨hmi1 e0 hf.1, beq_iff_eq.mp hf.2⟩
        apply hrun T5 o0 o1 e0 (oddsTail ++ evensTail) hk1 hr1
          (fun b hb => hp1 b (hmem_T5 b hb)) (fun b hb => hmi1 b (hmem_T5 b hb))
          (fun b hb => hs1 b (hmem_T5 b hb)) (by omega) (by omega) hmtf3 ho0_p ho1_p he0_p
        intro hE3' hO0'
        have hOT_nil : oddsTail = [] := by
          rw [List.filter_append, List.length_append] at hO0'
          have h1 : oddsTail.filter isOddA = oddsTail := List.filter_eq_self.mpr (fun b hb => by
            have hm : b ∈ odds := by rw [ho_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
            exact (List.mem_filter.mp hm).2)
          rw [h1] at hO0'; exact List.eq_nil_of_length_eq_zero (by omega)
        subst hOT_nil
        have hET_filt : evensTail.filter isEvenA = evensTail := List.filter_eq_self.mpr (fun b hb => by
          have hm : b ∈ evens := by rw [he_eq]; exact List.mem_cons_of_mem _ hb
          exact (List.mem_filter.mp hm).2)
        rw [List.nil_append, hET_filt] at hE3'
        have hET_len : evensTail.length = 3 := by rw [he_eq] at hE4'; simp at hE4'; omega
        have hT1_len6 : T1.branchesA.length = 6 := by
          have h := listFilterPartition_length T1.branchesA isOddA
          rw [hpart_eq, ho_eq, he_eq] at h; simp at h; omega
        have hT1_E4 : evens.length = 4 := by rw [he_eq]; simp [hET_len]
        obtain ⟨idx, hidx⟩ := hwit_ev hT1_len6 hT1_E4
        have hdrop_eq : evens.drop 1 = evensTail := by rw [he_eq]; rfl
        have hsum_all : (T1.branchesA.map (fun b => b.stars.length)).sum / 2 =
            (o0.stars.length + o1.stars.length + e0.stars.length) / 2 +
            (evensTail.map (fun b => b.stars.length / 2)).sum := by
          have h1 := listFilterPartition_sum T1.branchesA isOddA (fun b => b.stars.length)
          rw [hpart_eq, ho_eq, he_eq] at h1; simp at h1
          have h2 := list_sum_half_eq_half_sum (evensTail.map (fun b => b.stars.length)) (fun x hx => by
            rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
            have hm : b ∈ evens := by rw [he_eq]; exact List.mem_cons_of_mem _ hb
            exact beq_iff_eq.mp (List.mem_filter.mp hm).2)
          simp only [List.map_map, Function.comp_def] at h2; omega
        refine ⟨⟨idx.val, by rw [List.nil_append, ← hdrop_eq]; exact idx.isLt⟩, ?_⟩
        have hget : ([] ++ evensTail)[idx.val]'(by rw [List.nil_append, ← hdrop_eq]; exact idx.isLt) =
            (evens.drop 1)[idx] := list_getElem_eq_of_eq (by rw [List.nil_append, hdrop_eq]) idx.val _ idx.isLt
        have hrhs : (o0.stars.length + o1.stars.length + e0.stars.length) / 2 +
            (([] ++ evensTail).map (fun (b : BranchA) => b.stars.length / 2)).sum =
            (T1.branchesA.map (fun b => b.stars.length)).sum / 2 := hsum_all.symm
        rw [hrhs]
        simpa only [Fin.getElem_fin, hget] using hidx
  by_cases h624_case : T.branchesA.length = 6 ∧ (T.branchesA.filter isEvenA).length = 4
  · obtain ⟨bStar, hbStar_mem, hbStar_ev, hbStar_par⟩ := h624 h624_case.1 h624_case.2
    obtain ⟨idx0, hidx0_lt, hbStar_eq⟩ := List.getElem_of_mem hbStar_mem
    let idxB : Fin T.branchesA.length := ⟨idx0, hidx0_lt⟩
    apply T.zeroCentered_of_moveToBackA idxB
    let T1 : RootedH3Tree := { branchesA := listMoveToBack T.branchesA idxB, starsB := T.starsB,
                               starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
    have hmem1 : ∀ b ∈ T1.branchesA, b ∈ T.branchesA := fun b hb => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hback := listMoveToBack_getElem T.branchesA idxB ((listMoveToBackEquiv T.branchesA idxB).invFun ⟨j, hj⟩)
      simp only [(listMoveToBackEquiv T.branchesA idxB).right_inv] at hback
      change (listMoveToBack T.branchesA idxB)[j]'hj ∈ T.branchesA
      rw [show (listMoveToBack T.branchesA idxB)[j]'hj = T.branchesA[(listMoveToBackEquiv T.branchesA idxB).invFun ⟨j, hj⟩] from hback]
      exact List.getElem_mem _
    have hlen1 : T1.branchesA.length = 6 := by dsimp [T1]; rw [listMoveToBack_length]; exact h624_case.1
    have hsum1 : (T1.branchesA.map (fun b => b.stars.length)).sum =
        (T.branchesA.map (fun b => b.stars.length)).sum := listMoveToBack_sum T.branchesA idxB _
    have hE1_len : (T1.branchesA.filter isEvenA).length = 4 := by
      have hcnt : ∀ (l : List BranchA), (l.filter isEvenA).length = (l.map (fun b => if isEvenA b then 1 else 0)).sum := by
        intro l; induction l with | nil => simp | cons a t ih => by_cases h : isEvenA a = true <;> simp [h, ih] <;> omega
      rw [hcnt T1.branchesA]
      have hT_cnt : (T.branchesA.map (fun b => if isEvenA b then 1 else 0)).sum = 4 := by
        rw [← hcnt T.branchesA]; exact h624_case.2
      dsimp [T1]; rw [listMoveToBack_sum T.branchesA idxB (fun b => if isEvenA b then 1 else 0)]; exact hT_cnt
    have hO1_len : (T1.branchesA.filter isOddA).length = 2 := by
      have h := listFilterPartition_length T1.branchesA isEvenA
      dsimp [listFilterPartition] at h; rw [List.length_append] at h
      change (T1.branchesA.filter isEvenA).length + (T1.branchesA.filter isOddA).length = T1.branchesA.length at h; omega
    apply hprep T1 hk hr (fun b hb => hp b (hmem1 b hb)) (fun b hb => hmi_ge2 b (hmem1 b hb))
      (fun b hb => hs_ev b (hmem1 b hb)) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro _ _
    have hpre_eq : T1.branchesA = (T.branchesA.take idx0 ++ T.branchesA.drop (idx0 + 1)) ++ [bStar] := by
      dsimp [T1, listMoveToBack, idxB]; rw [hbStar_eq]
    have hfilt_eq : T1.branchesA.filter isEvenA =
        (T.branchesA.take idx0 ++ T.branchesA.drop (idx0 + 1)).filter isEvenA ++ [bStar] := by
      rw [hpre_eq, List.filter_append]; simp [isEvenA, hbStar_ev]
    have hpre_E_len : ((T.branchesA.take idx0 ++ T.branchesA.drop (idx0 + 1)).filter isEvenA).length = 3 := by
      have h := hE1_len; rw [hfilt_eq, List.length_append] at h; simp only [List.length_cons, List.length_nil] at h; omega
    refine ⟨⟨2, by rw [List.length_drop, hE1_len]; omega⟩, ?_⟩
    have hget : ((T1.branchesA.filter isEvenA).drop 1)[2]'(by rw [List.length_drop, hE1_len]; omega) = bStar := by
      rw [List.getElem_drop]
      have h1 := list_getElem_eq_of_eq hfilt_eq 3 (by omega) (by rw [List.length_append, hpre_E_len]; simp)
      rw [List.getElem_append_right (by omega : ((T.branchesA.take idx0 ++ T.branchesA.drop (idx0 + 1)).filter isEvenA).length ≤ 3)] at h1
      simpa [hpre_E_len] using h1
    simpa only [Fin.getElem_fin, hget, hsum1] using hbStar_par
  · exact hprep T hk hr hp hmi_ge2 hs_ev hm_ge4 hm_even hO_ge2 hE_lo hE_hi
      (fun h6 h4 => absurd ⟨h6, h4⟩ h624_case)

/-- Theorem 1C Case 3 Core (`r = 0`, `m = 4, O = 0, E = 4`, Triple Opening + Shell-Bounce). -/
private theorem theorem1C_case3_core (T : RootedH3Tree)
    (hk : T.starsB = []) (hr : T.centerLeaves = 0)
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm4 : T.branchesA.length = 4)
    (hall_ev : ∀ b ∈ T.branchesA, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0)
    (hex4 : ∃ b ∈ T.branchesA, b.stars.length % 4 = 0) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  obtain ⟨b0, hb0_mem, hb0_4⟩ := hex4
  obtain ⟨idx0, hidx0_lt, hb0_eq⟩ := List.getElem_of_mem hb0_mem
  obtain ⟨idxS, hidxS⟩ := list_exists_matching_half_parity_of_zero
    (T.branchesA.map (fun b => b.stars.length))
    ⟨⟨idx0, by rw [List.length_map]; exact hidx0_lt⟩, by simp [hb0_eq]; omega⟩
  let idxB : Fin T.branchesA.length := ⟨idxS.val, by simpa using idxS.isLt⟩
  apply T.zeroCentered_of_moveToBackA idxB
  let T1 : RootedH3Tree := { branchesA := listMoveToBack T.branchesA idxB, starsB := T.starsB,
                             starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
  have hmem1 : ∀ b ∈ T1.branchesA, b ∈ T.branchesA := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hback := listMoveToBack_getElem T.branchesA idxB ((listMoveToBackEquiv T.branchesA idxB).invFun ⟨j, hj⟩)
    simp only [(listMoveToBackEquiv T.branchesA idxB).right_inv] at hback
    change (listMoveToBack T.branchesA idxB)[j]'hj ∈ T.branchesA
    rw [show (listMoveToBack T.branchesA idxB)[j]'hj = T.branchesA[(listMoveToBackEquiv T.branchesA idxB).invFun ⟨j, hj⟩] from hback]
    exact List.getElem_mem _
  have hlen1 : T1.branchesA.length = 4 := by dsimp [T1]; rw [listMoveToBack_length]; exact hm4
  let preA := T.branchesA.take idxB.val ++ T.branchesA.drop (idxB.val + 1)
  let eStar := T.branchesA[idxB]
  have hA1_sp : T1.branchesA = preA ++ [eStar] := rfl
  have hpre_len : preA.length = 3 := by dsimp [preA]; rw [List.length_append, List.length_take, List.length_drop]; have := idxB.isLt; omega
  rcases hpre_eq : preA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, r3⟩⟩⟩
  · rw [hpre_eq] at hpre_len; simp at hpre_len
  · rw [hpre_eq] at hpre_len; simp at hpre_len
  · rw [hpre_eq] at hpre_len; simp at hpre_len
  · have hr3 : r3 = [] := by rw [hpre_eq] at hpre_len; simpa using hpre_len
    subst hr3
    have ha0 := hall_ev a0 (hmem1 a0 (by rw [hA1_sp, hpre_eq]; simp))
    have ha1 := hall_ev a1 (hmem1 a1 (by rw [hA1_sp, hpre_eq]; simp))
    have ha2 := hall_ev a2 (hmem1 a2 (by rw [hA1_sp, hpre_eq]; simp))
    have heS := hall_ev eStar (List.getElem_mem _)
    have hp1 : ∀ b ∈ T1.branchesA, b.p = 0 := fun b hb => hp b (hmem1 b hb)
    have hs1 : ∀ b ∈ T1.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0 := fun b hb => hs_ev b (hmem1 b hb)
    let n := T1.numEdges
    have hM_eq : (T1.branchesA.map (fun b => b.stars.length)).sum =
        a0.stars.length + a1.stars.length + a2.stars.length + eStar.stars.length := by
      rw [hA1_sp, hpre_eq]; simp; omega
    have hS_ge : 16 ≤ (T1.branchesA.map (fun b => b.stars.sum)).sum := by
      have h := list_sum_ge_mul 4 (T1.branchesA.map (fun b => b.stars.sum)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
        have h1 := list_sum_ge_mul 2 b.stars (fun s hs => (hs1 b hb s hs).1); have h2 := (hall_ev b (hmem1 b hb)).1; omega)
      rw [List.length_map] at h; omega
    have hn_eq : n = 4 + (T1.branchesA.map (fun b => b.stars.length)).sum +
        (T1.branchesA.map (fun b => b.stars.sum)).sum := by
      have h := T1.numEdges_pure_eq hr hp1; rw [hk] at h; simp [hlen1] at h; dsimp [n]; omega
    let st0 := BagState.initStar n ⟨n - 1, by omega⟩ 1 3 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hst0 := BagState.initStar_props n ⟨n - 1, by omega⟩ 1 3 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hL0 : st0.L = 2 := hst0.2.2.1
    have hR0 : st0.R = n - 3 := hst0.2.2.2.1
    have hcur0 : st0.cur.val = n - 1 := by have := hst0.2.1; change st0.cur = ⟨n - 1, _⟩ at this; rw [this]
    obtain ⟨st5, hcur5, hL5, hR5, hsum5, hsl5⟩ :=
      opening5Even_first5 st0 2 a0.stars.length a1.stars.length a2.stars.length (Nat.le_refl 2)
        ha0 ha1 ha2 hL0 hR0 hcur0 (by omega)
    have hhalf_sum : (T.branchesA.map (fun b => b.stars.length / 2)).sum =
        a0.stars.length / 2 + a1.stars.length / 2 + a2.stars.length / 2 + eStar.stars.length / 2 := by
      have h1 := listMoveToBack_sum T.branchesA idxB (fun b => b.stars.length / 2)
      change (T1.branchesA.map (fun b => b.stars.length / 2)).sum = _ at h1
      rw [← h1, hA1_sp, hpre_eq]; simp; omega
    have hpar_eS : (eStar.stars.length / 2) % 2 = (T.branchesA.map (fun b => b.stars.length / 2)).sum % 2 := by
      simp only [Fin.getElem_fin, List.getElem_map, List.map_map, Function.comp_def] at hidxS
      exact hidxS
    have hh1_odd : ((n - 3) - st5.R) % 2 = 1 := by omega
    have hdsPre : [a0.stars.length, a1.stars.length, a2.stars.length] = preA.map (fun b => b.stars.length) := by
      rw [hpre_eq]; rfl
    rw [hdsPre] at hsl5
    obtain ⟨G, lbls, kids, hext0G, hinj, hL1_p, hk_len, hk_nd, hk_par, hk_ch, _⟩ :=
      shellBounce_finish_prop31 st0 st5 2 (n - 3) 1 n 0 (fun _ => 0) preA eStar heS
        (by rw [← hA1_sp]; exact hs1) (by omega) (by omega) (Nat.le_refl _) (by omega)
        hsl5.1 hcur5 (by omega) (by rw [hpre_eq]; simp; omega) (by omega) hh1_odd
        (by omega) (by omega)
        (hsl5.weaken (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => h.elim (fun h => Or.inr (by omega)) (fun h => Or.inr (by omega)))))
        (fun w hw => by simp [finInterval_zero] at hw)
        (by simp only [finInterval_zero, List.map_nil, List.sum_nil]; rw [← hA1_sp]; omega)
    have hrootG : G.root.val = 0 := by rw [hext0G.root_eq]; exact hst0.1
    have hB0 : ∀ j : Fin T1.starsB.length, False := fun j =>
      Nat.not_lt_zero j.val ((show T1.starsB.length = 0 by rw [hk]; rfl) ▸ j.isLt)
    apply T1.zeroCentered_of_children hr rfl G (Or.inl hrootG) lbls
      (fun i1 i2 heq => hinj i1 i2 heq)
      (fun i => by
        have hl := hL1_p i
        refine ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; omega, ?_⟩
        rw [hext0G.par_out (lbls i) (by omega), hext0G.root_eq]
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hst0.2.2.2.2.2.1 (lbls i) (by omega) (by omega)
        · exact hst0.2.2.2.2.2.2 (lbls i) (by omega) (by omega))
      (fun j => absurd (hB0 j) id) (fun j => absurd (hB0 j) id) (fun j => absurd (hB0 j) id)
      (fun _ j => absurd (hB0 j) id) (fun j => absurd (hB0 j) id)
      (fun _ => [])
      (fun i => (hp1 (T1.branchesA[i]) (List.getElem_mem _)).symm)
      (fun _ => by simp) (fun _ _ hx => by simp at hx)
      kids hk_len hk_nd
      (fun i x hx => let p := hk_par i x hx; ⟨p.2.2.1, p.2.2.2⟩)
      (fun _ _ hx => by simp at hx)
      (fun i j => hk_ch i j (by rw [hk_len i]; exact j.isLt))

/-- **Theorem 1C (Zero-Hole Opening Reductions for Even `m ≥ 4` with All-Even `s(w) ≥ 2`)**:
    Covers all three cases of Section 3 (5-Even Opening, 3-Vertex `{O, E, O}` Opening, and
    `m = 4, O = 0, E = 4` Triple Opening + Shell-Bounce), with arbitrary `r ≥ 0` center leaves. -/
theorem theorem1C_even_m_all_even_s (T : RootedH3Tree)
    (hk : T.starsB = [])
    (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hmi_ge2 : ∀ b ∈ T.branchesA, 2 ≤ b.stars.length)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm_ge4 : 4 ≤ T.branchesA.length)
    (hm_even : T.branchesA.length % 2 = 0)
    (hcase :
      -- Case 1: 5-Even Opening (`E ≥ 5`)
      (5 ≤ (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length ∧
        ((T.branchesA.filter (fun b => !(b.stars.length % 2 == 0))).length = 0 →
          T.branchesA.length % 4 = 0 → ∃ b ∈ T.branchesA, b.stars.length % 4 = 0)) ∨
      -- Case 2: 3-Vertex `{O, E, O}` Opening (`O ≥ 2, 1 ≤ E ≤ 4`)
      (2 ≤ (T.branchesA.filter (fun b => !(b.stars.length % 2 == 0))).length ∧
        1 ≤ (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length ∧
        (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length ≤ 4 ∧
        (T.branchesA.length = 6 →
          (T.branchesA.filter (fun b => b.stars.length % 2 == 0)).length = 4 →
          ∃ b ∈ T.branchesA, b.stars.length % 2 = 0 ∧
            (b.stars.length / 2) % 2 = ((T.branchesA.map (fun x => x.stars.length)).sum / 2) % 2)) ∨
      -- Case 3: Triple Opening + Shell-Bounce (`m = 4, O = 0, E = 4`)
      (T.branchesA.length = 4 ∧
        (∀ b ∈ T.branchesA, 2 ≤ b.stars.length ∧ b.stars.length % 2 = 0) ∧
        (∃ b ∈ T.branchesA, b.stars.length % 4 = 0))) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply lemma2_free_leaf_peeling T
  rcases hcase with ⟨hE5, hmod4⟩ | ⟨hO2, hE1, hE4, h624⟩ | ⟨hm4, hall_ev, hex4⟩
  · exact theorem1C_case1_core T.stripCenterLeaves hk rfl hp hmi_ge2 hs_ev hm_ge4 hm_even hE5 hmod4
  · exact theorem1C_case2_core T.stripCenterLeaves hk rfl hp hmi_ge2 hs_ev hm_ge4 hm_even hO2 hE1 hE4 h624
  · exact theorem1C_case3_core T.stripCenterLeaves hk rfl hp hs_ev hm4 hall_ev hex4

end GracefulDiam6
