/-
  GracefulDiam6.AttainableCalculus
  ================================
  Zero-sorry Lean 4.36.0 formalization of:
  1. Complete height-3 diameter-6 trees (`treeOfBranches`), constructive list permutations
     (`LPerm`), branch-permutation & intra-branch star-permutation invariance, and the
     parity-matching star-reordering theorem (`permMatchingParities`).
  2. Unified Stage-2 alternating-tape transfer geometry (`s2Tape`), single-step interval
     reflection (`s2StepBag`), and Superdock's strict Stage-2 `NicelyAttainable` &
     `Attainable` sequence calculus (`nil`, `append`, `append_att`, `toAttainable`).
-/

import GracefulDiam6.TransferAlgebra

namespace GracefulDiam6

/-! ## 1. Star Parities and Constructive List Permutations (`LPerm`) -/

inductive StarParity where
  | o | e
deriving DecidableEq, Repr

def parityOf (s : Nat) : StarParity :=
  if s % 2 = 1 then .o else .e

theorem parityOf_odd {s : Nat} (h : parityOf s = .o) : 1 ≤ s ∧ s % 2 = 1 := by
  unfold parityOf at h
  split at h
  · rename_i hm; exact ⟨by omega, hm⟩
  · cases h

theorem parityOf_even_pos {s : Nat} (hs : 1 ≤ s) (h : parityOf s = .e) :
    2 ≤ s ∧ s % 2 = 0 := by
  unfold parityOf at h
  split at h
  · cases h
  · rename_i hm; exact ⟨by omega, by omega⟩

theorem odd_half_decomp {s : Nat} (hs : 1 ≤ s) (ho : s % 2 = 1) :
    s = 1 + 2 * ((s - 1) / 2) := by omega

theorem even_half_decomp {s : Nat} (hs : 2 ≤ s) (he : s % 2 = 0) :
    s = 2 + 2 * ((s - 2) / 2) := by omega

/-- Constructive `Type`-valued list permutation allowing direct recursion into `Equiv`. -/
inductive LPerm {α : Type} : List α → List α → Type where
  | nil : LPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : LPerm l₁ l₂ → LPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : LPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : LPerm l₁ l₂ → LPerm l₂ l₃ → LPerm l₁ l₃

def LPerm.refl {α : Type} : (l : List α) → LPerm l l
  | [] => .nil
  | x :: xs => .cons x (LPerm.refl xs)

def LPerm.symm {α : Type} : {l₁ l₂ : List α} → LPerm l₁ l₂ → LPerm l₂ l₁
  | _, _, .nil => .nil
  | _, _, .cons x h => .cons x h.symm
  | _, _, .swap x y l => .swap y x l
  | _, _, .trans h₁ h₂ => .trans h₂.symm h₁.symm

def LPerm.appendLeft {α : Type} : (l : List α) → {r₁ r₂ : List α} → LPerm r₁ r₂ →
    LPerm (l ++ r₁) (l ++ r₂)
  | [], _, _, h => h
  | x :: xs, _, _, h => .cons x (LPerm.appendLeft xs h)

def LPerm.middleCons {α : Type} (x : α) : (l₁ l₂ : List α) →
    LPerm (l₁ ++ x :: l₂) (x :: (l₁ ++ l₂))
  | [], _ => LPerm.refl _
  | y :: ys, l₂ =>
      .trans (.cons y (LPerm.middleCons x ys l₂)) (.swap x y (ys ++ l₂))

def LPerm.append {α : Type} : {a₁ a₂ b₁ b₂ : List α} →
    LPerm a₁ a₂ → LPerm b₁ b₂ → LPerm (a₁ ++ b₁) (a₂ ++ b₂)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons x ha, hb => .cons x (LPerm.append ha hb)
  | _, _, _, _, .swap x y l, hb =>
      .trans (.swap x y (l ++ _)) (.cons x (.cons y (LPerm.appendLeft l hb)))
  | _, _, _, _, .trans ha₁ ha₂, hb =>
      .trans (LPerm.append ha₁ (LPerm.refl _)) (LPerm.append ha₂ hb)

def LPerm.appendComm {α : Type} : (l₁ l₂ : List α) → LPerm (l₁ ++ l₂) (l₂ ++ l₁)
  | [], l₂ => by simpa using LPerm.refl l₂
  | x :: xs, l₂ =>
      .trans (.cons x (LPerm.appendComm xs l₂)) (LPerm.middleCons x l₂ xs).symm

theorem LPerm.length_eq {α : Type} : {l₁ l₂ : List α} → LPerm l₁ l₂ → l₁.length = l₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length_eq
  | _, _, .swap _ _ _ => rfl
  | _, _, .trans h₁ h₂ => h₁.length_eq.trans h₂.length_eq

theorem LPerm.mem_iff {α : Type} {z : α} : {l₁ l₂ : List α} → LPerm l₁ l₂ → (z ∈ l₁ ↔ z ∈ l₂)
  | _, _, .nil => Iff.rfl
  | _, _, .cons _ h => by simp [h.mem_iff]
  | _, _, .swap _ _ _ => by simp [or_left_comm]
  | _, _, .trans h₁ h₂ => (h₁.mem_iff).trans h₂.mem_iff

theorem LPerm.sum_map_eq {α : Type} (f : α → Nat) :
    {l₁ l₂ : List α} → LPerm l₁ l₂ → (l₁.map f).sum = (l₂.map f).sum
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.sum_map_eq f]
  | _, _, .swap _ _ _ => by simp; omega
  | _, _, .trans h₁ h₂ => (h₁.sum_map_eq f).trans (h₂.sum_map_eq f)

theorem LPerm.sum_eq : {l₁ l₂ : List Nat} → LPerm l₁ l₂ → l₁.sum = l₂.sum
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.sum_eq]
  | _, _, .swap _ _ _ => by simp; omega
  | _, _, .trans h₁ h₂ => h₁.sum_eq.trans h₂.sum_eq

def LPerm.map {α β : Type} (f : α → β) : {l₁ l₂ : List α} → LPerm l₁ l₂ →
    LPerm (l₁.map f) (l₂.map f)
  | _, _, .nil => .nil
  | _, _, .cons x h => .cons (f x) (h.map f)
  | _, _, .swap x y l => .swap (f x) (f y) (l.map f)
  | _, _, .trans h₁ h₂ => .trans (h₁.map f) (h₂.map f)

def LPerm.filterPartition {α : Type} (p : α → Bool) :
    (l : List α) → LPerm l (l.filter p ++ l.filter (fun x => !p x))
  | [] => .nil
  | x :: xs =>
      match hpx : p x with
      | true => by
          simp only [List.filter, hpx, Bool.not_true, List.cons_append]
          exact .cons x (LPerm.filterPartition p xs)
      | false => by
          simp only [List.filter, hpx, Bool.not_false]
          exact .trans (.cons x (LPerm.filterPartition p xs))
            (LPerm.middleCons x (xs.filter p) (xs.filter (fun y => !p y))).symm

/-- Convert an `LPerm l₁ l₂` into an explicit index bijection `Equiv (Fin l₁.length) (Fin l₂.length)`. -/
def LPerm.toEquiv {α : Type} : {l₁ l₂ : List α} → LPerm l₁ l₂ →
    { e : Equiv (Fin l₁.length) (Fin l₂.length) // ∀ i : Fin l₁.length, l₂[e.toFun i] = l₁[i] }
  | _, _, .nil =>
      ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl },
       fun i => Fin.elim0 i⟩
  | _, _, .cons _ h =>
      let ⟨e, he⟩ := h.toEquiv
      let toF : Fin (_ + 1) → Fin (_ + 1)
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨k + 1, hk⟩ => ⟨(e.toFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
            Nat.succ_lt_succ (e.toFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩
      let invF : Fin (_ + 1) → Fin (_ + 1)
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨k + 1, hk⟩ => ⟨(e.invFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
            Nat.succ_lt_succ (e.invFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩
      ⟨{ toFun := toF
         invFun := invF
         left_inv := fun i => by
           rcases i with ⟨_ | k, hk⟩
           · rfl
           · apply Fin.ext
             dsimp [toF, invF]
             exact congrArg (· + 1) (congrArg Fin.val (e.left_inv ⟨k, Nat.lt_of_succ_lt_succ hk⟩))
         right_inv := fun j => by
           rcases j with ⟨_ | k, hk⟩
           · rfl
           · apply Fin.ext
             dsimp [toF, invF]
             exact congrArg (· + 1) (congrArg Fin.val (e.right_inv ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) },
       fun i => by
         rcases i with ⟨_ | k, hk⟩
         · rfl
         · dsimp [toF]
           exact he ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩
  | _, _, .swap _ _ l =>
      let sw : Fin (l.length + 2) → Fin (l.length + 2)
        | ⟨0, _⟩ => ⟨1, by omega⟩
        | ⟨1, _⟩ => ⟨0, by omega⟩
        | ⟨k + 2, hk⟩ => ⟨k + 2, hk⟩
      ⟨{ toFun := sw
         invFun := sw
         left_inv := fun i => by
           rcases i with ⟨_ | _ | k, hk⟩ <;> rfl
         right_inv := fun i => by
           rcases i with ⟨_ | _ | k, hk⟩ <;> rfl },
       fun i => by
         rcases i with ⟨_ | _ | k, hk⟩ <;> rfl⟩
  | _, _, .trans h₁ h₂ =>
      let ⟨e₁, he₁⟩ := h₁.toEquiv
      let ⟨e₂, he₂⟩ := h₂.toEquiv
      ⟨e₁.trans e₂, fun i => by
        dsimp [Equiv.trans]
        exact (he₂ (e₁.toFun i)).trans (he₁ i)⟩

/-- Extract an element satisfying `p x = true` to the head of a list via `LPerm`. -/
def extractFirst {α : Type} (p : α → Bool) :
    (l : List α) → (∃ x ∈ l, p x = true) →
    (pair : α × List α) × (PLift (p pair.1 = true) × LPerm l (pair.1 :: pair.2))
  | [], h => by exfalso; rcases h with ⟨_, hm, _⟩; cases hm
  | x :: xs, h =>
      if hpx : p x = true then
        ⟨(x, xs), ⟨hpx⟩, LPerm.refl _⟩
      else
        have hxs : ∃ y ∈ xs, p y = true := by
          rcases h with ⟨y, hy, hpy⟩
          cases hy with
          | head => exact absurd hpy hpx
          | tail _ hmem => exact ⟨y, hmem, hpy⟩
        let ⟨(y, ys), ⟨hpy⟩, hperm⟩ := extractFirst p xs hxs
        ⟨(y, x :: ys), ⟨hpy⟩, .trans (.cons x hperm) (.swap y x ys)⟩

def countPar (p : StarParity) : List StarParity → Nat
  | [] => 0
  | q :: qs => (if q = p then 1 else 0) + countPar p qs

theorem countPar_cons (p q : StarParity) (pw : List StarParity) :
    countPar p (q :: pw) = (if q = p then 1 else 0) + countPar p pw := rfl

theorem countPar_append (p : StarParity) (a b : List StarParity) :
    countPar p (a ++ b) = countPar p a + countPar p b := by
  induction a with
  | nil => simp [countPar]
  | cons q qs ih =>
      simp only [List.cons_append, countPar_cons, ih]
      omega

theorem countPar_perm (p : StarParity) :
    {a b : List StarParity} → LPerm a b → countPar p a = countPar p b
  | _, _, .nil => rfl
  | _, _, .cons q h => by rw [countPar_cons, countPar_cons, countPar_perm p h]
  | _, _, .swap q₁ q₂ l => by rw [countPar_cons, countPar_cons, countPar_cons, countPar_cons]; omega
  | _, _, .trans h₁ h₂ => (countPar_perm p h₁).trans (countPar_perm p h₂)

theorem countPar_total (pw : List StarParity) :
    countPar .o pw + countPar .e pw = pw.length := by
  induction pw with
  | nil => rfl
  | cons q qs ih =>
      cases q <;> simp [countPar_cons] <;> omega

theorem exists_of_countPar_pos {p : StarParity} :
    {s : List Nat} → 0 < countPar p (s.map parityOf) → ∃ x ∈ s, decide (parityOf x = p) = true
  | [], h => by simp [countPar] at h
  | x :: xs, h => by
      simp only [List.map_cons, countPar_cons] at h
      by_cases hx : parityOf x = p
      · exact ⟨x, List.mem_cons_self, decide_eq_true hx⟩
      · simp [hx] at h
        obtain ⟨y, hy, hpy⟩ := exists_of_countPar_pos h
        exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-- Any star list `s` whose `.o` and `.e` counts match `pw` permutes via `LPerm` to `s'`
    with `s'.map parityOf = pw`. -/
def permMatchingParities :
    (s : List Nat) → (pw : List StarParity) →
    countPar .o (s.map parityOf) = countPar .o pw →
    countPar .e (s.map parityOf) = countPar .e pw →
    (s' : List Nat) × (LPerm s s' × PLift (s'.map parityOf = pw))
  | s, [], ho, he =>
      have hlen : s.length = 0 := by
        have htot := countPar_total (s.map parityOf)
        simp at htot
        rw [ho, he] at htot
        simp [countPar] at htot
        exact htot.symm
      ⟨[], (by cases s with | nil => exact LPerm.nil | cons _ _ => simp at hlen), ⟨rfl⟩⟩
  | s, p :: pw_rest, ho, he =>
      have hpos : 0 < countPar p (s.map parityOf) := by
        cases p
        · rw [ho, countPar_cons]; simp; omega
        · rw [he, countPar_cons]; simp; omega
      let ⟨(x, s_rem), ⟨hx_bool⟩, hperm_x⟩ :=
        extractFirst (fun z => decide (parityOf z = p)) s (exists_of_countPar_pos hpos)
      have hpx : parityOf x = p := of_decide_eq_true hx_bool
      have hmap_perm : LPerm (s.map parityOf) (p :: s_rem.map parityOf) := by
        have hm : LPerm (s.map parityOf) ((x :: s_rem).map parityOf) := hperm_x.map parityOf
        dsimp [List.map] at hm
        rw [hpx] at hm
        exact hm
      have ho_rem : countPar .o (s_rem.map parityOf) = countPar .o pw_rest := by
        have hc := countPar_perm .o hmap_perm
        rw [ho, countPar_cons, countPar_cons] at hc
        omega
      have he_rem : countPar .e (s_rem.map parityOf) = countPar .e pw_rest := by
        have hc := countPar_perm .e hmap_perm
        rw [he, countPar_cons, countPar_cons] at hc
        omega
      let ⟨s'_rem, hperm_rem, ⟨hmap_rem⟩⟩ := permMatchingParities s_rem pw_rest ho_rem he_rem
      ⟨x :: s'_rem, .trans hperm_x (.cons x hperm_rem), ⟨by simp [hpx, hmap_rem]⟩⟩

/-! ## 2. Canonical Complete Height-3 Trees (`treeOfBranches`) & Reindexing Invariance -/

def ValidBranches (B : List (List Nat)) : Prop :=
  ∀ s ∈ B, s ≠ [] ∧ ∀ x ∈ s, 1 ≤ x

theorem ValidBranches.ofPerm {B₁ B₂ : List (List Nat)} (h : LPerm B₁ B₂) (hv : ValidBranches B₁) :
    ValidBranches B₂ :=
  fun s hs => hv s ((h.mem_iff).mpr hs)

inductive LPermStars : List (List Nat) → List (List Nat) → Type where
  | nil : LPermStars [] []
  | cons {s₁ s₂ : List Nat} {B₁ B₂ : List (List Nat)} :
      LPerm s₁ s₂ → LPermStars B₁ B₂ → LPermStars (s₁ :: B₁) (s₂ :: B₂)

theorem ValidBranches.ofPermStars {B₁ B₂ : List (List Nat)}
    (h : LPermStars B₁ B₂) (hv : ValidBranches B₁) : ValidBranches B₂ := by
  induction h with
  | nil => intro s hs; cases hs
  | @cons s₁ s₂ r₁ r₂ hs hr ih =>
      intro s hmem
      cases hmem with
      | head =>
          have h1 := hv s₁ List.mem_cons_self
          refine ⟨fun hnil => h1.1 ?_, fun x hx => h1.2 x ((hs.mem_iff).mpr hx)⟩
          have hlen := hs.length_eq
          rw [hnil] at hlen
          cases s₁ with
          | nil => rfl
          | cons _ _ => simp at hlen
      | tail _ hm => exact ih (fun t ht => hv t (List.mem_cons_of_mem _ ht)) s hm

def mkBranchesA : (B : List (List Nat)) → ValidBranches B → List BranchA
  | [], _ => []
  | s :: rest, hB =>
      ⟨0, s, (hB s List.mem_cons_self).1, (hB s List.mem_cons_self).2⟩ ::
      mkBranchesA rest (fun t ht => hB t (List.mem_cons_of_mem _ ht))

theorem mkBranchesA_length : (B : List (List Nat)) → (hB : ValidBranches B) →
    (mkBranchesA B hB).length = B.length
  | [], _ => rfl
  | _ :: rest, _ => congrArg (· + 1) (mkBranchesA_length rest _)

theorem mkBranchesA_getElem : (B : List (List Nat)) → (hB : ValidBranches B) →
    (i : Nat) → (hi : i < B.length) →
    ((mkBranchesA B hB)[i]'(by rw [mkBranchesA_length]; exact hi)).p = 0 ∧
    ((mkBranchesA B hB)[i]'(by rw [mkBranchesA_length]; exact hi)).stars = B[i]'hi
  | [], _, _, hi => by simp at hi
  | _ :: _, _, 0, _ => ⟨rfl, rfl⟩
  | _ :: rest, hB, k + 1, hi =>
      mkBranchesA_getElem rest (fun t ht => hB t (List.mem_cons_of_mem _ ht)) k
        (Nat.lt_of_succ_lt_succ hi)

theorem mkBranchesA_numEdges_map : (B : List (List Nat)) → (hB : ValidBranches B) →
    (mkBranchesA B hB).map BranchA.numEdges = B.map (fun s => 1 + s.length + s.sum)
  | [], _ => rfl
  | s :: rest, hB => by
      simp only [mkBranchesA, List.map_cons, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
      congr 1
      · omega
      · exact mkBranchesA_numEdges_map rest (fun t ht => hB t (List.mem_cons_of_mem _ ht))

def treeOfBranches (B : List (List Nat)) (hB : ValidBranches B) : RootedH3Tree where
  branchesA := mkBranchesA B hB
  starsB := []
  starsB_pos := by simp
  centerLeaves := 0

private theorem sum_branch_edges_decomp : (B : List (List Nat)) →
    (B.map (fun s => 1 + s.length + s.sum)).sum =
      B.length + (B.map List.length).sum + (B.map List.sum).sum
  | [] => rfl
  | s :: rest => by
      have ih := sum_branch_edges_decomp rest
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem treeOfBranches_numEdges (B : List (List Nat)) (hB : ValidBranches B) :
    (treeOfBranches B hB).numEdges =
      B.length + (B.map List.length).sum + (B.map List.sum).sum := by
  unfold treeOfBranches RootedH3Tree.numEdges
  simp only [List.map_nil, List.sum_nil, Nat.zero_add]
  rw [mkBranchesA_numEdges_map]
  exact sum_branch_edges_decomp B

theorem validBranches_of_complete (A : List BranchA) :
    ValidBranches (A.map BranchA.stars) := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
  exact ⟨b.stars_ne, b.stars_pos⟩

theorem mkBranchesA_eq_self : (A : List BranchA) → (hp : ∀ b ∈ A, b.p = 0) →
    mkBranchesA (A.map BranchA.stars) (validBranches_of_complete A) = A
  | [], _ => rfl
  | b :: bs, hp => by
      have hb0 : b.p = 0 := hp b List.mem_cons_self
      have hhead : (⟨0, b.stars, b.stars_ne, b.stars_pos⟩ : BranchA) = b := by
        cases b; simp at hb0; subst hb0; rfl
      simp only [List.map_cons, mkBranchesA, hhead]
      congr 1
      exact mkBranchesA_eq_self bs (fun c hc => hp c (List.mem_cons_of_mem _ hc))

theorem strip_eq_treeOfBranches (T : RootedH3Tree)
    (hk : T.starsB = []) (hp : ∀ b ∈ T.branchesA, b.p = 0) :
    T.stripCenterLeaves =
      treeOfBranches (T.branchesA.map BranchA.stars) (validBranches_of_complete T.branchesA) := by
  unfold RootedH3Tree.stripCenterLeaves treeOfBranches
  simp [hk, mkBranchesA_eq_self T.branchesA hp]

/-- Branch permutation invariance for `treeOfBranches`. -/
theorem treeOfBranches_zeroCentered_of_perm {B₁ B₂ : List (List Nat)}
    (hB₁ : ValidBranches B₁) (hB₂ : ValidBranches B₂)
    (hperm : LPerm B₁ B₂)
    (h₂ : HasZeroCenteredGraceful (treeOfBranches B₂ hB₂).numEdges (treeOfBranches B₂ hB₂).toGraph .center) :
    HasZeroCenteredGraceful (treeOfBranches B₁ hB₁).numEdges (treeOfBranches B₁ hB₁).toGraph .center := by
  have hne : (treeOfBranches B₁ hB₁).numEdges = (treeOfBranches B₂ hB₂).numEdges := by
    rw [treeOfBranches_numEdges, treeOfBranches_numEdges,
        hperm.length_eq, hperm.sum_map_eq List.length, hperm.sum_map_eq List.sum]
  let ⟨e0, he0⟩ := hperm.toEquiv
  have hlen1 : (treeOfBranches B₁ hB₁).branchesA.length = B₁.length := mkBranchesA_length B₁ hB₁
  have hlen2 : (treeOfBranches B₂ hB₂).branchesA.length = B₂.length := mkBranchesA_length B₂ hB₂
  let eA : Equiv (Fin (treeOfBranches B₁ hB₁).branchesA.length)
                 (Fin (treeOfBranches B₂ hB₂).branchesA.length) :=
    { toFun := fun i => ⟨(e0.toFun ⟨i.val, hlen1 ▸ i.isLt⟩).val,
        hlen2.symm ▸ (e0.toFun ⟨i.val, hlen1 ▸ i.isLt⟩).isLt⟩
      invFun := fun j => ⟨(e0.invFun ⟨j.val, hlen2 ▸ j.isLt⟩).val,
        hlen1.symm ▸ (e0.invFun ⟨j.val, hlen2 ▸ j.isLt⟩).isLt⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        exact congrArg Fin.val (e0.left_inv ⟨i.val, hlen1 ▸ i.isLt⟩)
      right_inv := fun j => by
        apply Fin.ext; dsimp
        exact congrArg Fin.val (e0.right_inv ⟨j.val, hlen2 ▸ j.isLt⟩) }
  have hA : ∀ i : Fin (treeOfBranches B₁ hB₁).branchesA.length,
      (treeOfBranches B₂ hB₂).branchesA[eA.toFun i] = (treeOfBranches B₁ hB₁).branchesA[i] := by
    intro i
    have hi1 : i.val < B₁.length := hlen1 ▸ i.isLt
    have hj2 : (e0.toFun ⟨i.val, hi1⟩).val < B₂.length := (e0.toFun ⟨i.val, hi1⟩).isLt
    have g1 := mkBranchesA_getElem B₁ hB₁ i.val hi1
    have g2 := mkBranchesA_getElem B₂ hB₂ (e0.toFun ⟨i.val, hi1⟩).val hj2
    have hstars : B₂[(e0.toFun ⟨i.val, hi1⟩).val]'hj2 = B₁[i.val]'hi1 := he0 ⟨i.val, hi1⟩
    change (mkBranchesA B₂ hB₂)[(e0.toFun ⟨i.val, hi1⟩).val]'(hlen2.symm ▸ hj2) =
           (mkBranchesA B₁ hB₁)[i.val]'i.isLt
    generalize (mkBranchesA B₂ hB₂)[(e0.toFun ⟨i.val, hi1⟩).val]'(hlen2.symm ▸ hj2) = b2 at g2 ⊢
    generalize (mkBranchesA B₁ hB₁)[i.val]'i.isLt = b1 at g1 ⊢
    cases b1; cases b2
    dsimp at g1 g2
    rcases g1 with ⟨rfl, rfl⟩
    rcases g2 with ⟨rfl, hst2⟩
    have heq_s := hst2.trans hstars
    subst heq_s; rfl
  let ⟨iso, hc⟩ := RootedH3Tree.isoOfReindexA (treeOfBranches B₁ hB₁) (treeOfBranches B₂ hB₂) eA hA rfl rfl
  rw [hne]
  exact iso.preserves_zeroCentered hc h₂

private def lpermStarsGet :
    {B₁ B₂ : List (List Nat)} → LPermStars B₁ B₂ → (i : Nat) → (hi : i < B₁.length) →
    (hi₂ : i < B₂.length) → LPerm (B₁[i]'hi) (B₂[i]'hi₂)
  | _, _, .nil, _, hi, _ => by simp at hi
  | _, _, .cons hs _, 0, _, _ => hs
  | _, _, .cons _ hr, k + 1, hi, hi₂ =>
      lpermStarsGet hr k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi₂)

theorem LPermStars.length_eq : {B₁ B₂ : List (List Nat)} → LPermStars B₁ B₂ → B₁.length = B₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ hr => congrArg (· + 1) hr.length_eq

private theorem lpermStars_sums_eq :
    {B₁ B₂ : List (List Nat)} → LPermStars B₁ B₂ →
    (B₁.map List.length).sum = (B₂.map List.length).sum ∧
    (B₁.map List.sum).sum = (B₂.map List.sum).sum
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons hs hr => by
      have ih := lpermStars_sums_eq hr
      simp [hs.length_eq, hs.sum_eq, ih.1, ih.2]

theorem LPermStars.numEdges_eq {B₁ B₂ : List (List Nat)}
    (h₁ : ValidBranches B₁) (h₂ : ValidBranches B₂) (hp : LPermStars B₁ B₂) :
    (treeOfBranches B₁ h₁).numEdges = (treeOfBranches B₂ h₂).numEdges := by
  rw [treeOfBranches_numEdges, treeOfBranches_numEdges]
  have hs := lpermStars_sums_eq hp
  rw [hp.length_eq, hs.1, hs.2]

private theorem list_getElem_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (k : Nat)
    (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) : l₁[k]'hk₁ = l₂[k]'hk₂ := by
  subst h; rfl

/-- Intra-branch star permutation invariance for `treeOfBranches`. -/
theorem treeOfBranches_zeroCentered_of_permStars {B₁ B₂ : List (List Nat)}
    (hB₁ : ValidBranches B₁) (hB₂ : ValidBranches B₂)
    (hperm : LPermStars B₁ B₂)
    (h₂ : HasZeroCenteredGraceful (treeOfBranches B₂ hB₂).numEdges (treeOfBranches B₂ hB₂).toGraph .center) :
    HasZeroCenteredGraceful (treeOfBranches B₁ hB₁).numEdges (treeOfBranches B₁ hB₁).toGraph .center := by
  have hne : (treeOfBranches B₁ hB₁).numEdges = (treeOfBranches B₂ hB₂).numEdges :=
    hperm.numEdges_eq hB₁ hB₂
  have hlen1 : (treeOfBranches B₁ hB₁).branchesA.length = B₁.length := mkBranchesA_length B₁ hB₁
  have hlen2 : (treeOfBranches B₂ hB₂).branchesA.length = B₂.length := mkBranchesA_length B₂ hB₂
  have hlenA : (treeOfBranches B₁ hB₁).branchesA.length = (treeOfBranches B₂ hB₂).branchesA.length := by
    rw [hlen1, hlen2]; exact hperm.length_eq
  have hp0 : ∀ i : Fin (treeOfBranches B₁ hB₁).branchesA.length,
      ((treeOfBranches B₂ hB₂).branchesA[i.val]'(hlenA ▸ i.isLt)).p =
      ((treeOfBranches B₁ hB₁).branchesA[i]).p := fun i =>
    let hi1 : i.val < B₁.length := hlen1 ▸ i.isLt
    let hi2 : i.val < B₂.length := hlen2 ▸ (hlenA ▸ i.isLt)
    ((mkBranchesA_getElem B₂ hB₂ i.val hi2).1).trans ((mkBranchesA_getElem B₁ hB₁ i.val hi1).1).symm
  let eS : ∀ i : Fin (treeOfBranches B₁ hB₁).branchesA.length,
      Equiv (Fin ((treeOfBranches B₁ hB₁).branchesA[i]).stars.length)
            (Fin ((treeOfBranches B₂ hB₂).branchesA[i.val]'(hlenA ▸ i.isLt)).stars.length) := fun i =>
    let hi1 : i.val < B₁.length := hlen1 ▸ i.isLt
    let hi2 : i.val < B₂.length := hlen2 ▸ (hlenA ▸ i.isLt)
    let lp := lpermStarsGet hperm i.val hi1 hi2
    let ⟨e0, _⟩ := lp.toEquiv
    have hs1 : ((treeOfBranches B₁ hB₁).branchesA[i]).stars = B₁[i.val]'hi1 :=
      (mkBranchesA_getElem B₁ hB₁ i.val hi1).2
    have hs2 : ((treeOfBranches B₂ hB₂).branchesA[i.val]'(hlenA ▸ i.isLt)).stars = B₂[i.val]'hi2 :=
      (mkBranchesA_getElem B₂ hB₂ i.val hi2).2
    { toFun := fun j => ⟨(e0.toFun ⟨j.val, by rw [← hs1]; exact j.isLt⟩).val, by
        rw [hs2]; exact (e0.toFun _).isLt⟩
      invFun := fun j => ⟨(e0.invFun ⟨j.val, by rw [← hs2]; exact j.isLt⟩).val, by
        rw [hs1]; exact (e0.invFun _).isLt⟩
      left_inv := fun j => by
        apply Fin.ext; dsimp
        exact congrArg Fin.val (e0.left_inv ⟨j.val, by rw [← hs1]; exact j.isLt⟩)
      right_inv := fun j => by
        apply Fin.ext; dsimp
        exact congrArg Fin.val (e0.right_inv ⟨j.val, by rw [← hs2]; exact j.isLt⟩) }
  have hS : ∀ (i : Fin (treeOfBranches B₁ hB₁).branchesA.length)
      (j : Fin ((treeOfBranches B₁ hB₁).branchesA[i]).stars.length),
      ((treeOfBranches B₂ hB₂).branchesA[i.val]'(hlenA ▸ i.isLt)).stars[(eS i).toFun j] =
      ((treeOfBranches B₁ hB₁).branchesA[i]).stars[j] := by
    intro i j
    have hi1 : i.val < B₁.length := hlen1 ▸ i.isLt
    have hi2 : i.val < B₂.length := hlen2 ▸ (hlenA ▸ i.isLt)
    have hs1 : ((treeOfBranches B₁ hB₁).branchesA[i]).stars = B₁[i.val]'hi1 :=
      (mkBranchesA_getElem B₁ hB₁ i.val hi1).2
    have hs2 : ((treeOfBranches B₂ hB₂).branchesA[i.val]'(hlenA ▸ i.isLt)).stars = B₂[i.val]'hi2 :=
      (mkBranchesA_getElem B₂ hB₂ i.val hi2).2
    have he0 := ((lpermStarsGet hperm i.val hi1 hi2).toEquiv).2 ⟨j.val, by rw [← hs1]; exact j.isLt⟩
    have hget1 : ((treeOfBranches B₁ hB₁).branchesA[i]).stars[j] =
        (B₁[i.val]'hi1)[j.val]'(by rw [← hs1]; exact j.isLt) :=
      list_getElem_of_eq hs1 j.val j.isLt _
    have hget2 : ((treeOfBranches B₂ hB₂).branchesA[i.val]'(hlenA ▸ i.isLt)).stars[(eS i).toFun j] =
        (B₂[i.val]'hi2)[((eS i).toFun j).val]'(by rw [← hs2]; exact ((eS i).toFun j).isLt) :=
      list_getElem_of_eq hs2 ((eS i).toFun j).val ((eS i).toFun j).isLt _
    rw [hget2, hget1]
    exact he0
  let ⟨iso, hc⟩ := RootedH3Tree.isoOfReindexBranchStars (treeOfBranches B₁ hB₁) (treeOfBranches B₂ hB₂)
    hlenA hp0 eS hS rfl rfl
  rw [hne]
  exact iso.preserves_zeroCentered hc h₂

/-! ## 3. Stage-1 and Stage-2 Alternating Tape Coordinates & `s2StepBag` -/

def l1Tape (n i : Nat) : Nat :=
  if i % 2 = 0 then i / 2 else n - i / 2

def s2Tape (m n j : Nat) : Nat :=
  if j % 2 = 1 then m + 1 + j / 2 else n - m - j / 2

theorem l1Tape_adj_sum (n i : Nat) (hi : i / 2 ≤ n) :
    l1Tape n i + l1Tape n (i + 1) = n + (i % 2) := by
  unfold l1Tape
  by_cases he : i % 2 = 0
  · have ho : (i + 1) % 2 ≠ 0 := by omega
    have hdiv : (i + 1) / 2 = i / 2 := by omega
    simp [he, ho, hdiv]; omega
  · have ho : i % 2 = 1 := by omega
    have he2 : (i + 1) % 2 = 0 := by omega
    have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
    simp [ho, he2, hdiv]; omega

theorem s2Tape_adj_sum (m n j : Nat) (hj : m + 1 + j / 2 ≤ n) :
    s2Tape m n j + s2Tape m n (j + 1) = n + 1 - (j % 2) := by
  unfold s2Tape
  by_cases ho : j % 2 = 1
  · have he : (j + 1) % 2 ≠ 1 := by omega
    have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
    simp [ho, he, hdiv]; omega
  · have he : j % 2 = 0 := by omega
    have ho2 : (j + 1) % 2 = 1 := by omega
    have hdiv : (j + 1) / 2 = j / 2 := by omega
    simp [he, ho2, hdiv]; omega

theorem s2Tape_out_of_leafPool (m n Q j : Nat)
    (hj : j ≤ 2 * Q + 1) (hn : 2 * m + 2 * Q + 3 ≤ n) :
    s2Tape m n j < m + 2 + Q ∨ n - m - 1 - Q < s2Tape m n j := by
  unfold s2Tape
  by_cases ho : j % 2 = 1
  · left; simp [ho]; omega
  · right; simp [ho]; omega

theorem s2Tape_lt_succ (m n Q j : Nat)
    (hj : j ≤ 2 * Q + 1) (hn : 2 * m + 2 * Q + 3 ≤ n) :
    s2Tape m n j < n + 1 := by
  unfold s2Tape
  split <;> omega

theorem s2Tape_pos (m n Q j : Nat)
    (hj : j ≤ 2 * Q + 1) (hn : 2 * m + 2 * Q + 3 ≤ n) :
    0 < s2Tape m n j := by
  unfold s2Tape
  split <;> omega

theorem s2Tape_inj (m n Q i j : Nat)
    (hi : 1 ≤ i ∧ i ≤ 2 * Q + 1) (hj : 1 ≤ j ∧ j ≤ 2 * Q + 1)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (heq : s2Tape m n i = s2Tape m n j) : i = j := by
  unfold s2Tape at heq
  by_cases hoi : i % 2 = 1 <;> by_cases hoj : j % 2 = 1
  · simp [hoi, hoj] at heq; omega
  · simp [hoi, hoj] at heq; omega
  · simp [hoi, hoj] at heq; omega
  · simp [hoi, hoj] at heq; omega

theorem s2Tape_same_parity_diff (m n a b : Nat)
    (hpar : a % 2 = b % 2) (ha : m + a / 2 ≤ n) (hb : m + b / 2 ≤ n) :
    (s2Tape m n a ≤ s2Tape m n b ∧ s2Tape m n b - s2Tape m n a = natDist a b / 2) ∨
    (s2Tape m n b ≤ s2Tape m n a ∧ s2Tape m n a - s2Tape m n b = natDist a b / 2) := by
  unfold s2Tape natDist
  by_cases ho : a % 2 = 1
  · have hbo : b % 2 = 1 := by omega
    simp only [ho, hbo, ite_true]
    by_cases hle : a ≤ b
    · left; split <;> omega
    · right; split <;> omega
  · have hbe : b % 2 ≠ 1 := by omega
    simp only [ho, hbe, ite_false]
    by_cases hle : a ≤ b
    · right; split <;> omega
    · left; split <;> omega

def finSlice (n start len : Nat) (h : start + len ≤ n + 1) : List (Fin (n + 1)) :=
  (List.finRange len).map fun i => ⟨start + i.val, by have := i.isLt; omega⟩

theorem finSlice_length (n start len : Nat) (h : start + len ≤ n + 1) :
    (finSlice n start len h).length = len := by simp [finSlice]

theorem finSlice_nodup (n start len : Nat) (h : start + len ≤ n + 1) :
    (finSlice n start len h).Nodup := by
  apply list_nodup_map_of_inj
  · intro a b hab; have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
  · exact List.nodup_finRange len

theorem mem_finSlice {n start len : Nat} (h : start + len ≤ n + 1) (x : Fin (n + 1)) :
    x ∈ finSlice n start len h ↔ start ≤ x.val ∧ x.val < start + len := by
  simp only [finSlice, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨by dsimp; omega, by have := i.isLt; dsimp; omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x.val - start, by omega⟩, Fin.ext (by dsimp; omega)⟩

/-- **Single-Step Stage-2 Bag Transition (`s2StepBag`)** -/
theorem s2StepBag {m n Q : Nat} (st : BagState n) (a u b extra : Nat)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (ha : a ≤ 2 * Q + 1) (hu : 1 ≤ u ∧ u ≤ 2 * Q + 1) (hb : 1 ≤ b ∧ b ≤ 2 * Q + 1)
    (hau : a % 2 ≠ u % 2) (hbu : b % 2 ≠ u % 2)
    (hcur : st.cur.val = s2Tape m n u)
    (hsum : st.L + st.R = s2Tape m n a + s2Tape m n u)
    (hlo : m + 2 + Q ≤ st.L) (hhi : st.R ≤ n - m - 1 - Q)
    (_hd_pos : 1 ≤ natDist a b / 2 + 2 * extra)
    (hd_lt : natDist a b / 2 + 2 * extra < st.R - st.L + 1) :
    let d := natDist a b / 2 + 2 * extra
    ∃ (st' : BagState n) (kids : List (Fin (n + 1))),
      st'.tree.root = st.tree.root ∧
      st.L ≤ st'.L ∧ st'.R ≤ st.R ∧
      st'.R - st'.L + 1 = (st.R - st.L + 1) - d ∧
      st'.cur.val = s2Tape m n b ∧
      st'.L + st'.R = s2Tape m n u + s2Tape m n b ∧
      (∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → st'.tree.par x = st.tree.par x) ∧
      kids.length = d ∧ kids.Nodup ∧
      (∀ x ∈ kids, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = st.cur) := by
  intro d
  have hLR := st.hLR; have hRn := st.hRn
  have hab : a % 2 = b % 2 := by omega
  let vFin : Fin (n + 1) := ⟨s2Tape m n b, s2Tape_lt_succ m n Q b hb.2 hn⟩
  have hv_pool := s2Tape_out_of_leafPool m n Q b hb.2 hn
  rcases s2Tape_same_parity_diff m n a b hab (by omega) (by omega) with ⟨hle, hdiff⟩ | ⟨hle, hdiff⟩
  · let p := natDist a b / 2 + extra
    let q := extra
    let L' := st.L + p
    let R' := st.R - q
    have hLL' : st.L ≤ L' := by dsimp [L']; omega
    have hL'R' : L' ≤ R' := by dsimp [L', R', p, q, d] at *; omega
    have hR'R : R' ≤ st.R := by dsimp [R']; omega
    have hsum' : L' + R' = st.cur.val + vFin.val := by
      dsimp [L', R', p, q, vFin]; rw [hcur]; omega
    have hv_out : vFin.val < L' ∨ R' < vFin.val :=
      hv_pool.elim (fun h => Or.inl (by dsimp [vFin, L']; omega))
                   (fun h => Or.inr (by dsimp [vFin, R']; omega))
    let st' := st.stepRaw vFin L' R' hLL' hL'R' hR'R hsum' hv_out
    let kids := finSlice n st.L p (by omega) ++ finSlice n (R' + 1) q (by dsimp [R']; omega)
    refine ⟨st', kids, rfl, hLL', hR'R, by dsimp [st', BagState.stepRaw, L', R', p, q, d]; omega,
      rfl, by dsimp [st', BagState.stepRaw]; rw [← hcur]; exact hsum',
      fun x hx => st.stepRaw_par_outside vFin L' R' hLL' hL'R' hR'R hsum' hv_out x
        (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
      by simp [kids, finSlice_length, p, q, d]; omega,
      ?_, ?_⟩
    · dsimp [kids]; rw [List.nodup_append]
      refine ⟨finSlice_nodup _ _ _ _, finSlice_nodup _ _ _ _, fun x hx y hy hxy => ?_⟩
      rw [mem_finSlice] at hx hy; subst hxy; omega
    · intro x hx
      simp only [kids, List.mem_append, mem_finSlice] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨h1, by omega, Or.inl h2, ?_,
          st.stepRaw_par_kept_left vFin L' R' hLL' hL'R' hR'R hsum' hv_out x h1 h2⟩
        exact (st.hbag_leaf x h1 (by omega)).1
      · refine ⟨by omega, by dsimp [R'] at h2; omega, Or.inr (by dsimp [st', BagState.stepRaw]; omega), ?_,
          st.stepRaw_par_kept_right vFin L' R' hLL' hL'R' hR'R hsum' hv_out x (by omega) (by dsimp [R'] at h2; omega)⟩
        exact (st.hbag_leaf x (by omega) (by dsimp [R'] at h2; omega)).1
  · let p := extra
    let q := natDist a b / 2 + extra
    let L' := st.L + p
    let R' := st.R - q
    have hLL' : st.L ≤ L' := by dsimp [L']; omega
    have hL'R' : L' ≤ R' := by dsimp [L', R', p, q, d] at *; omega
    have hR'R : R' ≤ st.R := by dsimp [R']; omega
    have hsum' : L' + R' = st.cur.val + vFin.val := by
      dsimp [L', R', p, q, vFin]; rw [hcur]; omega
    have hv_out : vFin.val < L' ∨ R' < vFin.val :=
      hv_pool.elim (fun h => Or.inl (by dsimp [vFin, L']; omega))
                   (fun h => Or.inr (by dsimp [vFin, R']; omega))
    let st' := st.stepRaw vFin L' R' hLL' hL'R' hR'R hsum' hv_out
    let kids := finSlice n st.L p (by omega) ++ finSlice n (R' + 1) q (by dsimp [R']; omega)
    refine ⟨st', kids, rfl, hLL', hR'R, by dsimp [st', BagState.stepRaw, L', R', p, q, d]; omega,
      rfl, by dsimp [st', BagState.stepRaw]; rw [← hcur]; exact hsum',
      fun x hx => st.stepRaw_par_outside vFin L' R' hLL' hL'R' hR'R hsum' hv_out x
        (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
      by simp [kids, finSlice_length, p, q, d]; omega,
      ?_, ?_⟩
    · dsimp [kids]; rw [List.nodup_append]
      refine ⟨finSlice_nodup _ _ _ _, finSlice_nodup _ _ _ _, fun x hx y hy hxy => ?_⟩
      rw [mem_finSlice] at hx hy; subst hxy; omega
    · intro x hx
      simp only [kids, List.mem_append, mem_finSlice] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨h1, by omega, Or.inl h2, ?_,
          st.stepRaw_par_kept_left vFin L' R' hLL' hL'R' hR'R hsum' hv_out x h1 h2⟩
        exact (st.hbag_leaf x h1 (by omega)).1
      · refine ⟨by omega, by dsimp [R'] at h2; omega, Or.inr (by dsimp [st', BagState.stepRaw]; omega), ?_,
          st.stepRaw_par_kept_right vFin L' R' hLL' hL'R' hR'R hsum' hv_out x (by omega) (by dsimp [R'] at h2; omega)⟩
        exact (st.hbag_leaf x (by omega) (by dsimp [R'] at h2; omega)).1

/-! ## 4. Superdock's Strict `NicelyAttainable` and `Attainable` Sequence Calculus -/

def MatchesParities (ds : List Nat) (w : List StarParity) : Prop :=
  ds.length = w.length ∧ (∀ x ∈ ds, 1 ≤ x) ∧ ds.map parityOf = w

theorem MatchesParities.nil : MatchesParities [] [] :=
  ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩

theorem MatchesParities.split {ds : List Nat} {w₁ w₂ : List StarParity}
    (h : MatchesParities ds (w₁ ++ w₂)) :
    MatchesParities (ds.take w₁.length) w₁ ∧ MatchesParities (ds.drop w₁.length) w₂ ∧
    ds = ds.take w₁.length ++ ds.drop w₁.length := by
  rcases h with ⟨hlen, hpos, hmap⟩
  have hlen_app : ds.length = w₁.length + w₂.length := by simpa using hlen
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, (List.take_append_drop w₁.length ds).symm⟩
  · rw [List.length_take]; omega
  · intro x hx; exact hpos x (List.mem_of_mem_take hx)
  · have hm := congrArg (List.take w₁.length) hmap
    rw [← List.map_take] at hm
    simpa using hm
  · rw [List.length_drop]; omega
  · intro x hx; exact hpos x (List.mem_of_mem_drop hx)
  · have hm := congrArg (List.drop w₁.length) hmap
    rw [← List.map_drop] at hm
    simpa using hm

def SlotChildrenIn {n : Nat} (G : GracefulParentTree n) (m off L0 R0 : Nat)
    (Out : Nat → Prop) (ds : List Nat) : Prop :=
  ∀ (j : Nat) (hj : j < ds.length),
    ∃ kids : List (Fin (n + 1)),
      kids.length = ds[j]'hj ∧ kids.Nodup ∧
      ∀ x ∈ kids, L0 ≤ x.val ∧ x.val ≤ R0 ∧ Out x.val ∧
        x ≠ G.root ∧ (G.par x).val = s2Tape m n (off + 1 + j)

def NicelyAttainable (w : List StarParity) : Prop :=
  ∀ {m n Q off : Nat} (st : BagState n) (ds : List Nat),
    2 * m + 2 * Q + 3 ≤ n →
    off + w.length + 1 ≤ 2 * Q + 1 →
    MatchesParities ds w →
    st.cur.val = s2Tape m n (off + 1) →
    st.L + st.R = s2Tape m n off + s2Tape m n (off + 1) →
    m + 2 + Q ≤ st.L → st.R ≤ n - m - 1 - Q →
    ds.sum < st.R - st.L + 1 →
    ∃ st' : BagState n,
      st'.tree.root = st.tree.root ∧
      st.L ≤ st'.L ∧ st'.R ≤ st.R ∧
      st'.R - st'.L + 1 = (st.R - st.L + 1) - ds.sum ∧
      st'.cur.val = s2Tape m n (off + w.length + 1) ∧
      st'.L + st'.R = s2Tape m n (off + w.length) + s2Tape m n (off + w.length + 1) ∧
      (∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → st'.tree.par x = st.tree.par x) ∧
      SlotChildrenIn st'.tree m off st.L st.R (fun v => v < st'.L ∨ st'.R < v) ds

def Attainable (w : List StarParity) : Prop :=
  w ≠ [] ∧
  ∀ {m n Q off : Nat} (st : BagState n) (ds : List Nat),
    2 * m + 2 * Q + 3 ≤ n →
    off + w.length ≤ 2 * Q + 1 →
    MatchesParities ds w →
    st.cur.val = s2Tape m n (off + 1) →
    st.L + st.R = s2Tape m n off + s2Tape m n (off + 1) →
    m + 2 + Q ≤ st.L → st.R ≤ n - m - 1 - Q →
    ds.sum = st.R - st.L + 1 →
    ∃ G : GracefulParentTree n,
      G.root = st.tree.root ∧
      (∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → G.par x = st.tree.par x) ∧
      SlotChildrenIn G m off st.L st.R (fun _ => True) ds

theorem NicelyAttainable.nil : NicelyAttainable [] := by
  intro m n Q off st ds _ _ hmp hcur hsum _ _ _
  have hnil : ds = [] := by cases ds with | nil => rfl | cons _ _ => simp [MatchesParities] at hmp
  subst hnil
  exact ⟨st, rfl, Nat.le_refl _, Nat.le_refl _, by simp, by simpa using hcur, by simpa using hsum,
    fun _ _ => rfl, fun j hj => by simp at hj⟩

private theorem getElem_take_eq {α : Type} : (l : List α) → (n j : Nat) →
    (h1 : j < (l.take n).length) → (h2 : j < l.length) → (l.take n)[j]'h1 = l[j]'h2
  | [], _, _, h1, _ => by simp at h1
  | _ :: _, 0, _, h1, _ => by simp at h1
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, k + 1, j + 1, h1, h2 =>
      getElem_take_eq xs k j
        (Nat.lt_of_succ_lt_succ (by simpa [List.take_succ_cons] using h1))
        (Nat.lt_of_succ_lt_succ h2)

private theorem getElem_drop_eq {α : Type} : (l : List α) → (n j : Nat) →
    (h1 : j < (l.drop n).length) → (h2 : n + j < l.length) → (l.drop n)[j]'h1 = l[n + j]'h2
  | l, 0, j, _, _ => by congr 1; omega
  | [], _ + 1, _, h1, _ => by simp at h1
  | x :: xs, k + 1, j, h1, h2 => by
      have ih := getElem_drop_eq xs k j (by simpa using h1) (by simp at h2; omega)
      have h2' : (k + j) + 1 < (x :: xs).length := by simp at h2 ⊢; omega
      have heq : (x :: xs)[k + 1 + j]'h2 = (x :: xs)[(k + j) + 1]'h2' := by
        congr 1; omega
      rw [heq]; exact ih

theorem NicelyAttainable.append {w₁ w₂ : List StarParity}
    (h₁ : NicelyAttainable w₁) (h₂ : NicelyAttainable w₂) :
    NicelyAttainable (w₁ ++ w₂) := by
  intro m n Q off st ds hn hbound hmp hcur hsum hlo hhi hlt
  have ⟨hmp1, hmp2, hds_eq⟩ := hmp.split
  have hsum_ds : ds.sum = (ds.take w₁.length).sum + (ds.drop w₁.length).sum := by
    conv => lhs; rw [hds_eq]
    exact List.sum_append
  have hLR := st.hLR
  obtain ⟨st₁, hrt₁, hL₁, hR₁, hsz₁, hcur₁, hsum₁, hpar₁, hslot₁⟩ :=
    h₁ st (ds.take w₁.length) hn (by simp at hbound; omega) hmp1 hcur hsum hlo hhi (by omega)
  have hLR₁ := st₁.hLR
  obtain ⟨st₂, hrt₂, hL₂, hR₂, hsz₂, hcur₂, hsum₂, hpar₂, hslot₂⟩ :=
    h₂ (off := off + w₁.length) st₁ (ds.drop w₁.length) hn
      (by simp at hbound; omega) hmp2
      (by simpa [Nat.add_assoc] using hcur₁)
      (by simpa [Nat.add_assoc] using hsum₁)
      (by omega) (by omega) (by omega)
  refine ⟨st₂, hrt₂.trans hrt₁, Nat.le_trans hL₁ hL₂, Nat.le_trans hR₂ hR₁,
    by omega, by simpa [List.length_append, Nat.add_assoc] using hcur₂,
    by simpa [List.length_append, Nat.add_assoc] using hsum₂,
    fun x hx => (hpar₂ x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))).trans (hpar₁ x hx),
    ?_⟩
  intro j hj
  by_cases hj1 : j < w₁.length
  · have hjt : j < (ds.take w₁.length).length := by rw [hmp1.1]; exact hj1
    obtain ⟨kids, hklen, hknd, hk⟩ := hslot₁ j hjt
    refine ⟨kids, ?_, hknd, fun x hx => ?_⟩
    · rw [hklen]; exact getElem_take_eq ds w₁.length j hjt hj
    · obtain ⟨hx1, hx2, hxout1, hxr, hxp⟩ := hk x hx
      refine ⟨hx1, hx2,
        hxout1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)),
        by rw [hrt₂]; exact hxr, ?_⟩
      rw [hpar₂ x hxout1]; exact hxp
  · let j2 := j - w₁.length
    have hj2 : j2 < (ds.drop w₁.length).length := by
      have hlen := hmp.1; simp only [List.length_append] at hlen
      rw [hmp2.1]; dsimp [j2]; omega
    obtain ⟨kids, hklen, hknd, hk⟩ := hslot₂ j2 hj2
    refine ⟨kids, ?_, hknd, fun x hx => ?_⟩
    · rw [hklen]
      have hadd : w₁.length + j2 = j := by dsimp [j2]; omega
      have hdrop := getElem_drop_eq ds w₁.length j2 hj2 (by omega)
      rw [hdrop]; congr 1
    · obtain ⟨hx1, hx2, hxout2, hxr, hxp⟩ := hk x hx
      have hidx : off + w₁.length + 1 + j2 = off + 1 + j := by dsimp [j2]; omega
      rw [hidx] at hxp
      exact ⟨by omega, by omega, hxout2, hxr, hxp⟩

theorem NicelyAttainable.append_att {w₁ w₂ : List StarParity}
    (h₁ : NicelyAttainable w₁) (h₂ : Attainable w₂) :
    Attainable (w₁ ++ w₂) := by
  refine ⟨by intro h; exact h₂.1 (List.append_eq_nil_iff.mp h).2, ?_⟩
  intro m n Q off st ds hn hbound hmp hcur hsum hlo hhi heq_sum
  have ⟨hmp1, hmp2, hds_eq⟩ := hmp.split
  have hsum_ds : ds.sum = (ds.take w₁.length).sum + (ds.drop w₁.length).sum := by
    conv => lhs; rw [hds_eq]
    exact List.sum_append
  have hw2_pos : 0 < (ds.drop w₁.length).sum := by
    cases hdrop : ds.drop w₁.length with
    | nil =>
        have : w₂.length = 0 := by have := hmp2.1; rw [hdrop] at this; simpa using this.symm
        exact absurd (List.eq_nil_of_length_eq_zero this) h₂.1
    | cons d rest =>
        have hd1 : 1 ≤ d := hmp2.2.1 d (by rw [hdrop]; exact List.mem_cons_self)
        simp only [List.sum_cons]; omega
  obtain ⟨st₁, hrt₁, hL₁, hR₁, hsz₁, hcur₁, hsum₁, hpar₁, hslot₁⟩ :=
    h₁ st (ds.take w₁.length) hn (by
      have hw2_len : 1 ≤ w₂.length := List.length_pos_iff.mpr h₂.1
      simp at hbound; omega) hmp1 hcur hsum hlo hhi (by omega)
  obtain ⟨G, hrtG, hparG, hslot₂⟩ :=
    h₂.2 (off := off + w₁.length) st₁ (ds.drop w₁.length) hn
      (by simp at hbound; omega) hmp2
      (by simpa [Nat.add_assoc] using hcur₁)
      (by simpa [Nat.add_assoc] using hsum₁)
      (by omega) (by omega) (by omega)
  refine ⟨G, hrtG.trans hrt₁,
    fun x hx => (hparG x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))).trans (hpar₁ x hx),
    ?_⟩
  intro j hj
  by_cases hj1 : j < w₁.length
  · have hjt : j < (ds.take w₁.length).length := by rw [hmp1.1]; exact hj1
    obtain ⟨kids, hklen, hknd, hk⟩ := hslot₁ j hjt
    refine ⟨kids, ?_, hknd, fun x hx => ?_⟩
    · rw [hklen]; exact getElem_take_eq ds w₁.length j hjt hj
    · obtain ⟨hx1, hx2, hxout1, hxr, hxp⟩ := hk x hx
      refine ⟨hx1, hx2, trivial, by rw [hrtG]; exact hxr, ?_⟩
      rw [hparG x hxout1]; exact hxp
  · let j2 := j - w₁.length
    have hj2 : j2 < (ds.drop w₁.length).length := by
      have hlen := hmp.1; simp only [List.length_append] at hlen
      rw [hmp2.1]; dsimp [j2]; omega
    obtain ⟨kids, hklen, hknd, hk⟩ := hslot₂ j2 hj2
    refine ⟨kids, ?_, hknd, fun x hx => ?_⟩
    · rw [hklen]
      have hadd : w₁.length + j2 = j := by dsimp [j2]; omega
      have hdrop := getElem_drop_eq ds w₁.length j2 hj2 (by omega)
      rw [hdrop]; congr 1
    · obtain ⟨hx1, hx2, _, hxr, hxp⟩ := hk x hx
      have hidx : off + w₁.length + 1 + j2 = off + 1 + j := by dsimp [j2]; omega
      rw [hidx] at hxp
      exact ⟨by omega, by omega, trivial, hxr, hxp⟩

end GracefulDiam6
