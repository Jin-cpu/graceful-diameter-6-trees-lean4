/-
  GracefulDiam6.Stage2
  ====================
  Zero-sorry Lean 4 formalization of:
  - Contiguous intervals (`finInterval`), list-to-function assignment (`assignList`),
    list reordering/partition equivalences (`listMoveToFront`, `listMoveToBack`,
    `listFilterPartition`) with `RootedH3Tree` zero-centered reindexing bridges.
  - `BagExtends`, `TreeExtendsBag`, `stepRawKept`, `evenPairRL`/`evenPairLR` child extractors,
    `HasChildren`, `Stage2Spec`, and master bridge `RootedH3Tree.zeroCentered_of_children`.
  - Lemma 5a: Unified Prefix-Odd / Suffix-Even Zero-Hole Stage-2 Solver (`altChainL`, `altChainR`,
    `stage2AllEven`, `stage2PrefixOddSuffixEven`, `stage2Left`, `stage2Right`).
  - Lemma 5b: 5-Step Offset-2 Opening Gadget — Left & Right Mirror (`stage2FromLeftPlus2`,
    `stage2FromRightMinus2`).
  - Lemma 5c: 1-Hole Crossing Lemma for Odd `h1` (`runFourTupleBlocksRLLR`, `stage2H1OddHoleCross`).
  - Lemma 5d: Exact Closed-Form Formula for `D = 3, m = (2, 1, 1), s = ((2a, 2b), (2), (2))`
    (`lemma5d_k1_s2_exact`).
  - Lemma 6: Single-Branch 0-Centered Construction (`lemma6_single_branch`).
-/

import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra

namespace GracefulDiam6

/-! ## 1. Contiguous Intervals, `assignList`, and List Reordering Bridges -/

/-- Half-open contiguous interval `[start, start + len)` in `Fin (n + 1)`. -/
def finInterval (n start len : Nat) (h : start + len ≤ n + 1) : List (Fin (n + 1)) :=
  (List.finRange len).map fun i => ⟨start + i.val, by have := i.isLt; omega⟩

theorem finInterval_length (n start len : Nat) (h : start + len ≤ n + 1) :
    (finInterval n start len h).length = len := by
  simp [finInterval]

theorem finInterval_nodup (n start len : Nat) (h : start + len ≤ n + 1) :
    (finInterval n start len h).Nodup := by
  apply list_nodup_map_of_inj
  · intro a b hab
    have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
  · exact List.nodup_finRange len

theorem mem_finInterval {n start len : Nat} (h : start + len ≤ n + 1) (x : Fin (n + 1)) :
    x ∈ finInterval n start len h ↔ start ≤ x.val ∧ x.val < start + len := by
  simp only [finInterval, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨by dsimp; omega, by have := i.isLt; dsimp; omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x.val - start, by omega⟩, Fin.ext (by dsimp; omega)⟩

theorem finInterval_getElem {n start len : Nat} (h : start + len ≤ n + 1)
    (i : Nat) (hi : i < (finInterval n start len h).length) :
    ((finInterval n start len h)[i]'hi).val = start + i := by
  simp [finInterval]

theorem finInterval_zero (n start : Nat) (h : start + 0 ≤ n + 1) :
    finInterval n start 0 h = [] := by
  simp [finInterval]

theorem finInterval_eq_of_eq {n s1 l1 s2 l2 : Nat}
    (h1 : s1 + l1 ≤ n + 1) (h2 : s2 + l2 ≤ n + 1)
    (hs : s1 = s2) (hl : l1 = l2) :
    finInterval n s1 l1 h1 = finInterval n s2 l2 h2 := by
  subst hs; subst hl; rfl

theorem finInterval_append {n start len1 len2 : Nat} (h : start + (len1 + len2) ≤ n + 1) :
    finInterval n start (len1 + len2) h =
      finInterval n start len1 (by omega) ++ finInterval n (start + len1) len2 (by omega) := by
  apply List.ext_getElem
  · simp [finInterval_length]
  · intro i h1 h2
    apply Fin.ext
    rw [finInterval_getElem]
    rw [finInterval_length] at h1
    by_cases hlt : i < len1
    · rw [List.getElem_append_left (by rw [finInterval_length]; exact hlt), finInterval_getElem]
    · rw [List.getElem_append_right (by rw [finInterval_length]; omega), finInterval_getElem,
          finInterval_length]
      omega

theorem finInterval_succ_left {n start len : Nat} (h : start + (len + 1) ≤ n + 1) :
    finInterval n start (len + 1) h =
      ⟨start, by omega⟩ :: finInterval n (start + 1) len (by omega) := by
  rw [finInterval_eq_of_eq h (by omega) rfl (show len + 1 = 1 + len by omega),
      finInterval_append (by omega)]
  rfl

theorem finInterval_succ_right {n start len : Nat} (h : start + (len + 1) ≤ n + 1) :
    finInterval n start (len + 1) h =
      finInterval n start len (by omega) ++ [⟨start + len, by omega⟩] := by
  rw [finInterval_append h]
  rfl

/-- Assign numeric targets from a list `ds` to corresponding keys in `ws`. -/
def assignList {α : Type} [DecidableEq α] : List α → List Nat → α → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | w :: ws, d :: ds, x => if x = w then d else assignList ws ds x

theorem assignList_getElem {α : Type} [DecidableEq α] :
    ∀ (ws : List α) (ds : List Nat) (_ : ws.Nodup) (hlen : ws.length = ds.length)
      (i : Nat) (hi : i < ws.length), assignList ws ds (ws[i]'hi) = ds[i]'(by omega)
  | [], [], _, _, i, hi => by simp at hi
  | w :: ws, d :: ds, _, _, 0, _ => by simp [assignList]
  | w :: ws, d :: ds, hnd, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hmem : ws[i]'(by simp at hi; omega) ∈ ws := List.getElem_mem _
    have hne : ws[i]'(by simp at hi; omega) ≠ w := fun h => hnd.1 (h ▸ hmem)
    simp only [List.getElem_cons_succ, assignList, ite_eq_right hne]
    exact assignList_getElem ws ds hnd.2 (by simp at hlen; omega) i (by simp at hi; omega)

theorem assignList_map {α : Type} [DecidableEq α] :
    ∀ (ws : List α) (ds : List Nat), ws.Nodup → ws.length = ds.length →
    ws.map (assignList ws ds) = ds
  | ws, ds, hnd, hlen => by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_map]
      exact assignList_getElem ws ds hnd hlen i (by simp at hi1; exact hi1)

theorem assignList_sum {α : Type} [DecidableEq α] (ws : List α) (ds : List Nat)
    (hnd : ws.Nodup) (hlen : ws.length = ds.length) :
    (ws.map (assignList ws ds)).sum = ds.sum := by
  rw [assignList_map ws ds hnd hlen]

theorem assignList_forall {α : Type} [DecidableEq α] {P : Nat → Prop}
    (ws : List α) (ds : List Nat) (hnd : ws.Nodup) (hlen : ws.length = ds.length)
    (hP : ∀ d ∈ ds, P d) : ∀ w ∈ ws, P (assignList ws ds w) := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [assignList_getElem ws ds hnd hlen i hi]
  exact hP _ (List.getElem_mem _)

/-- Move element at index `idx` to the front of list `l`. -/
def listMoveToFront {α : Type} (l : List α) (idx : Fin l.length) : List α :=
  l[idx] :: (l.take idx.val ++ l.drop (idx.val + 1))

theorem listMoveToFront_length {α : Type} (l : List α) (idx : Fin l.length) :
    (listMoveToFront l idx).length = l.length := by
  dsimp [listMoveToFront]
  simp only [List.length_append, List.length_take, List.length_drop]
  have := idx.isLt; omega

def listMoveToFrontEquiv {α : Type} (l : List α) (idx : Fin l.length) :
    Equiv (Fin l.length) (Fin (listMoveToFront l idx).length) :=
  let hlen := listMoveToFront_length l idx
  { toFun := fun i =>
      if h1 : i.val = idx.val then ⟨0, by have := idx.isLt; omega⟩
      else if h2 : i.val < idx.val then ⟨i.val + 1, by have := idx.isLt; omega⟩
      else ⟨i.val, by have := i.isLt; omega⟩
    invFun := fun j =>
      if h1 : j.val = 0 then idx
      else if h2 : j.val ≤ idx.val then ⟨j.val - 1, by have := idx.isLt; omega⟩
      else ⟨j.val, by have := j.isLt; omega⟩
    left_inv := fun i => by
      apply Fin.ext; dsimp
      by_cases h1 : i.val = idx.val
      · simp [h1]
      · by_cases h2 : i.val < idx.val
        · simp [h1, h2]; have : i.val + 1 ≤ idx.val := by omega
          simp [this]
        · have hne0 : i.val ≠ 0 := by omega
          have hnotle : ¬ (i.val ≤ idx.val) := by omega
          simp [h1, h2, hne0, hnotle]
    right_inv := fun j => by
      apply Fin.ext; dsimp
      by_cases h1 : j.val = 0
      · simp [h1]
      · by_cases h2 : j.val ≤ idx.val
        · have hne : j.val - 1 ≠ idx.val := by omega
          have hlt : j.val - 1 < idx.val := by omega
          simp [h1, h2, hne, hlt]; omega
        · have hne : j.val ≠ idx.val := by omega
          have hnotlt : ¬ (j.val < idx.val) := by omega
          simp [h1, h2, hne, hnotlt] }

theorem listMoveToFront_getElem {α : Type} (l : List α) (idx : Fin l.length) (i : Fin l.length) :
    (listMoveToFront l idx)[(listMoveToFrontEquiv l idx).toFun i] = l[i] := by
  have htk : (l.take idx.val).length = idx.val := by rw [List.length_take]; have := idx.isLt; omega
  by_cases h1 : i.val = idx.val
  · have hval : ((listMoveToFrontEquiv l idx).toFun i).val = 0 := by
      simp [listMoveToFrontEquiv, h1]
    simp only [Fin.getElem_fin, hval, listMoveToFront, List.getElem_cons_zero]
    have hi : i = idx := Fin.ext h1
    subst hi; rfl
  · by_cases h2 : i.val < idx.val
    · have hval : ((listMoveToFrontEquiv l idx).toFun i).val = i.val + 1 := by
        simp [listMoveToFrontEquiv, h1, h2]
      simp only [Fin.getElem_fin, hval, listMoveToFront, List.getElem_cons_succ,
        List.getElem_append_left (by omega : i.val < (l.take idx.val).length), List.getElem_take]
    · have hval : ((listMoveToFrontEquiv l idx).toFun i).val = i.val := by
        simp [listMoveToFrontEquiv, h1, h2]
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero => dsimp at h1 h2; omega
        | succ k =>
          have hval' : ((listMoveToFrontEquiv l idx).toFun ⟨k + 1, hiv⟩).val = k + 1 := hval
          have hge : (l.take idx.val).length ≤ k := by dsimp at h1 h2; omega
          simp only [Fin.getElem_fin, hval', listMoveToFront, List.getElem_cons_succ,
            List.getElem_append_right hge, List.getElem_drop]
          congr 1; dsimp at h1 h2; omega

/-- Move element at index `idx` to the back of list `l`. -/
def listMoveToBack {α : Type} (l : List α) (idx : Fin l.length) : List α :=
  (l.take idx.val ++ l.drop (idx.val + 1)) ++ [l[idx]]

theorem listMoveToBack_length {α : Type} (l : List α) (idx : Fin l.length) :
    (listMoveToBack l idx).length = l.length := by
  dsimp [listMoveToBack]
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]
  have := idx.isLt; omega

def listMoveToBackEquiv {α : Type} (l : List α) (idx : Fin l.length) :
    Equiv (Fin l.length) (Fin (listMoveToBack l idx).length) :=
  let hlen := listMoveToBack_length l idx
  { toFun := fun i =>
      if h1 : i.val = idx.val then ⟨l.length - 1, by have := idx.isLt; omega⟩
      else if h2 : i.val < idx.val then ⟨i.val, by have := i.isLt; omega⟩
      else ⟨i.val - 1, by have := i.isLt; omega⟩
    invFun := fun j =>
      if h1 : j.val = l.length - 1 then idx
      else if h2 : j.val < idx.val then ⟨j.val, by have := j.isLt; omega⟩
      else ⟨j.val + 1, by have := j.isLt; omega⟩
    left_inv := fun i => by
      apply Fin.ext; dsimp
      by_cases h1 : i.val = idx.val
      · simp [h1]
      · by_cases h2 : i.val < idx.val
        · have hne : i.val ≠ l.length - 1 := by have := idx.isLt; omega
          simp [h1, h2, hne]
        · have hne : i.val - 1 ≠ l.length - 1 := by have := i.isLt; omega
          have hnotlt : ¬ (i.val - 1 < idx.val) := by omega
          simp [h1, h2, hne, hnotlt]; omega
    right_inv := fun j => by
      apply Fin.ext; dsimp
      by_cases h1 : j.val = l.length - 1
      · simp [h1]
      · by_cases h2 : j.val < idx.val
        · have hne : j.val ≠ idx.val := by omega
          simp [h1, h2, hne]
        · have hne : j.val + 1 ≠ idx.val := by omega
          have hnotlt : ¬ (j.val + 1 < idx.val) := by omega
          simp [h1, h2, hne, hnotlt] }

theorem listMoveToBack_getElem {α : Type} (l : List α) (idx : Fin l.length) (i : Fin l.length) :
    (listMoveToBack l idx)[(listMoveToBackEquiv l idx).toFun i] = l[i] := by
  have htk : (l.take idx.val).length = idx.val := by
    rw [List.length_take]; have := idx.isLt; omega
  have hmid : (l.take idx.val ++ l.drop (idx.val + 1)).length = l.length - 1 := by
    simp only [List.length_append, List.length_take, List.length_drop]
    have := idx.isLt; omega
  by_cases h1 : i.val = idx.val
  · have hval : ((listMoveToBackEquiv l idx).toFun i).val = l.length - 1 := by
      simp [listMoveToBackEquiv, h1]
    have hi : i = idx := Fin.ext h1
    subst hi
    have hge : (l.take i.val ++ l.drop (i.val + 1)).length ≤ l.length - 1 := by omega
    have hsub : l.length - 1 - (l.take i.val ++ l.drop (i.val + 1)).length = 0 := by omega
    simp only [Fin.getElem_fin, hval, listMoveToBack, List.getElem_append_right hge, hsub,
      List.getElem_cons_zero]
  · by_cases h2 : i.val < idx.val
    · have hval : ((listMoveToBackEquiv l idx).toFun i).val = i.val := by
        simp [listMoveToBackEquiv, h1, h2]
      have hlt1 : i.val < (l.take idx.val ++ l.drop (idx.val + 1)).length := by have := idx.isLt; omega
      have hlt2 : i.val < (l.take idx.val).length := by omega
      simp only [Fin.getElem_fin, hval, listMoveToBack, List.getElem_append_left hlt1,
        List.getElem_append_left hlt2, List.getElem_take]
    · have hval : ((listMoveToBackEquiv l idx).toFun i).val = i.val - 1 := by
        simp [listMoveToBackEquiv, h1, h2]
      have := i.isLt
      have hlt1 : i.val - 1 < (l.take idx.val ++ l.drop (idx.val + 1)).length := by omega
      have hge2 : (l.take idx.val).length ≤ i.val - 1 := by omega
      simp only [Fin.getElem_fin, hval, listMoveToBack, List.getElem_append_left hlt1,
        List.getElem_append_right hge2, List.getElem_drop]
      congr 1; omega

/-- Helper equivalence inserting index `0` at position `k` in `Fin (m + 1)`. -/
def finEquivInsertAt (m k : Nat) (hk : k ≤ m) : Equiv (Fin (m + 1)) (Fin (m + 1)) where
  toFun i :=
    if h1 : i.val = 0 then ⟨k, by omega⟩
    else if h2 : i.val ≤ k then ⟨i.val - 1, by omega⟩
    else i
  invFun j :=
    if h1 : j.val = k then ⟨0, by omega⟩
    else if h2 : j.val < k then ⟨j.val + 1, by omega⟩
    else j
  left_inv i := by
    apply Fin.ext; dsimp
    by_cases h1 : i.val = 0
    · simp [h1]
    · by_cases h2 : i.val ≤ k
      · have hne : i.val - 1 ≠ k := by omega
        have hlt : i.val - 1 < k := by omega
        simp [h1, h2, hne, hlt]; omega
      · have hne : i.val ≠ k := by omega
        have hnotlt : ¬ (i.val < k) := by omega
        simp [h1, h2, hne, hnotlt]
  right_inv j := by
    apply Fin.ext; dsimp
    by_cases h1 : j.val = k
    · simp [h1]
    · by_cases h2 : j.val < k
      · have hle : j.val + 1 ≤ k := by omega
        simp [h1, h2, hle]
      · have hne : j.val ≠ 0 := by omega
        have hnotle : ¬ (j.val ≤ k) := by omega
        simp [h1, h2, hne, hnotle]

/-- Partition list `l` into `l.filter P ++ l.filter (!P ·)`. -/
def listFilterPartition {α : Type} (l : List α) (P : α → Bool) : List α :=
  l.filter P ++ l.filter (fun x => !P x)

theorem listFilterPartition_length {α : Type} (l : List α) (P : α → Bool) :
    (listFilterPartition l P).length = l.length := by
  induction l with
  | nil => simp [listFilterPartition]
  | cons x xs ih =>
    dsimp [listFilterPartition] at ih ⊢
    cases hx : P x <;> simp [hx] at ih ⊢ <;> omega

theorem listFilterPartition_sum {α : Type} (l : List α) (P : α → Bool) (f : α → Nat) :
    ((listFilterPartition l P).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp [listFilterPartition]
  | cons x xs ih =>
    dsimp [listFilterPartition] at ih ⊢
    cases hx : P x <;> simp [hx] at ih ⊢ <;> omega

theorem listMoveToFront_sum {α : Type} (l : List α) (idx : Fin l.length) (f : α → Nat) :
    ((listMoveToFront l idx).map f).sum = (l.map f).sum := by
  have hsplit : l = l.take idx.val ++ [l[idx]] ++ l.drop (idx.val + 1) := by
    simp
  have hsum : (l.map f).sum = ((l.take idx.val ++ [l[idx]] ++ l.drop (idx.val + 1)).map f).sum :=
    congrArg (fun xs => (xs.map f).sum) hsplit
  rw [hsum]
  dsimp [listMoveToFront]
  simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil]
  omega

theorem listMoveToBack_sum {α : Type} (l : List α) (idx : Fin l.length) (f : α → Nat) :
    ((listMoveToBack l idx).map f).sum = (l.map f).sum := by
  have hsplit : l = l.take idx.val ++ [l[idx]] ++ l.drop (idx.val + 1) := by
    simp
  have hsum : (l.map f).sum = ((l.take idx.val ++ [l[idx]] ++ l.drop (idx.val + 1)).map f).sum :=
    congrArg (fun xs => (xs.map f).sum) hsplit
  rw [hsum]
  dsimp [listMoveToBack]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- Explicit element-preserving equivalence `Fin l.length ≃ Fin (listFilterPartition l P).length`. -/
def listFilterPartitionEquiv {α : Type} :
    ∀ (l : List α) (P : α → Bool),
    { e : Equiv (Fin l.length) (Fin (listFilterPartition l P).length) //
      ∀ i : Fin l.length, (listFilterPartition l P)[e.toFun i] = l[i] }
  | [], P =>
    ⟨{ toFun := fun i => absurd i.isLt (Nat.not_lt_zero _)
       invFun := fun j => absurd j.isLt (Nat.not_lt_zero _)
       left_inv := fun i => absurd i.isLt (Nat.not_lt_zero _)
       right_inv := fun j => absurd j.isLt (Nat.not_lt_zero _) },
     fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | x :: xs, P =>
    let ⟨e_xs, he_xs⟩ := listFilterPartitionEquiv xs P
    let hlen_xs := listFilterPartition_length xs P
    let hlen := listFilterPartition_length (x :: xs) P
    match hx : P x with
    | true =>
      let e : Equiv (Fin (x :: xs).length) (Fin (listFilterPartition (x :: xs) P).length) :=
        { toFun := fun i =>
            match i with
            | ⟨0, _⟩ => ⟨0, by simp [hlen]⟩
            | ⟨k + 1, hk⟩ =>
              let j := e_xs.toFun ⟨k, by simp at hk; omega⟩
              ⟨j.val + 1, by have := j.isLt; simp [hlen, hlen_xs] at this ⊢; omega⟩
          invFun := fun j =>
            match j with
            | ⟨0, _⟩ => ⟨0, by simp⟩
            | ⟨k + 1, hk⟩ =>
              let i := e_xs.invFun ⟨k, by simp [hlen] at hk; rw [hlen_xs]; omega⟩
              ⟨i.val + 1, by have := i.isLt; simp⟩
          left_inv := fun i => by
            cases i with
            | mk iv hi =>
              cases iv with
              | zero => rfl
              | succ k =>
                dsimp
                have h := congrArg Fin.val (e_xs.left_inv ⟨k, by simp at hi; omega⟩)
                exact Fin.ext (by dsimp at h ⊢; omega)
          right_inv := fun j => by
            cases j with
            | mk jv hj =>
              cases jv with
              | zero => rfl
              | succ k =>
                dsimp
                have h := congrArg Fin.val (e_xs.right_inv ⟨k, by simp [hlen] at hj; rw [hlen_xs]; omega⟩)
                exact Fin.ext (by dsimp at h ⊢; omega) }
      ⟨e, fun i => by
        cases i with
        | mk iv hi =>
          cases iv with
          | zero => simp [e, listFilterPartition, hx]
          | succ k =>
            have hstep := he_xs ⟨k, by simp at hi; omega⟩
            simpa [e, listFilterPartition, List.filter_cons, hx] using hstep⟩
    | false =>
      let k0 := (xs.filter P).length
      have hk0 : k0 ≤ xs.length := List.length_filter_le P xs
      let ins := finEquivInsertAt xs.length k0 hk0
      let lift : Equiv (Fin (x :: xs).length) (Fin (xs.length + 1)) :=
        { toFun := fun i =>
            match i with
            | ⟨0, _⟩ => ⟨0, by omega⟩
            | ⟨k + 1, hk⟩ =>
              let j := e_xs.toFun ⟨k, by simp at hk; omega⟩
              ⟨j.val + 1, by have := j.isLt; omega⟩
          invFun := fun j =>
            match j with
            | ⟨0, _⟩ => ⟨0, by simp⟩
            | ⟨k + 1, hk⟩ =>
              let i := e_xs.invFun ⟨k, by omega⟩
              ⟨i.val + 1, by have := i.isLt; simp⟩
          left_inv := fun i => by
            cases i with
            | mk iv hi =>
              cases iv with
              | zero => rfl
              | succ k =>
                dsimp
                have h := congrArg Fin.val (e_xs.left_inv ⟨k, by simp at hi; omega⟩)
                exact Fin.ext (by dsimp at h ⊢; omega)
          right_inv := fun j => by
            cases j with
            | mk jv hj =>
              cases jv with
              | zero => rfl
              | succ k =>
                dsimp
                have h := congrArg Fin.val (e_xs.right_inv ⟨k, by omega⟩)
                exact Fin.ext (by dsimp at h ⊢; omega) }
      let castEq : Equiv (Fin (xs.length + 1)) (Fin (listFilterPartition (x :: xs) P).length) :=
        { toFun := fun j => ⟨j.val, by have := j.isLt; have h := hlen; simp at h; omega⟩
          invFun := fun j => ⟨j.val, by have := j.isLt; have h := hlen; simp at h; omega⟩
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      let e := (lift.trans ins).trans castEq
      ⟨e, fun i => by
        have hpart : listFilterPartition (x :: xs) P =
            xs.filter P ++ (x :: xs.filter (fun y => !P y)) := by
          simp [listFilterPartition, hx]
        cases i with
        | mk iv hi =>
          cases iv with
          | zero =>
            have hval : (e.toFun ⟨0, hi⟩).val = k0 := rfl
            simp only [Fin.getElem_fin, hval, hpart]
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp
          | succ k =>
            have hstep := he_xs ⟨k, by simp at hi; omega⟩
            let j := e_xs.toFun ⟨k, by simp at hi; omega⟩
            by_cases hj : j.val + 1 ≤ k0
            · have hval : (e.toFun ⟨k + 1, hi⟩).val = j.val := by
                simp [e, Equiv.trans, lift, ins, finEquivInsertAt, castEq, j, hj]
              have hlt : j.val < (xs.filter P).length := by dsimp [k0] at hj; omega
              simp only [Fin.getElem_fin, hval, hpart, List.getElem_append_left hlt]
              have hstep' : (xs.filter P)[j.val]'hlt = xs[k]'(by simp at hi; omega) := by
                rw [← List.getElem_append_left hlt (bs := xs.filter (fun x => !P x))]
                exact hstep
              exact hstep'
            · have hval : (e.toFun ⟨k + 1, hi⟩).val = j.val + 1 := by
                simp [e, Equiv.trans, lift, ins, finEquivInsertAt, castEq, j, hj]
              have hge : (xs.filter P).length ≤ j.val := by dsimp [k0] at hj; omega
              have hge1 : (xs.filter P).length ≤ j.val + 1 := by omega
              have hsub : j.val + 1 - (xs.filter P).length = (j.val - (xs.filter P).length) + 1 := by omega
              simp only [Fin.getElem_fin, hval, hpart, List.getElem_append_right hge1, hsub,
                List.getElem_cons_succ]
              have hstep' : (xs.filter (fun x => !P x))[j.val - (xs.filter P).length]'(by
                  have := j.isLt; simp only [listFilterPartition, List.length_append] at this; omega) =
                  xs[k]'(by simp at hi; omega) := by
                rw [← List.getElem_append_right hge (bs := xs.filter (fun x => !P x))]
                exact hstep
              exact hstep'⟩

/-- Transport `HasZeroCenteredGraceful` across `isoOfReindexA` when edge counts match. -/
theorem RootedH3Tree.zeroCentered_of_reindexA (T₁ T₂ : RootedH3Tree)
    (eA : Equiv (Fin T₁.branchesA.length) (Fin T₂.branchesA.length))
    (hA : ∀ i, T₂.branchesA[eA.toFun i] = T₁.branchesA[i])
    (hB : T₁.starsB = T₂.starsB) (hL : T₁.centerLeaves = T₂.centerLeaves)
    (hsum : (T₁.branchesA.map BranchA.numEdges).sum = (T₂.branchesA.map BranchA.numEdges).sum)
    (h2 : HasZeroCenteredGraceful T₂.numEdges T₂.toGraph .center) :
    HasZeroCenteredGraceful T₁.numEdges T₁.toGraph .center := by
  have hne : T₁.numEdges = T₂.numEdges := by
    unfold RootedH3Tree.numEdges; rw [hB, hL, hsum]
  obtain ⟨iso, hc⟩ := RootedH3Tree.isoOfReindexA T₁ T₂ eA hA hB hL
  rw [hne]
  exact iso.preserves_zeroCentered hc h2

/-- Transport `HasZeroCenteredGraceful` across `isoOfReindexB` when edge counts match. -/
theorem RootedH3Tree.zeroCentered_of_reindexB (T₁ T₂ : RootedH3Tree)
    (eB : Equiv (Fin T₁.starsB.length) (Fin T₂.starsB.length))
    (hB : ∀ j, T₂.starsB[eB.toFun j] = T₁.starsB[j])
    (hA : T₁.branchesA = T₂.branchesA) (hL : T₁.centerLeaves = T₂.centerLeaves)
    (hsum : (T₁.starsB.map (fun t => 1 + t)).sum = (T₂.starsB.map (fun t => 1 + t)).sum)
    (h2 : HasZeroCenteredGraceful T₂.numEdges T₂.toGraph .center) :
    HasZeroCenteredGraceful T₁.numEdges T₁.toGraph .center := by
  have hne : T₁.numEdges = T₂.numEdges := by
    unfold RootedH3Tree.numEdges; rw [hA, hL, hsum]
  obtain ⟨iso, hc⟩ := RootedH3Tree.isoOfReindexB T₁ T₂ eB hB hA hL
  rw [hne]
  exact iso.preserves_zeroCentered hc h2

/-- Transport `HasZeroCenteredGraceful` across `isoOfReindexBranchStars` when edge counts match. -/
theorem RootedH3Tree.zeroCentered_of_reindexBranchStars (T₁ T₂ : RootedH3Tree)
    (hlen : T₁.branchesA.length = T₂.branchesA.length)
    (hp : ∀ i : Fin T₁.branchesA.length, (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).p = (T₁.branchesA[i]).p)
    (eS : ∀ i : Fin T₁.branchesA.length,
      Equiv (Fin (T₁.branchesA[i]).stars.length) (Fin (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).stars.length))
    (hS : ∀ (i : Fin T₁.branchesA.length) (j : Fin (T₁.branchesA[i]).stars.length),
      (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).stars[(eS i).toFun j] = (T₁.branchesA[i]).stars[j])
    (hB : T₁.starsB = T₂.starsB) (hL : T₁.centerLeaves = T₂.centerLeaves)
    (hsum : (T₁.branchesA.map BranchA.numEdges).sum = (T₂.branchesA.map BranchA.numEdges).sum)
    (h2 : HasZeroCenteredGraceful T₂.numEdges T₂.toGraph .center) :
    HasZeroCenteredGraceful T₁.numEdges T₁.toGraph .center := by
  have hne : T₁.numEdges = T₂.numEdges := by
    unfold RootedH3Tree.numEdges; rw [hB, hL, hsum]
  obtain ⟨iso, hc⟩ := RootedH3Tree.isoOfReindexBranchStars T₁ T₂ hlen hp eS hS hB hL
  rw [hne]
  exact iso.preserves_zeroCentered hc h2

/-! ## 2. `BagExtends`, `TreeExtendsBag`, Kept-Leaf Extractors, `HasChildren`, `Stage2Spec`, and Master Bridge -/

/-- `BagExtends st st'` states that `st'` was obtained from `st` by transfers restricted to
    `[st.L, st.R]`, preserving `root`, nesting `[st'.L, st'.R] ⊆ [st.L, st.R]`, and leaving
    `par` unchanged outside `[st.L, st.R]`. -/
structure BagExtends {n : Nat} (st st' : BagState n) : Prop where
  root_eq : st'.tree.root = st.tree.root
  L_le : st.L ≤ st'.L
  R_le : st'.R ≤ st.R
  par_out : ∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → st'.tree.par x = st.tree.par x

theorem BagExtends.refl {n : Nat} (st : BagState n) : BagExtends st st :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem BagExtends.trans {n : Nat} {st1 st2 st3 : BagState n}
    (h12 : BagExtends st1 st2) (h23 : BagExtends st2 st3) : BagExtends st1 st3 where
  root_eq := h23.root_eq.trans h12.root_eq
  L_le := Nat.le_trans h12.L_le h23.L_le
  R_le := Nat.le_trans h23.R_le h12.R_le
  par_out x hx := by
    have hx2 : x.val < st2.L ∨ st2.R < x.val :=
      hx.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h h12.L_le))
              (fun h => Or.inr (Nat.lt_of_le_of_lt h12.R_le h))
    rw [h23.par_out x hx2, h12.par_out x hx]

theorem BagExtends.of_stepRaw {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val) (hv_out : v.val < L' ∨ R' < v.val) :
    BagExtends st (st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out) where
  root_eq := rfl
  L_le := hLL'
  R_le := hR'R
  par_out x hx := st.stepRaw_par_outside v L' R' hLL' hL'R' hR'R hsum hv_out x (by omega)

theorem BagExtends.of_evenPairRL {n : Nat} (st : BagState n) (v z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge hd1_ev hd2_ge hd2_ev hfit huv huz hv_out hz_out) :
    BagExtends st (st.evenPairRL v z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit huv huz hv_out hz_out) := by
  have hp := st.evenPairRL_props v z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit huv huz hv_out hz_out
  exact ⟨hp.1, by rw [hp.2.2.1]; omega, by rw [hp.2.2.2.1]; omega, hp.2.2.2.2.2.1⟩

theorem BagExtends.of_evenPairLR {n : Nat} (st : BagState n) (u z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge hd1_ev hd2_ge hd2_ev hfit hvu hvz hu_out hz_out) :
    BagExtends st (st.evenPairLR u z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit hvu hvz hu_out hz_out) := by
  have hp := st.evenPairLR_props u z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit hvu hvz hu_out hz_out
  exact ⟨hp.1, by rw [hp.2.2.1]; omega, by rw [hp.2.2.2.1]; omega, hp.2.2.2.2.2.1⟩

/-- `TreeExtendsBag st G` states that `G` preserves `st.tree.root` and agrees with `st.tree.par`
    on every vertex strictly outside `[st.L, st.R]`. -/
structure TreeExtendsBag {n : Nat} (st : BagState n) (G : GracefulParentTree n) : Prop where
  root_eq : G.root = st.tree.root
  par_out : ∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → G.par x = st.tree.par x

theorem TreeExtendsBag.of_bag {n : Nat} (st : BagState n) : TreeExtendsBag st st.tree :=
  ⟨rfl, fun _ _ => rfl⟩

theorem TreeExtendsBag.trans_bag {n : Nat} {st1 st2 : BagState n} {G : GracefulParentTree n}
    (h12 : BagExtends st1 st2) (h2G : TreeExtendsBag st2 G) : TreeExtendsBag st1 G where
  root_eq := h2G.root_eq.trans h12.root_eq
  par_out x hx := by
    have hx2 : x.val < st2.L ∨ st2.R < x.val :=
      hx.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h h12.L_le))
              (fun h => Or.inr (Nat.lt_of_le_of_lt h12.R_le h))
    rw [h2G.par_out x hx2, h12.par_out x hx]

/-- The exact list of leaves kept on `st.cur` during `st.stepRaw v L' R'`. -/
def stepRawKept {n : Nat} (st : BagState n) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R) : List (Fin (n + 1)) :=
  finInterval n st.L (L' - st.L) (by have := st.hRn; omega) ++
  finInterval n (R' + 1) (st.R - R') (by have := st.hRn; omega)

theorem stepRawKept_length {n : Nat} (st : BagState n) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R) :
    (stepRawKept st L' R' hLL' hL'R' hR'R).length = (L' - st.L) + (st.R - R') := by
  simp [stepRawKept, finInterval_length]

theorem stepRawKept_nodup {n : Nat} (st : BagState n) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R) :
    (stepRawKept st L' R' hLL' hL'R' hR'R).Nodup := by
  dsimp [stepRawKept]
  rw [List.nodup_append]
  refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, ?_⟩
  intro a ha b hb hab; rw [mem_finInterval] at ha hb; subst hab; omega

theorem mem_stepRawKept {n : Nat} (st : BagState n) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R) (x : Fin (n + 1)) :
    x ∈ stepRawKept st L' R' hLL' hL'R' hR'R ↔
      (st.L ≤ x.val ∧ x.val < L') ∨ (R' < x.val ∧ x.val ≤ st.R) := by
  simp only [stepRawKept, List.mem_append, mem_finInterval]
  omega

/-- Bundled postcondition of `stepRaw`: returns `st'` extending `st`, plus the kept leaf list `ls`
    on `st.cur` lying inside `[st.L, st.R]` and strictly outside `[st'.L, st'.R]`. -/
theorem stepRaw_bundle {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val) (hv_out : v.val < L' ∨ R' < v.val) :
    ∃ (st' : BagState n) (ls : List (Fin (n + 1))),
      BagExtends st st' ∧
      st'.cur = v ∧ st'.L = L' ∧ st'.R = R' ∧
      ls.length = (L' - st.L) + (st.R - R') ∧
      ls.Nodup ∧
      ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < L' ∨ R' < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = st.cur := by
  let st' := st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out
  let ls := stepRawKept st L' R' hLL' hL'R' hR'R
  refine ⟨st', ls, BagExtends.of_stepRaw st v L' R' hLL' hL'R' hR'R hsum hv_out,
    rfl, rfl, rfl, stepRawKept_length st L' R' hLL' hL'R' hR'R,
    stepRawKept_nodup st L' R' hLL' hL'R' hR'R, ?_⟩
  intro x hx
  rw [mem_stepRawKept] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, by omega, Or.inl h2, (st.hbag_leaf x h1 (by omega)).1,
      st.stepRaw_par_kept_left v L' R' hLL' hL'R' hR'R hsum hv_out x h1 h2⟩
  · exact ⟨by omega, h2, Or.inr h1, (st.hbag_leaf x (by omega) h2).1,
      st.stepRaw_par_kept_right v L' R' hLL' hL'R' hR'R hsum hv_out x h1 h2⟩

/-- Bundled postcondition of `evenPairRL` (Lemma 4(1)). -/
theorem evenPairRL_bundle {n : Nat} (st : BagState n) (v z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0) (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (huv : st.cur.val + v.val = st.L + st.R + 1) (huz : st.cur.val + z.val = st.L + st.R + 2)
    (hv_out : v.val < st.L ∨ st.R < v.val) (hz_out : z.val < st.L ∨ st.R < z.val) :
    ∃ (st' : BagState n) (lu lv : List (Fin (n + 1))),
      BagExtends st st' ∧
      st'.cur = z ∧
      st'.L = st.L + (d1 + d2) / 2 + 1 ∧
      st'.R = st.R - (d1 + d2) / 2 + 1 ∧
      st'.L + st'.R = st.L + st.R + 2 ∧
      lu.length = d1 ∧ lu.Nodup ∧
      (∀ x ∈ lu, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = st.cur) ∧
      lv.length = d2 ∧ lv.Nodup ∧
      (∀ x ∈ lv, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = v) := by
  have hLR := st.hLR; have hRn := st.hRn
  let st' := st.evenPairRL v z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit huv huz hv_out hz_out
  have hp := st.evenPairRL_props v z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit huv huz hv_out hz_out
  let lu : List (Fin (n + 1)) :=
    ⟨st.L, by omega⟩ ::
    (finInterval n (st.L + d2 / 2 + 1) (d1 / 2) (by omega) ++
     finInterval n (st.R - (d1 + d2) / 2 + 2) (d1 / 2 - 1) (by omega))
  let lv : List (Fin (n + 1)) :=
    finInterval n (st.L + 1) (d2 / 2) (by omega) ++
    finInterval n (st.R - d2 / 2 + 1) (d2 / 2) (by omega)
  refine ⟨st', lu, lv, BagExtends.of_evenPairRL st v z d1 d2 _ _ _ _ _ _ _ _ _,
    hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    by simp [lu, finInterval_length]; omega, ?_, ?_,
    by simp [lv, finInterval_length]; omega, ?_, ?_⟩
  · dsimp [lu]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, ?_⟩
    · intro h; simp only [List.mem_append, mem_finInterval] at h; omega
    · intro a ha b hb hab; rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [lu, List.mem_cons, List.mem_append, mem_finInterval] at hx
    have hL' : st'.L = st.L + (d1 + d2) / 2 + 1 := hp.2.2.1
    have hR' : st'.R = st.R - (d1 + d2) / 2 + 1 := hp.2.2.2.1
    have hrt : st'.tree.root = st.tree.root := hp.1
    rcases hx with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by dsimp; omega, by dsimp; omega, Or.inl (by dsimp; omega),
        by rw [hrt]; exact (st.hbag_leaf _ (Nat.le_refl _) hLR).1, hp.2.2.2.2.2.2.1 _ rfl⟩
    · exact ⟨by omega, by omega, Or.inl (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.2.2.1 x (by omega) (by omega)⟩
    · exact ⟨by omega, by omega, Or.inr (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.2.2.2.1 x (by omega) (by omega)⟩
  · dsimp [lv]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, ?_⟩
    intro a ha b hb hab; rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [lv, List.mem_append, mem_finInterval] at hx
    have hL' : st'.L = st.L + (d1 + d2) / 2 + 1 := hp.2.2.1
    have hR' : st'.R = st.R - (d1 + d2) / 2 + 1 := hp.2.2.2.1
    have hrt : st'.tree.root = st.tree.root := hp.1
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by omega, by omega, Or.inl (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.2.1 x (by omega) (by omega)⟩
    · exact ⟨by omega, by omega, Or.inr (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.2.2.2.2 x (by omega) (by omega)⟩

/-- Bundled postcondition of `evenPairLR` (Lemma 4(2)). -/
theorem evenPairLR_bundle {n : Nat} (st : BagState n) (u z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0) (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (hvu : st.cur.val + u.val + 1 = st.L + st.R) (hvz : st.cur.val + z.val + 2 = st.L + st.R)
    (hu_out : u.val < st.L ∨ st.R < u.val) (hz_out : z.val < st.L ∨ st.R < z.val) :
    ∃ (st' : BagState n) (lv lu : List (Fin (n + 1))),
      BagExtends st st' ∧
      st'.cur = z ∧
      st'.L = st.L + (d1 + d2) / 2 - 1 ∧
      st'.R = st.R - (d1 + d2) / 2 - 1 ∧
      st'.L + st'.R + 2 = st.L + st.R ∧
      lv.length = d1 ∧ lv.Nodup ∧
      (∀ x ∈ lv, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = st.cur) ∧
      lu.length = d2 ∧ lu.Nodup ∧
      (∀ x ∈ lu, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st'.L ∨ st'.R < x.val) ∧
        x ≠ st'.tree.root ∧ st'.tree.par x = u) := by
  have hLR := st.hLR; have hRn := st.hRn
  let st' := st.evenPairLR u z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit hvu hvz hu_out hz_out
  have hp := st.evenPairLR_props u z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit hvu hvz hu_out hz_out
  let lv : List (Fin (n + 1)) :=
    ⟨st.R, by omega⟩ ::
    (finInterval n (st.L + d2 / 2) (d1 / 2 - 1) (by omega) ++
     finInterval n (st.R - (d1 + d2) / 2) (d1 / 2) (by omega))
  let lu : List (Fin (n + 1)) :=
    finInterval n st.L (d2 / 2) (by omega) ++
    finInterval n (st.R - d2 / 2) (d2 / 2) (by omega)
  refine ⟨st', lv, lu, BagExtends.of_evenPairLR st u z d1 d2 _ _ _ _ _ _ _ _ _,
    hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    by simp [lv, finInterval_length]; omega, ?_, ?_,
    by simp [lu, finInterval_length]; omega, ?_, ?_⟩
  · dsimp [lv]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, ?_⟩
    · intro h; simp only [List.mem_append, mem_finInterval] at h; omega
    · intro a ha b hb hab; rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [lv, List.mem_cons, List.mem_append, mem_finInterval] at hx
    have hL' : st'.L = st.L + (d1 + d2) / 2 - 1 := hp.2.2.1
    have hR' : st'.R = st.R - (d1 + d2) / 2 - 1 := hp.2.2.2.1
    have hrt : st'.tree.root = st.tree.root := hp.1
    rcases hx with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega),
        by rw [hrt]; exact (st.hbag_leaf _ hLR (Nat.le_refl _)).1, hp.2.2.2.2.2.2.2.2.2.2 _ rfl⟩
    · exact ⟨by omega, by omega, Or.inl (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.2.1 x (by omega) (by omega)⟩
    · exact ⟨by omega, by omega, Or.inr (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.2.2.1 x (by omega) (by omega)⟩
  · dsimp [lu]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, ?_⟩
    intro a ha b hb hab; rw [mem_finInterval] at ha hb; subst hab; omega
  · intro x hx
    simp only [lu, List.mem_append, mem_finInterval] at hx
    have hL' : st'.L = st.L + (d1 + d2) / 2 - 1 := hp.2.2.1
    have hR' : st'.R = st.R - (d1 + d2) / 2 - 1 := hp.2.2.2.1
    have hrt : st'.tree.root = st.tree.root := hp.1
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by omega, by omega, Or.inl (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.1 x (by omega) (by omega)⟩
    · exact ⟨by omega, by omega, Or.inr (by omega),
        by rw [hrt]; exact (st.hbag_leaf x (by omega) (by omega)).1,
        hp.2.2.2.2.2.2.2.2.2.1 x (by omega) (by omega)⟩

/-- Fast disjointness helper for nested transfer bags (avoids scanning large contexts in `omega`). -/
private theorem disj_of_nested_out {a L1 R1 L2 R2 : Nat}
    (h1 : a < L1 ∨ R1 < a) (hL : L1 ≤ L2) (hR : R2 ≤ R1) (h2 : L2 ≤ a) (h3 : a ≤ R2) : False := by
  omega

/-- `HasChildren G u d` asserts that `u` has at least `d` distinct non-root children in `G`. -/
def HasChildren {n : Nat} (G : GracefulParentTree n) (u : Fin (n + 1)) (d : Nat) : Prop :=
  ∃ ls : List (Fin (n + 1)), ls.length = d ∧ ls.Nodup ∧
    ∀ x ∈ ls, x ≠ G.root ∧ G.par x = u

/-- `Stage2Spec st ws s` is the `Prop`-level specification of every Stage-2 solver:
    there exists a `GracefulParentTree n` extending `st` outside `[st.L, st.R]` in which every
    `w ∈ ws` receives `s w` distinct non-root children inside `[st.L, st.R]`. -/
def Stage2Spec {n : Nat} (st : BagState n) (ws : List (Fin (n + 1))) (s : Fin (n + 1) → Nat) : Prop :=
  ∃ G : GracefulParentTree n,
    TreeExtendsBag st G ∧
    ∀ w ∈ ws, ∃ ls : List (Fin (n + 1)),
      ls.length = s w ∧ ls.Nodup ∧
      ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = w

theorem Stage2Spec.ofSublist {n : Nat} {st : BagState n} {ws ws' : List (Fin (n + 1))}
    {s : Fin (n + 1) → Nat} (h : Stage2Spec st ws s) (hsub : ∀ w ∈ ws', w ∈ ws) :
    Stage2Spec st ws' s := by
  obtain ⟨G, hext, hleaves⟩ := h
  exact ⟨G, hext, fun w hw => hleaves w (hsub w hw)⟩

/-- **Master Child-List Bridge**: Converts `L1` labels, `aLeafKids`/`aStarKids` lists, and
    `HasChildren` proofs for `B`-stars and `L3`-leaves into `HasZeroCenteredGraceful`. -/
theorem RootedH3Tree.zeroCentered_of_children (T : RootedH3Tree) (hCL : T.centerLeaves = 0)
    {n : Nat} (hne : n = T.numEdges)
    (G : GracefulParentTree n)
    (hroot_val : G.root.val = 0 ∨ G.root.val = n)
    (aLbl : Fin T.branchesA.length → Fin (n + 1))
    (haLbl_inj : Function.Injective aLbl)
    (haLbl_par : ∀ i, aLbl i ≠ G.root ∧ G.par (aLbl i) = G.root)
    (bLbl : Fin T.starsB.length → Fin (n + 1))
    (hbLbl_inj : Function.Injective bLbl)
    (hbLbl_par : ∀ j, bLbl j ≠ G.root ∧ G.par (bLbl j) = G.root)
    (hab_disj : ∀ i j, aLbl i ≠ bLbl j)
    (hbKids : ∀ j : Fin T.starsB.length, HasChildren G (bLbl j) T.starsB[j])
    (aLeafKids : Fin T.branchesA.length → List (Fin (n + 1)))
    (haLeaf_len : ∀ i, (aLeafKids i).length = (T.branchesA[i]).p)
    (haLeaf_nd : ∀ i, (aLeafKids i).Nodup)
    (haLeaf_par : ∀ i, ∀ x ∈ aLeafKids i, x ≠ G.root ∧ G.par x = aLbl i)
    (aStarKids : Fin T.branchesA.length → List (Fin (n + 1)))
    (haStar_len : ∀ i, (aStarKids i).length = (T.branchesA[i]).stars.length)
    (haStar_nd : ∀ i, (aStarKids i).Nodup)
    (haStar_par : ∀ i, ∀ x ∈ aStarKids i, x ≠ G.root ∧ G.par x = aLbl i)
    (ha_disj : ∀ i x, x ∈ aLeafKids i → x ∉ aStarKids i)
    (hl3Kids : ∀ (i : Fin T.branchesA.length) (j : Fin (T.branchesA[i]).stars.length),
      HasChildren G ((aStarKids i)[j.val]'(by rw [haStar_len i]; exact j.isLt))
        ((T.branchesA[i]).stars[j])) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  subst hne
  let bList : ∀ j : Fin T.starsB.length, List (Fin (T.numEdges + 1)) :=
    fun j => Classical.choose (hbKids j)
  have hbList_spec : ∀ j, (bList j).length = T.starsB[j] ∧ (bList j).Nodup ∧
      ∀ x ∈ bList j, x ≠ G.root ∧ G.par x = bLbl j :=
    fun j => Classical.choose_spec (hbKids j)
  let l3List : ∀ (i : Fin T.branchesA.length) (j : Fin (T.branchesA[i]).stars.length),
      List (Fin (T.numEdges + 1)) :=
    fun i j => Classical.choose (hl3Kids i j)
  have hl3List_spec : ∀ i j, (l3List i j).length = (T.branchesA[i]).stars[j] ∧
      (l3List i j).Nodup ∧
      ∀ x ∈ l3List i j, x ≠ G.root ∧ G.par x = (aStarKids i)[j.val]'(by rw [haStar_len i]; exact j.isLt) :=
    fun i j => Classical.choose_spec (hl3Kids i j)
  let φ : H3Vertex T → Fin (T.numEdges + 1)
    | .center => G.root
    | .l1Leaf idx => by exfalso; have := idx.isLt; omega
    | .bRoot j => bLbl j
    | .bLeaf j k => (bList j)[k.val]'(by rw [(hbList_spec j).1]; exact k.isLt)
    | .aRoot i => aLbl i
    | .aL2Leaf i k => (aLeafKids i)[k.val]'(by rw [haLeaf_len i]; exact k.isLt)
    | .aL2Star i j => (aStarKids i)[j.val]'(by rw [haStar_len i]; exact j.isLt)
    | .aL3Leaf i j k => (l3List i j)[k.val]'(by rw [(hl3List_spec i j).1]; exact k.isLt)
  apply T.zeroCentered_of_parentTree G φ hroot_val rfl
  · intro v hv
    cases v with
    | center => exact absurd rfl hv
    | l1Leaf idx => exfalso; have := idx.isLt; omega
    | bRoot j => exact (hbLbl_par j).1
    | bLeaf j k => exact ((hbList_spec j).2.2 _ (List.getElem_mem _)).1
    | aRoot i => exact (haLbl_par i).1
    | aL2Leaf i k => exact (haLeaf_par i _ (List.getElem_mem _)).1
    | aL2Star i j => exact (haStar_par i _ (List.getElem_mem _)).1
    | aL3Leaf i j k => exact ((hl3List_spec i j).2.2 _ (List.getElem_mem _)).1
  · intro v hv
    cases v with
    | center => exact absurd rfl hv
    | l1Leaf idx => exfalso; have := idx.isLt; omega
    | bRoot j => exact (hbLbl_par j).2
    | bLeaf j k => exact ((hbList_spec j).2.2 _ (List.getElem_mem _)).2
    | aRoot i => exact (haLbl_par i).2
    | aL2Leaf i k => exact (haLeaf_par i _ (List.getElem_mem _)).2
    | aL2Star i j => exact (haStar_par i _ (List.getElem_mem _)).2
    | aL3Leaf i j k => exact ((hl3List_spec i j).2.2 _ (List.getElem_mem _)).2
  · intro u v hu hv hpar hφ
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => exfalso; have := idx.isLt; omega
    | bRoot j1 =>
      cases v with
      | bRoot j2 => exact congrArg H3Vertex.bRoot (hbLbl_inj hφ)
      | aRoot i2 => exact absurd hφ.symm (hab_disj i2 j1)
      | l1Leaf idx => exfalso; have := idx.isLt; omega
      | center => exact absurd rfl hv
      | _ => cases hpar
    | aRoot i1 =>
      cases v with
      | aRoot i2 => exact congrArg H3Vertex.aRoot (haLbl_inj hφ)
      | bRoot j2 => exact absurd hφ (hab_disj i1 j2)
      | l1Leaf idx => exfalso; have := idx.isLt; omega
      | center => exact absurd rfl hv
      | _ => cases hpar
    | bLeaf j1 k1 =>
      cases v with
      | bLeaf j2 k2 =>
        injection hpar with hj; subst hj
        congr 1; exact Fin.ext (list_nodup_getElem_inj (hbList_spec j1).2.1 _ _ hφ)
      | _ => cases hpar
    | aL2Leaf i1 k1 =>
      cases v with
      | aL2Leaf i2 k2 =>
        injection hpar with hi; subst hi
        congr 1; exact Fin.ext (list_nodup_getElem_inj (haLeaf_nd i1) _ _ hφ)
      | aL2Star i2 j2 =>
        injection hpar with hi; subst hi
        have hm := List.getElem_mem (l := aStarKids i1) (n := j2.val) (by rw [haStar_len i1]; exact j2.isLt)
        have hφ' : (aLeafKids i1)[k1.val]'(by rw [haLeaf_len i1]; exact k1.isLt) =
            (aStarKids i1)[j2.val]'(by rw [haStar_len i1]; exact j2.isLt) := hφ
        rw [← hφ'] at hm
        exact absurd hm (ha_disj i1 _ (List.getElem_mem _))
      | _ => cases hpar
    | aL2Star i1 j1 =>
      cases v with
      | aL2Star i2 j2 =>
        injection hpar with hi; subst hi
        congr 1; exact Fin.ext (list_nodup_getElem_inj (haStar_nd i1) _ _ hφ)
      | aL2Leaf i2 k2 =>
        injection hpar with hi; subst hi
        have hm := List.getElem_mem (l := aStarKids i1) (n := j1.val) (by rw [haStar_len i1]; exact j1.isLt)
        have hφ' : (aStarKids i1)[j1.val]'(by rw [haStar_len i1]; exact j1.isLt) =
            (aLeafKids i1)[k2.val]'(by rw [haLeaf_len i1]; exact k2.isLt) := hφ
        rw [hφ'] at hm
        exact absurd hm (ha_disj i1 _ (List.getElem_mem _))
      | _ => cases hpar
    | aL3Leaf i1 j1 k1 =>
      cases v with
      | aL3Leaf i2 j2 k2 =>
        injection hpar with hi hj; subst hi; subst hj
        congr 1; exact Fin.ext (list_nodup_getElem_inj (hl3List_spec i1 j1).2.1 _ _ hφ)
      | _ => cases hpar

/-! ## 3. Lemma 5a: Unified Prefix-Odd / Suffix-Even Zero-Hole Stage-2 Solver -/

/-- Alternating consecutive-pair sum invariant on a list `ws`. -/
def AltSumList {n : Nat} (S : Nat) : Bool → List (Fin (n + 1)) → Prop
  | _, [] => True
  | _, [_] => True
  | true, u :: v :: rest => u.val + v.val = S ∧ AltSumList S false (v :: rest)
  | false, u :: v :: rest => u.val + v.val = S + 1 ∧ AltSumList S true (v :: rest)

/-- Core recursive turnaround for Phase 2 (Even Suffix) of Lemma 5a. -/
theorem stage2EvenRec {n : Nat} :
    ∀ (rest : List (Fin (n + 1))) (st : BagState n) (prev w0 : Fin (n + 1))
      (hi : Bool) (S : Nat) (s : Fin (n + 1) → Nat) (rem : Nat),
      st.cur = w0 →
      prev.val + w0.val = (if hi then S + 1 else S) →
      st.L + st.R = (if hi then S + 1 else S) →
      prev.val < st.L ∨ st.R < prev.val →
      (∀ w ∈ w0 :: rest, w.val < st.L ∨ st.R < w.val) →
      AltSumList S hi (w0 :: rest) →
      (∀ w ∈ w0 :: rest, 2 ≤ s w ∧ s w % 2 = 0) →
      1 ≤ rem →
      st.R - st.L + 1 = ((w0 :: rest).map s).sum + rem →
      ∃ st_ret : BagState n,
        BagExtends st st_ret ∧
        st_ret.cur = prev ∧
        st_ret.L + st_ret.R = (if hi then S + 1 else S) ∧
        st_ret.R - st_ret.L + 1 = rem ∧
        ∀ w ∈ w0 :: rest, ∃ ls : List (Fin (n + 1)),
          ls.length = s w ∧ ls.Nodup ∧
          ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st_ret.L ∨ st_ret.R < x.val) ∧
            x ≠ st_ret.tree.root ∧ st_ret.tree.par x = w := by
  intro rest
  induction rest with
  | nil =>
    intro st prev w0 hi S s rem hcur hpw hsum hprev_out _ _ heven hrem hsize
    have hs0 := heven w0 List.mem_cons_self
    have hsz : st.R - st.L + 1 = s w0 + rem := by simpa using hsize
    have hLR := st.hLR
    obtain ⟨st_ret, ls0, hext, hcur', hL', hR', hlen0, hnd0, hpar0⟩ :=
      stepRaw_bundle st prev (st.L + s w0 / 2) (st.R - s w0 / 2)
        (by omega) (by omega) (by omega) (by rw [hcur]; omega)
        (hprev_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    refine ⟨st_ret, hext, hcur', by omega, by omega, ?_⟩
    intro w hw; simp only [List.mem_singleton] at hw; subst hw
    exact ⟨ls0, by omega, hnd0, fun x hx => by
      have p := hpar0 x hx
      exact ⟨p.1, p.2.1, by rw [hL', hR']; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2.trans hcur⟩⟩
  | cons w1 rest' ih =>
    intro st prev w0 hi S s rem hcur hpw hsum hprev_out hout halt heven hrem hsize
    have hs0 := heven w0 List.mem_cons_self
    have hs1 := heven w1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hw0_out := hout w0 List.mem_cons_self
    have hw1_out := hout w1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hLR := st.hLR
    have hsum_w01 : w0.val + w1.val = if (!hi) then S + 1 else S := by
      cases hi <;> simp [AltSumList] at halt ⊢ <;> exact halt.1
    have halt_next : AltSumList S (!hi) (w1 :: rest') := by
      cases hi <;> simp [AltSumList] at halt ⊢ <;> exact halt.2
    have hsize_split : st.R - st.L + 1 = s w0 + ((w1 :: rest').map s).sum + rem := by
      simp only [List.map_cons, List.sum_cons] at hsize ⊢; omega
    have hsum_w1 : s w1 ≤ ((w1 :: rest').map s).sum := by simp
    -- Step 1: Forward w0 --(1)--> w1
    obtain ⟨L1, R1, hLL1, hL1R1, hR1R, hsum1, hlen1_eq, hsz1_eq⟩ :
        ∃ L1 R1 : Nat, st.L ≤ L1 ∧ L1 ≤ R1 ∧ R1 ≤ st.R ∧
          L1 + R1 = st.cur.val + w1.val ∧
          (L1 - st.L) + (st.R - R1) = 1 ∧
          R1 - L1 + 1 = ((w1 :: rest').map s).sum + (rem + (s w0 - 1)) := by
      cases hi
      · simp at hsum hsum_w01
        exact ⟨st.L + 1, st.R, by omega, by omega, Nat.le_refl _, by rw [hcur]; omega, by omega, by omega⟩
      · simp at hsum hsum_w01
        exact ⟨st.L, st.R - 1, Nat.le_refl _, by omega, by omega, by rw [hcur]; omega, by omega, by omega⟩
    obtain ⟨st1, kFwd, hext01, hcur1, hL1, hR1, hkFwd_len, hkFwd_nd, hkFwd_par⟩ :=
      stepRaw_bundle st w1 L1 R1 hLL1 hL1R1 hR1R hsum1
        (hw1_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    have hkFwd_len1 : kFwd.length = 1 := hkFwd_len.trans hlen1_eq
    -- Step 2: IH on rest' starting at st1 (cur = w1, prev = w0)
    have hsz1 : st1.R - st1.L + 1 = ((w1 :: rest').map s).sum + (rem + (s w0 - 1)) := by
      rw [hL1, hR1]; exact hsz1_eq
    obtain ⟨st2, hext12, hcur2, hsum2, hsz2, hrec_leaves⟩ :=
      ih st1 w0 w1 (!hi) S s (rem + (s w0 - 1)) hcur1 hsum_w01
        (by rw [hL1, hR1, hsum1, hcur]; exact hsum_w01)
        (hw0_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun w hw => (hout w (List.mem_cons_of_mem _ hw)).elim
          (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        halt_next (fun w hw => heven w (List.mem_cons_of_mem _ hw)) (by omega) hsz1
    -- Step 3: Backward w0 --(s w0 - 1)--> prev
    have hL2R2 := st2.hLR
    have hext02 := hext01.trans hext12
    have hprev_out2 : prev.val < st2.L ∨ st2.R < prev.val :=
      hprev_out.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext02.L_le))
                     (fun h => Or.inr (Nat.lt_of_le_of_lt hext02.R_le h))
    obtain ⟨L3, R3, hL2L3, hL3R3, hR3R2, hsum3, hlen3_eq, hsz3_eq⟩ :
        ∃ L3 R3 : Nat, st2.L ≤ L3 ∧ L3 ≤ R3 ∧ R3 ≤ st2.R ∧
          L3 + R3 = st2.cur.val + prev.val ∧
          (L3 - st2.L) + (st2.R - R3) = s w0 - 1 ∧
          R3 - L3 + 1 = rem := by
      cases hi
      · simp at hsum2 hpw
        exact ⟨st2.L + (s w0 / 2 - 1), st2.R - s w0 / 2, by omega, by omega, by omega,
          by rw [hcur2]; omega, by omega, by omega⟩
      · simp at hsum2 hpw
        exact ⟨st2.L + s w0 / 2, st2.R - (s w0 / 2 - 1), by omega, by omega, by omega,
          by rw [hcur2]; omega, by omega, by omega⟩
    obtain ⟨st_ret, kBack, hext23, hcur3, hL3, hR3, hkBack_len, hkBack_nd, hkBack_par⟩ :=
      stepRaw_bundle st2 prev L3 R3 hL2L3 hL3R3 hR3R2 hsum3
        (hprev_out2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    have hkBack_len' : kBack.length = s w0 - 1 := hkBack_len.trans hlen3_eq
    have hsz3 : st_ret.R - st_ret.L + 1 = rem := by rw [hL3, hR3]; exact hsz3_eq
    have hext13 := hext12.trans hext23
    have hext03 := hext01.trans hext13
    refine ⟨st_ret, hext03, hcur3, by rw [hL3, hR3, hsum3, hcur2, Nat.add_comm]; exact hpw, hsz3, ?_⟩
    intro w hw
    by_cases hw0 : w = w0
    · subst hw0
      refine ⟨kFwd ++ kBack, by rw [List.length_append, hkFwd_len1, hkBack_len']; omega, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hkFwd_nd, hkBack_nd, ?_⟩
        intro a ha b hb hab; subst hab
        have p1 := hkFwd_par a ha; have p2 := hkBack_par a hb
        exact disj_of_nested_out (by rw [hL1, hR1]; exact p1.2.2.1) hext12.L_le hext12.R_le p2.1 p2.2.1
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx1 | hx2
        · have p1 := hkFwd_par x hx1
          have hout1 : x.val < st1.L ∨ st1.R < x.val := by rw [hL1, hR1]; exact p1.2.2.1
          exact ⟨p1.1, p1.2.1,
            hout1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext13.L_le))
                       (fun h => Or.inr (Nat.lt_of_le_of_lt hext13.R_le h)),
            by rw [hext13.root_eq]; exact p1.2.2.2.1,
            by rw [hext13.par_out x hout1, p1.2.2.2.2, hcur]⟩
        · have p2 := hkBack_par x hx2
          exact ⟨Nat.le_trans hext02.L_le p2.1, Nat.le_trans p2.2.1 hext02.R_le,
            by rw [hL3, hR3]; exact p2.2.2.1, p2.2.2.2.1, p2.2.2.2.2.trans hcur2⟩
    · have hw' : w ∈ w1 :: rest' := by
        rcases List.mem_cons.mp hw with rfl | h; exact absurd rfl hw0; exact h
      obtain ⟨ls, hlen, hnd, hpar⟩ := hrec_leaves w hw'
      refine ⟨ls, hlen, hnd, fun x hx => ?_⟩
      have p := hpar x hx
      exact ⟨Nat.le_trans hext01.L_le p.1, Nat.le_trans p.2.1 hext01.R_le,
        p.2.2.1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext23.L_le))
                     (fun h => Or.inr (Nat.lt_of_le_of_lt hext23.R_le h)),
        by rw [hext23.root_eq]; exact p.2.2.2.1,
        by rw [hext23.par_out x p.2.2.1]; exact p.2.2.2.2⟩

/-- Phase 2 (All-Even Suffix) of Lemma 5a on any nonempty `AltSumList`. -/
theorem stage2AllEven {n : Nat} (st : BagState n) (w0 : Fin (n + 1)) (rest : List (Fin (n + 1)))
    (hi : Bool) (S : Nat) (s : Fin (n + 1) → Nat)
    (hcur : st.cur = w0)
    (hsum : st.L + st.R = if hi then S + 1 else S)
    (hout : ∀ w ∈ w0 :: rest, w.val < st.L ∨ st.R < w.val)
    (halt : AltSumList S hi (w0 :: rest))
    (heven : ∀ w ∈ w0 :: rest, 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 = ((w0 :: rest).map s).sum) :
    Stage2Spec st (w0 :: rest) s := by
  cases rest with
  | nil =>
    have hLR := st.hLR; have hRn := st.hRn
    have hsz : st.R - st.L + 1 = s w0 := by simpa using hsize
    refine ⟨st.tree, TreeExtendsBag.of_bag st, ?_⟩
    intro w hw; simp only [List.mem_singleton] at hw; subst hw
    refine ⟨finInterval n st.L (st.R - st.L + 1) (by omega),
      by rw [finInterval_length]; exact hsz, finInterval_nodup _ _ _ _, ?_⟩
    intro x hx; rw [mem_finInterval] at hx
    have hb := st.hbag_leaf x (by omega) (by omega)
    exact ⟨by omega, by omega, hb.1, hb.2.1.trans hcur⟩
  | cons w1 rest' =>
    have hs0 := heven w0 List.mem_cons_self
    have hs1 := heven w1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hw0_out := hout w0 List.mem_cons_self
    have hw1_out := hout w1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hLR := st.hLR
    have hsum_w01 : w0.val + w1.val = if (!hi) then S + 1 else S := by
      cases hi <;> simp [AltSumList] at halt ⊢ <;> exact halt.1
    have halt_next : AltSumList S (!hi) (w1 :: rest') := by
      cases hi <;> simp [AltSumList] at halt ⊢ <;> exact halt.2
    have hsize_split : st.R - st.L + 1 = s w0 + ((w1 :: rest').map s).sum := by
      simp only [List.map_cons, List.sum_cons] at hsize ⊢; omega
    have hsum_w1 : s w1 ≤ ((w1 :: rest').map s).sum := by simp
    let L1 := if hi then st.L else st.L + 1
    let R1 := if hi then st.R - 1 else st.R
    have hLL1 : st.L ≤ L1 := by cases hi <;> dsimp [L1] <;> omega
    have hL1R1 : L1 ≤ R1 := by cases hi <;> dsimp [L1, R1] <;> omega
    have hR1R : R1 ≤ st.R := by cases hi <;> dsimp [R1] <;> omega
    have hsum1 : L1 + R1 = st.cur.val + w1.val := by
      rw [hcur]; cases hi <;> (dsimp [L1, R1]; simp at hsum hsum_w01; omega)
    obtain ⟨st1, kFwd, hext01, hcur1, hL1, hR1, hkFwd_len, hkFwd_nd, hkFwd_par⟩ :=
      stepRaw_bundle st w1 L1 R1 hLL1 hL1R1 hR1R hsum1
        (hw1_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    have hkFwd_len1 : kFwd.length = 1 := by cases hi <;> dsimp [L1, R1] at hkFwd_len <;> omega
    have hsz1 : st1.R - st1.L + 1 = ((w1 :: rest').map s).sum + (s w0 - 1) := by
      cases hi <;> dsimp [L1, R1] at hL1 hR1 <;> omega
    obtain ⟨st2, hext12, hcur2, _, hsz2, hrec_leaves⟩ :=
      stage2EvenRec rest' st1 w0 w1 (!hi) S s (s w0 - 1) hcur1 hsum_w01
        (by rw [hL1, hR1, hsum1, hcur]; exact hsum_w01)
        (hw0_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun w hw => (hout w (List.mem_cons_of_mem _ hw)).elim
          (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        halt_next (fun w hw => heven w (List.mem_cons_of_mem _ hw)) (by omega) hsz1
    have hext02 := hext01.trans hext12
    have hLR2 := st2.hLR; have hRn2 := st2.hRn
    refine ⟨st2.tree, (TreeExtendsBag.of_bag st2).trans_bag hext02, ?_⟩
    intro w hw
    by_cases hw0 : w = w0
    · subst hw0
      let remBag := finInterval n st2.L (st2.R - st2.L + 1) (by omega)
      refine ⟨kFwd ++ remBag, by rw [List.length_append, hkFwd_len1, finInterval_length, hsz2]; omega, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hkFwd_nd, finInterval_nodup _ _ _ _, ?_⟩
        intro a ha b hb hab; subst hab
        have p1 := hkFwd_par a ha; rw [mem_finInterval] at hb
        have hL12 := hext12.L_le; have hR12 := hext12.R_le
        rcases p1.2.2.1 with h | h <;> omega
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx1 | hx2
        · have p1 := hkFwd_par x hx1
          have hout1 : x.val < st1.L ∨ st1.R < x.val := by rw [hL1, hR1]; exact p1.2.2.1
          exact ⟨p1.1, p1.2.1, by rw [hext12.root_eq]; exact p1.2.2.2.1,
            by rw [hext12.par_out x hout1, p1.2.2.2.2, hcur]⟩
        · rw [mem_finInterval] at hx2
          have hb := st2.hbag_leaf x (by omega) (by omega)
          have hL02 := hext02.L_le; have hR02 := hext02.R_le
          exact ⟨by omega, by omega, hb.1, hb.2.1.trans hcur2⟩
    · have hw' : w ∈ w1 :: rest' := by
        rcases List.mem_cons.mp hw with rfl | h; exact absurd rfl hw0; exact h
      obtain ⟨ls, hlen, hnd, hpar⟩ := hrec_leaves w hw'
      exact ⟨ls, hlen, hnd, fun x hx =>
        let p := hpar x hx
        ⟨Nat.le_trans hext01.L_le p.1, Nat.le_trans p.2.1 hext01.R_le, p.2.2.2.1, p.2.2.2.2⟩⟩

/-- **Lemma 5a (Abstract Prefix-Odd / Suffix-Even Solver)** on any nonempty `ws_odd ++ ws_even`. -/
theorem stage2PrefixOddSuffixEven {n : Nat} :
    ∀ (ws_odd ws_even : List (Fin (n + 1))) (st : BagState n)
      (hi : Bool) (S : Nat) (s : Fin (n + 1) → Nat)
      (hne : ws_odd ++ ws_even ≠ []),
      st.cur = (ws_odd ++ ws_even).head hne →
      st.L + st.R = (if hi then S + 1 else S) →
      (∀ w ∈ ws_odd ++ ws_even, w.val < st.L ∨ st.R < w.val) →
      AltSumList S hi (ws_odd ++ ws_even) →
      (∀ w ∈ ws_odd, 1 ≤ s w ∧ s w % 2 = 1) →
      (∀ w ∈ ws_even, 2 ≤ s w ∧ s w % 2 = 0) →
      st.R - st.L + 1 = ((ws_odd ++ ws_even).map s).sum →
      Stage2Spec st (ws_odd ++ ws_even) s := by
  intro ws_odd
  induction ws_odd with
  | nil =>
    intro ws_even st hi S s hne hcur hsum hout halt _ heven hsize
    cases ws_even with
    | nil => exact absurd rfl hne
    | cons w0 rest_even =>
      exact stage2AllEven st w0 rest_even hi S s hcur hsum hout halt heven hsize
  | cons w0 rest_odd ih =>
    intro ws_even st hi S s hne hcur hsum hout halt hodd heven hsize
    have hs0 := hodd w0 List.mem_cons_self
    have hcur0 : st.cur = w0 := by simpa using hcur
    have hLR := st.hLR; have hRn := st.hRn
    cases hnext : rest_odd ++ ws_even with
    | nil =>
      have heq_list : (w0 :: rest_odd) ++ ws_even = [w0] := by simp [hnext]
      have hsz : st.R - st.L + 1 = s w0 := by rw [heq_list] at hsize; simpa using hsize
      refine ⟨st.tree, TreeExtendsBag.of_bag st, ?_⟩
      intro w hw; rw [heq_list, List.mem_singleton] at hw; subst hw
      refine ⟨finInterval n st.L (st.R - st.L + 1) (by omega),
        by rw [finInterval_length]; exact hsz, finInterval_nodup _ _ _ _, ?_⟩
      intro x hx; rw [mem_finInterval] at hx
      have hb := st.hbag_leaf x (by omega) (by omega)
      exact ⟨by omega, by omega, hb.1, hb.2.1.trans hcur0⟩
    | cons w1 tail =>
      have hlist : (w0 :: rest_odd) ++ ws_even = w0 :: w1 :: tail := by simp [hnext]
      have hs1_ge : 1 ≤ s w1 := by
        have hm : w1 ∈ rest_odd ++ ws_even := by rw [hnext]; exact List.mem_cons_self
        rw [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact (hodd w1 (List.mem_cons_of_mem _ h1)).1
        · have := (heven w1 h2).1; omega
      have hw1_out : w1.val < st.L ∨ st.R < w1.val := hout w1 (by rw [hlist]; simp)
      have hsum_w01 : w0.val + w1.val = if (!hi) then S + 1 else S := by
        rw [hlist] at halt; cases hi <;> simp [AltSumList] at halt ⊢ <;> exact halt.1
      have halt_next : AltSumList S (!hi) (rest_odd ++ ws_even) := by
        rw [hlist] at halt; rw [hnext]
        cases hi <;> simp [AltSumList] at halt ⊢ <;> exact halt.2
      have hsz_split : st.R - st.L + 1 = s w0 + ((rest_odd ++ ws_even).map s).sum := by
        simpa [List.cons_append] using hsize
      have htail_pos : 1 ≤ ((rest_odd ++ ws_even).map s).sum := by
        rw [hnext]; simp only [List.map_cons, List.sum_cons]; omega
      let p0 := if hi then (s w0 - 1) / 2 else (s w0 + 1) / 2
      let q0 := if hi then (s w0 + 1) / 2 else (s w0 - 1) / 2
      let L1 := st.L + p0
      let R1 := st.R - q0
      have hLL1 : st.L ≤ L1 := by dsimp [L1]; omega
      have hL1R1 : L1 ≤ R1 := by cases hi <;> dsimp [L1, R1, p0, q0] <;> omega
      have hR1R : R1 ≤ st.R := by dsimp [R1]; omega
      have hsum1 : L1 + R1 = st.cur.val + w1.val := by
        rw [hcur0]; cases hi <;> (dsimp [L1, R1, p0, q0]; simp at hsum hsum_w01; omega)
      obtain ⟨st1, k0, hext01, hcur1, hL1, hR1, hk0_len, hk0_nd, hk0_par⟩ :=
        stepRaw_bundle st w1 L1 R1 hLL1 hL1R1 hR1R hsum1
          (hw1_out.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      have hk0_len' : k0.length = s w0 := by
        cases hi <;> dsimp [L1, R1, p0, q0] at hk0_len <;> omega
      have hne_next : rest_odd ++ ws_even ≠ [] := by rw [hnext]; simp
      obtain ⟨G, hext1G, hleaves_next⟩ :=
        ih ws_even st1 (!hi) S s hne_next
          (by rw [hcur1]; simp [hnext])
          (by rw [hL1, hR1, hsum1, hcur0]; exact hsum_w01)
          (fun w hw => (hout w (List.mem_cons_of_mem _ hw)).elim
            (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          halt_next (fun w hw => hodd w (List.mem_cons_of_mem _ hw)) heven
          (by cases hi <;> dsimp [L1, R1, p0, q0] at hL1 hR1 <;> omega)
      refine ⟨G, hext1G.trans_bag hext01, ?_⟩
      intro w hw
      by_cases hw0 : w = w0
      · subst hw0
        refine ⟨k0, hk0_len', hk0_nd, fun x hx => ?_⟩
        have p := hk0_par x hx
        have hout1 : x.val < st1.L ∨ st1.R < x.val := by rw [hL1, hR1]; exact p.2.2.1
        exact ⟨p.1, p.2.1, by rw [hext1G.root_eq]; exact p.2.2.2.1,
          by rw [hext1G.par_out x hout1, p.2.2.2.2, hcur0]⟩
      · have hw' : w ∈ rest_odd ++ ws_even := by
          rw [List.cons_append, List.mem_cons] at hw
          rcases hw with rfl | h; exact absurd rfl hw0; exact h
        obtain ⟨ls, hlen, hnd, hpar⟩ := hleaves_next w hw'
        exact ⟨ls, hlen, hnd, fun x hx =>
          let p := hpar x hx
          ⟨Nat.le_trans hext01.L_le p.1, Nat.le_trans p.2.1 hext01.R_le, p.2.2.1, p.2.2.2⟩⟩

/-! ### Alternating Chains `altChainL` and `altChainR` -/

mutual
def altChainL (n wL0 wR0 : Nat) : (a : Nat) →
    wL0 + (a + 1) / 2 ≤ n + 1 → wR0 ≤ n → List (Fin (n + 1))
  | 0, _, _ => []
  | a + 1, hL, hR =>
    ⟨wL0, by omega⟩ :: altChainR n (wL0 + 1) wR0 a (by omega) hR

def altChainR (n wL0 wR0 : Nat) : (a : Nat) →
    wL0 + a / 2 ≤ n + 1 → wR0 ≤ n → List (Fin (n + 1))
  | 0, _, _ => []
  | a + 1, hL, hR =>
    ⟨wR0, by omega⟩ :: altChainL n wL0 (wR0 - 1) a (by omega) (by omega)
end

theorem altChainL_length (n : Nat) :
    ∀ (a wL0 wR0 : Nat) (hL : wL0 + (a + 1) / 2 ≤ n + 1) (hR : wR0 ≤ n),
    (altChainL n wL0 wR0 a hL hR).length = a
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | a' + 2, wL0, wR0, hL, hR => by
    simp only [altChainL, altChainR, List.length_cons]
    have := altChainL_length n a' (wL0 + 1) (wR0 - 1) (by omega) (by omega)
    omega

theorem altChainR_length (n wL0 wR0 a : Nat) (hL hR) :
    (altChainR n wL0 wR0 a hL hR).length = a := by
  cases a with
  | zero => rfl
  | succ a' => simp only [altChainR, List.length_cons, altChainL_length]

theorem mem_altChainL (n : Nat) :
    ∀ (a wL0 wR0 : Nat) (hL : wL0 + (a + 1) / 2 ≤ n + 1) (hR : wR0 ≤ n)
      (_hsep : a / 2 ≤ wR0) (x : Fin (n + 1)),
    x ∈ altChainL n wL0 wR0 a hL hR ↔
      (wL0 ≤ x.val ∧ x.val < wL0 + (a + 1) / 2) ∨
      (wR0 + 1 - a / 2 ≤ x.val ∧ x.val ≤ wR0)
  | 0, _, _, _, _, _, _ => by simp [altChainL]; omega
  | 1, wL0, wR0, hL, hR, _, x => by
    simp only [altChainL, altChainR, List.mem_singleton]
    constructor
    · intro h; left; rw [h]; dsimp; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Fin.ext (by dsimp; omega)
      · omega
  | a' + 2, wL0, wR0, hL, hR, hsep, x => by
    have hwR_ge1 : 1 ≤ wR0 := by omega
    simp only [altChainL, altChainR, List.mem_cons]
    rw [mem_altChainL n a' (wL0 + 1) (wR0 - 1) (by omega) (by omega) (by omega) x]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; dsimp; omega
      · right; dsimp; omega
      · left; omega
      · right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · by_cases hx : x.val = wL0
        · left; exact Fin.ext hx
        · right; right; left; omega
      · by_cases hx : x.val = wR0
        · right; left; exact Fin.ext hx
        · right; right; right; omega

theorem mem_altChainR (n wL0 wR0 a : Nat) (hL hR) (hsep : (a + 1) / 2 ≤ wR0) (x : Fin (n + 1)) :
    x ∈ altChainR n wL0 wR0 a hL hR ↔
      (wL0 ≤ x.val ∧ x.val < wL0 + a / 2) ∨
      (wR0 + 1 - (a + 1) / 2 ≤ x.val ∧ x.val ≤ wR0) := by
  cases a with
  | zero => simp [altChainR]; omega
  | succ a' =>
    have hwR_ge1 : 1 ≤ wR0 := by omega
    simp only [altChainR, List.mem_cons]
    rw [mem_altChainL n a' wL0 (wR0 - 1) (by omega) (by omega) (by omega)]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; dsimp; omega
      · left; omega
      · right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; left; omega
      · by_cases hx : x.val = wR0
        · left; exact Fin.ext hx
        · right; right; omega

theorem altChainL_nodup (n : Nat) :
    ∀ (a wL0 wR0 : Nat) (hL : wL0 + (a + 1) / 2 ≤ n + 1) (hR : wR0 ≤ n)
      (_hdisj : wL0 + (a + 1) / 2 ≤ wR0 + 1 - a / 2) (_hsep : a / 2 ≤ wR0),
    (altChainL n wL0 wR0 a hL hR).Nodup
  | 0, _, _, _, _, _, _ => by simp [altChainL]
  | 1, _, _, _, _, _, _ => by simp [altChainL, altChainR]
  | a' + 2, wL0, wR0, hL, hR, hdisj, hsep => by
    have hwR_ge1 : 1 ≤ wR0 := by omega
    simp only [altChainL, altChainR, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, altChainL_nodup n a' (wL0 + 1) (wR0 - 1) (by omega) (by omega) (by omega) (by omega)⟩
    · rintro (h | h)
      · have := congrArg Fin.val h; dsimp at this; omega
      · rw [mem_altChainL n a' (wL0 + 1) (wR0 - 1) _ _ (by omega)] at h
        dsimp at h; omega
    · intro h
      rw [mem_altChainL n a' (wL0 + 1) (wR0 - 1) _ _ (by omega)] at h
      dsimp at h; omega

theorem altChainR_nodup (n wL0 wR0 a : Nat) (hL hR) (hdisj : wL0 + a / 2 ≤ wR0 + 1 - (a + 1) / 2)
    (hsep : (a + 1) / 2 ≤ wR0) :
    (altChainR n wL0 wR0 a hL hR).Nodup := by
  cases a with
  | zero => simp [altChainR]
  | succ a' =>
    have hwR_ge1 : 1 ≤ wR0 := by omega
    simp only [altChainR, List.nodup_cons]
    refine ⟨?_, altChainL_nodup n a' wL0 (wR0 - 1) (by omega) (by omega) (by omega) (by omega)⟩
    intro h
    rw [mem_altChainL n a' wL0 (wR0 - 1) _ _ (by omega)] at h
    dsimp at h; omega

theorem altChainL_altSum (n : Nat) :
    ∀ (a wL0 wR0 : Nat) (hL : wL0 + (a + 1) / 2 ≤ n + 1) (hR : wR0 ≤ n) (_hsep : a / 2 ≤ wR0),
    AltSumList (wL0 + wR0) true (altChainL n wL0 wR0 a hL hR)
  | 0, _, _, _, _, _ => by simp [altChainL, AltSumList]
  | 1, _, _, _, _, _ => by simp [altChainL, altChainR, AltSumList]
  | 2, _, _, _, _, _ => by simp [altChainL, altChainR, AltSumList]
  | a' + 3, wL0, wR0, hL, hR, hsep => by
    have hwR_ge1 : 1 ≤ wR0 := by omega
    have hrec := altChainL_altSum n (a' + 1) (wL0 + 1) (wR0 - 1) (by omega) (by omega) (by omega)
    have hsum : (wL0 + 1) + (wR0 - 1) = wL0 + wR0 := by omega
    rw [hsum] at hrec
    simp only [altChainL, altChainR, AltSumList] at hrec ⊢
    exact ⟨trivial, by omega, hrec⟩

theorem altChainR_altSum (n wL0 wR0 a : Nat) (hL hR) (hpos : 1 ≤ wL0 + wR0) (hsep : (a + 1) / 2 ≤ wR0) :
    AltSumList (wL0 + wR0 - 1) false (altChainR n wL0 wR0 a hL hR) := by
  cases a with
  | zero => simp [altChainR, AltSumList]
  | succ a' =>
    cases a' with
    | zero => simp [altChainR, altChainL, AltSumList]
    | succ a'' =>
      have hwR_ge1 : 1 ≤ wR0 := by omega
      have hrec := altChainL_altSum n (a'' + 1) wL0 (wR0 - 1) (by omega) (by omega) (by omega)
      have hsum : wL0 + (wR0 - 1) = wL0 + wR0 - 1 := by omega
      rw [hsum] at hrec
      simp only [altChainR, altChainL, AltSumList] at hrec ⊢
      exact ⟨by omega, hrec⟩

theorem altChainL_take (n : Nat) :
    ∀ (a M wL0 wR0 : Nat) (ha : a ≤ M) (hL : wL0 + (M + 1) / 2 ≤ n + 1) (hR : wR0 ≤ n),
    (altChainL n wL0 wR0 M hL hR).take a = altChainL n wL0 wR0 a (by omega) hR
  | 0, _, _, _, _, _, _ => by simp [altChainL]
  | 1, M, wL0, wR0, ha, hL, hR => by
    cases M with
    | zero => omega
    | succ M' => simp [altChainL, altChainR]
  | a' + 2, M, wL0, wR0, ha, hL, hR => by
    cases M with
    | zero => omega
    | succ M' =>
      cases M' with
      | zero => omega
      | succ M'' =>
        simp only [altChainL, altChainR, List.take_succ_cons]
        congr 2
        exact altChainL_take n a' M'' (wL0 + 1) (wR0 - 1) (by omega) (by omega) (by omega)

theorem altChainR_take (n wL0 wR0 M a : Nat) (ha : a ≤ M) (hL hR) :
    (altChainR n wL0 wR0 M hL hR).take a = altChainR n wL0 wR0 a (by omega) hR := by
  cases a with
  | zero => simp [altChainR]
  | succ a' =>
    cases M with
    | zero => omega
    | succ M' =>
      simp only [altChainR, List.take_succ_cons]
      congr 1
      exact altChainL_take n a' M' wL0 (wR0 - 1) (by omega) (by omega) (by omega)

theorem altChainL_sum_eq (n : Nat) :
    ∀ (a wL0 wR0 : Nat) (hL : wL0 + (a + 1) / 2 ≤ n + 1) (hR : wR0 ≤ n)
      (hsep : a / 2 ≤ wR0) (s : Fin (n + 1) → Nat),
    ((altChainL n wL0 wR0 a hL hR).map s).sum =
      ((finInterval n wL0 ((a + 1) / 2) hL).map s).sum +
      ((finInterval n (wR0 + 1 - a / 2) (a / 2) (by omega)).map s).sum
  | 0, _, _, _, _, _, _ => by simp [altChainL, finInterval]
  | 1, wL0, wR0, hL, hR, _, s => by
    have h1 : finInterval n wL0 1 hL = [⟨wL0, by omega⟩] := by
      rw [finInterval_succ_left (n := n) (start := wL0) (len := 0) hL, finInterval_zero]
    simp [altChainL, altChainR, h1, finInterval_zero]
  | a' + 2, wL0, wR0, hL, hR, hsep, s => by
    have hwR_ge1 : 1 ≤ wR0 := by omega
    simp only [altChainL, altChainR, List.map_cons, List.sum_cons]
    rw [altChainL_sum_eq n a' (wL0 + 1) (wR0 - 1) (by omega) (by omega) (by omega) s]
    have h1 : finInterval n wL0 ((a' + 2 + 1) / 2) hL =
        ⟨wL0, by omega⟩ :: finInterval n (wL0 + 1) ((a' + 1) / 2) (by omega) := by
      rw [finInterval_eq_of_eq hL (by omega) rfl (show (a' + 2 + 1) / 2 = (a' + 1) / 2 + 1 by omega)]
      exact finInterval_succ_left (by omega)
    have h2 : finInterval n (wR0 + 1 - (a' + 2) / 2) ((a' + 2) / 2) (by omega) =
        finInterval n (wR0 - 1 + 1 - a' / 2) (a' / 2) (by omega) ++ [⟨wR0, by omega⟩] := by
      rw [finInterval_eq_of_eq (by omega) (by omega)
          (show wR0 + 1 - (a' + 2) / 2 = wR0 - 1 + 1 - a' / 2 by omega)
          (show (a' + 2) / 2 = a' / 2 + 1 by omega)]
      rw [finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [h1, h2]
    simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil]
    omega

theorem altChainR_sum_eq (n wL0 wR0 a : Nat) (hL hR) (hsep : (a + 1) / 2 ≤ wR0) (s : Fin (n + 1) → Nat) :
    ((altChainR n wL0 wR0 a hL hR).map s).sum =
      ((finInterval n wL0 (a / 2) hL).map s).sum +
      ((finInterval n (wR0 + 1 - (a + 1) / 2) ((a + 1) / 2) (by omega)).map s).sum := by
  cases a with
  | zero => simp [altChainR, finInterval]
  | succ a' =>
    have hwR_ge1 : 1 ≤ wR0 := by omega
    simp only [altChainR, List.map_cons, List.sum_cons]
    rw [altChainL_sum_eq n a' wL0 (wR0 - 1) (by omega) (by omega) (by omega)]
    have h2 : finInterval n (wR0 + 1 - (a' + 1 + 1) / 2) ((a' + 1 + 1) / 2) (by omega) =
        finInterval n (wR0 - 1 + 1 - a' / 2) (a' / 2) (by omega) ++ [⟨wR0, by omega⟩] := by
      rw [finInterval_eq_of_eq (by omega) (by omega)
          (show wR0 + 1 - (a' + 1 + 1) / 2 = wR0 - 1 + 1 - a' / 2 by omega)
          (show (a' + 1 + 1) / 2 = a' / 2 + 1 by omega)]
      rw [finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [h2]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega

private theorem list_head_eq_of_eq {α : Type} {l1 l2 : List α} (heq : l1 = l2)
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) : l1.head h1 = l2.head h2 := by
  subst heq; rfl

/-- **Lemma 5a (Left Start — Concrete Wrapper)** on `altChainL n wL0 wR0 a` split at `o ≤ a`. -/
theorem stage2Left {n : Nat} (st : BagState n) (wL0 wR0 a o : Nat) (s : Fin (n + 1) → Nat)
    (ha_pos : 1 ≤ a) (_ho_le : o ≤ a)
    (hL_lt : wL0 + (a + 1) / 2 ≤ st.L)
    (hR_gt : st.R < wR0 + 1 - a / 2)
    (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0)
    (hsum : st.L + st.R = wL0 + wR0 + 1)
    (hodd : ∀ w ∈ (altChainL n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le).take o,
      1 ≤ s w ∧ s w % 2 = 1)
    (heven : ∀ w ∈ (altChainL n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le).drop o,
      2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((altChainL n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le).map s).sum) :
    Stage2Spec st (altChainL n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let C := altChainL n wL0 wR0 a (by omega) hR_le
  have hsplit : C.take o ++ C.drop o = C := List.take_append_drop o C
  have hneC : C ≠ [] := by
    intro h; have := congrArg List.length h
    dsimp [C] at this; rw [altChainL_length] at this; omega
  have hne : C.take o ++ C.drop o ≠ [] := by rw [hsplit]; exact hneC
  have hC_head : (C.head hneC).val = wL0 := by
    have hgen : ∀ (m : Nat) (hm : 1 ≤ m) (hLm : wL0 + (m + 1) / 2 ≤ n + 1)
        (h : altChainL n wL0 wR0 m hLm hR_le ≠ []),
        ((altChainL n wL0 wR0 m hLm hR_le).head h).val = wL0 := by
      intro m hm hLm h
      cases m with | zero => omega | succ m' => rfl
    exact hgen a ha_pos _ hneC
  have hhead : (C.take o ++ C.drop o).head hne = st.cur := by
    apply Fin.ext
    rw [list_head_eq_of_eq hsplit hne hneC, hC_head, hcur]
  have hout : ∀ w ∈ C.take o ++ C.drop o, w.val < st.L ∨ st.R < w.val := by
    intro w hw; rw [hsplit] at hw
    rw [mem_altChainL n a wL0 wR0 _ _ (by omega)] at hw
    rcases hw with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have halt : AltSumList (wL0 + wR0) true (C.take o ++ C.drop o) := by
    rw [hsplit]; exact altChainL_altSum n a wL0 wR0 _ _ (by omega)
  have hres := stage2PrefixOddSuffixEven (C.take o) (C.drop o) st true (wL0 + wR0) s hne
    hhead.symm (by simpa using hsum) hout halt hodd heven (by rw [hsplit]; exact hsize)
  rw [hsplit] at hres
  exact hres

/-- **Lemma 5a (Right Start — Concrete Wrapper)** on `altChainR n wL0 wR0 a` split at `o ≤ a`. -/
theorem stage2Right {n : Nat} (st : BagState n) (wL0 wR0 a o : Nat) (s : Fin (n + 1) → Nat)
    (ha_pos : 1 ≤ a) (_ho_le : o ≤ a)
    (hL_lt : wL0 + a / 2 ≤ st.L)
    (hR_gt : st.R < wR0 + 1 - (a + 1) / 2)
    (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0)
    (hsum : st.L + st.R + 1 = wL0 + wR0)
    (hodd : ∀ w ∈ (altChainR n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le).take o,
      1 ≤ s w ∧ s w % 2 = 1)
    (heven : ∀ w ∈ (altChainR n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le).drop o,
      2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((altChainR n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le).map s).sum) :
    Stage2Spec st (altChainR n wL0 wR0 a (by have := st.hLR; have := st.hRn; omega) hR_le) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let C := altChainR n wL0 wR0 a (by omega) hR_le
  have hsplit : C.take o ++ C.drop o = C := List.take_append_drop o C
  have hneC : C ≠ [] := by
    intro h; have := congrArg List.length h
    dsimp [C] at this; rw [altChainR_length] at this; omega
  have hne : C.take o ++ C.drop o ≠ [] := by rw [hsplit]; exact hneC
  have hC_head : (C.head hneC).val = wR0 := by
    have hgen : ∀ (m : Nat) (hm : 1 ≤ m) (hLm : wL0 + m / 2 ≤ n + 1)
        (h : altChainR n wL0 wR0 m hLm hR_le ≠ []),
        ((altChainR n wL0 wR0 m hLm hR_le).head h).val = wR0 := by
      intro m hm hLm h
      cases m with | zero => omega | succ m' => rfl
    exact hgen a ha_pos _ hneC
  have hhead : (C.take o ++ C.drop o).head hne = st.cur := by
    apply Fin.ext
    rw [list_head_eq_of_eq hsplit hne hneC, hC_head, hcur]
  have hout : ∀ w ∈ C.take o ++ C.drop o, w.val < st.L ∨ st.R < w.val := by
    intro w hw; rw [hsplit] at hw
    rw [mem_altChainR n wL0 wR0 a _ _ (by omega)] at hw
    rcases hw with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have halt : AltSumList (wL0 + wR0 - 1) false (C.take o ++ C.drop o) := by
    rw [hsplit]; exact altChainR_altSum n wL0 wR0 a _ _ (by omega) (by omega)
  have hres := stage2PrefixOddSuffixEven (C.take o) (C.drop o) st false (wL0 + wR0 - 1) s hne
    hhead.symm (by simp; omega) hout halt hodd heven (by rw [hsplit]; exact hsize)
  rw [hsplit] at hres
  exact hres

/-- Convenience wrapper for Lemma 5a (All-Even Left) on `finInterval wL0 kL ++ finInterval (wR0+1-kR) kR`. -/
theorem stage2AllEvenLeftIntervals {n : Nat} (st : BagState n) (wL0 wR0 kL kR : Nat) (s : Fin (n + 1) → Nat)
    (hkL : 1 ≤ kL) (hbal : kR ≤ kL ∧ kL ≤ kR + 1)
    (hL_lt : wL0 + kL ≤ st.L) (hR_gt : st.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0) (hsum : st.L + st.R = wL0 + wR0 + 1)
    (heven : ∀ w ∈ finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) kR (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum) :
    Stage2Spec st
      (finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) kR (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  have haL : (kL + kR + 1) / 2 = kL := by omega
  have haR : (kL + kR) / 2 = kR := by omega
  have hres := stage2Left st wL0 wR0 (kL + kR) 0 s (by omega) (Nat.zero_le _)
    (by omega) (by omega) hR_le hcur hsum (by simp)
    (by
      intro w hw; simp at hw
      rw [mem_altChainL n (kL + kR) wL0 wR0 _ _ (by omega)] at hw
      apply heven w; simp only [List.mem_append, mem_finInterval]; omega)
    (by rw [altChainL_sum_eq n (kL + kR) wL0 wR0 _ _ (by omega)]; simpa [haL, haR] using hsize)
  exact hres.ofSublist (fun w hw => by
    simp only [List.mem_append, mem_finInterval] at hw
    rw [mem_altChainL n (kL + kR) wL0 wR0 _ _ (by omega)]; omega)

/-- Convenience wrapper for Lemma 5a (All-Even Right) on `finInterval wL0 kL ++ finInterval (wR0+1-kR) kR`. -/
theorem stage2AllEvenRightIntervals {n : Nat} (st : BagState n) (wL0 wR0 kL kR : Nat) (s : Fin (n + 1) → Nat)
    (hkR : 1 ≤ kR) (hbal : kL ≤ kR ∧ kR ≤ kL + 1)
    (hL_lt : wL0 + kL ≤ st.L) (hR_gt : st.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0) (hsum : st.L + st.R + 1 = wL0 + wR0)
    (heven : ∀ w ∈ finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) kR (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum) :
    Stage2Spec st
      (finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) kR (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  have haL : (kL + kR) / 2 = kL := by omega
  have haR : (kL + kR + 1) / 2 = kR := by omega
  have hres := stage2Right st wL0 wR0 (kL + kR) 0 s (by omega) (Nat.zero_le _)
    (by omega) (by omega) hR_le hcur hsum (by simp)
    (by
      intro w hw; simp at hw
      rw [mem_altChainR n wL0 wR0 (kL + kR) _ _ (by omega)] at hw
      apply heven w; simp only [List.mem_append, mem_finInterval]; omega)
    (by rw [altChainR_sum_eq n wL0 wR0 (kL + kR) _ _ (by omega)]; simpa [haL, haR] using hsize)
  exact hres.ofSublist (fun w hw => by
    simp only [List.mem_append, mem_finInterval] at hw
    rw [mem_altChainR n wL0 wR0 (kL + kR) _ _ (by omega)]; omega)

/-! ## 4. Lemma 5b: 5-Step Offset-2 Opening Gadget (Left & Right Mirror) -/

private theorem stage2LeftPlus2_open3 {n : Nat} (st : BagState n) (wL0 wR0 : Nat)
    (sL0 : Nat) (hsL0_ge : 2 ≤ sL0) (hsL0_ev : sL0 % 2 = 0)
    (hL_lt : wL0 + 2 ≤ st.L) (hR_gt : st.R < wR0) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0 + 1) (hsum : st.L + st.R = wL0 + wR0 + 2)
    (hsz : sL0 + 3 ≤ st.R - st.L + 1) :
    let vL0 : Fin (n + 1) := ⟨wL0, by have := st.hLR; have := st.hRn; omega⟩
    let vL1 : Fin (n + 1) := ⟨wL0 + 1, by have := st.hLR; have := st.hRn; omega⟩
    let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
    ∃ (st3 : BagState n) (k1 k2 k3 : List (Fin (n + 1))),
      BagExtends st st3 ∧
      st3.cur = vR0 ∧
      st3.L = st.L + sL0 / 2 ∧
      st3.R = st.R - 2 - sL0 / 2 ∧
      k1.length = 1 ∧ k1.Nodup ∧
      (∀ x ∈ k1, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st3.L ∨ st3.R < x.val) ∧
        x ≠ st3.tree.root ∧ st3.tree.par x = vL1) ∧
      k2.length = 1 ∧ k2.Nodup ∧
      (∀ x ∈ k2, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st3.L ∨ st3.R < x.val) ∧
        x ≠ st3.tree.root ∧ st3.tree.par x = vR0) ∧
      k3.length = sL0 ∧ k3.Nodup ∧
      (∀ x ∈ k3, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st3.L ∨ st3.R < x.val) ∧
        x ≠ st3.tree.root ∧ st3.tree.par x = vL0) := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  have hcur_eq : st.cur = vL1 := Fin.ext hcur
  obtain ⟨st1, k1, hext01, hcur1, hL1, hR1, hk1_len, hk1_nd, hk1_par⟩ :=
    stepRaw_bundle st vR0 st.L (st.R - 1) (Nat.le_refl _) (by omega) (by omega)
      (by rw [hcur]; dsimp [vR0]; omega) (Or.inr (by dsimp [vR0]; omega))
  obtain ⟨st2, k2, hext12, hcur2, hL2, hR2, hk2_len, hk2_nd, hk2_par⟩ :=
    stepRaw_bundle st1 vL0 st.L (st.R - 2) (by omega) (by omega) (by omega)
      (by rw [hcur1]; dsimp [vR0, vL0]; omega) (Or.inl (by dsimp [vL0]; omega))
  obtain ⟨st3, k3, hext23, hcur3, hL3, hR3, hk3_len, hk3_nd, hk3_par⟩ :=
    stepRaw_bundle st2 vR0 (st.L + sL0 / 2) (st.R - 2 - sL0 / 2)
      (by omega) (by omega) (by omega)
      (by rw [hcur2]; dsimp [vL0, vR0]; omega) (Or.inr (by dsimp [vR0]; omega))
  have hext02 := hext01.trans hext12
  have hext13 := hext12.trans hext23
  refine ⟨st3, k1, k2, k3, hext02.trans hext23, hcur3, hL3, hR3,
    by omega, hk1_nd, ?_, by omega, hk2_nd, ?_, by omega, hk3_nd, ?_⟩
  · intro x hx; have p := hk1_par x hx
    have hout1 : x.val < st1.L ∨ st1.R < x.val := by rw [hL1, hR1]; exact p.2.2.1
    exact ⟨p.1, p.2.1,
      hout1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext13.L_le))
                 (fun h => Or.inr (Nat.lt_of_le_of_lt hext13.R_le h)),
      by rw [hext13.root_eq]; exact p.2.2.2.1, by rw [hext13.par_out x hout1, p.2.2.2.2, hcur_eq]⟩
  · intro x hx; have p := hk2_par x hx
    have hout2 : x.val < st2.L ∨ st2.R < x.val := by rw [hL2, hR2]; exact p.2.2.1
    exact ⟨Nat.le_trans hext01.L_le p.1, Nat.le_trans p.2.1 hext01.R_le,
      hout2.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext23.L_le))
                 (fun h => Or.inr (Nat.lt_of_le_of_lt hext23.R_le h)),
      by rw [hext23.root_eq]; exact p.2.2.2.1, by rw [hext23.par_out x hout2, p.2.2.2.2, hcur1]⟩
  · intro x hx; have p := hk3_par x hx
    exact ⟨Nat.le_trans hext02.L_le p.1, Nat.le_trans p.2.1 hext02.R_le,
      by rw [hL3, hR3]; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2.trans hcur2⟩

private theorem stage2LeftPlus2_21 {n : Nat} (st : BagState n) (wL0 wR0 : Nat) (s : Fin (n + 1) → Nat)
    (hL_lt : wL0 + 2 ≤ st.L) (hR_gt : st.R < wR0) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0 + 1) (hsum : st.L + st.R = wL0 + wR0 + 2)
    (heven : ∀ w ∈ finInterval n wL0 2 (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n wR0 1 (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 2 (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n wR0 1 (by omega)).map s).sum) :
    Stage2Spec st
      (finInterval n wL0 2 (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n wR0 1 (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  have hsL0 := heven vL0 (by simp [mem_finInterval, vL0])
  have hsL1 := heven vL1 (by simp [mem_finInterval, vL1])
  have hsR0 := heven vR0 (by simp [mem_finInterval, vR0])
  let sL0 := s vL0; let sL1 := s vL1; let sR0 := s vR0
  have hsz_tot : st.R - st.L + 1 = sL0 + sL1 + sR0 := by
    have h1 : finInterval n wL0 2 (by omega) = [vL0, vL1] := by
      rw [finInterval_succ_left (by omega), finInterval_succ_left (by omega), finInterval_zero]
    have h2 : finInterval n wR0 1 (by omega) = [vR0] := by
      rw [finInterval_succ_left (by omega), finInterval_zero]
    rw [h1, h2] at hsize; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
    dsimp [sL0, sL1, sR0]; omega
  obtain ⟨st3, k1, k2, k3, hext03, hcur3, hL3, hR3, hk1_len, hk1_nd, hk1_par, hk2_len, hk2_nd, hk2_par, hk3_len, hk3_nd, hk3_par⟩ :=
    stage2LeftPlus2_open3 st wL0 wR0 sL0 hsL0.1 hsL0.2 hL_lt hR_gt hR_le hcur hsum (by omega)
  obtain ⟨st4, k4, hext34, hcur4, hL4, hR4, hk4_len, hk4_nd, hk4_par⟩ :=
    stepRaw_bundle st3 vL1 (st3.L + sR0 / 2) (st3.R - (sR0 / 2 - 1))
      (by omega) (by omega) (by omega)
      (by rw [hcur3]; dsimp [vR0, vL1]; omega) (Or.inl (by dsimp [vL1]; omega))
  have hext04 := hext03.trans hext34
  have hLR4 := st4.hLR; have hRn4 := st4.hRn
  refine ⟨st4.tree, (TreeExtendsBag.of_bag st4).trans_bag hext04, fun w hw => ?_⟩
  have hcases : w = vL0 ∨ w = vR0 ∨ w = vL1 := by
    simp only [List.mem_append, mem_finInterval] at hw
    rcases hw with ⟨_, _⟩ | ⟨_, _⟩
    · by_cases h : w.val = wL0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr (Fin.ext (by dsimp [vL1]; omega)))
    · exact Or.inr (Or.inl (Fin.ext (by dsimp [vR0]; omega)))
  rcases hcases with rfl | rfl | rfl
  · refine ⟨k3, hk3_len, hk3_nd, fun x hx => ?_⟩
    have p := hk3_par x hx
    exact ⟨p.1, p.2.1, by rw [hext34.root_eq]; exact p.2.2.2.1, by rw [hext34.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · refine ⟨k2 ++ k4, by rw [List.length_append]; change k2.length + k4.length = sR0; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk2_nd, hk4_nd, fun a ha b hb hab => ?_⟩
      subst hab; have p2 := hk2_par a ha; have p4 := hk4_par a hb
      rcases p2.2.2.1 with h | h <;> omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx2 | hx4
      · have p := hk2_par x hx2
        exact ⟨p.1, p.2.1, by rw [hext34.root_eq]; exact p.2.2.2.1, by rw [hext34.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk4_par x hx4
        exact ⟨Nat.le_trans hext03.L_le p.1, Nat.le_trans p.2.1 hext03.R_le, p.2.2.2.1, p.2.2.2.2.trans hcur3⟩
  · let rem4 := finInterval n st4.L (st4.R - st4.L + 1) (by omega)
    refine ⟨k1 ++ rem4, by rw [List.length_append, finInterval_length]; change k1.length + (st4.R - st4.L + 1) = sL1; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk1_nd, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
      subst hab; have p1 := hk1_par a ha; rw [mem_finInterval] at hb
      have hL34 := hext34.L_le; have hR34 := hext34.R_le
      rcases p1.2.2.1 with h | h <;> omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx1 | hxr
      · have p := hk1_par x hx1
        exact ⟨p.1, p.2.1, by rw [hext34.root_eq]; exact p.2.2.2.1, by rw [hext34.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · rw [mem_finInterval] at hxr
        have hb := st4.hbag_leaf x (by omega) (by omega)
        have hL04 := hext04.L_le; have hR04 := hext04.R_le
        exact ⟨by omega, by omega, hb.1, hb.2.1.trans hcur4⟩

private theorem stage2LeftPlus2_31 {n : Nat} (st : BagState n) (wL0 wR0 : Nat) (s : Fin (n + 1) → Nat)
    (hL_lt : wL0 + 3 ≤ st.L) (hR_gt : st.R < wR0) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0 + 1) (hsum : st.L + st.R = wL0 + wR0 + 2)
    (heven : ∀ w ∈ finInterval n wL0 3 (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n wR0 1 (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 3 (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n wR0 1 (by omega)).map s).sum)
    (hsR0_ge4 : 4 ≤ s ⟨wR0, by omega⟩) :
    Stage2Spec st
      (finInterval n wL0 3 (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n wR0 1 (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vL2 : Fin (n + 1) := ⟨wL0 + 2, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  have hsL0 := heven vL0 (by simp [mem_finInterval, vL0])
  have hsL1 := heven vL1 (by simp [mem_finInterval, vL1])
  have hsL2 := heven vL2 (by simp [mem_finInterval, vL2])
  have hsR0 := heven vR0 (by simp [mem_finInterval, vR0])
  let sL0 := s vL0; let sL1 := s vL1; let sL2 := s vL2; let sR0 := s vR0
  have hsR0_4 : 4 ≤ sR0 := hsR0_ge4
  have hsz_tot : st.R - st.L + 1 = sL0 + sL1 + sL2 + sR0 := by
    have h1 : finInterval n wL0 3 (by omega) = [vL0, vL1, vL2] := by
      rw [finInterval_succ_left (by omega), finInterval_succ_left (by omega),
          finInterval_succ_left (by omega), finInterval_zero]
    have h2 : finInterval n wR0 1 (by omega) = [vR0] := by
      rw [finInterval_succ_left (by omega), finInterval_zero]
    rw [h1, h2] at hsize; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
    dsimp [sL0, sL1, sL2, sR0]; omega
  obtain ⟨st3, k1, k2, k3, hext03, hcur3, hL3, hR3, hk1_len, hk1_nd, hk1_par, hk2_len, hk2_nd, hk2_par, hk3_len, hk3_nd, hk3_par⟩ :=
    stage2LeftPlus2_open3 st wL0 wR0 sL0 hsL0.1 hsL0.2 (by omega) hR_gt hR_le hcur hsum (by omega)
  obtain ⟨st4, k4, hext34, hcur4, hL4, hR4, hk4_len, hk4_nd, hk4_par⟩ :=
    stepRaw_bundle st3 vL2 (st3.L + 2) st3.R (by omega) (by omega) (Nat.le_refl _)
      (by rw [hcur3]; dsimp [vR0, vL2]; omega) (Or.inl (by dsimp [vL2]; omega))
  obtain ⟨st5, k5, hext45, hcur5, hL5, hR5, hk5_len, hk5_nd, hk5_par⟩ :=
    stepRaw_bundle st4 vR0 (st4.L + sL2 / 2) (st4.R - sL2 / 2) (by omega) (by omega) (by omega)
      (by rw [hcur4]; dsimp [vL2, vR0]; omega) (Or.inr (by dsimp [vR0]; omega))
  obtain ⟨st6, k6, hext56, hcur6, hL6, hR6, hk6_len, hk6_nd, hk6_par⟩ :=
    stepRaw_bundle st5 vL1 (st5.L + (sR0 / 2 - 2)) (st5.R - (sR0 / 2 - 1)) (by omega) (by omega) (by omega)
      (by rw [hcur5]; dsimp [vR0, vL1]; omega) (Or.inl (by dsimp [vL1]; omega))
  have hext04 := hext03.trans hext34
  have hext05 := hext04.trans hext45
  have hext06 := hext05.trans hext56
  have hext36 := (hext34.trans hext45).trans hext56
  have hLR6 := st6.hLR; have hRn6 := st6.hRn
  refine ⟨st6.tree, (TreeExtendsBag.of_bag st6).trans_bag hext06, fun w hw => ?_⟩
  have hcases : w = vL0 ∨ w = vL2 ∨ w = vR0 ∨ w = vL1 := by
    simp only [List.mem_append, mem_finInterval] at hw
    rcases hw with ⟨_, _⟩ | ⟨_, _⟩
    · by_cases h : w.val = wL0
      · exact Or.inl (Fin.ext h)
      · by_cases h' : w.val = wL0 + 1
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h')))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp [vL2]; omega)))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [vR0]; omega))))
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨k3, hk3_len, hk3_nd, fun x hx => ?_⟩
    have p := hk3_par x hx
    exact ⟨p.1, p.2.1, by rw [hext36.root_eq]; exact p.2.2.2.1, by rw [hext36.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · refine ⟨k5, by change k5.length = sL2; omega, hk5_nd, fun x hx => ?_⟩
    have p := hk5_par x hx
    have hout5 : x.val < st5.L ∨ st5.R < x.val := by rw [hL5, hR5]; exact p.2.2.1
    exact ⟨Nat.le_trans hext04.L_le p.1, Nat.le_trans p.2.1 hext04.R_le,
      by rw [hext56.root_eq]; exact p.2.2.2.1, by rw [hext56.par_out x hout5, p.2.2.2.2, hcur4]⟩
  · refine ⟨k2 ++ k4 ++ k6,
      by rw [List.length_append, List.length_append]; change k2.length + k4.length + k6.length = sR0; omega, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hk2_nd, hk4_nd, fun a ha b hb hab => ?_⟩, hk6_nd, fun a ha b hb hab => ?_⟩
      · subst hab; have p2 := hk2_par a ha; have p4 := hk4_par a hb
        rcases p2.2.2.1 with h | h <;> omega
      · subst hab; have p6 := hk6_par a hb; rw [List.mem_append] at ha
        rcases ha with ha2 | ha4
        · have p2 := hk2_par a ha2; have hext35 := hext34.trans hext45
          have hL35 := hext35.L_le; have hR35 := hext35.R_le
          rcases p2.2.2.1 with h | h <;> omega
        · have p4 := hk4_par a ha4; have hL45 := hext45.L_le; have hR45 := hext45.R_le
          rcases p4.2.2.1 with h | h <;> omega
    · intro x hx; rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx2 | hx4) | hx6
      · have p := hk2_par x hx2
        exact ⟨p.1, p.2.1, by rw [hext36.root_eq]; exact p.2.2.2.1, by rw [hext36.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk4_par x hx4; have hext46 := hext45.trans hext56
        have hout4 : x.val < st4.L ∨ st4.R < x.val := by rw [hL4, hR4]; exact p.2.2.1
        exact ⟨Nat.le_trans hext03.L_le p.1, Nat.le_trans p.2.1 hext03.R_le,
          by rw [hext46.root_eq]; exact p.2.2.2.1, by rw [hext46.par_out x hout4, p.2.2.2.2, hcur3]⟩
      · have p := hk6_par x hx6
        exact ⟨Nat.le_trans hext05.L_le p.1, Nat.le_trans p.2.1 hext05.R_le, p.2.2.2.1, p.2.2.2.2.trans hcur5⟩
  · let rem6 := finInterval n st6.L (st6.R - st6.L + 1) (by omega)
    refine ⟨k1 ++ rem6, by rw [List.length_append, finInterval_length]; change k1.length + (st6.R - st6.L + 1) = sL1; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk1_nd, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
      subst hab; have p1 := hk1_par a ha; rw [mem_finInterval] at hb
      have hL36 := hext36.L_le; have hR36 := hext36.R_le
      rcases p1.2.2.1 with h | h <;> omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx1 | hxr
      · have p := hk1_par x hx1
        exact ⟨p.1, p.2.1, by rw [hext36.root_eq]; exact p.2.2.2.1, by rw [hext36.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · rw [mem_finInterval] at hxr
        have hb := st6.hbag_leaf x (by omega) (by omega)
        have hL06 := hext06.L_le; have hR06 := hext06.R_le
        exact ⟨by omega, by omega, hb.1, hb.2.1.trans hcur6⟩

private theorem stage2LeftPlus2_open5 {n : Nat} (st : BagState n) (wL0 wR0 : Nat)
    (sL0 sL1 sR0 : Nat)
    (hsL0_ge : 2 ≤ sL0) (hsL0_ev : sL0 % 2 = 0)
    (hsL1_ge : 2 ≤ sL1) (hsL1_ev : sL1 % 2 = 0)
    (hsR0_ge : 2 ≤ sR0) (hsR0_ev : sR0 % 2 = 0)
    (hL_lt : wL0 + 2 ≤ st.L) (hR_gt : st.R < wR0 - 1) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0 + 1) (hsum : st.L + st.R = wL0 + wR0 + 2)
    (hsz : sL0 + sL1 + sR0 + 1 ≤ st.R - st.L + 1) :
    let vL0 : Fin (n + 1) := ⟨wL0, by have := st.hLR; have := st.hRn; omega⟩
    let vL1 : Fin (n + 1) := ⟨wL0 + 1, by have := st.hLR; have := st.hRn; omega⟩
    let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
    let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
    ∃ (st5 : BagState n),
      BagExtends st st5 ∧
      st5.cur = vR1 ∧
      st5.L + st5.R + 1 = (wL0 + 2) + (wR0 - 1) ∧
      st5.R - st5.L + 1 = (st.R - st.L + 1) - (sL0 + sL1 + sR0) ∧
      ∀ (G : GracefulParentTree n), TreeExtendsBag st5 G →
        (∃ ls : List (Fin (n + 1)), ls.length = sL0 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vL0) ∧
        (∃ ls : List (Fin (n + 1)), ls.length = sR0 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vR0) ∧
        (∃ ls : List (Fin (n + 1)), ls.length = sL1 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vL1) := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  obtain ⟨st3, k1, k2, k3, hext03, hcur3, hL3, hR3, hk1_len, hk1_nd, hk1_par, hk2_len, hk2_nd, hk2_par, hk3_len, hk3_nd, hk3_par⟩ :=
    stage2LeftPlus2_open3 st wL0 wR0 sL0 hsL0_ge hsL0_ev hL_lt (by omega) hR_le hcur hsum (by omega)
  obtain ⟨st4, k4, hext34, hcur4, hL4, hR4, hk4_len, hk4_nd, hk4_par⟩ :=
    stepRaw_bundle st3 vL1 (st3.L + sR0 / 2) (st3.R - (sR0 / 2 - 1))
      (by omega) (by omega) (by omega)
      (by rw [hcur3]; dsimp [vR0, vL1]; omega) (Or.inl (by dsimp [vL1]; omega))
  obtain ⟨st5, k5, hext45, hcur5, hL5, hR5, hk5_len, hk5_nd, hk5_par⟩ :=
    stepRaw_bundle st4 vR1 (st4.L + (sL1 / 2 - 1)) (st4.R - sL1 / 2)
      (by omega) (by omega) (by omega)
      (by rw [hcur4]; dsimp [vL1, vR1]; omega) (Or.inr (by dsimp [vR1]; omega))
  have hext04 := hext03.trans hext34
  have hext05 := hext04.trans hext45
  have hext35 := hext34.trans hext45
  refine ⟨st5, hext05, hcur5, by omega, by omega, fun G hext5G => ?_⟩
  have hext3G := hext5G.trans_bag hext35
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨k3, hk3_len, hk3_nd, fun x hx => ?_⟩
    have p := hk3_par x hx
    exact ⟨p.1, p.2.1, by rw [hext3G.root_eq]; exact p.2.2.2.1, by rw [hext3G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · refine ⟨k2 ++ k4, by rw [List.length_append]; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk2_nd, hk4_nd, fun a ha b hb hab => ?_⟩
      subst hab; have p2 := hk2_par a ha; have p4 := hk4_par a hb
      exact disj_of_nested_out p2.2.2.1 (Nat.le_refl _) (Nat.le_refl _) p4.1 p4.2.1
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx2 | hx4
      · have p := hk2_par x hx2
        exact ⟨p.1, p.2.1, by rw [hext3G.root_eq]; exact p.2.2.2.1, by rw [hext3G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk4_par x hx4; have hext4G := hext5G.trans_bag hext45
        have hout4 : x.val < st4.L ∨ st4.R < x.val := by rw [hL4, hR4]; exact p.2.2.1
        exact ⟨Nat.le_trans hext03.L_le p.1, Nat.le_trans p.2.1 hext03.R_le,
          by rw [hext4G.root_eq]; exact p.2.2.2.1, by rw [hext4G.par_out x hout4, p.2.2.2.2, hcur3]⟩
  · refine ⟨k1 ++ k5, by rw [List.length_append]; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk1_nd, hk5_nd, fun a ha b hb hab => ?_⟩
      subst hab; have p1 := hk1_par a ha; have p5 := hk5_par a hb
      exact disj_of_nested_out p1.2.2.1 hext34.L_le hext34.R_le p5.1 p5.2.1
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx1 | hx5
      · have p := hk1_par x hx1
        exact ⟨p.1, p.2.1, by rw [hext3G.root_eq]; exact p.2.2.2.1, by rw [hext3G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk5_par x hx5
        have hout5 : x.val < st5.L ∨ st5.R < x.val := by rw [hL5, hR5]; exact p.2.2.1
        exact ⟨Nat.le_trans hext04.L_le p.1, Nat.le_trans p.2.1 hext04.R_le,
          by rw [hext5G.root_eq]; exact p.2.2.2.1, by rw [hext5G.par_out x hout5, p.2.2.2.2, hcur4]⟩

private theorem stage2LeftPlus2_kR2_bal2 {n : Nat} (st5 : BagState n) (wL0 wR0 kL kR : Nat)
    (s : Fin (n + 1) → Nat)
    (hkR : 2 ≤ kR) (hkL_eq : kL = kR + 2)
    (hL_lt : wL0 + kL ≤ st5.L) (hR_gt : st5.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur5 : st5.cur = ⟨wR0 - 1, by omega⟩)
    (hsum5 : st5.L + st5.R + 1 = (wL0 + 2) + (wR0 - 1))
    (heven : ∀ w ∈ finInterval n (wL0 + 2) (kL - 2) (by have := st5.hLR; have := st5.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) (kR - 1) (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsz5 : st5.R - st5.L + 1 =
      ((finInterval n (wL0 + 2) (kL - 2) (by have := st5.hLR; have := st5.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)).map s).sum) :
    Stage2Spec st5
      (finInterval n (wL0 + 2) (kL - 2) (by have := st5.hLR; have := st5.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)) s := by
  have hLR5 := st5.hLR; have hRn5 := st5.hRn
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  let vL2 : Fin (n + 1) := ⟨wL0 + 2, by omega⟩
  let vL3 : Fin (n + 1) := ⟨wL0 + 3, by omega⟩
  have hsR1 := heven vR1 (by simp [mem_finInterval, vR1]; omega)
  have hsL2 := heven vL2 (by simp [mem_finInterval, vL2]; omega)
  have hsL3 := heven vL3 (by simp [mem_finInterval, vL3]; omega)
  have hWL5_peel : ((finInterval n (wL0 + 2) (kL - 2) (by omega)).map s).sum =
      s vL2 + ((finInterval n (wL0 + 3) (kL - 3) (by omega)).map s).sum := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kL - 2 = (kL - 3) + 1 by omega),
        finInterval_succ_left (by omega)]; simp [vL2]
  have hWL5_ge : s vL3 ≤ ((finInterval n (wL0 + 3) (kL - 3) (by omega)).map s).sum := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kL - 3 = (kL - 4) + 1 by omega),
        finInterval_succ_left (by omega)]; simp [vL3]
  have hWR5_peel : ((finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)).map s).sum =
      ((finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)).map s).sum + s vR1 := by
    have h1 : finInterval n (wR0 + 1 - kR) (kR - 1) (by omega) =
        finInterval n (wR0 + 1 - kR) (kR - 2) (by omega) ++ [vR1] := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kR - 1 = (kR - 2) + 1 by omega),
          finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp [vR1]; omega)
    rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]; rfl
  obtain ⟨st6, kR1, kL2, hext56, hcur6, hL6, hR6, hsum6, hkR1_len, hkR1_nd, hkR1_par, hkL2_len, hkL2_nd, hkL2_par⟩ :=
    evenPairRL_bundle st5 vL2 vL3 (s vR1) (s vL2) hsR1.1 hsR1.2 hsL2.1 hsL2.2 (by omega)
      (by rw [hcur5]; dsimp [vL2]; omega) (by rw [hcur5]; dsimp [vL3]; omega)
      (Or.inl (by dsimp [vL2]; omega)) (Or.inl (by dsimp [vL3]; omega))
  have hsz6 : st6.R - st6.L + 1 =
      ((finInterval n (wL0 + 3) (kL - 3) (by omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)).map s).sum := by omega
  obtain ⟨G, hext6G, hrem_leaves⟩ :=
    stage2AllEvenLeftIntervals st6 (wL0 + 3) (wR0 - 2) (kL - 3) (kR - 2) s
      (by omega) (by omega) (by have := hext56.L_le; omega) (by have := hext56.R_le; omega) (by omega)
      (by rw [hcur6]) (by omega)
      (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega)
      (by
        rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 - 2 + 1 - (kR - 2) = wR0 + 1 - kR by omega) rfl]
        exact hsz6)
  refine ⟨G, hext6G.trans_bag hext56, fun w hw => ?_⟩
  by_cases hR' : w = vR1
  · subst hR'
    refine ⟨kR1, hkR1_len, hkR1_nd, fun x hx => ?_⟩
    have p := hkR1_par x hx
    exact ⟨p.1, p.2.1, by rw [hext6G.root_eq]; exact p.2.2.2.1, by rw [hext6G.par_out x p.2.2.1, p.2.2.2.2, hcur5]⟩
  · by_cases hL2' : w = vL2
    · subst hL2'
      refine ⟨kL2, hkL2_len, hkL2_nd, fun x hx => ?_⟩
      have p := hkL2_par x hx
      exact ⟨p.1, p.2.1, by rw [hext6G.root_eq]; exact p.2.2.2.1, by rw [hext6G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
    · obtain ⟨ls, hlen, hnd, hpar⟩ := hrem_leaves w (by
        simp only [List.mem_append, mem_finInterval] at hw ⊢
        have hnR1 : w.val ≠ wR0 - 1 := fun h => hR' (Fin.ext h)
        have hn2 : w.val ≠ wL0 + 2 := fun h => hL2' (Fin.ext h)
        omega)
      exact ⟨ls, hlen, hnd, fun x hx =>
        let p := hpar x hx
        ⟨Nat.le_trans hext56.L_le p.1, Nat.le_trans p.2.1 hext56.R_le, p.2.2.1, p.2.2.2⟩⟩

private theorem stage2LeftPlus2_kR2 {n : Nat} (st : BagState n) (wL0 wR0 kL kR : Nat) (s : Fin (n + 1) → Nat)
    (hkL : 2 ≤ kL) (hkR : 2 ≤ kR) (hbal : kR ≤ kL ∧ kL ≤ kR + 2)
    (hL_lt : wL0 + kL ≤ st.L) (hR_gt : st.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0 + 1) (hsum : st.L + st.R = wL0 + wR0 + 2)
    (heven : ∀ w ∈ finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) kR (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum) :
    Stage2Spec st
      (finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) kR (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  have hsL0 := heven vL0 (by simp [mem_finInterval, vL0]; omega)
  have hsL1 := heven vL1 (by simp [mem_finInterval, vL1]; omega)
  have hsR0 := heven vR0 (by simp [mem_finInterval, vR0]; omega)
  have hsR1 := heven vR1 (by simp [mem_finInterval, vR1]; omega)
  let sL0 := s vL0; let sL1 := s vL1; let sR0 := s vR0; let sR1 := s vR1
  have hWL_peel : ((finInterval n wL0 kL (by omega)).map s).sum =
      sL0 + sL1 + ((finInterval n (wL0 + 2) (kL - 2) (by omega)).map s).sum := by
    have h1 : finInterval n wL0 kL (by omega) =
        vL0 :: vL1 :: finInterval n (wL0 + 2) (kL - 2) (by omega) := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kL = ((kL - 2) + 1) + 1 by omega),
          finInterval_succ_left (by omega), finInterval_succ_left (by omega)]
    rw [h1]; simp only [List.map_cons, List.sum_cons]; dsimp [sL0, sL1]; omega
  have hWR_peel : ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum =
      ((finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)).map s).sum + sR0 := by
    have h1 : finInterval n (wR0 + 1 - kR) kR (by omega) =
        finInterval n (wR0 + 1 - kR) (kR - 1) (by omega) ++ [vR0] := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kR = (kR - 1) + 1 by omega),
          finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp [vR0]; omega)
    rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]; rfl
  have hWR_rem_ge : sR1 ≤ ((finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)).map s).sum := by
    have h1 : finInterval n (wR0 + 1 - kR) (kR - 1) (by omega) =
        finInterval n (wR0 + 1 - kR) (kR - 2) (by omega) ++ [vR1] := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kR - 1 = (kR - 2) + 1 by omega),
          finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp [vR1]; omega)
    rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    dsimp [sR1]; omega
  have hsz_tot : st.R - st.L + 1 =
      sL0 + sL1 + sR0 +
      ((finInterval n (wL0 + 2) (kL - 2) (by omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)).map s).sum := by omega
  obtain ⟨st5, hext05, hcur5, hsum5, hsz5_sub, hlift3⟩ :=
    stage2LeftPlus2_open5 st wL0 wR0 sL0 sL1 sR0 hsL0.1 hsL0.2 hsL1.1 hsL1.2 hsR0.1 hsR0.2
      (by omega) (by omega) hR_le hcur hsum (by omega)
  have hsz5 : st5.R - st5.L + 1 =
      ((finInterval n (wL0 + 2) (kL - 2) (by omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)).map s).sum := by omega
  have hspec5 : Stage2Spec st5
      (finInterval n (wL0 + 2) (kL - 2) (by omega) ++
       finInterval n (wR0 + 1 - kR) (kR - 1) (by omega)) s := by
    by_cases hbal2 : kL ≤ kR + 1
    · have hspec5' := stage2AllEvenRightIntervals st5 (wL0 + 2) (wR0 - 1) (kL - 2) (kR - 1) s
        (by omega) (by omega) (by have := hext05.L_le; omega) (by have := hext05.R_le; omega) (by omega)
        (by rw [hcur5]) hsum5
        (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega)
        (by
          rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 - 1 + 1 - (kR - 1) = wR0 + 1 - kR by omega) rfl]
          exact hsz5)
      rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 - 1 + 1 - (kR - 1) = wR0 + 1 - kR by omega) rfl] at hspec5'
      exact hspec5'
    · exact stage2LeftPlus2_kR2_bal2 st5 wL0 wR0 kL kR s hkR (by omega)
        (by have := hext05.L_le; omega) (by have := hext05.R_le; omega) hR_le hcur5 hsum5
        (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega) hsz5
  obtain ⟨G, hext5G, hrem_leaves⟩ := hspec5
  have ⟨hlL0, hlR0, hlL1⟩ := hlift3 G hext5G
  refine ⟨G, hext5G.trans_bag hext05, fun w hw => ?_⟩
  by_cases hw0 : w = vL0
  · subst hw0; exact hlL0
  · by_cases hwR : w = vR0
    · subst hwR; exact hlR0
    · by_cases hw1 : w = vL1
      · subst hw1; exact hlL1
      · obtain ⟨ls, hlen, hnd, hpar⟩ := hrem_leaves w (by
          simp only [List.mem_append, mem_finInterval] at hw ⊢
          have hn0 : w.val ≠ wL0 := fun h => hw0 (Fin.ext h)
          have hnR : w.val ≠ wR0 := fun h => hwR (Fin.ext h)
          have hn1 : w.val ≠ wL0 + 1 := fun h => hw1 (Fin.ext h)
          omega)
        exact ⟨ls, hlen, hnd, fun x hx =>
          let p := hpar x hx
          ⟨Nat.le_trans hext05.L_le p.1, Nat.le_trans p.2.1 hext05.R_le, p.2.2.1, p.2.2.2⟩⟩

/-- **Lemma 5b(1) (Left Offset-2 Start)**: `cur = wL0 + 1`, `L + R = wL0 + wR0 + 2`,
    `kL ≥ 2, kR ≥ 1, kR ≤ kL ≤ kR + 2`, all `s w ≥ 2` even, and `s wR0 ≥ 4` when `(kL, kR) = (3, 1)`. -/
theorem stage2FromLeftPlus2 {n : Nat} (st : BagState n) (wL0 wR0 kL kR : Nat) (s : Fin (n + 1) → Nat)
    (hkL : 2 ≤ kL) (hkR : 1 ≤ kR) (hbal : kR ≤ kL ∧ kL ≤ kR + 2)
    (hL_lt : wL0 + kL ≤ st.L) (hR_gt : st.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wL0 + 1) (hsum : st.L + st.R = wL0 + wR0 + 2)
    (heven : ∀ w ∈ finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) kR (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum)
    (h31 : kL = 3 → kR = 1 → 4 ≤ s ⟨wR0, by omega⟩) :
    Stage2Spec st
      (finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) kR (by omega)) s := by
  by_cases hkR1 : kR = 1
  · subst hkR1
    have hrew : wR0 + 1 - 1 = wR0 := by omega
    by_cases hkL2 : kL = 2
    · subst hkL2
      simpa [hrew] using stage2LeftPlus2_21 st wL0 wR0 s hL_lt (by omega) hR_le hcur hsum
        (by simpa [hrew] using heven) (by simpa [hrew] using hsize)
    · have hkL3 : kL = 3 := by omega
      subst hkL3
      simpa [hrew] using stage2LeftPlus2_31 st wL0 wR0 s hL_lt (by omega) hR_le hcur hsum
        (by simpa [hrew] using heven) (by simpa [hrew] using hsize) (h31 rfl rfl)
  · exact stage2LeftPlus2_kR2 st wL0 wR0 kL kR s hkL (by omega) hbal hL_lt hR_gt hR_le hcur hsum heven hsize

private theorem stage2RightMinus2_open3 {n : Nat} (st : BagState n) (wL0 wR0 : Nat)
    (sR0 : Nat) (hsR0_ge : 2 ≤ sR0) (hsR0_ev : sR0 % 2 = 0)
    (hL_lt : wL0 + 1 ≤ st.L) (_hR_gt : st.R < wR0 - 1) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0 - 1) (hsum : st.L + st.R + 2 = wL0 + wR0)
    (hsz : sR0 + 3 ≤ st.R - st.L + 1) :
    let vL0 : Fin (n + 1) := ⟨wL0, by have := st.hLR; have := st.hRn; omega⟩
    let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
    let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
    ∃ (st3 : BagState n) (k1 k2 k3 : List (Fin (n + 1))),
      BagExtends st st3 ∧
      st3.cur = vL0 ∧
      st3.L = st.L + 2 + sR0 / 2 ∧
      st3.R = st.R - sR0 / 2 ∧
      k1.length = 1 ∧ k1.Nodup ∧
      (∀ x ∈ k1, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st3.L ∨ st3.R < x.val) ∧
        x ≠ st3.tree.root ∧ st3.tree.par x = vR1) ∧
      k2.length = 1 ∧ k2.Nodup ∧
      (∀ x ∈ k2, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st3.L ∨ st3.R < x.val) ∧
        x ≠ st3.tree.root ∧ st3.tree.par x = vL0) ∧
      k3.length = sR0 ∧ k3.Nodup ∧
      (∀ x ∈ k3, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st3.L ∨ st3.R < x.val) ∧
        x ≠ st3.tree.root ∧ st3.tree.par x = vR0) := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  have hcur_eq : st.cur = vR1 := Fin.ext hcur
  obtain ⟨st1, k1, hext01, hcur1, hL1, hR1, hk1_len, hk1_nd, hk1_par⟩ :=
    stepRaw_bundle st vL0 (st.L + 1) st.R (by omega) (by omega) (Nat.le_refl _)
      (by rw [hcur]; dsimp [vL0]; omega) (Or.inl (by dsimp [vL0]; omega))
  obtain ⟨st2, k2, hext12, hcur2, hL2, hR2, hk2_len, hk2_nd, hk2_par⟩ :=
    stepRaw_bundle st1 vR0 (st.L + 2) st.R (by omega) (by omega) (by omega)
      (by rw [hcur1]; dsimp [vL0, vR0]; omega) (Or.inr (by dsimp [vR0]; omega))
  obtain ⟨st3, k3, hext23, hcur3, hL3, hR3, hk3_len, hk3_nd, hk3_par⟩ :=
    stepRaw_bundle st2 vL0 (st.L + 2 + sR0 / 2) (st.R - sR0 / 2)
      (by omega) (by omega) (by omega)
      (by rw [hcur2]; dsimp [vR0, vL0]; omega) (Or.inl (by dsimp [vL0]; omega))
  have hext02 := hext01.trans hext12
  have hext13 := hext12.trans hext23
  refine ⟨st3, k1, k2, k3, hext02.trans hext23, hcur3, hL3, hR3,
    by omega, hk1_nd, ?_, by omega, hk2_nd, ?_, by omega, hk3_nd, ?_⟩
  · intro x hx; have p := hk1_par x hx
    have hout1 : x.val < st1.L ∨ st1.R < x.val := by rw [hL1, hR1]; exact p.2.2.1
    exact ⟨p.1, p.2.1,
      hout1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext13.L_le))
                 (fun h => Or.inr (Nat.lt_of_le_of_lt hext13.R_le h)),
      by rw [hext13.root_eq]; exact p.2.2.2.1, by rw [hext13.par_out x hout1, p.2.2.2.2, hcur_eq]⟩
  · intro x hx; have p := hk2_par x hx
    have hout2 : x.val < st2.L ∨ st2.R < x.val := by rw [hL2, hR2]; exact p.2.2.1
    exact ⟨Nat.le_trans hext01.L_le p.1, Nat.le_trans p.2.1 hext01.R_le,
      hout2.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hext23.L_le))
                 (fun h => Or.inr (Nat.lt_of_le_of_lt hext23.R_le h)),
      by rw [hext23.root_eq]; exact p.2.2.2.1, by rw [hext23.par_out x hout2, p.2.2.2.2, hcur1]⟩
  · intro x hx; have p := hk3_par x hx
    exact ⟨Nat.le_trans hext02.L_le p.1, Nat.le_trans p.2.1 hext02.R_le,
      by rw [hL3, hR3]; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2.trans hcur2⟩

private theorem stage2RightMinus2_12 {n : Nat} (st : BagState n) (wL0 wR0 : Nat) (s : Fin (n + 1) → Nat)
    (hL_lt : wL0 + 1 ≤ st.L) (hR_gt : st.R < wR0 - 1) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0 - 1) (hsum : st.L + st.R + 2 = wL0 + wR0)
    (heven : ∀ w ∈ finInterval n wL0 1 (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 - 1) 2 (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 1 (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 - 1) 2 (by omega)).map s).sum) :
    Stage2Spec st
      (finInterval n wL0 1 (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 - 1) 2 (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  have hsL0 := heven vL0 (by simp [mem_finInterval, vL0])
  have hsR0 := heven vR0 (by simp [mem_finInterval, vR0]; omega)
  have hsR1 := heven vR1 (by simp [mem_finInterval, vR1])
  let sL0 := s vL0; let sR0 := s vR0; let sR1 := s vR1
  have hsz_tot : st.R - st.L + 1 = sL0 + sR0 + sR1 := by
    have h1 : finInterval n wL0 1 (by omega) = [vL0] := by
      rw [finInterval_succ_left (by omega), finInterval_zero]
    have h2 : finInterval n (wR0 - 1) 2 (by omega) = [vR1, vR0] := by
      rw [finInterval_succ_left (by omega), finInterval_succ_left (by omega), finInterval_zero]
      congr 1; congr 1; exact Fin.ext (by dsimp [vR0]; omega)
    rw [h1, h2] at hsize; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
    dsimp [sL0, sR0, sR1]; omega
  obtain ⟨st3, k1, k2, k3, hext03, hcur3, hL3, hR3, hk1_len, hk1_nd, hk1_par, hk2_len, hk2_nd, hk2_par, hk3_len, hk3_nd, hk3_par⟩ :=
    stage2RightMinus2_open3 st wL0 wR0 sR0 hsR0.1 hsR0.2 hL_lt hR_gt hR_le hcur hsum (by omega)
  obtain ⟨st4, k4, hext34, hcur4, hL4, hR4, hk4_len, hk4_nd, hk4_par⟩ :=
    stepRaw_bundle st3 vR1 (st3.L + (sL0 / 2 - 1)) (st3.R - sL0 / 2)
      (by omega) (by omega) (by omega)
      (by rw [hcur3]; dsimp [vL0, vR1]; omega) (Or.inr (by dsimp [vR1]; omega))
  have hext04 := hext03.trans hext34
  have hLR4 := st4.hLR; have hRn4 := st4.hRn
  refine ⟨st4.tree, (TreeExtendsBag.of_bag st4).trans_bag hext04, fun w hw => ?_⟩
  have hcases : w = vR0 ∨ w = vL0 ∨ w = vR1 := by
    simp only [List.mem_append, mem_finInterval] at hw
    rcases hw with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inr (Or.inl (Fin.ext (by dsimp [vL0]; omega)))
    · by_cases h : w.val = wR0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr (Fin.ext (by dsimp [vR1]; omega)))
  rcases hcases with rfl | rfl | rfl
  · refine ⟨k3, hk3_len, hk3_nd, fun x hx => ?_⟩
    have p := hk3_par x hx
    exact ⟨p.1, p.2.1, by rw [hext34.root_eq]; exact p.2.2.2.1, by rw [hext34.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · refine ⟨k2 ++ k4, by rw [List.length_append]; change k2.length + k4.length = sL0; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk2_nd, hk4_nd, fun a ha b hb hab => ?_⟩
      subst hab; have p2 := hk2_par a ha; have p4 := hk4_par a hb
      rcases p2.2.2.1 with h | h <;> omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx2 | hx4
      · have p := hk2_par x hx2
        exact ⟨p.1, p.2.1, by rw [hext34.root_eq]; exact p.2.2.2.1, by rw [hext34.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk4_par x hx4
        exact ⟨Nat.le_trans hext03.L_le p.1, Nat.le_trans p.2.1 hext03.R_le, p.2.2.2.1, p.2.2.2.2.trans hcur3⟩
  · let rem4 := finInterval n st4.L (st4.R - st4.L + 1) (by omega)
    refine ⟨k1 ++ rem4, by rw [List.length_append, finInterval_length]; change k1.length + (st4.R - st4.L + 1) = sR1; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk1_nd, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
      subst hab; have p1 := hk1_par a ha; rw [mem_finInterval] at hb
      have hL34 := hext34.L_le; have hR34 := hext34.R_le
      rcases p1.2.2.1 with h | h <;> omega
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx1 | hxr
      · have p := hk1_par x hx1
        exact ⟨p.1, p.2.1, by rw [hext34.root_eq]; exact p.2.2.2.1, by rw [hext34.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · rw [mem_finInterval] at hxr
        have hb := st4.hbag_leaf x (by omega) (by omega)
        have hL04 := hext04.L_le; have hR04 := hext04.R_le
        exact ⟨by omega, by omega, hb.1, hb.2.1.trans hcur4⟩

private theorem stage2RightMinus2_13_steps {n : Nat} (st : BagState n) (wL0 wR0 sL0 sR0 sR1 sR2 : Nat)
    (hsL0_4 : 4 ≤ sL0) (hsL0_ev : sL0 % 2 = 0)
    (hsR0_ge : 2 ≤ sR0) (hsR0_ev : sR0 % 2 = 0)
    (hsR1_ge : 2 ≤ sR1) (hsR1_ev : sR1 % 2 = 0)
    (hsR2_ge : 2 ≤ sR2) (hsR2_ev : sR2 % 2 = 0)
    (hL_lt : wL0 + 1 ≤ st.L) (hR_gt : st.R < wR0 - 2) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0 - 1) (hsum : st.L + st.R + 2 = wL0 + wR0)
    (hsz_tot : st.R - st.L + 1 = sL0 + sR0 + sR1 + sR2) :
    let vL0 : Fin (n + 1) := ⟨wL0, by have := st.hLR; have := st.hRn; omega⟩
    let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
    let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
    let vR2 : Fin (n + 1) := ⟨wR0 - 2, by omega⟩
    ∃ (G : GracefulParentTree n),
      TreeExtendsBag st G ∧
      (∃ ls : List (Fin (n + 1)), ls.length = sR0 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vR0) ∧
      (∃ ls : List (Fin (n + 1)), ls.length = sR2 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vR2) ∧
      (∃ ls : List (Fin (n + 1)), ls.length = sL0 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vL0) ∧
      (∃ ls : List (Fin (n + 1)), ls.length = sR1 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vR1) := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  let vR2 : Fin (n + 1) := ⟨wR0 - 2, by omega⟩
  obtain ⟨st3, k1, k2, k3, hext03, hcur3, hL3, hR3, hk1_len, hk1_nd, hk1_par, hk2_len, hk2_nd, hk2_par, hk3_len, hk3_nd, hk3_par⟩ :=
    stage2RightMinus2_open3 st wL0 wR0 sR0 hsR0_ge hsR0_ev hL_lt (by omega) hR_le hcur hsum (by omega)
  obtain ⟨st4, k4, hext34, hcur4, hL4, hR4, hk4_len, hk4_nd, hk4_par⟩ :=
    stepRaw_bundle st3 vR2 st3.L (st3.R - 2) (Nat.le_refl _) (by omega) (by omega)
      (by rw [hcur3]; dsimp [vL0, vR2]; omega) (Or.inr (by dsimp [vR2]; omega))
  obtain ⟨st5, k5, hext45, hcur5, hL5, hR5, hk5_len, hk5_nd, hk5_par⟩ :=
    stepRaw_bundle st4 vL0 (st4.L + sR2 / 2) (st4.R - sR2 / 2) (by omega) (by omega) (by omega)
      (by rw [hcur4]; dsimp [vR2, vL0]; omega) (Or.inl (by dsimp [vL0]; omega))
  obtain ⟨st6, k6, hext56, hcur6, hL6, hR6, hk6_len, hk6_nd, hk6_par⟩ :=
    stepRaw_bundle st5 vR1 (st5.L + (sL0 / 2 - 1)) (st5.R - (sL0 / 2 - 2)) (by omega) (by omega) (by omega)
      (by rw [hcur5]; dsimp [vL0, vR1]; omega) (Or.inr (by dsimp [vR1]; omega))
  have hk5_len' : k5.length = sR2 := by have := st4.hLR; omega
  have hk246_len : (k2 ++ k4 ++ k6).length = sL0 := by rw [List.length_append, List.length_append]; omega
  have hk1rem_len : k1.length + (st6.R - st6.L + 1) = sR1 := by omega
  have hext04 := hext03.trans hext34
  have hext05 := hext04.trans hext45
  have hext06 := hext05.trans hext56
  have hext36 := (hext34.trans hext45).trans hext56
  have hLR6 := st6.hLR; have hRn6 := st6.hRn
  refine ⟨st6.tree, (TreeExtendsBag.of_bag st6).trans_bag hext06, ?_, ?_, ?_, ?_⟩
  · refine ⟨k3, hk3_len, hk3_nd, fun x hx => ?_⟩
    have p := hk3_par x hx
    exact ⟨p.1, p.2.1, by rw [hext36.root_eq]; exact p.2.2.2.1, by rw [hext36.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · refine ⟨k5, hk5_len', hk5_nd, fun x hx => ?_⟩
    have p := hk5_par x hx
    have hout5 : x.val < st5.L ∨ st5.R < x.val := by rw [hL5, hR5]; exact p.2.2.1
    exact ⟨Nat.le_trans hext04.L_le p.1, Nat.le_trans p.2.1 hext04.R_le,
      by rw [hext56.root_eq]; exact p.2.2.2.1, by rw [hext56.par_out x hout5, p.2.2.2.2, hcur4]⟩
  · refine ⟨k2 ++ k4 ++ k6, hk246_len, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hk2_nd, hk4_nd, fun a ha b hb hab => ?_⟩, hk6_nd, fun a ha b hb hab => ?_⟩
      · subst hab; have p2 := hk2_par a ha; have p4 := hk4_par a hb
        exact disj_of_nested_out p2.2.2.1 (Nat.le_refl _) (Nat.le_refl _) p4.1 p4.2.1
      · subst hab; have p6 := hk6_par a hb; rw [List.mem_append] at ha
        rcases ha with ha2 | ha4
        · have p2 := hk2_par a ha2; have hext35 := hext34.trans hext45
          exact disj_of_nested_out p2.2.2.1 hext35.L_le hext35.R_le p6.1 p6.2.1
        · have p4 := hk4_par a ha4
          exact disj_of_nested_out (by rw [hL4, hR4]; exact p4.2.2.1) hext45.L_le hext45.R_le p6.1 p6.2.1
    · intro x hx; rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx2 | hx4) | hx6
      · have p := hk2_par x hx2
        exact ⟨p.1, p.2.1, by rw [hext36.root_eq]; exact p.2.2.2.1, by rw [hext36.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk4_par x hx4; have hext46 := hext45.trans hext56
        have hout4 : x.val < st4.L ∨ st4.R < x.val := by rw [hL4, hR4]; exact p.2.2.1
        exact ⟨Nat.le_trans hext03.L_le p.1, Nat.le_trans p.2.1 hext03.R_le,
          by rw [hext46.root_eq]; exact p.2.2.2.1, by rw [hext46.par_out x hout4, p.2.2.2.2, hcur3]⟩
      · have p := hk6_par x hx6
        exact ⟨Nat.le_trans hext05.L_le p.1, Nat.le_trans p.2.1 hext05.R_le, p.2.2.2.1, p.2.2.2.2.trans hcur5⟩
  · let rem6 := finInterval n st6.L (st6.R - st6.L + 1) (by omega)
    refine ⟨k1 ++ rem6, by rw [List.length_append, finInterval_length]; exact hk1rem_len, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk1_nd, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
      subst hab; have p1 := hk1_par a ha; rw [mem_finInterval] at hb
      exact disj_of_nested_out p1.2.2.1 hext36.L_le hext36.R_le hb.1 (by omega)
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx1 | hxr
      · have p := hk1_par x hx1
        exact ⟨p.1, p.2.1, by rw [hext36.root_eq]; exact p.2.2.2.1, by rw [hext36.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · rw [mem_finInterval] at hxr
        have hb := st6.hbag_leaf x hxr.1 (by omega)
        exact ⟨Nat.le_trans hext06.L_le hxr.1, Nat.le_trans (by omega) hext06.R_le, hb.1, hb.2.1.trans hcur6⟩

private theorem stage2RightMinus2_13 {n : Nat} (st : BagState n) (wL0 wR0 : Nat) (s : Fin (n + 1) → Nat)
    (hL_lt : wL0 + 1 ≤ st.L) (hR_gt : st.R < wR0 - 2) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0 - 1) (hsum : st.L + st.R + 2 = wL0 + wR0)
    (heven : ∀ w ∈ finInterval n wL0 1 (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 - 2) 3 (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 1 (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 - 2) 3 (by omega)).map s).sum)
    (hsL0_ge4 : 4 ≤ s ⟨wL0, by have := st.hLR; have := st.hRn; omega⟩) :
    Stage2Spec st
      (finInterval n wL0 1 (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 - 2) 3 (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  let vR2 : Fin (n + 1) := ⟨wR0 - 2, by omega⟩
  have hsL0 := heven vL0 (by simp [mem_finInterval, vL0])
  have hsR0 := heven vR0 (by simp [mem_finInterval, vR0]; omega)
  have hsR1 := heven vR1 (by simp [mem_finInterval, vR1]; omega)
  have hsR2 := heven vR2 (by simp [mem_finInterval, vR2])
  have hsz_tot : st.R - st.L + 1 = s vL0 + s vR0 + s vR1 + s vR2 := by
    have h1 : finInterval n wL0 1 (by omega) = [vL0] := by
      rw [finInterval_succ_left (by omega), finInterval_zero]
    have h2 : finInterval n (wR0 - 2) 3 (by omega) = [vR2, vR1, vR0] := by
      rw [finInterval_succ_left (by omega), finInterval_succ_left (by omega),
          finInterval_succ_left (by omega), finInterval_zero]
      congr 1; congr 1
      · exact Fin.ext (by dsimp [vR1]; omega)
      · congr 1; exact Fin.ext (by dsimp [vR0]; omega)
    rw [h1, h2] at hsize; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize; omega
  obtain ⟨G, hext, hR0, hR2, hL0, hR1⟩ :=
    stage2RightMinus2_13_steps st wL0 wR0 (s vL0) (s vR0) (s vR1) (s vR2)
      hsL0_ge4 hsL0.2 hsR0.1 hsR0.2 hsR1.1 hsR1.2 hsR2.1 hsR2.2 hL_lt hR_gt hR_le hcur hsum hsz_tot
  refine ⟨G, hext, fun w hw => ?_⟩
  have hcases : w = vR0 ∨ w = vR2 ∨ w = vL0 ∨ w = vR1 := by
    simp only [List.mem_append, mem_finInterval] at hw
    rcases hw with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [vL0]; omega))))
    · by_cases h : w.val = wR0
      · exact Or.inl (Fin.ext h)
      · by_cases h' : w.val = wR0 - 1
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h')))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp [vR2]; omega)))
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hR0
  · exact hR2
  · exact hL0
  · exact hR1

private theorem stage2RightMinus2_open5 {n : Nat} (st : BagState n) (wL0 wR0 : Nat)
    (sL0 sR0 sR1 : Nat)
    (hsL0_ge : 2 ≤ sL0) (hsL0_ev : sL0 % 2 = 0)
    (hsR0_ge : 2 ≤ sR0) (hsR0_ev : sR0 % 2 = 0)
    (hsR1_ge : 2 ≤ sR1) (hsR1_ev : sR1 % 2 = 0)
    (hL_lt : wL0 + 2 ≤ st.L) (hR_gt : st.R < wR0 - 1) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0 - 1) (hsum : st.L + st.R + 2 = wL0 + wR0)
    (hsz : sL0 + sR0 + sR1 + 1 ≤ st.R - st.L + 1) :
    let vL0 : Fin (n + 1) := ⟨wL0, by have := st.hLR; have := st.hRn; omega⟩
    let vL1 : Fin (n + 1) := ⟨wL0 + 1, by have := st.hLR; have := st.hRn; omega⟩
    let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
    let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
    ∃ (st5 : BagState n),
      BagExtends st st5 ∧
      st5.cur = vL1 ∧
      st5.L + st5.R = (wL0 + 1) + (wR0 - 2) + 1 ∧
      st5.R - st5.L + 1 = (st.R - st.L + 1) - (sL0 + sR0 + sR1) ∧
      ∀ (G : GracefulParentTree n), TreeExtendsBag st5 G →
        (∃ ls : List (Fin (n + 1)), ls.length = sR0 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vR0) ∧
        (∃ ls : List (Fin (n + 1)), ls.length = sL0 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vL0) ∧
        (∃ ls : List (Fin (n + 1)), ls.length = sR1 ∧ ls.Nodup ∧ ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ x ≠ G.root ∧ G.par x = vR1) := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  obtain ⟨st3, k1, k2, k3, hext03, hcur3, hL3, hR3, hk1_len, hk1_nd, hk1_par, hk2_len, hk2_nd, hk2_par, hk3_len, hk3_nd, hk3_par⟩ :=
    stage2RightMinus2_open3 st wL0 wR0 sR0 hsR0_ge hsR0_ev (by omega) hR_gt hR_le hcur hsum (by omega)
  obtain ⟨st4, k4, hext34, hcur4, hL4, hR4, hk4_len, hk4_nd, hk4_par⟩ :=
    stepRaw_bundle st3 vR1 (st3.L + (sL0 / 2 - 1)) (st3.R - sL0 / 2)
      (by omega) (by omega) (by omega)
      (by rw [hcur3]; dsimp [vL0, vR1]; omega) (Or.inr (by dsimp [vR1]; omega))
  obtain ⟨st5, k5, hext45, hcur5, hL5, hR5, hk5_len, hk5_nd, hk5_par⟩ :=
    stepRaw_bundle st4 vL1 (st4.L + sR1 / 2) (st4.R - (sR1 / 2 - 1))
      (by omega) (by omega) (by omega)
      (by rw [hcur4]; dsimp [vR1, vL1]; omega) (Or.inl (by dsimp [vL1]; omega))
  have hext04 := hext03.trans hext34
  have hext05 := hext04.trans hext45
  have hext35 := hext34.trans hext45
  refine ⟨st5, hext05, hcur5, by omega, by omega, fun G hext5G => ?_⟩
  have hext3G := hext5G.trans_bag hext35
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨k3, hk3_len, hk3_nd, fun x hx => ?_⟩
    have p := hk3_par x hx
    exact ⟨p.1, p.2.1, by rw [hext3G.root_eq]; exact p.2.2.2.1, by rw [hext3G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · refine ⟨k2 ++ k4, by rw [List.length_append]; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk2_nd, hk4_nd, fun a ha b hb hab => ?_⟩
      subst hab; have p2 := hk2_par a ha; have p4 := hk4_par a hb
      exact disj_of_nested_out p2.2.2.1 (Nat.le_refl _) (Nat.le_refl _) p4.1 p4.2.1
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx2 | hx4
      · have p := hk2_par x hx2
        exact ⟨p.1, p.2.1, by rw [hext3G.root_eq]; exact p.2.2.2.1, by rw [hext3G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk4_par x hx4; have hext4G := hext5G.trans_bag hext45
        have hout4 : x.val < st4.L ∨ st4.R < x.val := by rw [hL4, hR4]; exact p.2.2.1
        exact ⟨Nat.le_trans hext03.L_le p.1, Nat.le_trans p.2.1 hext03.R_le,
          by rw [hext4G.root_eq]; exact p.2.2.2.1, by rw [hext4G.par_out x hout4, p.2.2.2.2, hcur3]⟩
  · refine ⟨k1 ++ k5, by rw [List.length_append]; omega, ?_, ?_⟩
    · rw [List.nodup_append]; refine ⟨hk1_nd, hk5_nd, fun a ha b hb hab => ?_⟩
      subst hab; have p1 := hk1_par a ha; have p5 := hk5_par a hb
      exact disj_of_nested_out p1.2.2.1 hext34.L_le hext34.R_le p5.1 p5.2.1
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx1 | hx5
      · have p := hk1_par x hx1
        exact ⟨p.1, p.2.1, by rw [hext3G.root_eq]; exact p.2.2.2.1, by rw [hext3G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · have p := hk5_par x hx5
        have hout5 : x.val < st5.L ∨ st5.R < x.val := by rw [hL5, hR5]; exact p.2.2.1
        exact ⟨Nat.le_trans hext04.L_le p.1, Nat.le_trans p.2.1 hext04.R_le,
          by rw [hext5G.root_eq]; exact p.2.2.2.1, by rw [hext5G.par_out x hout5, p.2.2.2.2, hcur4]⟩

private theorem stage2RightMinus2_kL2_bal2 {n : Nat} (st5 : BagState n) (wL0 wR0 kL kR : Nat)
    (s : Fin (n + 1) → Nat)
    (hkL : 2 ≤ kL) (hkR_eq : kR = kL + 2)
    (hL_lt : wL0 + kL ≤ st5.L) (hR_gt : st5.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur5 : st5.cur = ⟨wL0 + 1, by have := st5.hLR; have := st5.hRn; omega⟩)
    (hsum5 : st5.L + st5.R = (wL0 + 1) + (wR0 - 2) + 1)
    (heven : ∀ w ∈ finInterval n (wL0 + 1) (kL - 1) (by have := st5.hLR; have := st5.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) (kR - 2) (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsz5 : st5.R - st5.L + 1 =
      ((finInterval n (wL0 + 1) (kL - 1) (by have := st5.hLR; have := st5.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)).map s).sum) :
    Stage2Spec st5
      (finInterval n (wL0 + 1) (kL - 1) (by have := st5.hLR; have := st5.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)) s := by
  have hLR5 := st5.hLR; have hRn5 := st5.hRn
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vR2 : Fin (n + 1) := ⟨wR0 - 2, by omega⟩
  let vR3 : Fin (n + 1) := ⟨wR0 - 3, by omega⟩
  have hsL1 := heven vL1 (by simp [mem_finInterval, vL1]; omega)
  have hsR2 := heven vR2 (by simp [mem_finInterval, vR2]; omega)
  have hsR3 := heven vR3 (by simp [mem_finInterval, vR3]; omega)
  have hWL5_peel : ((finInterval n (wL0 + 1) (kL - 1) (by omega)).map s).sum =
      s vL1 + ((finInterval n (wL0 + 2) (kL - 2) (by omega)).map s).sum := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kL - 1 = (kL - 2) + 1 by omega),
        finInterval_succ_left (by omega)]; simp [vL1]
  have hWR5_peel : ((finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)).map s).sum =
      ((finInterval n (wR0 + 1 - kR) (kR - 3) (by omega)).map s).sum + s vR2 := by
    have h1 : finInterval n (wR0 + 1 - kR) (kR - 2) (by omega) =
        finInterval n (wR0 + 1 - kR) (kR - 3) (by omega) ++ [vR2] := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kR - 2 = (kR - 3) + 1 by omega),
          finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp [vR2]; omega)
    rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]; rfl
  have hWR5_ge : s vR3 ≤ ((finInterval n (wR0 + 1 - kR) (kR - 3) (by omega)).map s).sum := by
    have h1 : finInterval n (wR0 + 1 - kR) (kR - 3) (by omega) =
        finInterval n (wR0 + 1 - kR) (kR - 4) (by omega) ++ [vR3] := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kR - 3 = (kR - 4) + 1 by omega),
          finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp [vR3]; omega)
    rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  obtain ⟨st6, kL1, kR2, hext56, hcur6, hL6, hR6, hsum6, hkL1_len, hkL1_nd, hkL1_par, hkR2_len, hkR2_nd, hkR2_par⟩ :=
    evenPairLR_bundle st5 vR2 vR3 (s vL1) (s vR2) hsL1.1 hsL1.2 hsR2.1 hsR2.2 (by omega)
      (by rw [hcur5]; dsimp [vR2]; omega) (by rw [hcur5]; dsimp [vR3]; omega)
      (Or.inr (by dsimp [vR2]; omega)) (Or.inr (by dsimp [vR3]; omega))
  have hsz6 : st6.R - st6.L + 1 =
      ((finInterval n (wL0 + 2) (kL - 2) (by omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 3) (by omega)).map s).sum := by omega
  obtain ⟨G, hext6G, hrem_leaves⟩ :=
    stage2AllEvenRightIntervals st6 (wL0 + 2) (wR0 - 3) (kL - 2) (kR - 3) s
      (by omega) (by omega) (by have := hext56.L_le; omega) (by have := hext56.R_le; omega) (by omega)
      (by rw [hcur6]) (by omega)
      (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega)
      (by
        rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 - 3 + 1 - (kR - 3) = wR0 + 1 - kR by omega) rfl]
        exact hsz6)
  refine ⟨G, hext6G.trans_bag hext56, fun w hw => ?_⟩
  by_cases hL1' : w = vL1
  · subst hL1'
    refine ⟨kL1, hkL1_len, hkL1_nd, fun x hx => ?_⟩
    have p := hkL1_par x hx
    exact ⟨p.1, p.2.1, by rw [hext6G.root_eq]; exact p.2.2.2.1, by rw [hext6G.par_out x p.2.2.1, p.2.2.2.2, hcur5]⟩
  · by_cases hR2' : w = vR2
    · subst hR2'
      refine ⟨kR2, hkR2_len, hkR2_nd, fun x hx => ?_⟩
      have p := hkR2_par x hx
      exact ⟨p.1, p.2.1, by rw [hext6G.root_eq]; exact p.2.2.2.1, by rw [hext6G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
    · obtain ⟨ls, hlen, hnd, hpar⟩ := hrem_leaves w (by
        simp only [List.mem_append, mem_finInterval] at hw ⊢
        have hnL1 : w.val ≠ wL0 + 1 := fun h => hL1' (Fin.ext h)
        have hnR2 : w.val ≠ wR0 - 2 := fun h => hR2' (Fin.ext h)
        omega)
      exact ⟨ls, hlen, hnd, fun x hx =>
        let p := hpar x hx
        ⟨Nat.le_trans hext56.L_le p.1, Nat.le_trans p.2.1 hext56.R_le, p.2.2.1, p.2.2.2⟩⟩

private theorem stage2RightMinus2_kL2 {n : Nat} (st : BagState n) (wL0 wR0 kL kR : Nat) (s : Fin (n + 1) → Nat)
    (hkL : 2 ≤ kL) (hkR : 2 ≤ kR) (hbal : kL ≤ kR ∧ kR ≤ kL + 2)
    (hL_lt : wL0 + kL ≤ st.L) (hR_gt : st.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0 - 1) (hsum : st.L + st.R + 2 = wL0 + wR0)
    (heven : ∀ w ∈ finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) kR (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum) :
    Stage2Spec st
      (finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) kR (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let vL0 : Fin (n + 1) := ⟨wL0, by omega⟩
  let vL1 : Fin (n + 1) := ⟨wL0 + 1, by omega⟩
  let vR0 : Fin (n + 1) := ⟨wR0, by omega⟩
  let vR1 : Fin (n + 1) := ⟨wR0 - 1, by omega⟩
  have hsL0 := heven vL0 (by simp [mem_finInterval, vL0]; omega)
  have hsL1 := heven vL1 (by simp [mem_finInterval, vL1]; omega)
  have hsR0 := heven vR0 (by simp [mem_finInterval, vR0]; omega)
  have hsR1 := heven vR1 (by simp [mem_finInterval, vR1]; omega)
  let sL0 := s vL0; let sL1 := s vL1; let sR0 := s vR0; let sR1 := s vR1
  have hWL_peel : ((finInterval n wL0 kL (by omega)).map s).sum =
      sL0 + ((finInterval n (wL0 + 1) (kL - 1) (by omega)).map s).sum := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kL = (kL - 1) + 1 by omega),
        finInterval_succ_left (by omega)]; simp [sL0, vL0]
  have hWR_peel : ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum =
      ((finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)).map s).sum + sR1 + sR0 := by
    have h1 : finInterval n (wR0 + 1 - kR) kR (by omega) =
        (finInterval n (wR0 + 1 - kR) (kR - 2) (by omega) ++ [vR1]) ++ [vR0] := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kR = ((kR - 2) + 1) + 1 by omega),
          finInterval_succ_right (by omega), finInterval_succ_right (by omega)]
      congr 1
      · congr 2; exact Fin.ext (by dsimp [vR1]; omega)
      · congr 1; exact Fin.ext (by dsimp [vR0]; omega)
    rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]; rfl
  have hWL_rem_ge : sL1 ≤ ((finInterval n (wL0 + 1) (kL - 1) (by omega)).map s).sum := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show kL - 1 = (kL - 2) + 1 by omega),
        finInterval_succ_left (by omega)]; simp [sL1, vL1]
  have hsz_tot : st.R - st.L + 1 =
      sL0 + sR0 + sR1 +
      ((finInterval n (wL0 + 1) (kL - 1) (by omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)).map s).sum := by omega
  obtain ⟨st5, hext05, hcur5, hsum5, hsz5_sub, hlift3⟩ :=
    stage2RightMinus2_open5 st wL0 wR0 sL0 sR0 sR1 hsL0.1 hsL0.2 hsR0.1 hsR0.2 hsR1.1 hsR1.2
      (by omega) (by omega) hR_le hcur hsum (by omega)
  have hsz5 : st5.R - st5.L + 1 =
      ((finInterval n (wL0 + 1) (kL - 1) (by omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)).map s).sum := by omega
  have hspec5 : Stage2Spec st5
      (finInterval n (wL0 + 1) (kL - 1) (by omega) ++
       finInterval n (wR0 + 1 - kR) (kR - 2) (by omega)) s := by
    by_cases hbal2 : kR ≤ kL + 1
    · have hspec5' := stage2AllEvenLeftIntervals st5 (wL0 + 1) (wR0 - 2) (kL - 1) (kR - 2) s
        (by omega) (by omega) (by have := hext05.L_le; omega) (by have := hext05.R_le; omega) (by omega)
        (by rw [hcur5]) hsum5
        (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega)
        (by
          rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 - 2 + 1 - (kR - 2) = wR0 + 1 - kR by omega) rfl]
          exact hsz5)
      rw [finInterval_eq_of_eq (by omega) (by omega) (show wR0 - 2 + 1 - (kR - 2) = wR0 + 1 - kR by omega) rfl] at hspec5'
      exact hspec5'
    · exact stage2RightMinus2_kL2_bal2 st5 wL0 wR0 kL kR s hkL (by omega)
        (by have := hext05.L_le; omega) (by have := hext05.R_le; omega) hR_le hcur5 hsum5
        (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega) hsz5
  obtain ⟨G, hext5G, hrem_leaves⟩ := hspec5
  have ⟨hlR0, hlL0, hlR1⟩ := hlift3 G hext5G
  refine ⟨G, hext5G.trans_bag hext05, fun w hw => ?_⟩
  by_cases hwR : w = vR0
  · subst hwR; exact hlR0
  · by_cases hwL : w = vL0
    · subst hwL; exact hlL0
    · by_cases hw1 : w = vR1
      · subst hw1; exact hlR1
      · obtain ⟨ls, hlen, hnd, hpar⟩ := hrem_leaves w (by
          simp only [List.mem_append, mem_finInterval] at hw ⊢
          have hnR : w.val ≠ wR0 := fun h => hwR (Fin.ext h)
          have hnL : w.val ≠ wL0 := fun h => hwL (Fin.ext h)
          have hnR1 : w.val ≠ wR0 - 1 := fun h => hw1 (Fin.ext h)
          omega)
        exact ⟨ls, hlen, hnd, fun x hx =>
          let p := hpar x hx
          ⟨Nat.le_trans hext05.L_le p.1, Nat.le_trans p.2.1 hext05.R_le, p.2.2.1, p.2.2.2⟩⟩

/-- **Lemma 5b(2) (Right Offset-2 Mirror)**: `cur = wR0 - 1`, `L + R + 2 = wL0 + wR0`,
    `kL ≥ 1, kR ≥ 2, kL ≤ kR ≤ kL + 2`, all `s w ≥ 2` even, and `s wL0 ≥ 4` when `(kL, kR) = (1, 3)`. -/
theorem stage2FromRightMinus2 {n : Nat} (st : BagState n) (wL0 wR0 kL kR : Nat) (s : Fin (n + 1) → Nat)
    (hkL : 1 ≤ kL) (hkR : 2 ≤ kR) (hbal : kL ≤ kR ∧ kR ≤ kL + 2)
    (hL_lt : wL0 + kL ≤ st.L) (hR_gt : st.R < wR0 + 1 - kR) (hR_le : wR0 ≤ n)
    (hcur : st.cur.val = wR0 - 1) (hsum : st.L + st.R + 2 = wL0 + wR0)
    (heven : ∀ w ∈ finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (wR0 + 1 - kR) kR (by omega), 2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (wR0 + 1 - kR) kR (by omega)).map s).sum)
    (h13 : kL = 1 → kR = 3 → 4 ≤ s ⟨wL0, by have := st.hLR; have := st.hRn; omega⟩) :
    Stage2Spec st
      (finInterval n wL0 kL (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (wR0 + 1 - kR) kR (by omega)) s := by
  by_cases hkL1 : kL = 1
  · subst hkL1
    by_cases hkR2 : kR = 2
    · subst hkR2
      have hrew : wR0 + 1 - 2 = wR0 - 1 := by omega
      simpa [hrew] using stage2RightMinus2_12 st wL0 wR0 s hL_lt (by omega) hR_le hcur hsum
        (by simpa [hrew] using heven) (by simpa [hrew] using hsize)
    · have hkR3 : kR = 3 := by omega
      subst hkR3
      have hrew : wR0 + 1 - 3 = wR0 - 2 := by omega
      simpa [hrew] using stage2RightMinus2_13 st wL0 wR0 s hL_lt (by omega) hR_le hcur hsum
        (by simpa [hrew] using heven) (by simpa [hrew] using hsize) (h13 rfl rfl)
  · exact stage2RightMinus2_kL2 st wL0 wR0 kL kR s (by omega) hkR hbal hL_lt hR_gt hR_le hcur hsum heven hsize

/-! ## 5. Lemma 5c: 1-Hole Crossing Lemma for Odd `h1` -/

/-- Execute `k` consecutive 4-vertex Lemma 4(3) RL+LR blocks on `[l0, l0 + 2k)` and `[r0 + 1 - 2k, r0]`,
    starting at `cur = r0` with bag sum `r0 + l0 - 1` and exiting to `r0 - 2k` with the same sum. -/
theorem runFourTupleBlocksRLLR {n : Nat} :
    ∀ (k : Nat) (st : BagState n) (l0 r0 : Nat) (s : Fin (n + 1) → Nat) (rem : Nat)
      (hL_lt : l0 + 2 * k < st.L) (hR_gt : st.R < r0 - 2 * k) (hR_le : r0 ≤ n),
      st.cur.val = r0 →
      st.L + st.R + 1 = r0 + l0 →
      (∀ w ∈ finInterval n l0 (2 * k) (by have := st.hLR; have := st.hRn; omega) ++
             finInterval n (r0 + 1 - 2 * k) (2 * k) (by omega), 2 ≤ s w ∧ s w % 2 = 0) →
      1 ≤ rem →
      st.R - st.L + 1 =
        ((finInterval n l0 (2 * k) (by have := st.hLR; have := st.hRn; omega)).map s).sum +
        ((finInterval n (r0 + 1 - 2 * k) (2 * k) (by omega)).map s).sum + rem →
      ∃ st_end : BagState n,
        BagExtends st st_end ∧
        st_end.cur.val = r0 - 2 * k ∧
        st_end.L + st_end.R = st.L + st.R ∧
        st_end.R - st_end.L + 1 = rem ∧
        ∀ w ∈ finInterval n l0 (2 * k) (by have := st.hLR; have := st.hRn; omega) ++
              finInterval n (r0 + 1 - 2 * k) (2 * k) (by omega),
          ∃ ls : List (Fin (n + 1)),
            ls.length = s w ∧ ls.Nodup ∧
            ∀ x ∈ ls, st.L ≤ x.val ∧ x.val ≤ st.R ∧ (x.val < st_end.L ∨ st_end.R < x.val) ∧
              x ≠ st_end.tree.root ∧ st_end.tree.par x = w := by
  intro k
  induction k with
  | zero =>
    intro st l0 r0 s rem _ _ _ hcur _ _ _ hsize
    refine ⟨st, BagExtends.refl st, by simpa using hcur, rfl,
      by simp [finInterval] at hsize; exact hsize, ?_⟩
    intro w hw; simp [finInterval] at hw
  | succ k ih =>
    intro st l0 r0 s rem hL_lt hR_gt hR_le hcur hsum heven hrem hsize
    have hLR := st.hLR; have hRn := st.hRn
    let vl0 : Fin (n + 1) := ⟨l0, by omega⟩
    let vl1 : Fin (n + 1) := ⟨l0 + 1, by omega⟩
    let vr0 : Fin (n + 1) := ⟨r0, by omega⟩
    let vr1 : Fin (n + 1) := ⟨r0 - 1, by omega⟩
    let vr2 : Fin (n + 1) := ⟨r0 - 2, by omega⟩
    have hcur_eq : st.cur = vr0 := Fin.ext hcur
    have hsl0 := heven vl0 (by simp [mem_finInterval, vl0])
    have hsl1 := heven vl1 (by simp [mem_finInterval, vl1]; omega)
    have hsr0 := heven vr0 (by simp [mem_finInterval, vr0]; omega)
    have hsr1 := heven vr1 (by simp [mem_finInterval, vr1]; omega)
    have hL_peel : ((finInterval n l0 (2 * (k + 1)) (by omega)).map s).sum =
        s vl0 + s vl1 + ((finInterval n (l0 + 2) (2 * k) (by omega)).map s).sum := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show 2 * (k + 1) = (2 * k + 1) + 1 by omega),
          finInterval_succ_left (by omega), finInterval_succ_left (by omega),
          finInterval_eq_of_eq (by omega) (by omega) (show l0 + 1 + 1 = l0 + 2 by omega) rfl]
      simp only [List.map_cons, List.sum_cons, vl0, vl1]; omega
    have hR_peel : ((finInterval n (r0 + 1 - 2 * (k + 1)) (2 * (k + 1)) (by omega)).map s).sum =
        ((finInterval n (r0 - 2 + 1 - 2 * k) (2 * k) (by omega)).map s).sum + s vr1 + s vr0 := by
      have h1 : finInterval n (r0 + 1 - 2 * (k + 1)) (2 * (k + 1)) (by omega) =
          (finInterval n (r0 - 2 + 1 - 2 * k) (2 * k) (by omega) ++ [vr1]) ++ [vr0] := by
        rw [finInterval_eq_of_eq (by omega) (by omega)
            (show r0 + 1 - 2 * (k + 1) = r0 - 2 + 1 - 2 * k by omega)
            (show 2 * (k + 1) = (2 * k + 1) + 1 by omega),
            finInterval_succ_right (by omega), finInterval_succ_right (by omega)]
        congr 1
        · congr 2; exact Fin.ext (by dsimp [vr1]; omega)
        · congr 1; exact Fin.ext (by dsimp [vr0]; omega)
      rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
      omega
    obtain ⟨stA, kr0, kl0, hextA, hcurA, hLA, hRA, hsumA, hkr0_len, hkr0_nd, hkr0_par, hkl0_len, hkl0_nd, hkl0_par⟩ :=
      evenPairRL_bundle st vl0 vl1 (s vr0) (s vl0) hsr0.1 hsr0.2 hsl0.1 hsl0.2 (by omega)
        (by rw [hcur]; dsimp [vl0]; omega) (by rw [hcur]; dsimp [vl1]; omega)
        (Or.inl (by dsimp [vl0]; omega)) (Or.inl (by dsimp [vl1]; omega))
    obtain ⟨stB, kl1, kr1, hextB, hcurB, hLB, hRB, hsumB, hkl1_len, hkl1_nd, hkl1_par, hkr1_len, hkr1_nd, hkr1_par⟩ :=
      evenPairLR_bundle stA vr1 vr2 (s vl1) (s vr1) hsl1.1 hsl1.2 hsr1.1 hsr1.2 (by omega)
        (by rw [hcurA]; dsimp [vl1, vr1]; omega) (by rw [hcurA]; dsimp [vl1, vr2]; omega)
        (Or.inr (by dsimp [vr1]; omega)) (Or.inr (by dsimp [vr2]; omega))
    have hext0B := hextA.trans hextB
    have hLRA := stA.hLR
    have hszB : stB.R - stB.L + 1 =
        ((finInterval n (l0 + 2) (2 * k) (by omega)).map s).sum +
        ((finInterval n (r0 - 2 + 1 - 2 * k) (2 * k) (by omega)).map s).sum + rem := by omega
    obtain ⟨st_end, hextBE, hcurE, hsumE, hszE, hrec_leaves⟩ :=
      ih stB (l0 + 2) (r0 - 2) s rem
        (by have := hext0B.L_le; omega) (by have := hext0B.R_le; omega) (by omega)
        (by rw [hcurB]) (by omega)
        (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega)
        hrem hszB
    refine ⟨st_end, hext0B.trans hextBE, by rw [hcurE]; omega, by omega, hszE, fun w hw => ?_⟩
    by_cases hw1 : w = vr0
    · subst hw1
      have hextAE := hextB.trans hextBE
      refine ⟨kr0, hkr0_len, hkr0_nd, fun x hx => ?_⟩
      have p := hkr0_par x hx
      exact ⟨p.1, p.2.1,
        p.2.2.1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hextAE.L_le))
                     (fun h => Or.inr (Nat.lt_of_le_of_lt hextAE.R_le h)),
        by rw [hextAE.root_eq]; exact p.2.2.2.1, by rw [hextAE.par_out x p.2.2.1, p.2.2.2.2, hcur_eq]⟩
    · by_cases hw2 : w = vl0
      · subst hw2
        have hextAE := hextB.trans hextBE
        refine ⟨kl0, hkl0_len, hkl0_nd, fun x hx => ?_⟩
        have p := hkl0_par x hx
        exact ⟨p.1, p.2.1,
          p.2.2.1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hextAE.L_le))
                       (fun h => Or.inr (Nat.lt_of_le_of_lt hextAE.R_le h)),
          by rw [hextAE.root_eq]; exact p.2.2.2.1, by rw [hextAE.par_out x p.2.2.1]; exact p.2.2.2.2⟩
      · by_cases hw3 : w = vl1
        · subst hw3
          refine ⟨kl1, hkl1_len, hkl1_nd, fun x hx => ?_⟩
          have p := hkl1_par x hx
          exact ⟨Nat.le_trans hextA.L_le p.1, Nat.le_trans p.2.1 hextA.R_le,
            p.2.2.1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hextBE.L_le))
                         (fun h => Or.inr (Nat.lt_of_le_of_lt hextBE.R_le h)),
            by rw [hextBE.root_eq]; exact p.2.2.2.1, by rw [hextBE.par_out x p.2.2.1, p.2.2.2.2, hcurA]⟩
        · by_cases hw4 : w = vr1
          · subst hw4
            refine ⟨kr1, hkr1_len, hkr1_nd, fun x hx => ?_⟩
            have p := hkr1_par x hx
            exact ⟨Nat.le_trans hextA.L_le p.1, Nat.le_trans p.2.1 hextA.R_le,
              p.2.2.1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h hextBE.L_le))
                           (fun h => Or.inr (Nat.lt_of_le_of_lt hextBE.R_le h)),
              by rw [hextBE.root_eq]; exact p.2.2.2.1, by rw [hextBE.par_out x p.2.2.1]; exact p.2.2.2.2⟩
          · obtain ⟨ls, hlen, hnd, hpar⟩ := hrec_leaves w (by
              simp only [List.mem_append, mem_finInterval] at hw ⊢
              have hr0' : w.val ≠ r0 := fun h => hw1 (Fin.ext h)
              have hl0' : w.val ≠ l0 := fun h => hw2 (Fin.ext h)
              have hl1' : w.val ≠ l0 + 1 := fun h => hw3 (Fin.ext h)
              have hr1' : w.val ≠ r0 - 1 := fun h => hw4 (Fin.ext h)
              omega)
            exact ⟨ls, hlen, hnd, fun x hx =>
              let p := hpar x hx
              ⟨Nat.le_trans hext0B.L_le p.1, Nat.le_trans p.2.1 hext0B.R_le, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩⟩

private theorem stage2H1HoleTail_steps {n : Nat} (st1 : BagState n) (l0 r0 h1 h2 srl sll sh : Nat)
    (hsrl_ge : 2 ≤ srl) (hsrl_ev : srl % 2 = 0)
    (hsll_ge : 2 ≤ sll) (hsll_ev : sll % 2 = 0)
    (hsh_ge : 2 ≤ sh) (hsh_ev : sh % 2 = 0)
    (hh1_pos : 1 ≤ h1) (hh2_pos : 1 ≤ h2)
    (hL_lt : l0 + h1 + h2 + 1 ≤ st1.L) (_hR_gt : st1.R < r0 - h1 - h2) (hR_le : r0 ≤ n)
    (hcur1 : st1.cur.val = r0 - (h1 - 1)) (hsum1 : st1.L + st1.R + 1 = r0 + l0)
    (hsz_ge : srl + sll + sh + 1 ≤ st1.R - st1.L + 1) :
    let vrLast : Fin (n + 1) := ⟨r0 - (h1 - 1), by omega⟩
    let vlLast : Fin (n + 1) := ⟨l0 + (h1 - 1), by have := st1.hLR; have := st1.hRn; omega⟩
    let vlHole : Fin (n + 1) := ⟨l0 + h1, by have := st1.hLR; have := st1.hRn; omega⟩
    let vrLo0 : Fin (n + 1) := ⟨r0 - h1 - 1, by omega⟩
    ∃ (st3 : BagState n),
      BagExtends st1 st3 ∧
      st3.cur = vrLo0 ∧
      st3.L + st3.R + 1 = (r0 - h1 - 1) + (l0 + h1 + 1) ∧
      st3.R - st3.L + 1 = (st1.R - st1.L + 1) - (srl + sll + sh) ∧
      ∀ (G : GracefulParentTree n), TreeExtendsBag st3 G →
        (∃ ls : List (Fin (n + 1)), ls.length = srl ∧ ls.Nodup ∧ ∀ x ∈ ls, st1.L ≤ x.val ∧ x.val ≤ st1.R ∧ x ≠ G.root ∧ G.par x = vrLast) ∧
        (∃ ls : List (Fin (n + 1)), ls.length = sll ∧ ls.Nodup ∧ ∀ x ∈ ls, st1.L ≤ x.val ∧ x.val ≤ st1.R ∧ x ≠ G.root ∧ G.par x = vlLast) ∧
        (∃ ls : List (Fin (n + 1)), ls.length = sh ∧ ls.Nodup ∧ ∀ x ∈ ls, st1.L ≤ x.val ∧ x.val ≤ st1.R ∧ x ≠ G.root ∧ G.par x = vlHole) := by
  have hLR1 := st1.hLR; have hRn1 := st1.hRn
  let vrLast : Fin (n + 1) := ⟨r0 - (h1 - 1), by omega⟩
  let vlLast : Fin (n + 1) := ⟨l0 + (h1 - 1), by omega⟩
  let vlHole : Fin (n + 1) := ⟨l0 + h1, by omega⟩
  let vrLo0 : Fin (n + 1) := ⟨r0 - h1 - 1, by omega⟩
  have hcur1_eq : st1.cur = vrLast := Fin.ext hcur1
  obtain ⟨st2, krLast, klLast, hext12, hcur2, hL2, hR2, hsum2, hkrL_len, hkrL_nd, hkrL_par, hklL_len, hklL_nd, hklL_par⟩ :=
    evenPairRL_bundle st1 vlLast vlHole srl sll hsrl_ge hsrl_ev hsll_ge hsll_ev (by omega)
      (by rw [hcur1]; dsimp [vlLast]; omega) (by rw [hcur1]; dsimp [vlHole]; omega)
      (Or.inl (by dsimp [vlLast]; omega)) (Or.inl (by dsimp [vlHole]; omega))
  have hLR2 := st2.hLR
  obtain ⟨st3, klHole, hext23, hcur3, hL3, hR3, hklH_len, hklH_nd, hklH_par⟩ :=
    stepRaw_bundle st2 vrLo0 (st2.L + (sh / 2 - 1)) (st2.R - (sh / 2 + 1))
      (by omega) (by omega) (by omega)
      (by rw [hcur2]; dsimp [vlHole, vrLo0]; omega)
      (Or.inr (by have := hext12.R_le; dsimp [vrLo0]; omega))
  have hklH_len' : klHole.length = sh := by omega
  have hext13 := hext12.trans hext23
  refine ⟨st3, hext13, hcur3, by omega, by omega, fun G hext3G => ?_⟩
  have hext2G := hext3G.trans_bag hext23
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨krLast, hkrL_len, hkrL_nd, fun x hx => ?_⟩
    have p := hkrL_par x hx
    exact ⟨p.1, p.2.1, by rw [hext2G.root_eq]; exact p.2.2.2.1, by rw [hext2G.par_out x p.2.2.1, p.2.2.2.2, hcur1_eq]⟩
  · refine ⟨klLast, hklL_len, hklL_nd, fun x hx => ?_⟩
    have p := hklL_par x hx
    exact ⟨p.1, p.2.1, by rw [hext2G.root_eq]; exact p.2.2.2.1, by rw [hext2G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · refine ⟨klHole, hklH_len', hklH_nd, fun x hx => ?_⟩
    have p := hklH_par x hx
    have hout3 : x.val < st3.L ∨ st3.R < x.val := by rw [hL3, hR3]; exact p.2.2.1
    exact ⟨Nat.le_trans hext12.L_le p.1, Nat.le_trans p.2.1 hext12.R_le,
      by rw [hext3G.root_eq]; exact p.2.2.2.1, by rw [hext3G.par_out x hout3, p.2.2.2.2, hcur2]⟩

private theorem stage2H1HoleTail {n : Nat} (st1 : BagState n) (l0 r0 h1 h2 : Nat) (s : Fin (n + 1) → Nat)
    (hh1_pos : 1 ≤ h1) (_hh1_odd : h1 % 2 = 1) (hh2_pos : 1 ≤ h2)
    (hL_lt : l0 + h1 + h2 + 1 ≤ st1.L) (hR_gt : st1.R < r0 - h1 - h2) (hR_le : r0 ≤ n)
    (hcur1 : st1.cur.val = r0 - (h1 - 1))
    (hsum1 : st1.L + st1.R + 1 = r0 + l0)
    (heven : ∀ w ∈ finInterval n (l0 + (h1 - 1)) (h2 + 2) (by have := st1.hLR; have := st1.hRn; omega) ++
                   [⟨r0 - (h1 - 1), by omega⟩] ++
                   finInterval n (r0 - h1 - h2) h2 (by omega),
      2 ≤ s w ∧ s w % 2 = 0)
    (hsize1 : st1.R - st1.L + 1 =
      s ⟨r0 - (h1 - 1), by omega⟩ +
      s ⟨l0 + (h1 - 1), by have := st1.hLR; have := st1.hRn; omega⟩ +
      s ⟨l0 + h1, by have := st1.hLR; have := st1.hRn; omega⟩ +
      ((finInterval n (l0 + h1 + 1) h2 (by have := st1.hLR; have := st1.hRn; omega)).map s).sum +
      ((finInterval n (r0 - h1 - h2) h2 (by omega)).map s).sum) :
    Stage2Spec st1
      (finInterval n (l0 + (h1 - 1)) (h2 + 2) (by have := st1.hLR; have := st1.hRn; omega) ++
       [⟨r0 - (h1 - 1), by omega⟩] ++
       finInterval n (r0 - h1 - h2) h2 (by omega)) s := by
  have hLR1 := st1.hLR; have hRn1 := st1.hRn
  let vrLast : Fin (n + 1) := ⟨r0 - (h1 - 1), by omega⟩
  let vlLast : Fin (n + 1) := ⟨l0 + (h1 - 1), by omega⟩
  let vlHole : Fin (n + 1) := ⟨l0 + h1, by omega⟩
  let vrLo0 : Fin (n + 1) := ⟨r0 - h1 - 1, by omega⟩
  have hsrLast := heven vrLast (by simp [vrLast])
  have hslLast := heven vlLast (by simp [mem_finInterval, vlLast])
  have hslHole := heven vlHole (by simp [mem_finInterval, vlHole]; omega)
  have hsrLo0 := heven vrLo0 (by simp [mem_finInterval, vrLo0]; omega)
  have hWRlo_pos : s vrLo0 ≤ ((finInterval n (r0 - h1 - h2) h2 (by omega)).map s).sum := by
    have hsp1 : finInterval n (r0 - h1 - h2) h2 (by omega) =
        finInterval n (r0 - h1 - h2) (h2 - 1) (by omega) ++ [vrLo0] := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show h2 = (h2 - 1) + 1 by omega),
          finInterval_succ_right (by omega)]
      congr 2; exact Fin.ext (by dsimp [vrLo0]; omega)
    rw [hsp1]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  have hsz_eq : st1.R - st1.L + 1 = s vrLast + s vlLast + s vlHole +
      ((finInterval n (l0 + h1 + 1) h2 (by omega)).map s).sum +
      ((finInterval n (r0 - h1 - h2) h2 (by omega)).map s).sum := hsize1
  obtain ⟨st3, hext13, hcur3, hsum3, hsz3_sub, hlift3⟩ :=
    stage2H1HoleTail_steps st1 l0 r0 h1 h2 (s vrLast) (s vlLast) (s vlHole)
      hsrLast.1 hsrLast.2 hslLast.1 hslLast.2 hslHole.1 hslHole.2 hh1_pos hh2_pos
      hL_lt hR_gt hR_le hcur1 hsum1 (by omega)
  have hsz3 : st3.R - st3.L + 1 =
      ((finInterval n (l0 + h1 + 1) h2 (by omega)).map s).sum +
      ((finInterval n (r0 - h1 - h2) h2 (by omega)).map s).sum := by omega
  obtain ⟨G, hext3G, hrem_leaves⟩ :=
    stage2AllEvenRightIntervals st3 (l0 + h1 + 1) (r0 - h1 - 1) h2 h2 s hh2_pos (by omega)
      (by have := hext13.L_le; omega) (by have := hext13.R_le; omega) (by omega)
      (by rw [hcur3]) (by omega)
      (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval, List.mem_singleton] at hw ⊢; omega)
      (by
        rw [finInterval_eq_of_eq (by omega) (by omega) (show r0 - h1 - 1 + 1 - h2 = r0 - h1 - h2 by omega) rfl]
        exact hsz3)
  have ⟨hl1, hl2, hl3⟩ := hlift3 G hext3G
  refine ⟨G, hext3G.trans_bag hext13, fun w hw => ?_⟩
  by_cases hw1 : w = vrLast
  · subst hw1; exact hl1
  · by_cases hw2 : w = vlLast
    · subst hw2; exact hl2
    · by_cases hw3 : w = vlHole
      · subst hw3; exact hl3
      · obtain ⟨ls, hlen, hnd, hpar⟩ := hrem_leaves w (by
          simp only [List.mem_append, mem_finInterval, List.mem_singleton] at hw ⊢
          have hneq1 : w.val ≠ r0 - (h1 - 1) := fun h => hw1 (Fin.ext h)
          have hneq2 : w.val ≠ l0 + (h1 - 1) := fun h => hw2 (Fin.ext h)
          have hneq3 : w.val ≠ l0 + h1 := fun h => hw3 (Fin.ext h)
          rcases hw with (⟨_, _⟩ | rfl) | ⟨_, _⟩
          · left; omega
          · exact absurd rfl hw1
          · right; omega)
        exact ⟨ls, hlen, hnd, fun x hx =>
          let p := hpar x hx
          ⟨Nat.le_trans hext13.L_le p.1, Nat.le_trans p.2.1 hext13.R_le, p.2.2.1, p.2.2.2⟩⟩

/-- **Lemma 5c (1-Hole Crossing Lemma for Odd `h1`)**:
    Completes Stage 2 for `W_L_rem = [l0, l0 + h1 + h2]`, `W_R_hi = [r0 + 1 - h1, r0]`,
    and `W_R_lo = [r0 - h1 - h2, r0 - h1 - 1]` (separated by single hole `r0 - h1`),
    starting from `cur = r0` with bag sum `r0 + l0 - 1`, odd `h1 ≥ 1`, `h2 ≥ 1`, all `s w ≥ 2` even. -/
theorem stage2H1OddHoleCross {n : Nat} (st : BagState n) (l0 r0 h1 h2 : Nat) (s : Fin (n + 1) → Nat)
    (hh1_pos : 1 ≤ h1) (hh1_odd : h1 % 2 = 1) (hh2_pos : 1 ≤ h2)
    (hL_lt : l0 + h1 + h2 + 1 ≤ st.L)
    (hR_gt : st.R < r0 - h1 - h2)
    (hR_le : r0 ≤ n)
    (hcur : st.cur.val = r0)
    (hsum : st.L + st.R + 1 = r0 + l0)
    (heven : ∀ w ∈ finInterval n l0 (h1 + h2 + 1) (by have := st.hLR; have := st.hRn; omega) ++
                   finInterval n (r0 + 1 - h1) h1 (by omega) ++
                   finInterval n (r0 - h1 - h2) h2 (by omega),
      2 ≤ s w ∧ s w % 2 = 0)
    (hsize : st.R - st.L + 1 =
      ((finInterval n l0 (h1 + h2 + 1) (by have := st.hLR; have := st.hRn; omega)).map s).sum +
      ((finInterval n (r0 + 1 - h1) h1 (by omega)).map s).sum +
      ((finInterval n (r0 - h1 - h2) h2 (by omega)).map s).sum) :
    Stage2Spec st
      (finInterval n l0 (h1 + h2 + 1) (by have := st.hLR; have := st.hRn; omega) ++
       finInterval n (r0 + 1 - h1) h1 (by omega) ++
       finInterval n (r0 - h1 - h2) h2 (by omega)) s := by
  have hLR := st.hLR; have hRn := st.hRn
  let k := (h1 - 1) / 2
  have hk_eq : 2 * k = h1 - 1 := by omega
  let vrLast : Fin (n + 1) := ⟨r0 - (h1 - 1), by omega⟩
  let vlLast : Fin (n + 1) := ⟨l0 + (h1 - 1), by omega⟩
  let vlHole : Fin (n + 1) := ⟨l0 + h1, by omega⟩
  have hsrLast := heven vrLast (by simp [mem_finInterval, vrLast]; omega)
  have hWL_split : ((finInterval n l0 (h1 + h2 + 1) (by omega)).map s).sum =
      ((finInterval n l0 (2 * k) (by omega)).map s).sum + s vlLast + s vlHole +
      ((finInterval n (l0 + h1 + 1) h2 (by omega)).map s).sum := by
    have hsp1 : finInterval n l0 (h1 + h2 + 1) (by omega) =
        finInterval n l0 (2 * k) (by omega) ++
        finInterval n (l0 + 2 * k) (2 + h2) (by omega) := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show h1 + h2 + 1 = 2 * k + (2 + h2) by omega)]
      exact finInterval_append (by omega)
    have hsp2 : finInterval n (l0 + 2 * k) (2 + h2) (by omega) =
        vlLast :: vlHole :: finInterval n (l0 + h1 + 1) h2 (by omega) := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show 2 + h2 = (h2 + 1) + 1 by omega),
          finInterval_succ_left (by omega), finInterval_succ_left (by omega)]
      congr 1
      · exact Fin.ext (by dsimp [vlLast]; omega)
      · congr 1
        · exact Fin.ext (by dsimp [vlHole]; omega)
        · exact finInterval_eq_of_eq (by omega) (by omega) (by omega) rfl
    rw [hsp1, hsp2]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  have hWR_split : ((finInterval n (r0 + 1 - h1) h1 (by omega)).map s).sum =
      s vrLast + ((finInterval n (r0 + 1 - 2 * k) (2 * k) (by omega)).map s).sum := by
    have hsp1 : finInterval n (r0 + 1 - h1) h1 (by omega) =
        vrLast :: finInterval n (r0 + 1 - 2 * k) (2 * k) (by omega) := by
      rw [finInterval_eq_of_eq (by omega) (by omega)
          (show r0 + 1 - h1 = r0 - (h1 - 1) by omega) (show h1 = 2 * k + 1 by omega),
          finInterval_succ_left (by omega)]
      congr 1; exact finInterval_eq_of_eq (by omega) (by omega) (by omega) rfl
    rw [hsp1]; simp only [List.map_cons, List.sum_cons]
  let remLoop := s vrLast + s vlLast + s vlHole +
      ((finInterval n (l0 + h1 + 1) h2 (by omega)).map s).sum +
      ((finInterval n (r0 - h1 - h2) h2 (by omega)).map s).sum
  obtain ⟨st1, hext01, hcur1_val, hsum1, hsz1, hloop_leaves⟩ :=
    runFourTupleBlocksRLLR k st l0 r0 s remLoop (by omega) (by omega) hR_le hcur hsum
      (fun w hw => by apply heven w; simp only [List.mem_append, mem_finInterval] at hw ⊢; omega)
      (by dsimp [remLoop]; omega) (by dsimp [remLoop]; omega)
  obtain ⟨G, hext1G, htail_leaves⟩ :=
    stage2H1HoleTail st1 l0 r0 h1 h2 s hh1_pos hh1_odd hh2_pos
      (by have := hext01.L_le; omega) (by have := hext01.R_le; omega) hR_le
      (by omega) (by omega)
      (fun w hw => by
        apply heven w
        simp only [List.mem_append, mem_finInterval, List.mem_singleton] at hw ⊢
        rcases hw with (⟨_, _⟩ | rfl) | ⟨_, _⟩
        · left; left; omega
        · left; right; dsimp; omega
        · right; omega)
      hsz1
  refine ⟨G, hext1G.trans_bag hext01, fun w hw => ?_⟩
  by_cases hblk : w ∈ finInterval n l0 (2 * k) (by omega) ++
                      finInterval n (r0 + 1 - 2 * k) (2 * k) (by omega)
  · obtain ⟨ls, hlen, hnd, hpar⟩ := hloop_leaves w hblk
    refine ⟨ls, hlen, hnd, fun x hx => ?_⟩
    have p := hpar x hx
    exact ⟨p.1, p.2.1, by rw [hext1G.root_eq]; exact p.2.2.2.1, by rw [hext1G.par_out x p.2.2.1]; exact p.2.2.2.2⟩
  · obtain ⟨ls, hlen, hnd, hpar⟩ := htail_leaves w (by
      simp only [List.mem_append, mem_finInterval, List.mem_singleton] at hw hblk ⊢
      rcases hw with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩
      · left; left; omega
      · left; right; exact Fin.ext (by dsimp; omega)
      · right; omega)
    exact ⟨ls, hlen, hnd, fun x hx =>
      let p := hpar x hx
      ⟨Nat.le_trans hext01.L_le p.1, Nat.le_trans p.2.1 hext01.R_le, p.2.2.1, p.2.2.2⟩⟩

/-! ## 6. Lemma 5d: Exact Closed-Form Formula for `D = 3, m = (2, 1, 1), s = ((2a, 2b), (2), (2))` -/

/-- The closed-form `GracefulParentTree (11 + 2*a + 2*b)` of Lemma 5d (root `0`). -/
def lemma5dTree (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : GracefulParentTree (11 + 2 * a + 2 * b) := by
  let n := 11 + 2 * a + 2 * b
  let par : Fin (n + 1) → Fin (n + 1) := fun x =>
    if x.val = 0 then ⟨0, by omega⟩
    else if x.val = 2 ∨ x.val = n - 1 ∨ x.val = n then ⟨0, by omega⟩
    else if x.val = 1 then ⟨n - 1, by omega⟩
    else if x.val = n - 2 then ⟨2, by omega⟩
    else if x.val = 3 ∨ x.val = n - 3 then ⟨n, by omega⟩
    else if x.val = n - 5 ∨ x.val = n - 4 then ⟨1, by omega⟩
    else if x.val = 5 ∨ x.val = 6 then ⟨n - 2, by omega⟩
    else if 6 + a ≤ x.val ∧ x.val ≤ 5 + a + 2 * b then ⟨n - 3, by omega⟩
    else ⟨3, by omega⟩
  let rank : Fin (n + 1) → Nat := fun x =>
    if x.val = 0 then 0
    else if x.val = 2 ∨ x.val = n - 1 ∨ x.val = n then 1
    else if x.val = 1 ∨ x.val = n - 2 ∨ x.val = 3 ∨ x.val = n - 3 then 2
    else 3
  have hpar_root : par ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
  have hrank_lt : ∀ x : Fin (n + 1), x ≠ ⟨0, by omega⟩ → rank (par x) < rank x := by
    intro x hx
    have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
    have hxn := x.isLt
    have hr0 : rank ⟨0, by omega⟩ = 0 := rfl
    have hr1 : rank ⟨2, by omega⟩ = 1 := rfl
    have hr2 : rank ⟨n - 1, by omega⟩ = 1 := by
      dsimp [rank]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hr3 : rank ⟨n, by omega⟩ = 1 := by
      dsimp [rank]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hr4 : rank ⟨1, by omega⟩ = 2 := by
      dsimp [rank]; rw [ite_eq_right (by omega)]
    have hr5 : rank ⟨n - 2, by omega⟩ = 2 := by
      dsimp [rank]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hr6 : rank ⟨3, by omega⟩ = 2 := by
      dsimp [rank]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hr7 : rank ⟨n - 3, by omega⟩ = 2 := by
      dsimp [rank]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases c1 : x.val = 2 ∨ x.val = n - 1 ∨ x.val = n
    · have hp : par x = ⟨0, by omega⟩ := by dsimp [par]; rw [ite_eq_right hx0, ite_eq_left c1]
      have hrx : rank x = 1 := by dsimp [rank]; rw [ite_eq_right hx0, ite_eq_left c1]
      rw [hp, hr0, hrx]; omega
    · by_cases c2 : x.val = 1
      · have hp : par x = ⟨n - 1, by omega⟩ := by dsimp [par]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_left c2]
        have hrx : rank x = 2 := by dsimp [rank]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_left (by omega)]
        rw [hp, hr2, hrx]; omega
      · by_cases c3 : x.val = n - 2
        · have hp : par x = ⟨2, by omega⟩ := by
            dsimp [par]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
          have hrx : rank x = 2 := by dsimp [rank]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_left (by omega)]
          rw [hp, hr1, hrx]; omega
        · by_cases c4 : x.val = 3 ∨ x.val = n - 3
          · have hp : par x = ⟨n, by omega⟩ := by
              dsimp [par]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
            have hrx : rank x = 2 := by dsimp [rank]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_left (by omega)]
            rw [hp, hr3, hrx]; omega
          · have hrx : rank x = 3 := by
              dsimp [rank]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_right (by omega)]
            rw [hrx]
            by_cases c5 : x.val = n - 5 ∨ x.val = n - 4
            · have hp : par x = ⟨1, by omega⟩ := by
                dsimp [par]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
                  ite_eq_right c4, ite_eq_left c5]
              rw [hp, hr4]; omega
            · by_cases c6 : x.val = 5 ∨ x.val = 6
              · have hp : par x = ⟨n - 2, by omega⟩ := by
                  dsimp [par]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
                    ite_eq_right c4, ite_eq_right c5, ite_eq_left c6]
                rw [hp, hr5]; omega
              · by_cases c7 : 6 + a ≤ x.val ∧ x.val ≤ 5 + a + 2 * b
                · have hp : par x = ⟨n - 3, by omega⟩ := by
                    dsimp [par]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
                      ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7]
                  rw [hp, hr7]; omega
                · have hp : par x = ⟨3, by omega⟩ := by
                    dsimp [par]; rw [ite_eq_right hx0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
                      ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7]
                  rw [hp, hr6]; omega
  have hdist_val : ∀ x : Fin (n + 1), x.val ≠ 0 →
      (x.val = 2 ∧ natDist x.val (par x).val = 2) ∨
      (x.val = n - 1 ∧ natDist x.val (par x).val = n - 1) ∨
      (x.val = n ∧ natDist x.val (par x).val = n) ∨
      (x.val = 1 ∧ natDist x.val (par x).val = n - 2) ∨
      (x.val = n - 2 ∧ natDist x.val (par x).val = n - 4) ∨
      (x.val = 3 ∧ natDist x.val (par x).val = n - 3) ∨
      (x.val = n - 3 ∧ natDist x.val (par x).val = 3) ∨
      (x.val = n - 5 ∧ natDist x.val (par x).val = n - 6) ∨
      (x.val = n - 4 ∧ natDist x.val (par x).val = n - 5) ∨
      (x.val = 5 ∧ natDist x.val (par x).val = n - 7) ∨
      (x.val = 6 ∧ natDist x.val (par x).val = n - 8) ∨
      (6 + a ≤ x.val ∧ x.val ≤ 5 + a + 2 * b ∧ natDist x.val (par x).val = n - 3 - x.val) ∨
      (x.val = 4 ∧ natDist x.val (par x).val = 1) ∨
      (7 ≤ x.val ∧ x.val ≤ 5 + a ∧ natDist x.val (par x).val = x.val - 3) ∨
      (6 + a + 2 * b ≤ x.val ∧ x.val ≤ n - 6 ∧ natDist x.val (par x).val = x.val - 3) := by
    intro x hx0
    have hxn := x.isLt
    dsimp only [par]
    rw [ite_eq_right hx0]
    by_cases h2 : x.val = 2
    · left; rw [ite_eq_left (Or.inl h2)]; exact ⟨h2, by unfold natDist; dsimp [n]; split <;> omega⟩
    · by_cases hnm1 : x.val = n - 1
      · right; left; rw [ite_eq_left (Or.inr (Or.inl hnm1))]
        exact ⟨hnm1, by unfold natDist; dsimp [n]; split <;> omega⟩
      · by_cases hn : x.val = n
        · right; right; left; rw [ite_eq_left (Or.inr (Or.inr hn))]
          exact ⟨hn, by unfold natDist; dsimp [n]; split <;> omega⟩
        · rw [ite_eq_right (by omega)]
          by_cases h1 : x.val = 1
          · right; right; right; left; rw [ite_eq_left h1]
            exact ⟨h1, by unfold natDist; dsimp [n]; split <;> omega⟩
          · rw [ite_eq_right h1]
            by_cases hnm2 : x.val = n - 2
            · right; right; right; right; left; rw [ite_eq_left hnm2]
              exact ⟨hnm2, by unfold natDist; dsimp [n]; split <;> omega⟩
            · rw [ite_eq_right hnm2]
              by_cases h3 : x.val = 3
              · right; right; right; right; right; left; rw [ite_eq_left (Or.inl h3)]
                exact ⟨h3, by unfold natDist; dsimp [n]; split <;> omega⟩
              · by_cases hnm3 : x.val = n - 3
                · right; right; right; right; right; right; left; rw [ite_eq_left (Or.inr hnm3)]
                  exact ⟨hnm3, by unfold natDist; dsimp [n]; split <;> omega⟩
                · rw [ite_eq_right (by omega)]
                  by_cases hnm5 : x.val = n - 5
                  · right; right; right; right; right; right; right; left
                    rw [ite_eq_left (Or.inl hnm5)]
                    exact ⟨hnm5, by unfold natDist; dsimp [n]; split <;> omega⟩
                  · by_cases hnm4 : x.val = n - 4
                    · right; right; right; right; right; right; right; right; left
                      rw [ite_eq_left (Or.inr hnm4)]
                      exact ⟨hnm4, by unfold natDist; dsimp [n]; split <;> omega⟩
                    · rw [ite_eq_right (by omega)]
                      by_cases h5 : x.val = 5
                      · right; right; right; right; right; right; right; right; right; left
                        rw [ite_eq_left (Or.inl h5)]
                        exact ⟨h5, by unfold natDist; dsimp [n]; split <;> omega⟩
                      · by_cases h6 : x.val = 6
                        · right; right; right; right; right; right; right; right; right; right; left
                          rw [ite_eq_left (Or.inr h6)]
                          exact ⟨h6, by unfold natDist; dsimp [n]; split <;> omega⟩
                        · rw [ite_eq_right (by omega)]
                          by_cases hY : 6 + a ≤ x.val ∧ x.val ≤ 5 + a + 2 * b
                          · right; right; right; right; right; right; right; right; right; right; right; left
                            rw [ite_eq_left hY]
                            exact ⟨hY.1, hY.2, by unfold natDist; dsimp [n]; split <;> omega⟩
                          · rw [ite_eq_right hY]
                            by_cases h4 : x.val = 4
                            · right; right; right; right; right; right; right; right; right; right; right; right; left
                              exact ⟨h4, by unfold natDist; dsimp [n]; split <;> omega⟩
                            · by_cases hX1 : 7 ≤ x.val ∧ x.val ≤ 5 + a
                              · right; right; right; right; right; right; right; right; right; right; right; right; right; left
                                exact ⟨hX1.1, hX1.2, by unfold natDist; dsimp [n]; split <;> omega⟩
                              · right; right; right; right; right; right; right; right; right; right; right; right; right; right
                                exact ⟨by omega, by omega, by unfold natDist; dsimp [n]; split <;> omega⟩
  refine
    { root := ⟨0, by omega⟩
      par := par
      par_root := hpar_root
      rank := rank
      rank_lt := hrank_lt
      edge_diff_bij := ?_ }
  intro d hd1 hdn
  have hmk : ∀ v : Fin (n + 1), v.val ≠ 0 → natDist v.val (par v).val = d →
      ∃ x : Fin (n + 1), x ≠ ⟨0, by omega⟩ ∧ natDist x.val (par x).val = d ∧
        ∀ y : Fin (n + 1), y ≠ ⟨0, by omega⟩ → natDist y.val (par y).val = d → y = x := by
    intro v hv0 hdv
    refine ⟨v, fun h => hv0 (congrArg Fin.val h), hdv, fun y hy hdy => ?_⟩
    have hy0 : y.val ≠ 0 := fun h => hy (Fin.ext h)
    apply Fin.ext
    rcases hdist_val v hv0 with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hdist_val y hy0 with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    omega
  have hmk_from : ∀ (v : Fin (n + 1)), v.val ≠ 0 →
      (natDist v.val (par v).val = d) →
      ∃ x : Fin (n + 1), x ≠ ⟨0, by omega⟩ ∧ natDist x.val (par x).val = d ∧
        ∀ y : Fin (n + 1), y ≠ ⟨0, by omega⟩ → natDist y.val (par y).val = d → y = x := hmk
  have huse : ∀ (v : Fin (n + 1)) (hv0 : v.val ≠ 0),
      (∀ w : Nat,
        ((v.val = 2 ∧ w = 2) ∨ (v.val = n - 1 ∧ w = n - 1) ∨ (v.val = n ∧ w = n) ∨
         (v.val = 1 ∧ w = n - 2) ∨ (v.val = n - 2 ∧ w = n - 4) ∨ (v.val = 3 ∧ w = n - 3) ∨
         (v.val = n - 3 ∧ w = 3) ∨ (v.val = n - 5 ∧ w = n - 6) ∨ (v.val = n - 4 ∧ w = n - 5) ∨
         (v.val = 5 ∧ w = n - 7) ∨ (v.val = 6 ∧ w = n - 8) ∨
         (6 + a ≤ v.val ∧ v.val ≤ 5 + a + 2 * b ∧ w = n - 3 - v.val) ∨
         (v.val = 4 ∧ w = 1) ∨ (7 ≤ v.val ∧ v.val ≤ 5 + a ∧ w = v.val - 3) ∨
         (6 + a + 2 * b ≤ v.val ∧ v.val ≤ n - 6 ∧ w = v.val - 3)) → w = d) →
      ∃ x : Fin (n + 1), x ≠ ⟨0, by omega⟩ ∧ natDist x.val (par x).val = d ∧
        ∀ y : Fin (n + 1), y ≠ ⟨0, by omega⟩ → natDist y.val (par y).val = d → y = x :=
    fun v hv0 h => hmk_from v hv0 (h _ (hdist_val v hv0))
  by_cases c1 : d = 1
  · exact huse ⟨4, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c2 : d = 2
  · exact huse ⟨2, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c3 : d = 3
  · exact huse ⟨n - 3, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c4 : d ≤ 2 + a
  · exact huse ⟨d + 3, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c5 : d ≤ 2 + a + 2 * b
  · exact huse ⟨n - 3 - d, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c6 : d ≤ n - 9
  · exact huse ⟨d + 3, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c7 : d = n - 8
  · exact huse ⟨6, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c8 : d = n - 7
  · exact huse ⟨5, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c9 : d = n - 6
  · exact huse ⟨n - 5, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c10 : d = n - 5
  · exact huse ⟨n - 4, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c11 : d = n - 4
  · exact huse ⟨n - 2, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c12 : d = n - 3
  · exact huse ⟨3, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c13 : d = n - 2
  · exact huse ⟨1, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  by_cases c14 : d = n - 1
  · exact huse ⟨n - 1, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  · exact huse ⟨n, by omega⟩ (by dsimp; omega) (by intro w hw; dsimp at hw; rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)

/-- **Lemma 5d (Exact Closed-Form Formula for `D = 3, m = (2, 1, 1), s = ((2a, 2b), (2), (2))`)**. -/
theorem lemma5d_k1_s2_exact (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let A1 : BranchA := { p := 0, stars := [2 * a, 2 * b], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    let A2 : BranchA := { p := 0, stars := [2], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    let A3 : BranchA := { p := 0, stars := [2], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    let T : RootedH3Tree := { branchesA := [A1, A2, A3], starsB := [],
                              starsB_pos := fun _ h => by simp at h, centerLeaves := 0 }
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  dsimp only
  let A1 : BranchA := { p := 0, stars := [2 * a, 2 * b], stars_ne := by simp,
                        stars_pos := fun x hx => by simp at hx; omega }
  let A2 : BranchA := { p := 0, stars := [2], stars_ne := by simp,
                        stars_pos := fun x hx => by simp at hx; omega }
  let A3 : BranchA := { p := 0, stars := [2], stars_ne := by simp,
                        stars_pos := fun x hx => by simp at hx; omega }
  let T : RootedH3Tree := { branchesA := [A1, A2, A3], starsB := [],
                            starsB_pos := fun _ h => by simp at h, centerLeaves := 0 }
  let n := 11 + 2 * a + 2 * b
  have hne : n = T.numEdges := by
    simp [T, RootedH3Tree.numEdges, A1, A2, A3, BranchA.numEdges, BranchA.numL2, BranchA.numL3, n]
    omega
  let G : GracefulParentTree n := lemma5dTree a b ha hb
  let aLbl : Fin T.branchesA.length → Fin (n + 1) := fun i =>
    if i.val = 0 then ⟨n, by omega⟩
    else if i.val = 1 then ⟨n - 1, by omega⟩
    else ⟨2, by omega⟩
  let aStarKids : ∀ i : Fin T.branchesA.length, List (Fin (n + 1)) := fun i =>
    if i.val = 0 then [⟨3, by omega⟩, ⟨n - 3, by omega⟩]
    else if i.val = 1 then [⟨1, by omega⟩]
    else [⟨n - 2, by omega⟩]
  let X : List (Fin (n + 1)) :=
    ⟨4, by omega⟩ :: (finInterval n 7 (a - 1) (by omega) ++ finInterval n (6 + a + 2 * b) a (by omega))
  let Y : List (Fin (n + 1)) := finInterval n (6 + a) (2 * b) (by omega)
  have hparG : ∀ x : Fin (n + 1), G.par x =
      if x.val = 0 then ⟨0, by omega⟩
      else if x.val = 2 ∨ x.val = n - 1 ∨ x.val = n then ⟨0, by omega⟩
      else if x.val = 1 then ⟨n - 1, by omega⟩
      else if x.val = n - 2 then ⟨2, by omega⟩
      else if x.val = 3 ∨ x.val = n - 3 then ⟨n, by omega⟩
      else if x.val = n - 5 ∨ x.val = n - 4 then ⟨1, by omega⟩
      else if x.val = 5 ∨ x.val = 6 then ⟨n - 2, by omega⟩
      else if 6 + a ≤ x.val ∧ x.val ≤ 5 + a + 2 * b then ⟨n - 3, by omega⟩
      else ⟨3, by omega⟩ := fun _ => rfl
  have hrootG : G.root = ⟨0, by omega⟩ := rfl
  have hne0 : ∀ x : Fin (n + 1), x.val ≠ 0 → x ≠ G.root := fun x hx h => hx (congrArg Fin.val (h.trans hrootG))
  apply T.zeroCentered_of_children rfl hne G (Or.inl rfl)
    aLbl
    (by
      intro i1 i2 h
      have hi1 := i1.isLt; have hi2 := i2.isLt; dsimp [T] at hi1 hi2
      have hv := congrArg Fin.val h; dsimp [aLbl] at hv
      apply Fin.ext
      by_cases c1 : i1.val = 0 <;> by_cases c2 : i2.val = 0
      · omega
      · by_cases d2 : i2.val = 1 <;> simp [c1, c2, d2] at hv <;> omega
      · by_cases d1 : i1.val = 1 <;> simp [c1, c2, d1] at hv <;> omega
      · by_cases d1 : i1.val = 1 <;> by_cases d2 : i2.val = 1 <;> simp [c1, c2, d1, d2] at hv <;> omega)
    (by
      intro i; have hi := i.isLt; dsimp [T] at hi; dsimp only [aLbl]
      by_cases c0 : i.val = 0
      · rw [ite_eq_left c0]
        refine ⟨hne0 _ (by dsimp; omega), ?_⟩
        rw [hparG]; rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]; rfl
      · rw [ite_eq_right c0]
        by_cases c1 : i.val = 1
        · rw [ite_eq_left c1]
          refine ⟨hne0 _ (by dsimp; omega), ?_⟩
          rw [hparG]; rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]; rfl
        · rw [ite_eq_right c1]
          refine ⟨hne0 _ (by dsimp; omega), ?_⟩
          rw [hparG]; rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]; rfl)
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ => [])
    (fun i => by
      cases i with | mk iv hi =>
      cases iv with
      | zero => rfl
      | succ iv' => cases iv' with | zero => rfl | succ iv'' => cases iv'' with | zero => rfl | succ _ => simp [T] at hi; omega)
    (fun _ => by simp)
    (fun _ _ h => by simp at h)
    aStarKids
    (fun i => by
      cases i with | mk iv hi =>
      cases iv with
      | zero => rfl
      | succ iv' => cases iv' with | zero => rfl | succ iv'' => cases iv'' with | zero => rfl | succ _ => simp [T] at hi; omega)
    (fun i => by
      dsimp only [aStarKids]
      by_cases c0 : i.val = 0
      · rw [ite_eq_left c0]; simp; omega
      · rw [ite_eq_right c0]; by_cases c1 : i.val = 1 <;> simp [c1])
    (fun i x hx => by
      dsimp only [aStarKids, aLbl] at hx ⊢
      by_cases c0 : i.val = 0
      · rw [ite_eq_left c0] at hx ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;>
        · refine ⟨hne0 _ (by dsimp; omega), ?_⟩
          rw [hparG]
          rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
              ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
      · rw [ite_eq_right c0] at hx ⊢
        by_cases c1 : i.val = 1
        · rw [ite_eq_left c1] at hx ⊢; simp only [List.mem_singleton] at hx; subst hx
          refine ⟨hne0 _ (by dsimp; omega), ?_⟩
          rw [hparG, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]; rfl
        · rw [ite_eq_right c1] at hx ⊢; simp only [List.mem_singleton] at hx; subst hx
          refine ⟨hne0 _ (by dsimp; omega), ?_⟩
          rw [hparG, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
              ite_eq_right (by dsimp; omega), ite_eq_left rfl])
    (fun _ _ h => by simp at h)
    (fun i j => by
      cases i with | mk iv hi =>
      cases iv with
      | zero =>
        cases j with | mk jv hj =>
        cases jv with
        | zero =>
          refine ⟨X, by simp [X, finInterval_length, T, A1]; omega, ?_, ?_⟩
          · dsimp [X]; rw [List.nodup_cons, List.nodup_append]
            refine ⟨?_, finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, ?_⟩
            · intro h; simp only [List.mem_append, mem_finInterval] at h; omega
            · intro u hu v hv huv; rw [mem_finInterval] at hu hv; subst huv; omega
          · intro x hx; simp only [X, List.mem_cons, List.mem_append, mem_finInterval] at hx
            change x ≠ G.root ∧ G.par x = ⟨3, by omega⟩
            rcases hx with rfl | ⟨_, _⟩ | ⟨_, _⟩
            · refine ⟨hne0 _ (by dsimp; omega), ?_⟩
              rw [hparG]
              rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
                  ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
                  ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
            · refine ⟨hne0 _ (by omega), ?_⟩
              rw [hparG]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
            · refine ⟨hne0 _ (by omega), ?_⟩
              rw [hparG]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
        | succ jv' =>
          cases jv' with
          | zero =>
            refine ⟨Y, by simp [Y, finInterval_length, T, A1], finInterval_nodup _ _ _ _, ?_⟩
            intro x hx; rw [mem_finInterval] at hx
            change x ≠ G.root ∧ G.par x = ⟨n - 3, by omega⟩
            refine ⟨hne0 _ (by omega), ?_⟩
            rw [hparG]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega)]
          | succ _ => simp [T, A1] at hj; omega
      | succ iv' =>
        cases iv' with
        | zero =>
          cases j with | mk jv hj =>
          cases jv with
          | zero =>
            refine ⟨[⟨n - 5, by omega⟩, ⟨n - 4, by omega⟩], rfl, by simp; omega, ?_⟩
            intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            change x ≠ G.root ∧ G.par x = ⟨1, by omega⟩
            rcases hx with rfl | rfl <;>
            · refine ⟨hne0 _ (by dsimp; omega), ?_⟩
              rw [hparG]
              rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
                  ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
          | succ _ => simp [T, A2] at hj
        | succ iv'' =>
          cases iv'' with
          | zero =>
            cases j with | mk jv hj =>
            cases jv with
            | zero =>
              refine ⟨[⟨5, by omega⟩, ⟨6, by omega⟩], rfl, by simp, ?_⟩
              intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              change x ≠ G.root ∧ G.par x = ⟨n - 2, by omega⟩
              rcases hx with rfl | rfl <;>
              · refine ⟨hne0 _ (by dsimp; omega), ?_⟩
                rw [hparG]
                rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
                    ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
                    ite_eq_left (by dsimp; omega)]
            | succ _ => simp [T, A3] at hj
          | succ _ => simp [T] at hi; omega)

/-! ## 7. Lemma 6: Single-Branch 0-Centered Construction -/

/-- Single-branch `RootedH3Tree` with `branchesA = [A1]`, `starsB = []`, `centerLeaves = 0`. -/
def singleBranchTree (A1 : BranchA) : RootedH3Tree where
  branchesA := [A1]
  starsB := []
  starsB_pos := fun _ h => by simp at h
  centerLeaves := 0

theorem singleBranchTree_numEdges (A1 : BranchA) :
    (singleBranchTree A1).numEdges = 1 + A1.p + A1.stars.length + A1.stars.sum := by
  simp [singleBranchTree, RootedH3Tree.numEdges, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
  omega

private theorem list_sum_eq_getElem0_of_len1 (l : List Nat) (h : l.length = 1) :
    l.sum = l[0]'(by omega) := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp at h
    subst h; simp

/-- **Lemma 6(1) (Caterpillar Branch, `m₁⁺ = 1`)**: Arbitrary `p₁ ≥ 0` and `s₁ ≥ 1`. -/
theorem lemma6_caterpillar (A1 : BranchA) (hcat : A1.stars.length = 1) :
    HasZeroCenteredGraceful (singleBranchTree A1).numEdges (singleBranchTree A1).toGraph .center := by
  let T := singleBranchTree A1
  let n := T.numEdges
  have hn_eq : n = 1 + A1.p + 1 + A1.stars.sum := by
    dsimp [n, T]; rw [singleBranchTree_numEdges, hcat]
  have hs0_sum : A1.stars.sum = A1.stars[0]'(by omega) :=
    list_sum_eq_getElem0_of_len1 A1.stars hcat
  have hs1_pos : 1 ≤ A1.stars.sum := by
    rw [hs0_sum]; exact A1.stars_pos _ (List.getElem_mem _)
  let st1 := BagState.initStar n ⟨n, by omega⟩ 0 1 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst1 := BagState.initStar_props n ⟨n, by omega⟩ 0 1 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  let st2 := st1.stepRaw ⟨A1.p + 1, by omega⟩ (A1.p + 2) (n - 1)
    (by rw [hst1.2.2.1]; omega) (by omega) (by rw [hst1.2.2.2.1]; omega)
    (by rw [hst1.2.1]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hroot2 : st2.tree.root.val = 0 := hst1.1
  let aLeaves := finInterval n 1 A1.p (by omega)
  let aStars : List (Fin (n + 1)) := [⟨A1.p + 1, by omega⟩]
  let l3 := finInterval n (A1.p + 2) A1.stars.sum (by omega)
  have hpar_n : ∀ x : Fin (n + 1), 1 ≤ x.val → x.val ≤ A1.p + 1 →
      x ≠ st2.tree.root ∧ st2.tree.par x = ⟨n, by omega⟩ := by
    intro x h1 h2
    refine ⟨by intro h; have := congrArg Fin.val h; rw [hroot2] at this; omega, ?_⟩
    exact st1.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by rw [hst1.2.2.1]; omega) (by omega)
  apply T.zeroCentered_of_children rfl rfl st2.tree (Or.inl hroot2)
    (fun _ => ⟨n, by omega⟩)
    (fun i1 i2 _ => Fin.ext (by have := i1.isLt; have := i2.isLt; dsimp [T, singleBranchTree] at *; omega))
    (fun _ => ⟨by intro h; have := congrArg Fin.val h; rw [hroot2] at this; dsimp at this; omega,
      by dsimp only [st2]
         rw [st1.stepRaw_par_outside _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp; omega))]
         exact hst1.2.2.2.2.2.2 ⟨n, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩)
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ => aLeaves)
    (fun i => by
      cases i with | mk iv hiv => cases iv with
      | zero => exact finInterval_length _ _ _ _
      | succ _ => simp [T, singleBranchTree] at hiv)
    (fun _ => finInterval_nodup _ _ _ _)
    (fun _ x hx => by rw [mem_finInterval] at hx; exact hpar_n x (by omega) (by omega))
    (fun _ => aStars)
    (fun i => by
      cases i with | mk iv hiv => cases iv with
      | zero => change 1 = A1.stars.length; omega
      | succ _ => simp [T, singleBranchTree] at hiv)
    (fun _ => by simp [aStars])
    (fun _ x hx => by
      simp only [aStars, List.mem_singleton] at hx; subst hx
      exact hpar_n _ (by dsimp; omega) (by dsimp; omega))
    (fun _ x hx1 hx2 => by
      rw [mem_finInterval] at hx1; simp only [aStars, List.mem_singleton] at hx2; subst hx2; dsimp at hx1; omega)
    (fun i j => by
      cases i with | mk iv hiv => cases iv with
      | succ _ => simp [T, singleBranchTree] at hiv
      | zero =>
        have hj0 : j.val = 0 := by have := j.isLt; change j.val < A1.stars.length at this; omega
        refine ⟨l3, ?_, finInterval_nodup _ _ _ _, ?_⟩
        · change l3.length = A1.stars[j.val]'(by omega)
          rw [finInterval_length, hs0_sum]; simp [hj0]
        · intro x hx; rw [mem_finInterval] at hx
          have hb := st2.hbag_leaf x (by dsimp [st2, BagState.stepRaw]; omega) (by dsimp [st2, BagState.stepRaw]; omega)
          exact ⟨hb.1, by simp [aStars, hj0]; exact hb.2.1⟩)

private theorem lemma6_odd_sorted (A1' : BranchA) (o : Nat)
    (hodd : A1'.numL2 % 2 = 1) (ho_le : o ≤ A1'.stars.length)
    (hodd_pre : ∀ j : Nat, (hj : j < o) →
      1 ≤ A1'.stars[j]'(by omega) ∧ A1'.stars[j]'(by omega) % 2 = 1)
    (heven_suf : ∀ j : Nat, o ≤ j → (hj : j < A1'.stars.length) →
      2 ≤ A1'.stars[j]'hj ∧ A1'.stars[j]'hj % 2 = 0) :
    HasZeroCenteredGraceful (singleBranchTree A1').numEdges (singleBranchTree A1').toGraph .center := by
  let T := singleBranchTree A1'
  let n := T.numEdges
  let m1 := A1'.numL2
  have hm1_def : m1 = A1'.p + A1'.stars.length := rfl
  have hm1_pos : 1 ≤ A1'.stars.length := by
    cases hs : A1'.stars with | nil => exact absurd hs A1'.stars_ne | cons _ _ => simp
  have hstars_sum_pos : A1'.stars.length ≤ A1'.stars.sum := by
    have hgen : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih => have := hl a List.mem_cons_self; have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)); simp; omega
    exact hgen A1'.stars A1'.stars_pos
  have hn_eq : n = 1 + m1 + A1'.stars.sum := by
    dsimp [n, T, m1, BranchA.numL2]; rw [singleBranchTree_numEdges]; omega
  let st1 := BagState.initStar n ⟨n, by omega⟩ 0 1 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst1 := BagState.initStar_props n ⟨n, by omega⟩ 0 1 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  let L2 := (m1 + 1) / 2 + 1
  let R2 := n - 1 - (m1 - 1) / 2
  let st2 := st1.stepRaw ⟨1, by omega⟩ L2 R2
    (by rw [hst1.2.2.1]; dsimp [L2]; omega)
    (by dsimp [L2, R2]; omega)
    (by rw [hst1.2.2.2.1]; dsimp [R2]; omega)
    (by rw [hst1.2.1]; dsimp [L2, R2]; omega)
    (Or.inl (by dsimp [L2]; omega))
  let Cfull := altChainL n 1 (n - 1) m1 (by omega) (by omega)
  have hCfull_nd : Cfull.Nodup := altChainL_nodup n m1 1 (n - 1) (by omega) (by omega) (by omega) (by omega)
  let aStars := altChainL n 1 (n - 1) A1'.stars.length (by omega) (by omega)
  let aLeaves := Cfull.drop A1'.stars.length
  have haStars_eq : Cfull.take A1'.stars.length = aStars :=
    altChainL_take n A1'.stars.length m1 1 (n - 1) (by omega) (by omega) (by omega)
  have haStars_len : aStars.length = A1'.stars.length := altChainL_length _ _ _ _ _ _
  have haStars_nd : aStars.Nodup :=
    altChainL_nodup n A1'.stars.length 1 (n - 1) (by omega) (by omega) (by omega) (by omega)
  have hC_split : aStars ++ aLeaves = Cfull := by rw [← haStars_eq]; exact List.take_append_drop _ _
  have hC_nd_split : (aStars ++ aLeaves).Nodup := hC_split ▸ hCfull_nd
  have haLeaves_nd : aLeaves.Nodup := (List.nodup_append.mp hC_nd_split).2.1
  have ha_disj : ∀ x, x ∈ aLeaves → x ∉ aStars := fun x hx1 hx2 =>
    (List.nodup_append.mp hC_nd_split).2.2 x hx2 x hx1 rfl
  have haLeaves_len : aLeaves.length = A1'.p := by
    have h1 := congrArg List.length hC_split
    rw [List.length_append, haStars_len, altChainL_length] at h1
    omega
  let sFun := assignList aStars A1'.stars
  have hodd_s : ∀ w ∈ aStars.take o, 1 ≤ sFun w ∧ sFun w % 2 = 1 := by
    intro w hw; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
    have hidx_o : idx < o := by rw [List.length_take, haStars_len] at hidx; omega
    have hidx_len : idx < aStars.length := by omega
    rw [List.getElem_take]; dsimp [sFun]
    rw [assignList_getElem aStars A1'.stars haStars_nd haStars_len idx hidx_len]
    exact hodd_pre idx hidx_o
  have heven_s : ∀ w ∈ aStars.drop o, 2 ≤ sFun w ∧ sFun w % 2 = 0 := by
    intro w hw; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
    rw [List.length_drop, haStars_len] at hidx; rw [List.getElem_drop]
    have hidx_len : o + idx < aStars.length := by omega
    dsimp [sFun]
    rw [assignList_getElem aStars A1'.stars haStars_nd haStars_len (o + idx) hidx_len]
    exact heven_suf (o + idx) (by omega) (by omega)
  have hsum_s : (aStars.map sFun).sum = A1'.stars.sum :=
    assignList_sum aStars A1'.stars haStars_nd haStars_len
  obtain ⟨G, hext2G, hl3_all⟩ :=
    stage2Left st2 1 (n - 1) A1'.stars.length o sFun hm1_pos ho_le
      (by dsimp [st2, BagState.stepRaw, L2]; omega)
      (by dsimp [st2, BagState.stepRaw, R2]; omega)
      (by omega)
      rfl
      (by dsimp [st2, BagState.stepRaw, L2, R2]; omega)
      hodd_s heven_s
      (by dsimp [st2, BagState.stepRaw, L2, R2]; rw [hsum_s]; omega)
  have hrootG : G.root.val = 0 := by rw [hext2G.root_eq]; exact hst1.1
  have hC_par : ∀ x ∈ Cfull, x ≠ G.root ∧ G.par x = ⟨n, by omega⟩ := by
    intro x hx
    rw [mem_altChainL n m1 1 (n - 1) _ _ (by omega)] at hx
    have hne : x ≠ G.root := by intro h; have := congrArg Fin.val h; rw [hrootG] at this; omega
    refine ⟨hne, ?_⟩
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hout : x.val < st2.L ∨ st2.R < x.val := Or.inl (by dsimp [st2, BagState.stepRaw, L2]; omega)
      rw [hext2G.par_out x hout]
      exact st1.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by rw [hst1.2.2.1]; omega) (by dsimp [L2]; omega)
    · have hout : x.val < st2.L ∨ st2.R < x.val := Or.inr (by dsimp [st2, BagState.stepRaw, R2]; omega)
      rw [hext2G.par_out x hout]
      exact st1.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by dsimp [R2]; omega) (by rw [hst1.2.2.2.1]; omega)
  apply T.zeroCentered_of_children rfl rfl G (Or.inl hrootG)
    (fun _ => ⟨n, by omega⟩)
    (fun i1 i2 _ => Fin.ext (by have := i1.isLt; have := i2.isLt; dsimp [T, singleBranchTree] at *; omega))
    (fun _ => ⟨by intro h; have := congrArg Fin.val h; rw [hrootG] at this; dsimp at this; omega,
      by rw [hext2G.par_out _ (Or.inr (by dsimp [st2, BagState.stepRaw, R2]; omega))]
         dsimp only [st2]
         rw [st1.stepRaw_par_outside _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp [R2]; omega)),
             hext2G.root_eq]
         exact hst1.2.2.2.2.2.2 ⟨n, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩)
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ => aLeaves)
    (fun i => by cases i with | mk iv hi => cases iv with | zero => exact haLeaves_len | succ _ => simp [T, singleBranchTree] at hi)
    (fun _ => haLeaves_nd)
    (fun _ x hx => hC_par x (hC_split ▸ List.mem_append_right _ hx))
    (fun _ => aStars)
    (fun i => by cases i with | mk iv hi => cases iv with | zero => exact haStars_len | succ _ => simp [T, singleBranchTree] at hi)
    (fun _ => haStars_nd)
    (fun _ x hx => hC_par x (hC_split ▸ List.mem_append_left _ hx))
    (fun _ x hx => ha_disj x hx)
    (fun i j => by
      cases i with | mk iv hi => cases iv with
      | succ _ => simp [T, singleBranchTree] at hi
      | zero =>
        have hjlt : j.val < aStars.length := by rw [haStars_len]; exact j.isLt
        obtain ⟨ls, hlen, hnd, hpar⟩ := hl3_all aStars[j.val] (List.getElem_mem hjlt)
        refine ⟨ls, ?_, hnd, fun x hx => ⟨(hpar x hx).2.2.1, (hpar x hx).2.2.2⟩⟩
        rw [hlen]; dsimp [sFun]
        exact assignList_getElem aStars A1'.stars haStars_nd haStars_len j.val hjlt)

/-- **Lemma 6(2) (Odd `m₁ = p₁ + m₁⁺`)**: Arbitrary `p₁ ≥ 0` and arbitrary mixed odd/even `s(w) ≥ 1`. -/
theorem lemma6_odd (A1 : BranchA) (hodd : A1.numL2 % 2 = 1) :
    HasZeroCenteredGraceful (singleBranchTree A1).numEdges (singleBranchTree A1).toGraph .center := by
  let isOdd : Nat → Bool := fun x => x % 2 == 1
  let stars' := listFilterPartition A1.stars isOdd
  have hlen_s : stars'.length = A1.stars.length := listFilterPartition_length A1.stars isOdd
  have hsum_s : stars'.sum = A1.stars.sum := by
    have h := listFilterPartition_sum A1.stars isOdd id; simpa [List.map_id] using h
  let ⟨eS, heS⟩ := listFilterPartitionEquiv A1.stars isOdd
  let A1' : BranchA :=
    { p := A1.p, stars := stars'
      stars_ne := fun h => A1.stars_ne (List.eq_nil_of_length_eq_zero (by rw [← hlen_s, h]; rfl))
      stars_pos := fun s hs => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        have hback := heS (eS.invFun ⟨j, hj⟩)
        simp only [eS.right_inv] at hback
        change stars'[j]'hj ≥ 1
        rw [show stars'[j]'hj = A1.stars[eS.invFun ⟨j, hj⟩] from hback]
        exact A1.stars_pos _ (List.getElem_mem _) }
  have hA1'_edges : A1.numEdges = A1'.numEdges := by
    dsimp [BranchA.numEdges, BranchA.numL2, BranchA.numL3, A1']; omega
  apply RootedH3Tree.zeroCentered_of_reindexBranchStars (singleBranchTree A1) (singleBranchTree A1')
    rfl (fun i => by cases i with | mk iv hi => cases iv with | zero => rfl | succ _ => simp [singleBranchTree] at hi)
    (fun i => match i with | ⟨0, _⟩ => eS | ⟨_ + 1, hi⟩ => absurd hi (by simp [singleBranchTree]))
    (fun i j => match i with | ⟨0, _⟩ => heS j | ⟨_ + 1, hi⟩ => absurd hi (by simp [singleBranchTree]))
    rfl rfl (by simp [singleBranchTree, hA1'_edges])
  let o := (A1.stars.filter isOdd).length
  have ho_le : o ≤ A1'.stars.length := by dsimp [A1', stars', listFilterPartition, o]; simp
  apply lemma6_odd_sorted A1' o (by dsimp [BranchA.numL2, A1']; dsimp [BranchA.numL2] at hodd; omega) ho_le
  · intro j hj
    have hlt_f : j < (A1.stars.filter isOdd).length := hj
    simp only [A1', stars', listFilterPartition, List.getElem_append_left hlt_f]
    have hmem_f := List.getElem_mem (l := A1.stars.filter isOdd) (n := j) hlt_f
    rw [List.mem_filter] at hmem_f
    exact ⟨A1.stars_pos _ hmem_f.1, beq_iff_eq.mp hmem_f.2⟩
  · intro j hge hj
    have hge_f : (A1.stars.filter isOdd).length ≤ j := hge
    simp only [A1', stars', listFilterPartition, List.getElem_append_right hge_f]
    have hflen : (A1.stars.filter isOdd).length + (A1.stars.filter (fun x => !isOdd x)).length = A1'.stars.length := by
      dsimp [A1', stars', listFilterPartition]; simp
    have hmem_f := List.getElem_mem (l := A1.stars.filter (fun x => !isOdd x))
      (n := j - (A1.stars.filter isOdd).length) (by dsimp [o] at hge; omega)
    rw [List.mem_filter] at hmem_f
    have hpos := A1.stars_pos _ hmem_f.1
    have hmod : (A1.stars.filter (fun x => !isOdd x))[j - (A1.stars.filter isOdd).length] % 2 = 0 := by
      have := hmem_f.2; dsimp [isOdd] at this; simp at this; omega
    exact ⟨by omega, hmod⟩

private theorem lemma6_even_core (B : BranchA) (bal : Nat)
    (hm1_ge : 4 ≤ B.numL2) (hm1_ev : B.numL2 % 2 = 0)
    (hBeven : ∀ s ∈ B.stars, 2 ≤ s ∧ s % 2 = 0)
    (hbal_le : bal ≤ 2) (hbal_par : B.stars.length % 2 = bal % 2)
    (hkR_ge : 1 ≤ (B.stars.length - bal) / 2)
    (hkR_le : (B.stars.length - bal) / 2 ≤ B.numL2 / 2 - 1)
    (hkL_ge : 2 ≤ (B.stars.length - bal) / 2 + bal)
    (hkL_le : (B.stars.length - bal) / 2 + bal ≤ B.numL2 / 2 + 1)
    (hB31 : (B.stars.length - bal) / 2 + bal = 3 → (B.stars.length - bal) / 2 = 1 →
      4 ≤ B.stars[B.stars.length - 1]'(by omega)) :
    HasZeroCenteredGraceful (singleBranchTree B).numEdges (singleBranchTree B).toGraph .center := by
  let kR := (B.stars.length - bal) / 2
  let kL := kR + bal
  have hbal_le_len : bal ≤ B.stars.length := by omega
  have hk_sum : kL + kR = B.stars.length := by
    have h1 : 2 * kR = B.stars.length - bal := by dsimp [kR]; omega
    dsimp [kL]; omega
  let T := singleBranchTree B
  let n := T.numEdges
  let m1 := B.numL2
  have hm1_def : m1 = B.p + B.stars.length := rfl
  have hkR_le' : kR ≤ m1 / 2 - 1 := hkR_le
  have hkL_le' : kL ≤ m1 / 2 + 1 := hkL_le
  have hsum_ge : 2 * B.stars.length ≤ B.stars.sum := by
    have hgen : ∀ l : List Nat, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih => have := hl a List.mem_cons_self; have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)); simp; omega
    exact hgen B.stars (fun x hx => (hBeven x hx).1)
  have hn_eq : n = 1 + m1 + B.stars.sum := by
    dsimp [n, T, m1, BranchA.numL2]; rw [singleBranchTree_numEdges]; omega
  let st1 := BagState.initStar n ⟨n, by omega⟩ 0 1 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst1 := BagState.initStar_props n ⟨n, by omega⟩ 0 1 (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  let L2 := m1 / 2 + 2
  let R2 := n - m1 / 2
  let st2 := st1.stepRaw ⟨2, by omega⟩ L2 R2
    (by rw [hst1.2.2.1]; dsimp [L2]; omega)
    (by dsimp [L2, R2]; omega)
    (by rw [hst1.2.2.2.1]; dsimp [R2]; omega)
    (by rw [hst1.2.1]; dsimp [L2, R2]; omega)
    (Or.inl (by dsimp [L2]; omega))
  let aStars := finInterval n 1 kL (by omega) ++
                finInterval n (n - kR) kR (by omega)
  let aLeaves := finInterval n (1 + kL) (m1 / 2 + 1 - kL) (by omega) ++
                 finInterval n (n - m1 / 2 + 1) (m1 / 2 - 1 - kR) (by omega)
  have haStars_len : aStars.length = B.stars.length := by
    simp [aStars, finInterval_length]; omega
  have haLeaves_len : aLeaves.length = B.p := by
    simp [aLeaves, finInterval_length]
    change (m1 / 2 + 1 - kL) + (m1 / 2 - 1 - kR) = B.p
    omega
  have haStars_nd : aStars.Nodup := by
    dsimp [aStars]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  have haLeaves_nd : aLeaves.Nodup := by
    dsimp [aLeaves]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  have ha_disj : ∀ x, x ∈ aLeaves → x ∉ aStars := by
    intro x hx1 hx2; simp only [aLeaves, aStars, List.mem_append, mem_finInterval] at hx1 hx2; omega
  let sFun := assignList aStars B.stars
  have hsum_s : ((finInterval n 1 kL (by omega)).map sFun).sum +
      ((finInterval n (n - 1 + 1 - kR) kR (by omega)).map sFun).sum = B.stars.sum := by
    have hmap := assignList_sum aStars B.stars haStars_nd haStars_len
    simp only [aStars, List.map_append, List.sum_append] at hmap
    rw [finInterval_eq_of_eq (by omega) (by omega) (show n - 1 + 1 - kR = n - kR by omega) rfl]
    exact hmap
  have hs31 : kL = 3 → kR = 1 → 4 ≤ sFun ⟨n - 1, by omega⟩ := by
    intro h3 h1
    have hlast_eq : aStars[B.stars.length - 1]'(by omega) = ⟨n - 1, by omega⟩ := by
      apply Fin.ext; dsimp [aStars]
      rw [List.getElem_append_right (by rw [finInterval_length]; omega),
          finInterval_getElem, finInterval_length]
      omega
    rw [← hlast_eq]; dsimp [sFun]
    rw [assignList_getElem aStars B.stars haStars_nd haStars_len (B.stars.length - 1) (by omega)]
    exact hB31 h3 h1
  obtain ⟨G, hext2G, hl3_all⟩ :=
    stage2FromLeftPlus2 st2 1 (n - 1) kL kR sFun hkL_ge hkR_ge (by dsimp [kL]; omega)
      (by dsimp [st2, BagState.stepRaw, L2]; omega)
      (by dsimp [st2, BagState.stepRaw, R2]; omega)
      (by omega)
      rfl
      (by dsimp [st2, BagState.stepRaw, L2, R2]; omega)
      (fun w hw => by
        rw [finInterval_eq_of_eq (by omega) (by omega) (show n - 1 + 1 - kR = n - kR by omega) rfl] at hw
        exact assignList_forall aStars B.stars haStars_nd haStars_len hBeven w hw)
      (by dsimp [st2, BagState.stepRaw, L2, R2]; rw [hsum_s]; omega)
      hs31
  have hrootG : G.root.val = 0 := by rw [hext2G.root_eq]; exact hst1.1
  have hW_par : ∀ x : Fin (n + 1), (1 ≤ x.val ∧ x.val < L2) ∨ (R2 < x.val ∧ x.val ≤ n - 1) →
      x ≠ G.root ∧ G.par x = ⟨n, by omega⟩ := by
    intro x hx
    have hne : x ≠ G.root := by intro h; have := congrArg Fin.val h; rw [hrootG] at this; dsimp [L2, R2] at hx; omega
    refine ⟨hne, ?_⟩
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hext2G.par_out x (Or.inl h2)]
      exact st1.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by rw [hst1.2.2.1]; omega) h2
    · rw [hext2G.par_out x (Or.inr h1)]
      exact st1.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x h1 (by rw [hst1.2.2.2.1]; omega)
  apply T.zeroCentered_of_children rfl rfl G (Or.inl hrootG)
    (fun _ => ⟨n, by omega⟩)
    (fun i1 i2 _ => Fin.ext (by have := i1.isLt; have := i2.isLt; dsimp [T, singleBranchTree] at *; omega))
    (fun _ => ⟨by intro h; have := congrArg Fin.val h; rw [hrootG] at this; dsimp at this; omega,
      by rw [hext2G.par_out _ (Or.inr (by dsimp [st2, BagState.stepRaw, R2]; omega))]
         dsimp only [st2]
         rw [st1.stepRaw_par_outside _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp [R2]; omega)),
             hext2G.root_eq]
         exact hst1.2.2.2.2.2.2 ⟨n, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩)
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ j => absurd j.isLt (Nat.not_lt_zero _))
    (fun j => absurd j.isLt (Nat.not_lt_zero _))
    (fun _ => aLeaves)
    (fun i => by cases i with | mk iv hi => cases iv with | zero => exact haLeaves_len | succ _ => simp [T, singleBranchTree] at hi)
    (fun _ => haLeaves_nd)
    (fun _ x hx => by
      simp only [aLeaves, List.mem_append, mem_finInterval] at hx
      exact hW_par x (by dsimp [L2, R2]; omega))
    (fun _ => aStars)
    (fun i => by cases i with | mk iv hi => cases iv with | zero => exact haStars_len | succ _ => simp [T, singleBranchTree] at hi)
    (fun _ => haStars_nd)
    (fun _ x hx => by
      simp only [aStars, List.mem_append, mem_finInterval] at hx
      exact hW_par x (by dsimp [L2, R2]; omega))
    (fun _ x hx => ha_disj x hx)
    (fun i j => by
      cases i with | mk iv hi => cases iv with
      | succ _ => simp [T, singleBranchTree] at hi
      | zero =>
        have hjlt : j.val < aStars.length := by rw [haStars_len]; exact j.isLt
        have hmem_int : aStars[j.val] ∈ finInterval n 1 kL (by omega) ++
            finInterval n (n - 1 + 1 - kR) kR (by omega) := by
          rw [finInterval_eq_of_eq (by omega) (by omega) (show n - 1 + 1 - kR = n - kR by omega) rfl]
          exact List.getElem_mem hjlt
        obtain ⟨ls, hlen, hnd, hpar⟩ := hl3_all aStars[j.val] hmem_int
        refine ⟨ls, ?_, hnd, fun x hx => ⟨(hpar x hx).2.2.1, (hpar x hx).2.2.2⟩⟩
        rw [hlen]; dsimp [sFun]
        exact assignList_getElem aStars B.stars haStars_nd haStars_len j.val hjlt)

/-- **Lemma 6(3) (Even `m₁ ≥ 4`, all even `s(w) ≥ 2`)**. -/
theorem lemma6_even (A1 : BranchA)
    (hm1_ge : 4 ≤ A1.numL2) (hm1_ev : A1.numL2 % 2 = 0)
    (heven_s : ∀ s ∈ A1.stars, 2 ≤ s ∧ s % 2 = 0)
    (hbal_ex : ∃ bal : Nat, bal ≤ 2 ∧ A1.stars.length % 2 = bal % 2 ∧
      let kR := (A1.stars.length - bal) / 2
      let kL := kR + bal
      1 ≤ kR ∧ kR ≤ A1.numL2 / 2 - 1 ∧ 2 ≤ kL ∧ kL ≤ A1.numL2 / 2 + 1 ∧
      (kL = 3 → kR = 1 → ∃ s ∈ A1.stars, 4 ≤ s)) :
    HasZeroCenteredGraceful (singleBranchTree A1).numEdges (singleBranchTree A1).toGraph .center := by
  obtain ⟨bal, hbal_le, hbal_par, hkR_ge, hkR_le, hkL_ge, hkL_le, h31⟩ := hbal_ex
  by_cases hc31 : (A1.stars.length - bal) / 2 + bal = 3 ∧ (A1.stars.length - bal) / 2 = 1
  · obtain ⟨s0, hs0_mem, hs0_ge4⟩ := h31 hc31.1 hc31.2
    obtain ⟨idx, hidx, hs0_eq⟩ := List.getElem_of_mem hs0_mem
    let stars' := listMoveToBack A1.stars ⟨idx, hidx⟩
    let eS := listMoveToBackEquiv A1.stars ⟨idx, hidx⟩
    have hlen' : stars'.length = A1.stars.length := listMoveToBack_length A1.stars ⟨idx, hidx⟩
    have hsum' : stars'.sum = A1.stars.sum := by
      have := listMoveToBack_sum A1.stars ⟨idx, hidx⟩ id; simpa [List.map_id] using this
    let B : BranchA :=
      { p := A1.p, stars := stars'
        stars_ne := fun h => A1.stars_ne (List.eq_nil_of_length_eq_zero (by rw [← hlen', h]; rfl))
        stars_pos := fun s hs => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
          have hback := listMoveToBack_getElem A1.stars ⟨idx, hidx⟩ (eS.invFun ⟨j, hj⟩)
          simp only [eS, (listMoveToBackEquiv A1.stars ⟨idx, hidx⟩).right_inv] at hback
          change stars'[j]'hj ≥ 1
          rw [show stars'[j]'hj = A1.stars[eS.invFun ⟨j, hj⟩] from hback]
          exact A1.stars_pos _ (List.getElem_mem _) }
    have hB_edges : A1.numEdges = B.numEdges := by
      dsimp [BranchA.numEdges, BranchA.numL2, BranchA.numL3, B]; omega
    have hB_m1 : B.numL2 = A1.numL2 := by dsimp [BranchA.numL2, B]; omega
    apply RootedH3Tree.zeroCentered_of_reindexBranchStars (singleBranchTree A1) (singleBranchTree B)
      rfl (fun i => by cases i with | mk iv hi => cases iv with | zero => rfl | succ _ => simp [singleBranchTree] at hi)
      (fun i => match i with | ⟨0, _⟩ => eS | ⟨_ + 1, hi⟩ => absurd hi (by simp [singleBranchTree]))
      (fun i j => match i with | ⟨0, _⟩ => listMoveToBack_getElem A1.stars ⟨idx, hidx⟩ j | ⟨_ + 1, hi⟩ => absurd hi (by simp [singleBranchTree]))
      rfl rfl (by simp [singleBranchTree, hB_edges])
    apply lemma6_even_core B bal (by omega) (by omega)
      (fun s hs => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        have hback := listMoveToBack_getElem A1.stars ⟨idx, hidx⟩ (eS.invFun ⟨j, hj⟩)
        simp only [eS, (listMoveToBackEquiv A1.stars ⟨idx, hidx⟩).right_inv] at hback
        change 2 ≤ stars'[j]'hj ∧ stars'[j]'hj % 2 = 0
        rw [show stars'[j]'hj = A1.stars[eS.invFun ⟨j, hj⟩] from hback]
        exact heven_s _ (List.getElem_mem _))
      hbal_le (by change stars'.length % 2 = bal % 2; rw [hlen']; exact hbal_par)
      (by change 1 ≤ (stars'.length - bal) / 2; rw [hlen']; exact hkR_ge)
      (by change (stars'.length - bal) / 2 ≤ B.numL2 / 2 - 1; rw [hlen', hB_m1]; exact hkR_le)
      (by change 2 ≤ (stars'.length - bal) / 2 + bal; rw [hlen']; exact hkL_ge)
      (by change (stars'.length - bal) / 2 + bal ≤ B.numL2 / 2 + 1; rw [hlen', hB_m1]; exact hkL_le)
    · intro _ _
      have hlast := listMoveToBack_getElem A1.stars ⟨idx, hidx⟩ ⟨idx, hidx⟩
      have hval : ((listMoveToBackEquiv A1.stars ⟨idx, hidx⟩).toFun ⟨idx, hidx⟩).val = A1.stars.length - 1 := by
        simp [listMoveToBackEquiv]
      have hge : stars'[stars'.length - 1]'(by omega) = A1.stars[idx]'hidx := by
        have hidx_eq : stars'.length - 1 = A1.stars.length - 1 := by omega
        simp only [Fin.getElem_fin, hval] at hlast
        simpa only [stars', hidx_eq] using hlast
      change 4 ≤ stars'[stars'.length - 1]'(by omega)
      rw [hge, hs0_eq]; exact hs0_ge4
  · exact lemma6_even_core A1 bal hm1_ge hm1_ev heven_s hbal_le hbal_par hkR_ge hkR_le hkL_ge hkL_le
      (fun h1 h2 => absurd ⟨h1, h2⟩ hc31)

/-- **Lemma 6 (Unified Single-Branch 0-Centered Construction)**:
    Combines Cases (1) Caterpillar, (2) Odd `m₁`, and (3) Even `m₁ ≥ 4` with all-even `s(w) ≥ 2`. -/
theorem lemma6_single_branch (A1 : BranchA)
    (hcase :
      A1.stars.length = 1 ∨
      A1.numL2 % 2 = 1 ∨
      (4 ≤ A1.numL2 ∧ A1.numL2 % 2 = 0 ∧ (∀ s ∈ A1.stars, 2 ≤ s ∧ s % 2 = 0) ∧
        ∃ bal : Nat, bal ≤ 2 ∧ A1.stars.length % 2 = bal % 2 ∧
          let kR := (A1.stars.length - bal) / 2
          let kL := kR + bal
          1 ≤ kR ∧ kR ≤ A1.numL2 / 2 - 1 ∧ 2 ≤ kL ∧ kL ≤ A1.numL2 / 2 + 1 ∧
          (kL = 3 → kR = 1 → ∃ s ∈ A1.stars, 4 ≤ s))) :
    HasZeroCenteredGraceful (singleBranchTree A1).numEdges (singleBranchTree A1).toGraph .center := by
  rcases hcase with h1 | h2 | ⟨h3a, h3b, h3c, h3d⟩
  · exact lemma6_caterpillar A1 h1
  · exact lemma6_odd A1 h2
  · exact lemma6_even A1 h3a h3b h3c h3d

end GracefulDiam6
