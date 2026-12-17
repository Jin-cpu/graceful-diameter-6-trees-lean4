/-
  GracefulDiam6.Stage2Atoms
  =========================
  Zero-sorry Lean 4.36.0 formalization of:
  1. `NiceChain` (unified strict `NicelyAttainable` + non-empty `Attainable` predicate).
  2. Symbolic 3-state (`zero | one | full`) Stage-2 slice walk engine (`SymWalkState` +
     `runSymSteps_slice`) handling both finite atoms and arbitrary-offset infinite carry ladders.
  3. All finite Stage-2 atoms (`o`, `eeee`, `eoooe`, `eoeeoe`, `eeoeoeeooe`, `e`, `ee`, `eee`,
     `eeeo`, `oeooo`, `oeoooo`) and all 7 infinite carry families (`ee o^{2k}`, `ee o^{2k} ee`,
     `ee o^{2+2d} eooooo`, `ee o^{5+2d} eoo`, `ee o^{6+2d} eo`, `ee o^{1+2d} e^{3+4c} oe`,
     `eo e^{2+4c} oe`), plus arbitrary `(oo, eeee)` block interleaving (`expandBlocks`).
-/

import GracefulDiam6.AttainableCalculus

namespace GracefulDiam6

/-! ## 1. `NiceChain` and Block Repetition Combinators -/

def NiceChain (w : List StarParity) : Prop :=
  NicelyAttainable w ∧ (w ≠ [] → Attainable w)

theorem NiceChain.nil : NiceChain [] :=
  ⟨NicelyAttainable.nil, fun h => False.elim (h rfl)⟩

theorem NiceChain.append {w₁ w₂ : List StarParity}
    (h₁ : NiceChain w₁) (h₂ : NiceChain w₂) : NiceChain (w₁ ++ w₂) := by
  refine ⟨NicelyAttainable.append h₁.1 h₂.1, fun hne => ?_⟩
  by_cases hw₂ : w₂ = []
  · subst hw₂; rw [List.append_nil] at hne ⊢; exact h₁.2 hne
  · exact NicelyAttainable.append_att h₁.1 (h₂.2 hw₂)

theorem NiceChain.append_att {w₁ w₂ : List StarParity}
    (h₁ : NiceChain w₁) (h₂ : Attainable w₂) : Attainable (w₁ ++ w₂) :=
  NicelyAttainable.append_att h₁.1 h₂

def repWord : Nat → List StarParity → List StarParity
  | 0, _ => []
  | q + 1, w => w ++ repWord q w

private theorem replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · rename_i hn; exact absurd h hn

private theorem ite_false_eq {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split
  · rename_i hp; exact absurd hp h
  · rfl

theorem repWord_singleton (q : Nat) (p : StarParity) :
    repWord q [p] = List.replicate q p := by
  induction q with
  | zero => rfl
  | succ q ih => simp [repWord, List.replicate_succ, ih]

theorem repWord_add (a b : Nat) (w : List StarParity) :
    repWord (a + b) w = repWord a w ++ repWord b w := by
  induction a with
  | zero => simp [repWord]
  | succ a ih => simp [Nat.succ_add, repWord, ih, List.append_assoc]

private theorem repWord_snoc (k : Nat) (x : List StarParity) :
    repWord k x ++ x = x ++ repWord k x := by
  induction k with
  | zero => simp [repWord]
  | succ k ih => dsimp [repWord]; rw [List.append_assoc, ih]

private theorem repWord_e4_comm_e3 (ec : Nat) :
    repWord ec [StarParity.e, .e, .e, .e] ++ [.e, .e, .e] =
      [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] := by
  induction ec with
  | zero => rfl
  | succ k ih =>
      change ([.e, .e, .e, .e] ++ repWord k [.e, .e, .e, .e]) ++ [.e, .e, .e] =
        [.e, .e, .e] ++ ([.e, .e, .e, .e] ++ repWord k [.e, .e, .e, .e])
      rw [List.append_assoc, ih]; rfl

theorem NiceChain.rep {w : List StarParity} (q : Nat) (h : NiceChain w) :
    NiceChain (repWord q w) := by
  induction q with
  | zero => exact NiceChain.nil
  | succ _ ih => exact h.append ih

theorem NiceChain.replicate_singleton {p : StarParity} (q : Nat) (h : NiceChain [p]) :
    NiceChain (List.replicate q p) := by
  rw [← repWord_singleton]; exact h.rep q

/-! ## 2. Definitional List Indexing (`atIdx`), Prefix Sums (`sumRange`), and Parity Bounds -/

def atIdx {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, j + 1 => atIdx d xs j

theorem atIdx_eq_getElem {α : Type} : (l : List α) → (d : α) → (j : Nat) →
    (hj : j < l.length) → atIdx d l j = l[j]'hj
  | [], _, _, hj => by simp at hj
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, d, j + 1, hj => atIdx_eq_getElem xs d j (Nat.lt_of_succ_lt_succ hj)

theorem atIdx_replicate {α : Type} : (n : Nat) → (x d : α) → (j : Nat) →
    j < n → atIdx d (List.replicate n x) j = x
  | 0, _, _, _, hj => by omega
  | _ + 1, _, _, 0, _ => rfl
  | n + 1, x, d, j + 1, hj => atIdx_replicate n x d j (by omega)

theorem atIdx_append_left {α : Type} : (a b : List α) → (d : α) → (j : Nat) →
    j < a.length → atIdx d (a ++ b) j = atIdx d a j
  | [], _, _, _, hj => by simp at hj
  | _ :: _, _, _, 0, _ => rfl
  | _ :: xs, b, d, j + 1, hj => atIdx_append_left xs b d j (Nat.lt_of_succ_lt_succ hj)

theorem atIdx_append_mid {α : Type} : (pre mid post : List α) → (d : α) → (i : Nat) →
    i < mid.length → atIdx d (pre ++ mid ++ post) (pre.length + i) = atIdx d mid i
  | [], mid, post, d, i, hi => by
      simp only [List.nil_append, List.length_nil, Nat.zero_add]
      exact atIdx_append_left mid post d i hi
  | _ :: xs, mid, post, d, i, hi => by
      simp only [List.cons_append, List.length_cons]
      have hadd : xs.length + 1 + i = (xs.length + i) + 1 := by omega
      rw [hadd]; exact atIdx_append_mid xs mid post d i hi

theorem atIdx_set {α : Type} : (l : List α) → (idx : Nat) → (v d : α) → (j : Nat) →
    idx < l.length → atIdx d (l.set idx v) j = (if j = idx then v else atIdx d l j)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, 0, _, _, 0, _ => rfl
  | _ :: _, 0, _, _, _ + 1, _ => rfl
  | _ :: _, _ + 1, _, _, 0, _ => rfl
  | _ :: xs, i + 1, v, d, j + 1, h => by
      dsimp [List.set, atIdx]
      rw [atIdx_set xs i v d j (Nat.lt_of_succ_lt_succ h)]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange f k + f k

theorem sumRange_zero (k : Nat) : sumRange (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [sumRange, ih]

theorem sumRange_congr {f g : Nat → Nat} (k : Nat) (h : ∀ j < k, f j = g j) :
    sumRange f k = sumRange g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [sumRange]
      rw [ih (fun j hj => h j (by omega)), h k (by omega)]

theorem sumRange_add_at (f : Nat → Nat) (k idx d : Nat) (hidx : idx < k) :
    sumRange (fun j => if j = idx then f j + d else f j) k = sumRange f k + d := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [sumRange]
      by_cases heq : k = idx
      · subst heq
        have hcon : sumRange (fun j => if j = k then f j + d else f j) k = sumRange f k :=
          sumRange_congr k (fun j hj => by simp [Nat.ne_of_lt hj])
        simp [hcon]; omega
      · rw [ih (by omega)]
        simp [heq]; omega

theorem sumRange_shift (f : Nat → Nat) (k : Nat) :
    sumRange f (k + 1) = f 0 + sumRange (fun j => f (j + 1)) k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
      change sumRange f (k + 1) + f (k + 1) = f 0 + (sumRange (fun j => f (j + 1)) k + f (k + 1))
      rw [ih]; omega

theorem sumRange_atIdx_eq_sum : (ds : List Nat) →
    sumRange (atIdx 0 ds) ds.length = ds.sum
  | [] => rfl
  | x :: xs => by
      rw [List.length_cons, sumRange_shift, List.sum_cons]
      dsimp [atIdx]
      rw [sumRange_atIdx_eq_sum xs]

theorem sumRange_le (f g : Nat → Nat) (k : Nat) (hle : ∀ j < k, f j ≤ g j) :
    sumRange f k ≤ sumRange g k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumRange]
      have h1 := ih (fun j hj => hle j (by omega))
      have h2 := hle k (by omega)
      omega

theorem sumRange_lt_of_lt (f g : Nat → Nat) (k v : Nat)
    (hv : v < k) (hle : ∀ j < k, f j ≤ g j) (hlt : f v < g v) :
    sumRange f k < sumRange g k := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [sumRange]
      by_cases heq : v = k
      · subst heq
        have h1 := sumRange_le f g v (fun j hj => hle j (by omega))
        omega
      · have h1 := ih (by omega) (fun j hj => hle j (by omega))
        have h2 := hle k (by omega)
        omega

theorem sumRange_eq_except (f g : Nat → Nat) (k v : Nat)
    (hv : v < k) (heq : ∀ j < k, j ≠ v → f j = g j) (hle : f v ≤ g v) :
    sumRange f k + (g v - f v) = sumRange g k := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [sumRange]
      by_cases hvk : v = k
      · subst hvk
        have hcon : sumRange f v = sumRange g v :=
          sumRange_congr v (fun j hj => heq j (by omega) (Nat.ne_of_lt hj))
        rw [hcon]; omega
      · have h1 := ih (by omega) (fun j hj hne => heq j (by omega) hne)
        have h2 := heq k (by omega) (fun h => hvk h.symm)
        omega

theorem natDist_add_left (off a b : Nat) : natDist (off + a) (off + b) = natDist a b := by
  unfold natDist; split <;> split <;> omega

def minParity : StarParity → Nat
  | .o => 1
  | .e => 2

theorem matchesParities_atIdx : {ds : List Nat} → {w : List StarParity} →
    MatchesParities ds w → (j : Nat) → j < w.length →
    minParity (atIdx .o w j) ≤ atIdx 0 ds j ∧
    (atIdx 0 ds j) % 2 = (minParity (atIdx .o w j)) % 2
  | [], _, ⟨hlen, _, _⟩, _, hj => by simp [← hlen] at hj
  | _ :: _, [], _, _, hj => by simp at hj
  | x :: _, p :: _, ⟨_, hpos, hmap⟩, 0, _ => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hx1 : 1 ≤ x := hpos x List.mem_cons_self
      dsimp [atIdx]
      cases p with
      | o =>
          have ⟨ho1, ho2⟩ := parityOf_odd hmap.1
          exact ⟨ho1, ho2⟩
      | e =>
          have ⟨he1, he2⟩ := parityOf_even_pos hx1 hmap.1
          exact ⟨he1, he2⟩
  | _ :: xs, _ :: ws, ⟨hlen, hpos, hmap⟩, j + 1, hj => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      exact matchesParities_atIdx
        ⟨Nat.succ.inj hlen, fun y hy => hpos y (List.mem_cons_of_mem _ hy), hmap.2⟩
        j (Nat.lt_of_succ_lt_succ hj)

/-! ## 3. Symbolic 3-State Stage-2 Walk Engine (`SlotSt`, `SymWalkState`) -/

inductive SlotSt where
  | zero | one | full
deriving DecidableEq, Repr

def slotUsed (ds : List Nat) (s : SlotSt) (j : Nat) : Nat :=
  match s with
  | .zero => 0
  | .one => 1
  | .full => atIdx 0 ds j

structure SymWalkState (m n Q off L0 R0 : Nat) (G0 : GracefulParentTree n)
    (w : List StarParity) (ds : List Nat) where
  a : Nat
  u : Nat
  stFn : Nat → SlotSt
  st : BagState n
  ha : a ≤ w.length
  hu : 1 ≤ u ∧ u ≤ w.length + 1
  hpar_au : a % 2 ≠ u % 2
  hvalid : ∀ j < w.length, stFn j = .one → atIdx .o w j = .e
  hroot : st.tree.root = G0.root
  hL : L0 ≤ st.L
  hR : st.R ≤ R0
  hsz : st.R - st.L + 1 = (R0 - L0 + 1) - sumRange (fun j => slotUsed ds (stFn j) j) w.length
  hcur : st.cur.val = s2Tape m n (off + u)
  hsum : st.L + st.R = s2Tape m n (off + a) + s2Tape m n (off + u)
  hout : ∀ x : Fin (n + 1), (x.val < L0 ∨ R0 < x.val) → st.tree.par x = G0.par x
  hslots : ∀ j < w.length, ∃ kids : List (Fin (n + 1)),
    kids.length = slotUsed ds (stFn j) j ∧ kids.Nodup ∧
    ∀ x ∈ kids, L0 ≤ x.val ∧ x.val ≤ R0 ∧ (x.val < st.L ∨ st.R < x.val) ∧
      x ≠ st.tree.root ∧ (st.tree.par x).val = s2Tape m n (off + 1 + j)

theorem slotUsed_le {ds : List Nat} {w : List StarParity} (hmp : MatchesParities ds w)
    {stFn : Nat → SlotSt} (hvalid : ∀ j < w.length, stFn j = .one → atIdx .o w j = .e)
    (j : Nat) (hj : j < w.length) :
    slotUsed ds (stFn j) j ≤ atIdx 0 ds j := by
  have ⟨hmin, _⟩ := matchesParities_atIdx hmp j hj
  cases hs : stFn j with
  | zero => simp [slotUsed]
  | one =>
      have he := hvalid j hj hs
      rw [he] at hmin; dsimp [slotUsed, minParity] at hmin ⊢; omega
  | full => simp [slotUsed]

theorem slotUsed_lt_of_ne_full {ds : List Nat} {w : List StarParity} (hmp : MatchesParities ds w)
    {stFn : Nat → SlotSt} (hvalid : ∀ j < w.length, stFn j = .one → atIdx .o w j = .e)
    (j : Nat) (hj : j < w.length) (hne : stFn j ≠ .full) :
    slotUsed ds (stFn j) j < atIdx 0 ds j := by
  have ⟨hmin, _⟩ := matchesParities_atIdx hmp j hj
  cases hs : stFn j with
  | zero =>
      dsimp [slotUsed]
      cases hp : atIdx .o w j <;> rw [hp] at hmin <;> dsimp [minParity] at hmin <;> omega
  | one =>
      have he := hvalid j hj hs
      rw [he] at hmin; dsimp [slotUsed, minParity] at hmin ⊢; omega
  | full => exact absurd hs hne

def SymWalkState.init {m n Q off : Nat} (st0 : BagState n)
    (w : List StarParity) (ds : List Nat)
    (hcur : st0.cur.val = s2Tape m n (off + 1))
    (hsum : st0.L + st0.R = s2Tape m n off + s2Tape m n (off + 1)) :
    SymWalkState m n Q off st0.L st0.R st0.tree w ds where
  a := 0
  u := 1
  stFn := fun _ => .zero
  st := st0
  ha := Nat.zero_le _
  hu := ⟨Nat.le_refl 1, by omega⟩
  hpar_au := by decide
  hvalid := fun _ _ h => by cases h
  hroot := rfl
  hL := Nat.le_refl _
  hR := Nat.le_refl _
  hsz := by
    have hz : sumRange (fun j => slotUsed ds .zero j) w.length = 0 := sumRange_zero _
    rw [hz]; omega
  hcur := hcur
  hsum := by simpa using hsum
  hout := fun _ _ => rfl
  hslots := fun _ _ => ⟨[], rfl, List.nodup_nil, fun _ hx => False.elim (List.not_mem_nil hx)⟩

def validStepRule (p : StarParity) (s : SlotSt) (c : Nat) (drain : Bool) : Bool :=
  if drain then
    match s, p with
    | .zero, .o => c == 1
    | .zero, .e => (c == 0) || (c == 2)
    | .one,  .e => c == 1
    | _, _ => false
  else
    (s == .zero) && (p == .e) && (c == 1)

theorem SymWalkState.step {m n Q off L0 R0 : Nat} {G0 : GracefulParentTree n}
    {w : List StarParity} {ds : List Nat}
    (S : SymWalkState m n Q off L0 R0 G0 w ds)
    (b : Nat) (drain : Bool)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hoff_k : off + w.length ≤ 2 * Q + 1)
    (hoff_b : off + b ≤ 2 * Q + 1)
    (hmp : MatchesParities ds w)
    (hlo : m + 2 + Q ≤ L0) (hhi : R0 ≤ n - m - 1 - Q)
    (hbag_cap : ds.sum ≤ R0 - L0 + 1)
    (hu_k : S.u ≤ w.length)
    (hb : 1 ≤ b ∧ b ≤ w.length + 1)
    (hbu : b % 2 ≠ S.u % 2)
    (hrule : validStepRule (atIdx .o w (S.u - 1)) (S.stFn (S.u - 1)) (natDist S.a b / 2) drain = true)
    (hspare : drain = true → ds.sum < R0 - L0 + 1 ∨ ∃ v < w.length, v ≠ S.u - 1 ∧ S.stFn v ≠ .full) :
    ∃ S' : SymWalkState m n Q off L0 R0 G0 w ds,
      S'.a = S.u ∧ S'.u = b ∧
      S'.stFn = (fun j => if j = S.u - 1 then (if drain then .full else .one) else S.stFn j) := by
  have hidx : S.u - 1 < w.length := by have := S.hu.1; omega
  let newS : SlotSt := if drain then .full else .one
  let stFn' : Nat → SlotSt := fun j => if j = S.u - 1 then newS else S.stFn j
  have ⟨hmin, hpar_d⟩ := matchesParities_atIdx hmp (S.u - 1) hidx
  have hvalid' : ∀ j < w.length, stFn' j = .one → atIdx .o w j = .e := by
    intro j hj hs
    dsimp [stFn', newS] at hs
    by_cases hji : j = S.u - 1
    · subst hji; simp only [ite_true] at hs
      cases drain with
      | true => cases hs
      | false =>
          unfold validStepRule at hrule
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrule
          exact hrule.1.2
    · simp only [hji, ite_false] at hs
      exact S.hvalid j hj hs
  have hextra : ∃ extra : Nat,
      1 ≤ natDist S.a b / 2 + 2 * extra ∧
      slotUsed ds (S.stFn (S.u - 1)) (S.u - 1) + (natDist S.a b / 2 + 2 * extra) =
        slotUsed ds newS (S.u - 1) := by
    generalize hc_eq : natDist S.a b / 2 = c at hrule ⊢
    unfold validStepRule at hrule
    cases drain with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrule
        refine ⟨0, by omega, ?_⟩
        dsimp [newS]; rw [hrule.1.1, hrule.2]; rfl
    | true =>
        simp only [↓reduceIte] at hrule
        dsimp [newS]
        cases hs : S.stFn (S.u - 1) <;> cases hp : atIdx .o w (S.u - 1) <;>
          simp [hs, hp, Bool.or_eq_true, beq_iff_eq] at hrule
        · rw [hp] at hmin hpar_d; dsimp [minParity] at hmin hpar_d
          refine ⟨(atIdx 0 ds (S.u - 1) - 1) / 2, by omega, by dsimp [slotUsed]; omega⟩
        · rw [hp] at hmin hpar_d; dsimp [minParity] at hmin hpar_d
          rcases hrule with hc0 | hc2
          · refine ⟨atIdx 0 ds (S.u - 1) / 2, by omega, by dsimp [slotUsed]; omega⟩
          · refine ⟨(atIdx 0 ds (S.u - 1) - 2) / 2, by omega, by dsimp [slotUsed]; omega⟩
        · rw [hp] at hmin hpar_d; dsimp [minParity] at hmin hpar_d
          refine ⟨(atIdx 0 ds (S.u - 1) - 2) / 2, by omega, by dsimp [slotUsed]; omega⟩
  rcases hextra with ⟨extra, hd_pos, hslot_add⟩
  let d := natDist S.a b / 2 + 2 * extra
  have hsum_new : sumRange (fun j => slotUsed ds (stFn' j) j) w.length =
      sumRange (fun j => slotUsed ds (S.stFn j) j) w.length + d := by
    have hcon : sumRange (fun j => slotUsed ds (stFn' j) j) w.length =
        sumRange (fun j => if j = S.u - 1 then slotUsed ds (S.stFn j) j + d else slotUsed ds (S.stFn j) j) w.length :=
      sumRange_congr w.length (fun j _ => by
        dsimp [stFn', d]
        by_cases hji : j = S.u - 1
        · subst hji; simp [hslot_add]
        · simp [hji])
    rw [hcon, sumRange_add_at _ w.length (S.u - 1) d hidx]
  have hsum_ds : sumRange (atIdx 0 ds) w.length = ds.sum := by
    rw [← hmp.1]; exact sumRange_atIdx_eq_sum ds
  have hle_new : ∀ j < w.length, slotUsed ds (stFn' j) j ≤ atIdx 0 ds j :=
    fun j hj => slotUsed_le hmp hvalid' j hj
  have hlt_cap : sumRange (fun j => slotUsed ds (stFn' j) j) w.length < R0 - L0 + 1 := by
    cases hdrain : drain with
    | false =>
        have hne_f : stFn' (S.u - 1) ≠ .full := by dsimp [stFn', newS]; simp [hdrain]
        have hlt_v := slotUsed_lt_of_ne_full hmp hvalid' (S.u - 1) hidx hne_f
        have hlt_s := sumRange_lt_of_lt _ (atIdx 0 ds) w.length (S.u - 1) hidx hle_new hlt_v
        omega
    | true =>
        rcases hspare hdrain with hstrict | ⟨v, hv, hne_v, hnf_v⟩
        · have hle_s := sumRange_le _ (atIdx 0 ds) w.length hle_new
          omega
        · have hnf_v' : stFn' v ≠ .full := by dsimp [stFn']; simp [hne_v, hnf_v]
          have hlt_v := slotUsed_lt_of_ne_full hmp hvalid' v hv hnf_v'
          have hlt_s := sumRange_lt_of_lt _ (atIdx 0 ds) w.length v hv hle_new hlt_v
          omega
  have hd_dist : natDist (off + S.a) (off + b) / 2 + 2 * extra = d := by
    dsimp [d]; rw [natDist_add_left]
  have hd_lt_bag : natDist (off + S.a) (off + b) / 2 + 2 * extra < S.st.R - S.st.L + 1 := by
    rw [hd_dist]; have := S.hsz; omega
  obtain ⟨st', newKids, hrt', hL', hR', hsz', hcur', hsum', hpar', hklen', hknd', hk'⟩ :=
    s2StepBag (Q := Q) S.st (off + S.a) (off + S.u) (off + b) extra hn
      (by have := S.ha; omega) ⟨by have := S.hu.1; omega, by omega⟩
      ⟨by omega, hoff_b⟩
      (by have := S.hpar_au; omega) (by omega)
      S.hcur S.hsum (by have := S.hL; omega) (by have := S.hR; omega)
      (by rw [hd_dist]; exact hd_pos) hd_lt_bag
  rw [hd_dist] at hsz' hklen'
  refine ⟨{
    a := S.u
    u := b
    stFn := stFn'
    st := st'
    ha := hu_k
    hu := hb
    hpar_au := fun h => hbu h.symm
    hvalid := hvalid'
    hroot := hrt'.trans S.hroot
    hL := Nat.le_trans S.hL hL'
    hR := Nat.le_trans hR' S.hR
    hsz := by rw [hsz', S.hsz, hsum_new]; omega
    hcur := hcur'
    hsum := hsum'
    hout := fun x hx =>
      (hpar' x (hx.elim (fun h => Or.inl (by have := S.hL; omega))
                        (fun h => Or.inr (by have := S.hR; omega)))).trans (S.hout x hx)
    hslots := ?_
  }, rfl, rfl, rfl⟩
  intro j hj
  obtain ⟨oldKids, hold_len, hold_nd, hold⟩ := S.hslots j hj
  by_cases hji : j = S.u - 1
  · subst hji
    refine ⟨oldKids ++ newKids, ?_, ?_, ?_⟩
    · simp only [List.length_append, hold_len, hklen', stFn', ite_true]
      dsimp [d]; exact hslot_add
    · rw [List.nodup_append]
      refine ⟨hold_nd, hknd', fun x hx y hy hxy => ?_⟩
      subst hxy
      have ho := (hold x hx).2.2.1
      have hn1 := (hk' x hy).1
      have hn2 := (hk' x hy).2.1
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hxo | hxn
      · obtain ⟨hx1, hx2, hxout, hxr, hxp⟩ := hold x hxo
        refine ⟨hx1, hx2,
          hxout.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)),
          by rw [hrt']; exact hxr, ?_⟩
        rw [hpar' x hxout]; exact hxp
      · obtain ⟨hx1, hx2, hxout, hxr, hxp⟩ := hk' x hxn
        have hu_eq : off + 1 + (S.u - 1) = off + S.u := by have := S.hu.1; omega
        refine ⟨by have := S.hL; omega, by have := S.hR; omega, hxout, hxr, ?_⟩
        rw [hxp, S.hcur, hu_eq]
  · refine ⟨oldKids, ?_, hold_nd, fun x hx => ?_⟩
    · simp only [stFn', hji, ite_false]; exact hold_len
    · obtain ⟨hx1, hx2, hxout, hxr, hxp⟩ := hold x hx
      refine ⟨hx1, hx2,
        hxout.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)),
        by rw [hrt']; exact hxr, ?_⟩
      rw [hpar' x hxout]; exact hxp

theorem SymWalkState.finishNice {m n Q off : Nat} {st0 : BagState n}
    {w : List StarParity} {ds : List Nat}
    (S : SymWalkState m n Q off st0.L st0.R st0.tree w ds)
    (hmp : MatchesParities ds w)
    (ha : S.a = w.length) (hu : S.u = w.length + 1)
    (hfull : ∀ j < w.length, S.stFn j = .full) :
    ∃ st' : BagState n,
      st'.tree.root = st0.tree.root ∧
      st0.L ≤ st'.L ∧ st'.R ≤ st0.R ∧
      st'.R - st'.L + 1 = (st0.R - st0.L + 1) - ds.sum ∧
      st'.cur.val = s2Tape m n (off + w.length + 1) ∧
      st'.L + st'.R = s2Tape m n (off + w.length) + s2Tape m n (off + w.length + 1) ∧
      (∀ x : Fin (n + 1), (x.val < st0.L ∨ st0.R < x.val) → st'.tree.par x = st0.tree.par x) ∧
      SlotChildrenIn st'.tree m off st0.L st0.R (fun v => v < st'.L ∨ st'.R < v) ds := by
  have hsum_eq : sumRange (fun j => slotUsed ds (S.stFn j) j) w.length = ds.sum := by
    have hcon : sumRange (fun j => slotUsed ds (S.stFn j) j) w.length =
        sumRange (atIdx 0 ds) w.length :=
      sumRange_congr w.length (fun j hj => by simp [hfull j hj, slotUsed])
    rw [hcon, ← hmp.1, sumRange_atIdx_eq_sum]
  refine ⟨S.st, S.hroot, S.hL, S.hR, by rw [S.hsz, hsum_eq],
    by rw [S.hcur, hu, Nat.add_assoc], by rw [S.hsum, ha, hu, Nat.add_assoc], S.hout, ?_⟩
  intro j hj
  have hjw : j < w.length := by rw [← hmp.1]; exact hj
  obtain ⟨kids, hklen, hknd, hk⟩ := S.hslots j hjw
  refine ⟨kids, ?_, hknd, hk⟩
  rw [hklen, hfull j hjw]; dsimp [slotUsed]
  exact atIdx_eq_getElem ds 0 j hj

theorem SymWalkState.finishAtt {m n Q off : Nat} {st0 : BagState n}
    {w : List StarParity} {ds : List Nat}
    (S : SymWalkState m n Q off st0.L st0.R st0.tree w ds)
    (hmp : MatchesParities ds w)
    (heq_sum : ds.sum = st0.R - st0.L + 1)
    (hu_k : S.u ≤ w.length)
    (hfull : ∀ j < w.length, j ≠ S.u - 1 → S.stFn j = .full)
    (hnf : S.stFn (S.u - 1) ≠ .full) :
    ∃ G : GracefulParentTree n,
      G.root = st0.tree.root ∧
      (∀ x : Fin (n + 1), (x.val < st0.L ∨ st0.R < x.val) → G.par x = st0.tree.par x) ∧
      SlotChildrenIn G m off st0.L st0.R (fun _ => True) ds := by
  have hidx : S.u - 1 < w.length := by have := S.hu.1; omega
  have hlt_u := slotUsed_lt_of_ne_full hmp S.hvalid (S.u - 1) hidx hnf
  have hsum_exc : sumRange (fun j => slotUsed ds (S.stFn j) j) w.length +
      (atIdx 0 ds (S.u - 1) - slotUsed ds (S.stFn (S.u - 1)) (S.u - 1)) = ds.sum := by
    rw [← sumRange_atIdx_eq_sum ds, hmp.1]
    exact sumRange_eq_except _ (atIdx 0 ds) w.length (S.u - 1) hidx
      (fun j hj hne => by simp [hfull j hj hne, slotUsed]) (Nat.le_of_lt hlt_u)
  have hrem_sz : S.st.R - S.st.L + 1 = atIdx 0 ds (S.u - 1) - slotUsed ds (S.stFn (S.u - 1)) (S.u - 1) := by
    have := S.hsz; omega
  have hLR := S.st.hLR; have hRn := S.st.hRn
  let remKids := finSlice n S.st.L (S.st.R - S.st.L + 1) (by omega)
  refine ⟨S.st.tree, S.hroot, S.hout, ?_⟩
  intro j hj
  have hjw : j < w.length := by rw [← hmp.1]; exact hj
  obtain ⟨oldKids, hold_len, hold_nd, hold⟩ := S.hslots j hjw
  by_cases hji : j = S.u - 1
  · subst hji
    refine ⟨oldKids ++ remKids, ?_, ?_, ?_⟩
    · simp only [List.length_append, hold_len, remKids, finSlice_length, hrem_sz]
      have hgd := atIdx_eq_getElem ds 0 (S.u - 1) hj
      omega
    · rw [List.nodup_append]
      refine ⟨hold_nd, finSlice_nodup _ _ _ _, fun x hx y hy hxy => ?_⟩
      subst hxy
      have ho := (hold x hx).2.2.1
      rw [mem_finSlice] at hy
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hxo | hxr
      · obtain ⟨hx1, hx2, _, hxr', hxp⟩ := hold x hxo
        exact ⟨hx1, hx2, trivial, hxr', hxp⟩
      · rw [mem_finSlice] at hxr
        have ⟨hnr, hpar_cur, _⟩ := S.st.hbag_leaf x hxr.1 (by omega)
        have hu_eq : off + 1 + (S.u - 1) = off + S.u := by have := S.hu.1; omega
        refine ⟨by have := S.hL; omega, by have := S.hR; omega, trivial, hnr, ?_⟩
        rw [congrArg Fin.val hpar_cur, S.hcur, hu_eq]
  · refine ⟨oldKids, ?_, hold_nd, fun x hx => ?_⟩
    · rw [hold_len, hfull j hjw hji]; dsimp [slotUsed]
      exact atIdx_eq_getElem ds 0 j hj
    · obtain ⟨hx1, hx2, _, hxr, hxp⟩ := hold x hx
      exact ⟨hx1, hx2, trivial, hxr, hxp⟩

/-! ## 4. Unified Slice Step Runner (`runSymSteps`, `runSymSteps_slice`) -/

private theorem castSymWalkState {m n Q off L0 R0 : Nat} {G0 : GracefulParentTree n}
    {w₁ w₂ : List StarParity} {ds : List Nat} (heq : w₁ = w₂)
    (S : SymWalkState m n Q off L0 R0 G0 w₁ ds) :
    ∃ S' : SymWalkState m n Q off L0 R0 G0 w₂ ds,
      S'.a = S.a ∧ S'.u = S.u ∧ S'.stFn = S.stFn := by
  subst heq; exact ⟨S, rfl, rfl, rfl⟩

def runSymSteps (mid : List StarParity) :
    Nat → Nat → List SlotSt → List (Nat × Bool) → Option (Nat × Nat × List SlotSt)
  | a, u, stL, [] => some (a, u, stL)
  | a, u, stL, (b, drain) :: rest =>
      if 1 ≤ u ∧ u ≤ mid.length ∧ 1 ≤ b ∧ b ≤ mid.length ∧ b % 2 ≠ u % 2 then
        if validStepRule (atIdx .o mid (u - 1)) (atIdx .zero stL (u - 1)) (natDist a b / 2) drain = true then
          if (!drain || (stL.set (u - 1) (if drain then SlotSt.full else SlotSt.one)).any (fun s => s != .full)) = true then
            runSymSteps mid u b (stL.set (u - 1) (if drain then SlotSt.full else SlotSt.one)) rest
          else none
        else none
      else none

private theorem list_any_ne_full : (l : List SlotSt) →
    l.any (fun s => s != .full) = true → ∃ v < l.length, atIdx .zero l v ≠ .full
  | [], h => by simp at h
  | s :: rest, h => by
      simp only [List.any_cons, Bool.or_eq_true, bne_iff_ne] at h
      rcases h with hs | hrest
      · exact ⟨0, Nat.zero_lt_succ _, hs⟩
      · obtain ⟨v, hv, hne⟩ := list_any_ne_full rest hrest
        exact ⟨v + 1, Nat.succ_lt_succ hv, hne⟩

/-- Execute any symbolic sub-walk `steps` on active window `mid` inside `w = pre ++ mid ++ post`! -/
theorem runSymSteps_slice {m n Q off L0 R0 : Nat} {G0 : GracefulParentTree n}
    {pre mid post : List StarParity} {ds : List Nat}
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hoff_k : off + (pre ++ mid ++ post).length ≤ 2 * Q + 1)
    (hmp : MatchesParities ds (pre ++ mid ++ post))
    (hlo : m + 2 + Q ≤ L0) (hhi : R0 ≤ n - m - 1 - Q)
    (hbag_cap : ds.sum ≤ R0 - L0 + 1) :
    ∀ (steps : List (Nat × Bool)) (a u a' u' : Nat) (stL stL' : List SlotSt)
      (S : SymWalkState m n Q off L0 R0 G0 (pre ++ mid ++ post) ds),
      stL.length = mid.length →
      S.a = pre.length + a → S.u = pre.length + u →
      (∀ j < pre.length, S.stFn j = .full) →
      (∀ i < mid.length, S.stFn (pre.length + i) = atIdx .zero stL i) →
      (∀ j, pre.length + mid.length ≤ j → j < (pre ++ mid ++ post).length → S.stFn j = .zero) →
      runSymSteps mid a u stL steps = some (a', u', stL') →
      ∃ S' : SymWalkState m n Q off L0 R0 G0 (pre ++ mid ++ post) ds,
        stL'.length = mid.length ∧
        S'.a = pre.length + a' ∧ S'.u = pre.length + u' ∧
        (∀ j < pre.length, S'.stFn j = .full) ∧
        (∀ i < mid.length, S'.stFn (pre.length + i) = atIdx .zero stL' i) ∧
        (∀ j, pre.length + mid.length ≤ j → j < (pre ++ mid ++ post).length → S'.stFn j = .zero)
  | [], a, u, a', u', stL, stL', S, hlen, ha, hu, hpre, hmid, hpost, hrun => by
      simp [runSymSteps] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ⟨S, hlen, ha, hu, hpre, hmid, hpost⟩
  | (b, drain) :: rest, a, u, a', u', stL, stL', S, hlen, ha, hu, hpre, hmid, hpost, hrun => by
      unfold runSymSteps at hrun
      by_cases hbounds : 1 ≤ u ∧ u ≤ mid.length ∧ 1 ≤ b ∧ b ≤ mid.length ∧ b % 2 ≠ u % 2
      · rw [ite_true_eq hbounds] at hrun
        rcases hbounds with ⟨hu1, huk, hb1, hbk, hbu⟩
        by_cases hrule : validStepRule (atIdx .o mid (u - 1)) (atIdx .zero stL (u - 1)) (natDist a b / 2) drain = true
        · rw [ite_true_eq hrule] at hrun
          by_cases hspare_b : (!drain || (stL.set (u - 1) (if drain then SlotSt.full else SlotSt.one)).any (fun s => s != .full)) = true
          · rw [ite_true_eq hspare_b] at hrun
            have hidx : u - 1 < mid.length := by omega
            have hsub_u : S.u - 1 = pre.length + (u - 1) := by omega
            have hlen_w : (pre ++ mid ++ post).length = pre.length + mid.length + post.length := by simp; omega
            have hrule' : validStepRule (atIdx .o (pre ++ mid ++ post) (S.u - 1))
                (S.stFn (S.u - 1)) (natDist S.a (pre.length + b) / 2) drain = true := by
              rw [hsub_u, atIdx_append_mid pre mid post .o (u - 1) hidx,
                  hmid (u - 1) hidx, ha, natDist_add_left]
              exact hrule
            let newS := if drain then SlotSt.full else SlotSt.one
            let stL1 := stL.set (u - 1) newS
            have hlen1 : stL1.length = mid.length := by simp [stL1, hlen]
            have hspare : drain = true →
                ds.sum < R0 - L0 + 1 ∨
                ∃ v < (pre ++ mid ++ post).length, v ≠ S.u - 1 ∧ S.stFn v ≠ .full := by
              intro hd; subst hd
              simp only [Bool.not_true, Bool.false_or] at hspare_b
              obtain ⟨v, hv, hne_f⟩ := list_any_ne_full stL1 hspare_b
              rw [hlen1] at hv
              have hgd := atIdx_set stL (u - 1) .full .zero v (by rw [hlen]; exact hidx)
              have hv_ne : v ≠ u - 1 := by
                intro heq; subst heq; simp at hgd; dsimp [stL1, newS] at hne_f; exact hne_f hgd
              refine Or.inr ⟨pre.length + v, by omega, by omega, ?_⟩
              rw [hmid v hv]; simp [hv_ne] at hgd; dsimp [stL1, newS] at hne_f; rw [← hgd]; exact hne_f
            obtain ⟨S1, ha1, hu1', hfn1⟩ :=
              S.step (pre.length + b) drain hn hoff_k (by omega) hmp hlo hhi hbag_cap
                (by omega) ⟨by omega, by omega⟩ (by omega) hrule' hspare
            exact runSymSteps_slice hn hoff_k hmp hlo hhi hbag_cap rest u b a' u' stL1 stL' S1
              hlen1 (ha1.trans hu) hu1'
              (fun j hj => by
                have hne : j ≠ S.u - 1 := by omega
                have hval : S1.stFn j = (if j = S.u - 1 then (if drain then .full else .one) else S.stFn j) :=
                  congrFun hfn1 j
                rw [hval, ite_false_eq hne]
                exact hpre j hj)
              (fun i hi => by
                have hval : S1.stFn (pre.length + i) =
                    (if pre.length + i = S.u - 1 then (if drain then .full else .one) else S.stFn (pre.length + i)) :=
                  congrFun hfn1 (pre.length + i)
                rw [hval]; dsimp [stL1, newS]
                rw [atIdx_set stL (u - 1) _ .zero i (by rw [hlen]; exact hidx)]
                by_cases hii : i = u - 1
                · subst hii; rw [ite_true_eq hsub_u.symm, ite_true_eq rfl]
                · have hne : pre.length + i ≠ S.u - 1 := by omega
                  rw [ite_false_eq hne, ite_false_eq hii]
                  exact hmid i hi)
              (fun j hj1 hj2 => by
                have hne : j ≠ S.u - 1 := by omega
                have hval : S1.stFn j = (if j = S.u - 1 then (if drain then .full else .one) else S.stFn j) :=
                  congrFun hfn1 j
                rw [hval, ite_false_eq hne]
                exact hpost j hj1 hj2)
              hrun
          · rw [ite_false_eq hspare_b] at hrun; cases hrun
        · rw [ite_false_eq hrule] at hrun; cases hrun
      · rw [ite_false_eq hbounds] at hrun; cases hrun

/-- Close any pre-exit state at `u = w.length` into BOTH `NicelyAttainable w` and `Attainable w`. -/
theorem niceChain_of_preExit (w : List StarParity) (hkne : w ≠ [])
    (hpre : ∀ {m n Q off : Nat} (st0 : BagState n) (ds : List Nat),
      2 * m + 2 * Q + 3 ≤ n → off + w.length ≤ 2 * Q + 1 → MatchesParities ds w →
      st0.cur.val = s2Tape m n (off + 1) →
      st0.L + st0.R = s2Tape m n off + s2Tape m n (off + 1) →
      m + 2 + Q ≤ st0.L → st0.R ≤ n - m - 1 - Q → ds.sum ≤ st0.R - st0.L + 1 →
      ∃ S : SymWalkState m n Q off st0.L st0.R st0.tree w ds,
        S.u = w.length ∧
        (∀ j < w.length - 1, S.stFn j = .full) ∧
        S.stFn (w.length - 1) ≠ .full ∧
        validStepRule (atIdx .o w (w.length - 1)) (S.stFn (w.length - 1))
          (natDist S.a (w.length + 1) / 2) true = true) :
    NiceChain w := by
  have hk_pos : 1 ≤ w.length := List.length_pos_iff.mpr hkne
  refine ⟨?_, fun _ => ⟨hkne, ?_⟩⟩
  · intro m n Q off st0 ds hn hbound hmp hcur hsum hlo hhi hlt
    obtain ⟨S1, hu1, hprev, _, hrule_end⟩ :=
      hpre st0 ds hn (by omega) hmp hcur hsum hlo hhi (Nat.le_of_lt hlt)
    obtain ⟨S2, ha2, hu2, hfn2⟩ :=
      S1.step (w.length + 1) true hn (by omega) hbound hmp hlo hhi (Nat.le_of_lt hlt)
        (by rw [hu1]; exact Nat.le_refl _) ⟨by omega, Nat.le_refl _⟩ (by rw [hu1]; omega)
        (by rw [hu1]; exact hrule_end) (fun _ => Or.inl hlt)
    exact S2.finishNice hmp (ha2.trans hu1) hu2 (fun j hj => by
      rw [hfn2, hu1]
      by_cases hjl : j = w.length - 1
      · simp [hjl]
      · simp [hjl]; exact hprev j (by omega))
  · intro m n Q off st0 ds hn hbound hmp hcur hsum hlo hhi heq_sum
    obtain ⟨S1, hu1, hprev, hnf, _⟩ :=
      hpre st0 ds hn hbound hmp hcur hsum hlo hhi (Nat.le_of_eq heq_sum)
    exact S1.finishAtt hmp heq_sum (by rw [hu1]; exact Nat.le_refl _)
      (fun j _ hne => by rw [hu1] at hne; exact hprev j (by omega))
      (by rw [hu1]; exact hnf)

def checkNicePreSteps (w : List StarParity) (steps : List (Nat × Bool)) : Bool :=
  match runSymSteps w 0 1 (List.replicate w.length .zero) steps with
  | none => false
  | some (a, u, stL) =>
      (w.length != 0) &&
      (u == w.length) &&
      ((List.range (w.length - 1)).all (fun j => atIdx .zero stL j == .full)) &&
      (atIdx .zero stL (w.length - 1) != .full) &&
      validStepRule (atIdx .o w (w.length - 1)) (atIdx .zero stL (w.length - 1)) (natDist a (w.length + 1) / 2) true

def checkAttSteps (w : List StarParity) (steps : List (Nat × Bool)) : Bool :=
  match runSymSteps w 0 1 (List.replicate w.length .zero) steps with
  | none => false
  | some (_, u, stL) =>
      (w.length != 0) &&
      (1 ≤ u) && (u ≤ w.length) &&
      ((List.range w.length).all (fun j =>
        if j == u - 1 then atIdx .zero stL j != .full else atIdx .zero stL j == .full))

theorem niceChain_of_steps (w : List StarParity) (steps : List (Nat × Bool))
    (hok : checkNicePreSteps w steps = true) : NiceChain w := by
  unfold checkNicePreSteps at hok
  cases hrun : runSymSteps w 0 1 (List.replicate w.length .zero) steps with
  | none => simp [hrun] at hok
  | some res =>
      rcases res with ⟨a', u', stL'⟩
      simp only [hrun, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
      rcases hok with ⟨⟨⟨⟨hk0, hu_eq⟩, hall_prev⟩, hnf_last⟩, hrule_end⟩
      have hkne : w ≠ [] := by intro h; subst h; exact hk0 rfl
      apply niceChain_of_preExit w hkne
      intro m n Q off st0 ds hn hoff hmp hcur hsum hlo hhi hcap
      have hw_eq : ([] ++ w ++ []) = w := by simp
      let S0 := SymWalkState.init (Q := Q) st0 ([] ++ w ++ []) ds hcur hsum
      obtain ⟨S1_raw, _, ha1, hu1, _, hmid1, _⟩ :=
        runSymSteps_slice (pre := []) (mid := w) (post := []) hn
          (by simpa [hw_eq] using hoff) (by simpa [hw_eq] using hmp) hlo hhi hcap
          steps 0 1 a' u' (List.replicate w.length .zero) stL' S0
          List.length_replicate rfl rfl (fun _ h => by simp at h)
          (fun i hi => by dsimp [S0, SymWalkState.init]; rw [atIdx_replicate _ _ _ _ hi])
          (fun _ h1 h2 => by simp at h1 h2; omega) hrun
      obtain ⟨S1, ha1', hu1', hfn1'⟩ := castSymWalkState hw_eq S1_raw
      simp only [List.length_nil, Nat.zero_add] at ha1 hu1 hmid1
      have hidx_last : w.length - 1 < w.length := by have := List.length_pos_iff.mpr hkne; omega
      refine ⟨S1, hu1'.trans (hu1.trans hu_eq), ?_, ?_, ?_⟩
      · intro j hj
        rw [hfn1', hmid1 j (by omega)]
        exact of_decide_eq_true (List.all_eq_true.mp hall_prev j (List.mem_range.mpr hj))
      · rw [hfn1', hmid1 (w.length - 1) hidx_last]; exact hnf_last
      · rw [ha1', ha1, hfn1', hmid1 (w.length - 1) hidx_last]; exact hrule_end

theorem att_of_steps (w : List StarParity) (steps : List (Nat × Bool))
    (hok : checkAttSteps w steps = true) : Attainable w := by
  unfold checkAttSteps at hok
  cases hrun : runSymSteps w 0 1 (List.replicate w.length .zero) steps with
  | none => simp [hrun] at hok
  | some res =>
      rcases res with ⟨a', u', stL'⟩
      simp only [hrun, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hk0, hu1_b⟩, huk_b⟩, hall_end⟩
      have hkne : w ≠ [] := by intro h; subst h; exact hk0 rfl
      refine ⟨hkne, ?_⟩
      intro m n Q off st0 ds hn hbound hmp hcur hsum hlo hhi heq_sum
      have hw_eq : ([] ++ w ++ []) = w := by simp
      let S0 := SymWalkState.init (Q := Q) st0 ([] ++ w ++ []) ds hcur hsum
      obtain ⟨S1_raw, _, _, hu1, _, hmid1, _⟩ :=
        runSymSteps_slice (pre := []) (mid := w) (post := []) hn
          (by simpa [hw_eq] using hbound) (by simpa [hw_eq] using hmp) hlo hhi (Nat.le_of_eq heq_sum)
          steps 0 1 a' u' (List.replicate w.length .zero) stL' S0
          List.length_replicate rfl rfl (fun _ h => by simp at h)
          (fun i hi => by dsimp [S0, SymWalkState.init]; rw [atIdx_replicate _ _ _ _ hi])
          (fun _ h1 h2 => by simp at h1 h2; omega) hrun
      obtain ⟨S1, _, hu1', hfn1'⟩ := castSymWalkState hw_eq S1_raw
      simp only [List.length_nil, Nat.zero_add] at hu1 hmid1
      exact S1.finishAtt hmp heq_sum (by rw [hu1', hu1]; exact huk_b)
        (fun j hj hne => by
          rw [hu1', hu1] at hne
          have hm := List.all_eq_true.mp hall_end j (List.mem_range.mpr hj)
          have hbeq : (j == u' - 1) = false := beq_false_of_ne hne
          simp [hbeq] at hm
          rw [hfn1', hmid1 j hj]; exact hm)
        (by
          have hidx : u' - 1 < w.length := by omega
          have hm := List.all_eq_true.mp hall_end (u' - 1) (List.mem_range.mpr hidx)
          simp at hm
          rw [hu1', hu1, hfn1', hmid1 (u' - 1) hidx]; exact hm)

/-! ## 5. All Finite Base Atoms -/

theorem nice_o : NiceChain [.o] := niceChain_of_steps [.o] [] rfl

theorem nice_e4 : NiceChain [.e, .e, .e, .e] :=
  niceChain_of_steps [.e, .e, .e, .e]
    [(2, false), (1, true), (4, true), (3, false), (4, true)] rfl

theorem nice_eoooe : NiceChain [.e, .o, .o, .o, .e] :=
  niceChain_of_steps [.e, .o, .o, .o, .e]
    [(4, true), (3, true), (2, true), (5, true)] rfl

theorem nice_eoeeoe : NiceChain [.e, .o, .e, .e, .o, .e] :=
  niceChain_of_steps [.e, .o, .e, .e, .o, .e]
    [(4, true), (3, false), (2, false), (5, true), (4, true), (3, true), (6, true)] rfl

theorem nice_eeoeoeeooe : NiceChain [.e, .e, .o, .e, .o, .e, .e, .o, .o, .e] :=
  niceChain_of_steps [.e, .e, .o, .e, .o, .e, .e, .o, .o, .e]
    [(2, false), (1, true), (4, true), (3, false), (6, true), (5, false), (4, true),
     (7, true), (6, false), (9, true), (8, true), (7, true), (10, true)] rfl

theorem att_e : Attainable [.e] := att_of_steps [.e] [] rfl
theorem att_ee : Attainable [.e, .e] := att_of_steps [.e, .e] [(2, false), (1, true)] rfl
theorem att_eee : Attainable [.e, .e, .e] :=
  att_of_steps [.e, .e, .e] [(2, false), (3, false), (2, true), (1, true)] rfl
theorem att_eeeo : Attainable [.e, .e, .e, .o] :=
  att_of_steps [.e, .e, .e, .o] [(2, false), (3, false), (2, true), (1, true), (4, true)] rfl
theorem att_oeooo : Attainable [.o, .e, .o, .o, .o] :=
  att_of_steps [.o, .e, .o, .o, .o] [(2, true), (3, false), (4, true), (5, true), (2, true)] rfl
theorem att_oeoooo : Attainable [.o, .e, .o, .o, .o, .o] :=
  att_of_steps [.o, .e, .o, .o, .o, .o] [(2, true), (5, true), (4, true), (3, true), (6, true)] rfl

theorem att_e_rem : (r : Nat) → 1 ≤ r → r < 4 → Attainable (List.replicate r .e)
  | 1, _, _ => att_e
  | 2, _, _ => att_ee
  | 3, _, _ => att_eee
  | 0, h1, _ => by omega
  | _ + 4, _, h2 => by omega

/-! ## 6. Infinite Carry Ladders via `runSymSteps_slice` -/

/-- `carryEEO`: executes `[1, 2, 1, 4, 3, ..., 2+2k, 1+2k]` on `[.e, .e] ++ o^{2k} ++ tail`. -/
theorem carryEEO {m n Q off : Nat} (st0 : BagState n)
    (k : Nat) (tail : List StarParity) (ds : List Nat)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hoff : off + ([StarParity.e, .e] ++ List.replicate (2 * k) StarParity.o ++ tail).length ≤ 2 * Q + 1)
    (hmp : MatchesParities ds ([.e, .e] ++ List.replicate (2 * k) .o ++ tail))
    (hcur : st0.cur.val = s2Tape m n (off + 1))
    (hsum : st0.L + st0.R = s2Tape m n off + s2Tape m n (off + 1))
    (hlo : m + 2 + Q ≤ st0.L) (hhi : st0.R ≤ n - m - 1 - Q)
    (hcap : ds.sum ≤ st0.R - st0.L + 1) :
    let w := [.e, .e] ++ List.replicate (2 * k) .o ++ tail
    ∃ S : SymWalkState m n Q off st0.L st0.R st0.tree w ds,
      S.a = 2 + 2 * k ∧ S.u = 1 + 2 * k ∧
      S.stFn (2 * k) = (if k = 0 then .one else .zero) ∧
      (∀ j < 2 + 2 * k, j ≠ 2 * k → S.stFn j = .full) ∧
      (∀ j, 2 + 2 * k ≤ j → j < w.length → S.stFn j = .zero) := by
  induction k generalizing tail with
  | zero =>
      intro w
      have hw_eq : ([] ++ [.e, .e] ++ tail) = w := rfl
      let S0 := SymWalkState.init (Q := Q) st0 ([] ++ [.e, .e] ++ tail) ds hcur hsum
      obtain ⟨S1, _, ha1, hu1, _, hmid1, hpost1⟩ :=
        runSymSteps_slice (pre := []) (mid := [.e, .e]) (post := tail) hn hoff hmp hlo hhi hcap
          [(2, false), (1, true)] 0 1 2 1 [.zero, .zero] [.one, .full] S0
          rfl rfl rfl (fun _ h => by simp at h)
          (fun i hi => by match i with | 0 | 1 => rfl | _ + 2 => dsimp at hi; omega)
          (fun _ _ _ => rfl) rfl
      refine ⟨S1, by simpa using ha1, by simpa using hu1, hmid1 0 (by decide), ?_, ?_⟩
      · intro j hj hne; have hj1 : j = 1 := by omega
        subst hj1; exact hmid1 1 (by decide)
      · intro j hj1 hj2; exact hpost1 j (by simpa using hj1) hj2
  | succ k ih =>
      intro w
      let tail' := [.o, .o] ++ tail
      have hrep : List.replicate (2 * (k + 1)) StarParity.o =
          List.replicate (2 * k) .o ++ [.o, .o] := by
        have hadd : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hadd, replicate_add]; rfl
      have hw_eq1 : ([.e, .e] ++ List.replicate (2 * k) .o ++ tail') = w := by
        dsimp [w, tail']; rw [hrep]; simp [List.append_assoc]
      obtain ⟨Sk0, hak, huk, h2k, hfullk, hzerok⟩ :=
        ih tail' (by rw [hw_eq1]; exact hoff) (by rw [hw_eq1]; exact hmp)
      let pre : List StarParity := if k = 0 then [] else [.e, .e] ++ List.replicate (2 * k - 2) .o
      let mid : List StarParity := if k = 0 then [.e, .e, .o, .o] else [.o, .o, .o, .o]
      have hpre_len : pre.length = 2 * k := by
        cases k with | zero => rfl | succ k' => simp [pre]; omega
      have hmid_len : mid.length = 4 := by cases k <;> rfl
      have hw_slice : (pre ++ mid ++ tail) = w := by
        cases k with
        | zero => rfl
        | succ k' =>
            dsimp [pre, mid, w]
            have hr2 : List.replicate (2 * (k' + 1 + 1)) StarParity.o =
                List.replicate (2 * k') .o ++ [.o, .o, .o, .o] := by
              have hadd : 2 * (k' + 1 + 1) = 2 * k' + 4 := by omega
              rw [hadd, replicate_add]; rfl
            have hsub : 2 * (k' + 1) - 2 = 2 * k' := by omega
            simp [hsub, hr2, List.append_assoc]
      obtain ⟨Sk, hak', huk', hfnk⟩ := castSymWalkState (hw_eq1.trans hw_slice.symm) Sk0
      let stL_in : List SlotSt := [if k = 0 then .one else .zero, .full, .zero, .zero]
      have hrun_step : runSymSteps mid 2 1 stL_in [(4, true), (3, true)] =
          some (4, 3, [.full, .full, .zero, .full]) := by cases k <;> rfl
      obtain ⟨S1, _, ha1, hu1, hpre1, hmid1, hpost1⟩ :=
        runSymSteps_slice (pre := pre) (mid := mid) (post := tail) hn
          (by rw [hw_slice]; exact hoff) (by rw [hw_slice]; exact hmp) hlo hhi hcap
          [(4, true), (3, true)] 2 1 4 3 stL_in [.full, .full, .zero, .full] Sk
          (by rw [hmid_len]; rfl)
          (by rw [hak', hak, hpre_len]; omega)
          (by rw [huk', huk, hpre_len]; omega)
          (fun j hj => by rw [hfnk]; exact hfullk j (by rw [hpre_len] at hj; omega) (by rw [hpre_len] at hj; omega))
          (fun i hi => by
            rw [hfnk, hpre_len]
            rw [hmid_len] at hi
            match i with
            | 0 => simp [stL_in, atIdx, h2k]
            | 1 => exact hfullk (2 * k + 1) (by omega) (by omega)
            | 2 => exact hzerok (2 * k + 2) (by omega) (by rw [hw_eq1]; simp [w]; omega)
            | 3 => exact hzerok (2 * k + 3) (by omega) (by rw [hw_eq1]; simp [w]; omega)
            | _ + 4 => omega)
          (fun j hj1 hj2 => by
            rw [hfnk]; rw [hpre_len, hmid_len] at hj1; rw [hw_slice] at hj2
            exact hzerok j (by omega) (by rw [hw_eq1]; exact hj2))
          hrun_step
      obtain ⟨S2, ha2, hu2, hfn2⟩ := castSymWalkState hw_slice S1
      refine ⟨S2, by rw [ha2, ha1, hpre_len]; omega, by rw [hu2, hu1, hpre_len]; omega, ?_, ?_, ?_⟩
      · simp only [Nat.succ_ne_zero, ite_false]
        have heq_idx : 2 * (k + 1) = pre.length + 2 := by rw [hpre_len]; omega
        rw [hfn2, heq_idx, hmid1 2 (by rw [hmid_len]; decide)]; rfl
      · intro j hj hne
        rw [hfn2]
        by_cases hj_pre : j < pre.length
        · exact hpre1 j hj_pre
        · let i := j - pre.length
          have hj_eq : j = pre.length + i := by dsimp [i]; omega
          have hi_lt : i < 4 := by dsimp [i]; rw [hpre_len] at *; omega
          have hi_ne2 : i ≠ 2 := by dsimp [i]; rw [hpre_len] at *; omega
          rw [hj_eq, hmid1 i (by rw [hmid_len]; exact hi_lt)]
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => exact absurd rfl hi_ne2
          | 3 => rfl
          | _ + 4 => omega
      · intro j hj1 hj2
        rw [hfn2]
        exact hpost1 j (by rw [hpre_len, hmid_len]; omega) (by rw [hw_slice]; exact hj2)

/-- Helper: run a fixed tail `steps` after `carryEEO k tail`! -/
private theorem afterCarryEEO {m n Q off : Nat} (st0 : BagState n)
    (k : Nat) (tail : List StarParity) (ds : List Nat)
    (steps : List (Nat × Bool)) (a' u' : Nat) (stL' : List SlotSt)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hoff : off + ([StarParity.e, .e] ++ List.replicate (2 * k) StarParity.o ++ tail).length ≤ 2 * Q + 1)
    (hmp : MatchesParities ds ([.e, .e] ++ List.replicate (2 * k) .o ++ tail))
    (hcur : st0.cur.val = s2Tape m n (off + 1))
    (hsum : st0.L + st0.R = s2Tape m n off + s2Tape m n (off + 1))
    (hlo : m + 2 + Q ≤ st0.L) (hhi : st0.R ≤ n - m - 1 - Q)
    (hcap : ds.sum ≤ st0.R - st0.L + 1)
    (hrun0 : runSymSteps ([.e, .e] ++ tail) 2 1 ([.one, .full] ++ List.replicate tail.length .zero) steps = some (a', u', stL'))
    (hrunS : runSymSteps ([.o, .o] ++ tail) 2 1 ([.zero, .full] ++ List.replicate tail.length .zero) steps = some (a', u', stL')) :
    let w := [.e, .e] ++ List.replicate (2 * k) .o ++ tail
    ∃ S : SymWalkState m n Q off st0.L st0.R st0.tree w ds,
      stL'.length = 2 + tail.length ∧
      S.a = 2 * k + a' ∧ S.u = 2 * k + u' ∧
      (∀ j < 2 * k, S.stFn j = .full) ∧
      (∀ i < 2 + tail.length, S.stFn (2 * k + i) = atIdx .zero stL' i) := by
  intro w
  obtain ⟨Sk0, hak, huk, h2k, hfullk, hzerok⟩ :=
    carryEEO st0 k tail ds hn hoff hmp hcur hsum hlo hhi hcap
  let pre : List StarParity := if k = 0 then [] else [.e, .e] ++ List.replicate (2 * k - 2) .o
  let mid : List StarParity := (if k = 0 then [.e, .e] else [.o, .o]) ++ tail
  have hpre_len : pre.length = 2 * k := by
    cases k with | zero => rfl | succ k' => simp [pre]; omega
  have hmid_len : mid.length = 2 + tail.length := by cases k <;> simp [mid] <;> omega
  have hw_slice : (pre ++ mid ++ []) = w := by
    simp only [List.append_nil]
    cases k with
    | zero => rfl
    | succ k' =>
        dsimp [pre, mid, w]
        have hr : List.replicate (2 * (k' + 1)) StarParity.o =
            List.replicate (2 * k') .o ++ [.o, .o] := by
          have hadd : 2 * (k' + 1) = 2 * k' + 2 := by omega
          rw [hadd, replicate_add]; rfl
        have hsub : 2 * (k' + 1) - 2 = 2 * k' := by omega
        simp [hsub, hr, List.append_assoc]
  obtain ⟨Sk, hak', huk', hfnk⟩ := castSymWalkState hw_slice.symm Sk0
  let stL_in : List SlotSt := [if k = 0 then .one else .zero, .full] ++ List.replicate tail.length .zero
  have hrun : runSymSteps mid 2 1 stL_in steps = some (a', u', stL') := by
    cases k with | zero => exact hrun0 | succ _ => exact hrunS
  obtain ⟨S1, hlen1, ha1, hu1, hpre1, hmid1, _⟩ :=
    runSymSteps_slice (pre := pre) (mid := mid) (post := []) hn
      (by rw [hw_slice]; exact hoff) (by rw [hw_slice]; exact hmp) hlo hhi hcap
      steps 2 1 a' u' stL_in stL' Sk
      (by simp [stL_in, hmid_len]; omega)
      (by rw [hak', hak, hpre_len]; omega)
      (by rw [huk', huk, hpre_len]; omega)
      (fun j hj => by rw [hfnk]; exact hfullk j (by rw [hpre_len] at hj; omega) (by rw [hpre_len] at hj; omega))
      (fun i hi => by
        rw [hfnk, hpre_len]; rw [hmid_len] at hi
        match i with
        | 0 => simp [stL_in, atIdx, h2k]
        | 1 => exact hfullk (2 * k + 1) (by omega) (by omega)
        | i' + 2 =>
            have hlt : i' < tail.length := by omega
            have hrep_z : atIdx .zero stL_in (i' + 2) = .zero := by
              dsimp [stL_in, atIdx]; exact atIdx_replicate tail.length SlotSt.zero SlotSt.zero i' hlt
            rw [hrep_z]
            exact hzerok (2 * k + (i' + 2)) (by omega) (by simp; omega))
      (fun _ h1 h2 => by simp at h1 h2; omega)
      hrun
  obtain ⟨S2, ha2, hu2, hfn2⟩ := castSymWalkState hw_slice S1
  refine ⟨S2, by rw [hlen1, hmid_len], by rw [ha2, ha1, hpre_len], by rw [hu2, hu1, hpre_len],
    fun j hj => by rw [hfn2]; exact hpre1 j (by rw [hpre_len]; exact hj),
    fun i hi => by rw [hfn2, ← hpre_len]; exact hmid1 i (by rw [hmid_len]; exact hi)⟩

/-- `ee + o^{2k}` is `Attainable` for ALL `k ≥ 0`. -/
theorem att_ee_o2k (k : Nat) : Attainable ([.e, .e] ++ List.replicate (2 * k) .o) := by
  refine ⟨by simp, ?_⟩
  intro m n Q off st0 ds hn hbound hmp hcur hsum hlo hhi heq_sum
  have hmp' : MatchesParities ds ([.e, .e] ++ List.replicate (2 * k) .o ++ []) := by simpa using hmp
  obtain ⟨S_raw, _, hu, h2k, hfull, _⟩ :=
    carryEEO st0 k [] ds hn (by simp at hbound ⊢; omega) hmp' hcur hsum hlo hhi (Nat.le_of_eq heq_sum)
  obtain ⟨S, _, hu', hfn'⟩ := castSymWalkState (List.append_nil _) S_raw
  exact S.finishAtt hmp heq_sum (by rw [hu', hu]; simp; omega)
    (fun j hj hne => by rw [hfn']; exact hfull j (by simp at hj; omega) (by rw [hu', hu] at hne; omega))
    (by have hs : S.u - 1 = 2 * k := by rw [hu', hu]; omega
        rw [hfn', hs, h2k]; split <;> decide)

/-- `ee + o^{2k} + ee` satisfies `NiceChain` for ALL `k ≥ 0` (`k = 0` is `eeee`). -/
theorem nice_ee_o2k_ee (k : Nat) :
    NiceChain ([.e, .e] ++ List.replicate (2 * k) .o ++ [.e, .e]) := by
  let w : List StarParity := [.e, .e] ++ List.replicate (2 * k) .o ++ [.e, .e]
  have hlen : w.length = 2 * k + 4 := by dsimp [w]; simp
  apply niceChain_of_preExit w (by dsimp [w]; simp)
  intro m n Q off st0 ds hn hoff hmp hcur hsum hlo hhi hcap
  obtain ⟨S, _, ha, hu, hpre, hmid⟩ :=
    afterCarryEEO st0 k [.e, .e] ds [(4, true), (3, false), (4, true)] 3 4 [.full, .full, .full, .one]
      hn hoff hmp hcur hsum hlo hhi hcap rfl rfl
  have hidx_last : w.length - 1 = 2 * k + 3 := by omega
  have hw_last : atIdx .o w (w.length - 1) = .e := by
    have hsplit : w = ([StarParity.e, .e] ++ List.replicate (2 * k) .o) ++ [StarParity.e, .e] ++ [] := by
      dsimp [w]; simp
    have hlen_p : ([StarParity.e, .e] ++ List.replicate (2 * k) StarParity.o).length = 2 * k + 2 := by simp
    rw [hidx_last, hsplit]
    have h1 : 2 * k + 3 = ([StarParity.e, .e] ++ List.replicate (2 * k) StarParity.o).length + 1 := by omega
    rw [h1, atIdx_append_mid _ [StarParity.e, .e] [] .o 1 (by decide)]; rfl
  refine ⟨S, by rw [hu, hlen], ?_, ?_, ?_⟩
  · intro j hj
    have hj_lt : j < 2 * k + 3 := by dsimp [w] at hj; simp at hj; omega
    by_cases hjp : j < 2 * k
    · exact hpre j hjp
    · let i := j - 2 * k
      have hj_eq : j = 2 * k + i := by dsimp [i]; omega
      have hi : i < 3 := by dsimp [i]; omega
      rw [hj_eq, hmid i (by dsimp; omega)]
      rcases i with _ | _ | _ | _
      · rfl
      · rfl
      · rfl
      · omega
  · rw [hidx_last, hmid 3 (by decide)]; decide
  · rw [hw_last, hidx_last, hmid 3 (by decide), ha, hlen]
    have hd : natDist (2 * k + 3) (2 * k + 4 + 1) / 2 = 1 := by
      have h1 : 2 * k + 4 + 1 = 2 * k + 5 := by omega
      rw [h1, natDist_add_left]; rfl
    rw [hd]; rfl

/-- `ee + o^{2+2d} + eooooo` is `Attainable` for ALL `d ≥ 0` (`d = 0` is Li's `eeooeooooo`). -/
theorem att_ee_o2d2_eooooo (d : Nat) :
    Attainable ([.e, .e] ++ List.replicate (2 + 2 * d) .o ++ [.e, .o, .o, .o, .o, .o]) := by
  have hw_eq : ([StarParity.e, .e] ++ List.replicate (2 + 2 * d) .o ++ [.e, .o, .o, .o, .o, .o]) =
      ([.e, .e] ++ List.replicate (2 * (d + 1)) .o ++ [.e, .o, .o, .o, .o, .o]) := by
    have hrep : 2 + 2 * d = 2 * (d + 1) := by omega
    rw [hrep]
  rw [hw_eq]
  refine ⟨by simp, ?_⟩
  intro m n Q off st0 ds hn hbound hmp hcur hsum hlo hhi heq_sum
  obtain ⟨S, _, _, hu, hpre, hmid⟩ :=
    afterCarryEEO st0 (d + 1) [.e, .o, .o, .o, .o, .o] ds
      [(4, true), (3, true), (8, true), (5, true), (6, true), (7, true)]
      6 7 [.full, .full, .full, .full, .full, .full, .zero, .full]
      hn hbound hmp hcur hsum hlo hhi (Nat.le_of_eq heq_sum) rfl rfl
  exact S.finishAtt hmp heq_sum (by rw [hu]; simp)
    (fun j hj hne => by
      rw [hu] at hne
      by_cases hjp : j < 2 * (d + 1)
      · exact hpre j hjp
      · let i := j - 2 * (d + 1)
        have hj_eq : j = 2 * (d + 1) + i := by dsimp [i]; omega
        have hi : i < 8 := by dsimp [i]; simp at hj; omega
        have hi6 : i ≠ 6 := by dsimp [i]; omega
        rw [hj_eq, hmid i hi]
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 7 => rfl
        | 6 => exact absurd rfl hi6
        | _ + 8 => omega)
    (by
      rw [hu]
      have hs : 2 * (d + 1) + 7 - 1 = 2 * (d + 1) + 6 := by omega
      rw [hs, hmid 6 (by decide)]; decide)

/-- `ee + o^{5+2d} + eoo` is `Attainable` for ALL `d ≥ 0`. -/
theorem att_ee_o2d5_eoo (d : Nat) :
    Attainable ([.e, .e] ++ List.replicate (5 + 2 * d) .o ++ [.e, .o, .o]) := by
  have hw_eq : ([StarParity.e, .e] ++ List.replicate (5 + 2 * d) .o ++ [.e, .o, .o]) =
      ([.e, .e] ++ List.replicate (2 * (d + 2)) .o ++ [.o, .e, .o, .o]) := by
    have hr : List.replicate (5 + 2 * d) StarParity.o = List.replicate (2 * (d + 2)) .o ++ [.o] := by
      have hadd : 5 + 2 * d = 2 * (d + 2) + 1 := by omega
      rw [hadd, replicate_add]; rfl
    rw [hr]; simp [List.append_assoc]
  rw [hw_eq]
  refine ⟨by simp, ?_⟩
  intro m n Q off st0 ds hn hbound hmp hcur hsum hlo hhi heq_sum
  obtain ⟨S, _, _, hu, hpre, hmid⟩ :=
    afterCarryEEO st0 (d + 2) [.o, .e, .o, .o] ds
      [(4, true), (3, false), (6, true), (5, true), (4, true)]
      5 4 [.full, .full, .full, .one, .full, .full]
      hn hbound hmp hcur hsum hlo hhi (Nat.le_of_eq heq_sum) rfl rfl
  exact S.finishAtt hmp heq_sum (by rw [hu]; simp)
    (fun j hj hne => by
      rw [hu] at hne
      by_cases hjp : j < 2 * (d + 2)
      · exact hpre j hjp
      · let i := j - 2 * (d + 2)
        have hj_eq : j = 2 * (d + 2) + i := by dsimp [i]; omega
        have hi : i < 6 := by dsimp [i]; simp at hj; omega
        have hi3 : i ≠ 3 := by dsimp [i]; omega
        rw [hj_eq, hmid i hi]
        match i with
        | 0 | 1 | 2 | 4 | 5 => rfl
        | 3 => exact absurd rfl hi3
        | _ + 6 => omega)
    (by
      rw [hu]
      have hs : 2 * (d + 2) + 4 - 1 = 2 * (d + 2) + 3 := by omega
      rw [hs, hmid 3 (by decide)]; decide)

/-- `ee + o^{6+2d} + eo` is `Attainable` for ALL `d ≥ 0`. -/
theorem att_ee_o2d6_eo (d : Nat) :
    Attainable ([.e, .e] ++ List.replicate (6 + 2 * d) .o ++ [.e, .o]) := by
  have hw_eq : ([StarParity.e, .e] ++ List.replicate (6 + 2 * d) .o ++ [.e, .o]) =
      ([.e, .e] ++ List.replicate (2 * (d + 3)) .o ++ [.e, .o]) := by
    have hr : 6 + 2 * d = 2 * (d + 3) := by omega
    rw [hr]
  rw [hw_eq]
  refine ⟨by simp, ?_⟩
  intro m n Q off st0 ds hn hbound hmp hcur hsum hlo hhi heq_sum
  obtain ⟨S, _, _, hu, hpre, hmid⟩ :=
    afterCarryEEO st0 (d + 3) [.e, .o] ds
      [(4, true), (3, true)]
      4 3 [.full, .full, .zero, .full]
      hn hbound hmp hcur hsum hlo hhi (Nat.le_of_eq heq_sum) rfl rfl
  exact S.finishAtt hmp heq_sum (by rw [hu]; simp)
    (fun j hj hne => by
      rw [hu] at hne
      by_cases hjp : j < 2 * (d + 3)
      · exact hpre j hjp
      · let i := j - 2 * (d + 3)
        have hj_eq : j = 2 * (d + 3) + i := by dsimp [i]; omega
        have hi : i < 4 := by dsimp [i]; simp at hj; omega
        have hi2 : i ≠ 2 := by dsimp [i]; omega
        rw [hj_eq, hmid i hi]
        match i with
        | 0 | 1 | 3 => rfl
        | 2 => exact absurd rfl hi2
        | _ + 4 => omega)
    (by
      rw [hu]
      have hs : 2 * (d + 3) + 3 - 1 = 2 * (d + 3) + 2 := by omega
      rw [hs, hmid 2 (by decide)]; decide)

/-- `+4`-even shift ladder for `A(d, ec) = ee + o^{1+2d} + e^{3+4*ec} + oe`:
    maintains 3 active `.one` slots on `[.e, .e, .e]` at `(a = base + 2, u = base + 1)`. -/
private theorem carry3E {m n Q off L0 R0 : Nat} {G0 : GracefulParentTree n}
    {pre tail : List StarParity} {ds : List Nat} (ec : Nat)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hoff : off + (pre ++ [StarParity.e, .e, .e] ++ repWord ec [StarParity.e, .e, .e, .e] ++ tail).length ≤ 2 * Q + 1)
    (hmp : MatchesParities ds (pre ++ [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ tail))
    (hlo : m + 2 + Q ≤ L0) (hhi : R0 ≤ n - m - 1 - Q)
    (hcap : ds.sum ≤ R0 - L0 + 1)
    (S0 : SymWalkState m n Q off L0 R0 G0 (pre ++ [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ tail) ds)
    (ha0 : S0.a = pre.length + 2) (hu0 : S0.u = pre.length + 1)
    (hpre0 : ∀ j < pre.length, S0.stFn j = .full)
    (hmid0 : ∀ i < 3, S0.stFn (pre.length + i) = .one)
    (hpost0 : ∀ j, pre.length + 3 ≤ j →
      j < (pre ++ [StarParity.e, .e, .e] ++ repWord ec [StarParity.e, .e, .e, .e] ++ tail).length → S0.stFn j = .zero) :
    let preEnd := pre ++ repWord ec [.e, .e, .e, .e]
    ∃ S : SymWalkState m n Q off L0 R0 G0 (pre ++ [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ tail) ds,
      S.a = preEnd.length + 2 ∧ S.u = preEnd.length + 1 ∧
      (∀ j < preEnd.length, S.stFn j = .full) ∧
      (∀ i < 3, S.stFn (preEnd.length + i) = .one) ∧
      (∀ j, preEnd.length + 3 ≤ j →
        j < (pre ++ [StarParity.e, .e, .e] ++ repWord ec [StarParity.e, .e, .e, .e] ++ tail).length → S.stFn j = .zero) := by
  induction ec generalizing pre with
  | zero =>
      dsimp [repWord] at *; simp only [List.append_nil] at *
      exact ⟨S0, ha0, hu0, hpre0, hmid0, hpost0⟩
  | succ ec ih =>
      let mid7 : List StarParity := [.e, .e, .e, .e, .e, .e, .e]
      let post7 : List StarParity := repWord ec [.e, .e, .e, .e] ++ tail
      have hw7 : (pre ++ mid7 ++ post7) = (pre ++ [.e, .e, .e] ++ repWord (ec + 1) [.e, .e, .e, .e] ++ tail) := by
        dsimp [mid7, post7, repWord]; simp [List.append_assoc]
      obtain ⟨S0', ha0', hu0', hfn0'⟩ := castSymWalkState hw7.symm S0
      obtain ⟨S1, _, ha1, hu1, hpre1, hmid1, hpost1⟩ :=
        runSymSteps_slice (pre := pre) (mid := mid7) (post := post7) hn
          (by rw [hw7]; exact hoff) (by rw [hw7]; exact hmp) hlo hhi hcap
          [(4, true), (3, false), (2, true), (5, true), (4, false), (7, true), (6, false), (5, false)]
          2 1 6 5 [.one, .one, .one, .zero, .zero, .zero, .zero]
          [.full, .full, .full, .full, .one, .one, .one] S0'
          rfl (by rw [ha0', ha0]) (by rw [hu0', hu0])
          (fun j hj => by rw [hfn0']; exact hpre0 j hj)
          (fun i hi => by
            rw [hfn0']
            have hi7 : i < 7 := by simpa [mid7] using hi
            rcases i with _ | _ | _ | _ | _ | _ | _ | _
            · exact hmid0 0 (by decide)
            · exact hmid0 1 (by decide)
            · exact hmid0 2 (by decide)
            · exact hpost0 (pre.length + 3) (by omega) (by rw [← hw7]; simp [mid7])
            · exact hpost0 (pre.length + 4) (by omega) (by rw [← hw7]; simp [mid7])
            · exact hpost0 (pre.length + 5) (by omega) (by rw [← hw7]; simp [mid7])
            · exact hpost0 (pre.length + 6) (by omega) (by rw [← hw7]; simp [mid7])
            · omega)
          (fun j hj1 hj2 => by
            rw [hfn0']; exact hpost0 j (by simp [mid7] at hj1; omega) (by rw [← hw7]; exact hj2))
          rfl
      let pre1 := pre ++ [.e, .e, .e, .e]
      have hw_next : (pre1 ++ [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ tail) =
          (pre ++ [.e, .e, .e] ++ repWord (ec + 1) [.e, .e, .e, .e] ++ tail) := by
        dsimp [pre1, repWord]; simp [List.append_assoc]
      obtain ⟨S2, ha2, hu2, hfn2⟩ := castSymWalkState (hw7.trans hw_next.symm) S1
      have hlen_p1 : pre1.length = pre.length + 4 := by simp [pre1]
      obtain ⟨Sf, haf, huf, hpref, hmidf, hpostf⟩ :=
        ih (pre := pre1) (by rw [hw_next]; exact hoff) (by rw [hw_next]; exact hmp) S2
          (by rw [ha2, ha1, hlen_p1]) (by rw [hu2, hu1, hlen_p1])
          (fun j hj => by
            rw [hfn2]
            by_cases hjp : j < pre.length
            · exact hpre1 j hjp
            · let i := j - pre.length
              have hj_eq : j = pre.length + i := by dsimp [i]; omega
              have hi4 : i < 4 := by dsimp [i]; rw [hlen_p1] at hj; omega
              rw [hj_eq, hmid1 i (by simp [mid7]; omega)]
              rcases i with _ | _ | _ | _ | _ <;> first | rfl | omega)
          (fun i hi => by
            rw [hfn2, hlen_p1]
            have heq_add : pre.length + 4 + i = pre.length + (4 + i) := by omega
            rw [heq_add, hmid1 (4 + i) (by simp [mid7]; omega)]
            rcases i with _ | _ | _ | _ <;> first | rfl | omega)
          (fun j hj1 hj2 => by
            rw [hfn2]; rw [hlen_p1] at hj1; rw [hw_next] at hj2
            exact hpost1 j (by simp [mid7]; omega) (by rw [hw7]; exact hj2))
      obtain ⟨S_out, ha_out, hu_out, hfn_out⟩ := castSymWalkState hw_next Sf
      have hpe : (pre1 ++ repWord ec [StarParity.e, .e, .e, .e]).length =
          (pre ++ repWord (ec + 1) [StarParity.e, .e, .e, .e]).length := by
        dsimp [pre1, repWord]; simp; try omega
      refine ⟨S_out, by rw [ha_out, haf, hpe], by rw [hu_out, huf, hpe],
        fun j hj => by rw [hfn_out]; exact hpref j (by rw [hpe]; exact hj),
        fun i hi => by rw [hfn_out, ← hpe]; exact hmidf i hi,
        fun j hj1 hj2 => by rw [hfn_out]; exact hpostf j (by rw [hpe]; exact hj1) (by rw [hw_next]; exact hj2)⟩

/-- `A(d, ec) = ee + o^{1+2d} + e^{3+4*ec} + oe` satisfies `NiceChain` for ALL `d, ec ≥ 0`. -/
theorem nice_A_2param (d ec : Nat) :
    NiceChain ([.e, .e] ++ List.replicate (1 + 2 * d) .o ++ List.replicate (3 + 4 * ec) .e ++ [.o, .e]) := by
  let w : List StarParity := [.e, .e] ++ List.replicate (1 + 2 * d) .o ++ List.replicate (3 + 4 * ec) .e ++ [.o, .e]
  have hrep_o : List.replicate (1 + 2 * d) StarParity.o = List.replicate (2 * d) .o ++ [.o] := by
    have hadd : 1 + 2 * d = 2 * d + 1 := by omega
    rw [hadd, replicate_add]; rfl
  have hrep_e : List.replicate (3 + 4 * ec) StarParity.e = [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] := by
    induction ec with
    | zero => rfl
    | succ ec ih =>
        have hadd : 3 + 4 * (ec + 1) = (3 + 4 * ec) + 4 := by omega
        rw [hadd, replicate_add, ih]
        change ([.e, .e, .e] ++ repWord ec [.e, .e, .e, .e]) ++ [.e, .e, .e, .e] =
          [.e, .e, .e] ++ ([.e, .e, .e, .e] ++ repWord ec [.e, .e, .e, .e])
        rw [List.append_assoc, repWord_snoc]
  apply niceChain_of_preExit w (by dsimp [w]; simp)
  intro m n Q off st0 ds hn hoff hmp hcur hsum hlo hhi hcap
  let tail0 := [.o, .e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]
  have hw0 : ([.e, .e] ++ List.replicate (2 * d) .o ++ tail0) = w := by
    dsimp [w, tail0]; rw [hrep_o, hrep_e]; simp [List.append_assoc]
  -- Phase 1: carryEEO d + 5 entry steps into carry3E
  obtain ⟨Sc0, hac, huc, h2d, hfullc, hzeroc⟩ :=
    carryEEO st0 d tail0 ds hn (by rw [hw0]; exact hoff) (by rw [hw0]; exact hmp) hcur hsum hlo hhi hcap
  let preA : List StarParity := if d = 0 then [] else [.e, .e] ++ List.replicate (2 * d - 2) .o
  let midA : List StarParity := (if d = 0 then [.e, .e] else [.o, .o]) ++ [.o, .e, .e, .e]
  let postA : List StarParity := repWord ec [.e, .e, .e, .e] ++ [.o, .e]
  have hpreA_len : preA.length = 2 * d := by cases d with | zero => rfl | succ d' => dsimp [preA]; simp; omega
  have hwA : (preA ++ midA ++ postA) = ([.e, .e] ++ List.replicate (2 * d) .o ++ tail0) := by
    cases d with
    | zero => simp [preA, midA, postA, tail0, List.append_assoc]
    | succ d' =>
        dsimp [preA, midA, postA, tail0]
        have hr : List.replicate (2 * (d' + 1)) StarParity.o = List.replicate (2 * d') .o ++ [.o, .o] := by
          have hadd : 2 * (d' + 1) = 2 * d' + 2 := by omega
          rw [hadd, replicate_add]; rfl
        have hsub : 2 * (d' + 1) - 2 = 2 * d' := by omega
        simp [hsub, hr, List.append_assoc]
  obtain ⟨Sc, hac', huc', hfnc⟩ := castSymWalkState hwA.symm Sc0
  let stLA : List SlotSt := [if d = 0 then .one else .zero, .full, .zero, .zero, .zero, .zero]
  have hrunA : runSymSteps midA 2 1 stLA [(4, true), (3, false), (6, true), (5, false), (4, false)] =
      some (5, 4, [.full, .full, .full, .one, .one, .one]) := by cases d <;> rfl
  obtain ⟨S1, _, ha1, hu1, hpre1, hmid1, hpost1⟩ :=
    runSymSteps_slice (pre := preA) (mid := midA) (post := postA) hn
      (by rw [hwA, hw0]; exact hoff) (by rw [hwA, hw0]; exact hmp) hlo hhi hcap
      [(4, true), (3, false), (6, true), (5, false), (4, false)]
      2 1 5 4 stLA [.full, .full, .full, .one, .one, .one] Sc
      (by cases d <;> rfl) (by rw [hac', hac, hpreA_len]; omega) (by rw [huc', huc, hpreA_len]; omega)
      (fun j hj => by rw [hfnc]; exact hfullc j (by rw [hpreA_len] at hj; omega) (by rw [hpreA_len] at hj; omega))
      (fun i hi => by
        rw [hfnc, hpreA_len]
        have hi6 : i < 6 := by cases d <;> simp [midA] at hi <;> omega
        rcases i with _ | _ | _ | _ | _ | _ | _
        · simp [stLA, atIdx, h2d]
        · exact hfullc (2 * d + 1) (by omega) (by omega)
        · exact hzeroc (2 * d + 2) (by omega) (by dsimp [tail0]; simp; try omega)
        · exact hzeroc (2 * d + 3) (by omega) (by dsimp [tail0]; simp; try omega)
        · exact hzeroc (2 * d + 4) (by omega) (by dsimp [tail0]; simp; try omega)
        · exact hzeroc (2 * d + 5) (by omega) (by dsimp [tail0]; simp; try omega)
        · omega)
      (fun j hj1 hj2 => by
        rw [hfnc]; have hml : midA.length = 6 := by cases d <;> rfl
        rw [hpreA_len, hml] at hj1; rw [hwA] at hj2
        exact hzeroc j (by omega) hj2)
      hrunA
  -- Phase 2: carry3E ec
  let preB : List StarParity := [.e, .e] ++ List.replicate (2 * d) .o ++ [.o]
  have hpreB_len : preB.length = 2 * d + 3 := by dsimp [preB]; simp; try omega
  have hwB : (preB ++ [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]) = w := by
    rw [← hw0]; dsimp [preB, tail0]; simp [List.append_assoc]
  obtain ⟨S2, ha2, hu2, hfn2⟩ := castSymWalkState (hwA.trans (hw0.trans hwB.symm)) S1
  obtain ⟨S3, ha3, hu3, hpre3, hmid3, hpost3⟩ :=
    carry3E (pre := preB) (tail := [.o, .e]) ec hn
      (by rw [hwB]; exact hoff) (by rw [hwB]; exact hmp) hlo hhi hcap S2
      (by rw [ha2, ha1, hpreA_len, hpreB_len]; try omega)
      (by rw [hu2, hu1, hpreA_len, hpreB_len]; try omega)
      (fun j hj => by
        rw [hfn2]; rw [hpreB_len] at hj
        by_cases hjp : j < 2 * d
        · exact hpre1 j (by rw [hpreA_len]; exact hjp)
        · let i := j - 2 * d
          have hjeq : j = preA.length + i := by rw [hpreA_len]; dsimp [i]; omega
          have hi3 : i < 3 := by dsimp [i]; omega
          rw [hjeq, hmid1 i (by cases d <;> simp [midA] <;> omega)]
          rcases i with _ | _ | _ | _ <;> first | rfl | omega)
      (fun i hi => by
        rw [hfn2, hpreB_len]
        have hjeq : 2 * d + 3 + i = preA.length + (3 + i) := by rw [hpreA_len]; omega
        rw [hjeq, hmid1 (3 + i) (by cases d <;> simp [midA] <;> omega)]
        rcases i with _ | _ | _ | _ <;> first | rfl | omega)
      (fun j hj1 hj2 => by
        rw [hfn2]; rw [hpreB_len] at hj1; rw [hwB] at hj2
        have hml : midA.length = 6 := by cases d <;> rfl
        exact hpost1 j (by rw [hpreA_len, hml]; omega) (by rw [hwA, hw0]; exact hj2))
  -- Phase 3: close [.e, .e, .e, .o, .e] in 4 steps
  let preEnd := preB ++ repWord ec [.e, .e, .e, .e]
  have hwC : (preEnd ++ [.e, .e, .e, .o, .e] ++ []) =
      (preB ++ [.e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]) := by
    dsimp [preEnd]
    have h1 : [StarParity.e, .e, .e, .o, .e] = [.e, .e, .e] ++ [.o, .e] := rfl
    rw [List.append_nil, h1, List.append_assoc preB,
        ← List.append_assoc (repWord ec _), repWord_e4_comm_e3]
    simp only [List.append_assoc]
  obtain ⟨S3', ha3', hu3', hfn3'⟩ := castSymWalkState hwC.symm S3
  obtain ⟨S4, _, ha4, hu4, hpre4, hmid4, _⟩ :=
    runSymSteps_slice (pre := preEnd) (mid := [.e, .e, .e, .o, .e]) (post := []) hn
      (by rw [hwC, hwB]; exact hoff) (by rw [hwC, hwB]; exact hmp) hlo hhi hcap
      [(4, true), (3, true), (2, true), (5, true)]
      2 1 2 5 [.one, .one, .one, .zero, .zero] [.full, .full, .full, .full, .zero] S3'
      rfl (by rw [ha3', ha3]) (by rw [hu3', hu3])
      (fun j hj => by rw [hfn3']; exact hpre3 j hj)
      (fun i hi => by
        rw [hfn3']
        have hi5 : i < 5 := by simpa using hi
        rcases i with _ | _ | _ | _ | _ | _
        · exact hmid3 0 (by decide)
        · exact hmid3 1 (by decide)
        · exact hmid3 2 (by decide)
        · exact hpost3 (preEnd.length + 3) (Nat.le_refl _)
            (by rw [← hwC]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        · exact hpost3 (preEnd.length + 4) (by dsimp [preEnd]; omega)
            (by rw [← hwC]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        · omega)
      (fun _ h1 h2 => by simp at h1 h2; omega)
      rfl
  obtain ⟨Sf, haf, huf, hfnf⟩ := castSymWalkState (hwC.trans hwB) S4
  have hlen_w : w.length = preEnd.length + 5 := by
    have h := congrArg List.length (hwC.trans hwB)
    simp at h; exact h.symm
  have hidx_last : w.length - 1 = preEnd.length + 4 := by omega
  have hw_last : atIdx .o w (w.length - 1) = .e := by
    have hw_eq' : w = preEnd ++ [StarParity.e, .e, .e, .o, .e] ++ [] := (hwC.trans hwB).symm
    rw [hidx_last, hw_eq']
    rw [atIdx_append_mid preEnd [StarParity.e, .e, .e, .o, .e] [] .o 4 (by decide)]; rfl
  refine ⟨Sf, by rw [huf, hu4, hlen_w], ?_, ?_, ?_⟩
  · intro j hj
    have hj_lt : j < preEnd.length + 4 := by
      have : j < w.length - 1 := hj
      omega
    rw [hfnf]
    by_cases hjp : j < preEnd.length
    · exact hpre4 j hjp
    · let i := j - preEnd.length
      have hjeq : j = preEnd.length + i := by dsimp [i]; omega
      have hi4 : i < 4 := by dsimp [i]; omega
      rw [hjeq, hmid4 i (by dsimp; omega)]
      rcases i with _ | _ | _ | _ | _ <;> first | rfl | omega
  · rw [hfnf, hidx_last, hmid4 4 (by decide)]; decide
  · rw [hw_last, hfnf, hidx_last, hmid4 4 (by decide), haf, ha4, hlen_w]
    have hd : natDist (preEnd.length + 2) (preEnd.length + 5 + 1) / 2 = 2 := by
      have h1 : preEnd.length + 5 + 1 = preEnd.length + 6 := by omega
      rw [h1, natDist_add_left]; rfl
    rw [hd]; rfl

/-- `+4`-even shift ladder for `eo + e^{2+4*ec} + oe`:
    maintains `[.one, .full, .one, .one]` at `(a = base + 4, u = base + 1)`. -/
private theorem carryEOE {m n Q off L0 R0 : Nat} {G0 : GracefulParentTree n}
    {pre : List StarParity} {ds : List Nat} (ec : Nat) (mid0 : List StarParity)
    (hmid0_eq : mid0 = [.e, .o, .e, .e] ∨ mid0 = [.e, .e, .e, .e])
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hoff : off + (pre ++ mid0 ++ repWord ec [StarParity.e, .e, .e, .e] ++ [StarParity.o, .e]).length ≤ 2 * Q + 1)
    (hmp : MatchesParities ds (pre ++ mid0 ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]))
    (hlo : m + 2 + Q ≤ L0) (hhi : R0 ≤ n - m - 1 - Q)
    (hcap : ds.sum ≤ R0 - L0 + 1)
    (S0 : SymWalkState m n Q off L0 R0 G0 (pre ++ mid0 ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]) ds)
    (ha0 : S0.a = pre.length + 4) (hu0 : S0.u = pre.length + 1)
    (hpre0 : ∀ j < pre.length, S0.stFn j = .full)
    (hm0 : S0.stFn pre.length = .one ∧ S0.stFn (pre.length + 1) = .full ∧
           S0.stFn (pre.length + 2) = .one ∧ S0.stFn (pre.length + 3) = .one)
    (hpost0 : ∀ j, pre.length + 4 ≤ j →
      j < (pre ++ mid0 ++ repWord ec [StarParity.e, .e, .e, .e] ++ [StarParity.o, .e]).length → S0.stFn j = .zero) :
    ∃ (preEnd midEnd : List StarParity)
      (_ : preEnd ++ midEnd ++ [.o, .e] = pre ++ mid0 ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]),
      (midEnd = [.e, .o, .e, .e] ∨ midEnd = [.e, .e, .e, .e]) ∧
      ∃ S : SymWalkState m n Q off L0 R0 G0 (preEnd ++ midEnd ++ [.o, .e]) ds,
        S.a = preEnd.length + 4 ∧ S.u = preEnd.length + 1 ∧
        (∀ j < preEnd.length, S.stFn j = .full) ∧
        (S.stFn preEnd.length = .one ∧ S.stFn (preEnd.length + 1) = .full ∧
         S.stFn (preEnd.length + 2) = .one ∧ S.stFn (preEnd.length + 3) = .one) ∧
        (∀ j, preEnd.length + 4 ≤ j → j < (preEnd ++ midEnd ++ [StarParity.o, .e]).length → S.stFn j = .zero) := by
  induction ec generalizing pre mid0 with
  | zero =>
      have heq0 : (pre ++ mid0 ++ repWord 0 [.e, .e, .e, .e] ++ [.o, .e]) = (pre ++ mid0 ++ [.o, .e]) := by
        dsimp [repWord]; simp
      obtain ⟨S0', ha0', hu0', hfn0'⟩ := castSymWalkState heq0 S0
      refine ⟨pre, mid0, heq0.symm, hmid0_eq, S0', ha0'.trans ha0, hu0'.trans hu0,
        fun j hj => by rw [hfn0']; exact hpre0 j hj,
        ⟨by rw [hfn0']; exact hm0.1, by rw [hfn0']; exact hm0.2.1,
         by rw [hfn0']; exact hm0.2.2.1, by rw [hfn0']; exact hm0.2.2.2⟩,
        fun j hj1 hj2 => by rw [hfn0']; exact hpost0 j hj1 (by rw [heq0]; exact hj2)⟩
  | succ ec ih =>
      let mid8 := mid0 ++ [.e, .e, .e, .e]
      let post8 := repWord ec [.e, .e, .e, .e] ++ [.o, .e]
      have hw8 : (pre ++ mid8 ++ post8) =
          (pre ++ mid0 ++ repWord (ec + 1) [.e, .e, .e, .e] ++ [.o, .e]) := by
        dsimp [mid8, post8, repWord]; simp [List.append_assoc]
      have hmid0_len : mid0.length = 4 := by rcases hmid0_eq with rfl | rfl <;> rfl
      have hmid8_len : mid8.length = 8 := by simp [mid8, hmid0_len]
      have hrun8 : runSymSteps mid8 4 1 [.one, .full, .one, .one, .zero, .zero, .zero, .zero]
          [(6, true), (3, false), (4, true), (5, true), (6, false), (7, true), (8, false), (5, false)] =
          some (8, 5, [.full, .full, .full, .full, .one, .full, .one, .one]) := by
        rcases hmid0_eq with rfl | rfl <;> rfl
      obtain ⟨S0', ha0', hu0', hfn0'⟩ := castSymWalkState hw8.symm S0
      obtain ⟨S1, _, ha1, hu1, hpre1, hmid1, hpost1⟩ :=
        runSymSteps_slice (pre := pre) (mid := mid8) (post := post8) hn
          (by rw [hw8]; exact hoff) (by rw [hw8]; exact hmp) hlo hhi hcap
          [(6, true), (3, false), (4, true), (5, true), (6, false), (7, true), (8, false), (5, false)]
          4 1 8 5 [.one, .full, .one, .one, .zero, .zero, .zero, .zero]
          [.full, .full, .full, .full, .one, .full, .one, .one] S0'
          (by rw [hmid8_len]; rfl) (by rw [ha0', ha0]) (by rw [hu0', hu0])
          (fun j hj => by rw [hfn0']; exact hpre0 j hj)
          (fun i hi => by
            rw [hfn0']; rw [hmid8_len] at hi
            rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
            · exact hm0.1
            · exact hm0.2.1
            · exact hm0.2.2.1
            · exact hm0.2.2.2
            · exact hpost0 (pre.length + 4) (by omega) (by rw [← hw8]; simp [hmid8_len]; try omega)
            · exact hpost0 (pre.length + 5) (by omega) (by rw [← hw8]; simp [hmid8_len]; try omega)
            · exact hpost0 (pre.length + 6) (by omega) (by rw [← hw8]; simp [hmid8_len]; try omega)
            · exact hpost0 (pre.length + 7) (by omega) (by rw [← hw8]; simp [hmid8_len]; try omega)
            · omega)
          (fun j hj1 hj2 => by
            rw [hfn0']; rw [hmid8_len] at hj1; rw [hw8] at hj2
            exact hpost0 j (by omega) hj2)
          hrun8
      let pre1 := pre ++ mid0
      have hpre1_len : pre1.length = pre.length + 4 := by dsimp [pre1]; simp [hmid0_len]
      have hw_next : (pre1 ++ [.e, .e, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]) =
          (pre ++ mid0 ++ repWord (ec + 1) [.e, .e, .e, .e] ++ [.o, .e]) := by
        dsimp [pre1, repWord]; simp [List.append_assoc]
      obtain ⟨S2, ha2, hu2, hfn2⟩ := castSymWalkState (hw8.trans hw_next.symm) S1
      obtain ⟨preEnd, midEnd, heq_end, hmidEnd_eq, Sf, haf, huf, hpref, hmEnd, hpostf⟩ :=
        ih (pre := pre1) (mid0 := [.e, .e, .e, .e]) (Or.inr rfl)
          (by rw [hw_next]; exact hoff) (by rw [hw_next]; exact hmp) S2
          (by rw [ha2, ha1, hpre1_len]) (by rw [hu2, hu1, hpre1_len])
          (fun j hj => by
            rw [hfn2]
            by_cases hjp : j < pre.length
            · exact hpre1 j hjp
            · let i := j - pre.length
              have hjeq : j = pre.length + i := by dsimp [i]; omega
              have hi4 : i < 4 := by dsimp [i]; rw [hpre1_len] at hj; omega
              rw [hjeq, hmid1 i (by rw [hmid8_len]; omega)]
              rcases i with _ | _ | _ | _ | _ <;> first | rfl | omega)
          ⟨by rw [hfn2, hpre1_len, hmid1 4 (by rw [hmid8_len]; decide)]; rfl,
           by rw [hfn2, hpre1_len]; have h : pre.length + 4 + 1 = pre.length + 5 := by omega
              rw [h, hmid1 5 (by rw [hmid8_len]; decide)]; rfl,
           by rw [hfn2, hpre1_len]; have h : pre.length + 4 + 2 = pre.length + 6 := by omega
              rw [h, hmid1 6 (by rw [hmid8_len]; decide)]; rfl,
           by rw [hfn2, hpre1_len]; have h : pre.length + 4 + 3 = pre.length + 7 := by omega
              rw [h, hmid1 7 (by rw [hmid8_len]; decide)]; rfl⟩
          (fun j hj1 hj2 => by
            rw [hfn2]; rw [hpre1_len] at hj1; rw [hw_next] at hj2
            exact hpost1 j (by rw [hmid8_len]; omega) (by rw [hw8]; exact hj2))
      exact ⟨preEnd, midEnd, heq_end.trans hw_next, hmidEnd_eq, Sf, haf, huf, hpref, hmEnd, hpostf⟩

/-- `eo + e^{2+4*ec} + oe` satisfies `NiceChain` for ALL `ec ≥ 0`. -/
theorem nice_eo_e4d2_oe (ec : Nat) :
    NiceChain ([.e, .o] ++ List.replicate (2 + 4 * ec) .e ++ [.o, .e]) := by
  let w : List StarParity := [.e, .o] ++ List.replicate (2 + 4 * ec) .e ++ [.o, .e]
  have hrep_e : ([.e, .o] ++ List.replicate (2 + 4 * ec) StarParity.e ++ [.o, .e]) =
      ([] ++ [.e, .o, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]) := by
    have hr : List.replicate (2 + 4 * ec) StarParity.e = [.e, .e] ++ repWord ec [.e, .e, .e, .e] := by
      induction ec with
      | zero => rfl
      | succ k ih =>
          have hadd : 2 + 4 * (k + 1) = (2 + 4 * k) + 4 := by omega
          rw [hadd, replicate_add, ih]
          change ([.e, .e] ++ repWord k [.e, .e, .e, .e]) ++ [.e, .e, .e, .e] =
            [.e, .e] ++ ([.e, .e, .e, .e] ++ repWord k [.e, .e, .e, .e])
          rw [List.append_assoc, repWord_snoc]
    rw [hr]; simp
  apply niceChain_of_preExit w (by dsimp [w]; simp)
  intro m n Q off st0 ds hn hoff hmp hcur hsum hlo hhi hcap
  -- Phase 1: 4 initial steps on [.e, .o, .e, .e]
  let post0 := repWord ec [.e, .e, .e, .e] ++ [.o, .e]
  have hw0 : ([] ++ [.e, .o, .e, .e] ++ post0) = w := by dsimp [w, post0]; exact hrep_e.symm
  let S0 := SymWalkState.init (Q := Q) st0 ([] ++ [.e, .o, .e, .e] ++ post0) ds hcur hsum
  obtain ⟨S1, _, ha1, hu1, _, hmid1, hpost1⟩ :=
    runSymSteps_slice (pre := []) (mid := [.e, .o, .e, .e]) (post := post0) hn
      (by rw [hw0]; exact hoff) (by rw [hw0]; exact hmp) hlo hhi hcap
      [(2, false), (3, true), (4, false), (1, false)]
      0 1 4 1 [.zero, .zero, .zero, .zero] [.one, .full, .one, .one] S0
      rfl rfl rfl (fun _ h => by simp at h)
      (fun i hi => by
        have hi4 : i < 4 := by simpa using hi
        rcases i with _ | _ | _ | _ | _ <;> first | rfl | omega)
      (fun _ _ _ => rfl) rfl
  have hw1 : ([] ++ [.e, .o, .e, .e] ++ repWord ec [.e, .e, .e, .e] ++ [.o, .e]) =
      ([] ++ [.e, .o, .e, .e] ++ post0) := rfl
  obtain ⟨S1', ha1', hu1', hfn1'⟩ := castSymWalkState hw1.symm S1
  -- Phase 2: carryEOE ec
  obtain ⟨preEnd, midEnd, heq_end, hmidEnd_eq, S2, ha2, hu2, hpre2, hmEnd, hpost2⟩ :=
    carryEOE (pre := []) ec [.e, .o, .e, .e] (Or.inl rfl) hn
      (by rw [hw1, hw0]; exact hoff) (by rw [hw1, hw0]; exact hmp) hlo hhi hcap S1'
      (by rw [ha1', ha1]) (by rw [hu1', hu1])
      (fun _ h => by simp at h)
      ⟨by rw [hfn1']; exact hmid1 0 (by decide),
       by rw [hfn1']; exact hmid1 1 (by decide),
       by rw [hfn1']; exact hmid1 2 (by decide),
       by rw [hfn1']; exact hmid1 3 (by decide)⟩
      (fun j hj1 hj2 => by rw [hfn1']; exact hpost1 j hj1 (by rw [← hw1]; exact hj2))
  -- Phase 3: close (midEnd ++ [.o, .e]) in 5 steps
  let mid6 := midEnd ++ [.o, .e]
  have hmidEnd_len : midEnd.length = 4 := by rcases hmidEnd_eq with rfl | rfl <;> rfl
  have hmid6_len : mid6.length = 6 := by simp [mid6, hmidEnd_len]
  have hw6 : (preEnd ++ mid6 ++ []) = (preEnd ++ midEnd ++ [.o, .e]) := by simp [mid6, List.append_assoc]
  have hrun6 : runSymSteps mid6 4 1 [.one, .full, .one, .one, .zero, .zero]
      [(6, true), (3, false), (4, true), (5, true), (6, true)] =
      some (5, 6, [.full, .full, .full, .full, .full, .one]) := by
    rcases hmidEnd_eq with rfl | rfl <;> rfl
  obtain ⟨S2', ha2', hu2', hfn2'⟩ := castSymWalkState hw6.symm S2
  obtain ⟨S3, _, ha3, hu3, hpre3, hmid3, _⟩ :=
    runSymSteps_slice (pre := preEnd) (mid := mid6) (post := []) hn
      (by rw [hw6, heq_end, hw1, hw0]; exact hoff)
      (by rw [hw6, heq_end, hw1, hw0]; exact hmp) hlo hhi hcap
      [(6, true), (3, false), (4, true), (5, true), (6, true)]
      4 1 5 6 [.one, .full, .one, .one, .zero, .zero]
      [.full, .full, .full, .full, .full, .one] S2'
      (by rw [hmid6_len]; rfl) (by rw [ha2', ha2]) (by rw [hu2', hu2])
      (fun j hj => by rw [hfn2']; exact hpre2 j hj)
      (fun i hi => by
        rw [hfn2']; rw [hmid6_len] at hi
        rcases i with _ | _ | _ | _ | _ | _ | _
        · exact hmEnd.1
        · exact hmEnd.2.1
        · exact hmEnd.2.2.1
        · exact hmEnd.2.2.2
        · exact hpost2 (preEnd.length + 4) (by omega) (by simp [hmidEnd_len]; try omega)
        · exact hpost2 (preEnd.length + 5) (by omega) (by simp [hmidEnd_len]; try omega)
        · omega)
      (fun _ h1 h2 => by simp at h1 h2; omega)
      hrun6
  have hw_final : (preEnd ++ mid6 ++ []) = w := hw6.trans (heq_end.trans (hw1.trans hw0))
  obtain ⟨Sf, haf, huf, hfnf⟩ := castSymWalkState hw_final S3
  have hlen_w : w.length = preEnd.length + 6 := by
    have h := congrArg List.length hw_final
    simp [hmid6_len] at h; exact h.symm
  have hidx_last : w.length - 1 = preEnd.length + 5 := by omega
  have hw_last : atIdx .o w (w.length - 1) = .e := by
    rw [hidx_last, ← hw_final, atIdx_append_mid preEnd mid6 [] .o 5 (by rw [hmid6_len]; decide)]
    rcases hmidEnd_eq with rfl | rfl <;> rfl
  refine ⟨Sf, by rw [huf, hu3, hlen_w], ?_, ?_, ?_⟩
  · intro j hj
    have hj_lt : j < preEnd.length + 5 := by
      have : j < w.length - 1 := hj
      omega
    rw [hfnf]
    by_cases hjp : j < preEnd.length
    · exact hpre3 j hjp
    · let i := j - preEnd.length
      have hjeq : j = preEnd.length + i := by dsimp [i]; omega
      have hi5 : i < 5 := by dsimp [i]; omega
      rw [hjeq, hmid3 i (by rw [hmid6_len]; omega)]
      rcases i with _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  · rw [hfnf, hidx_last, hmid3 5 (by rw [hmid6_len]; decide)]; decide
  · rw [hw_last, hfnf, hidx_last, hmid3 5 (by rw [hmid6_len]; decide), haf, ha3, hlen_w]
    have hd : natDist (preEnd.length + 5) (preEnd.length + 6 + 1) / 2 = 1 := by
      have h1 : preEnd.length + 6 + 1 = preEnd.length + 7 := by omega
      rw [h1, natDist_add_left]; rfl
    rw [hd]; rfl

/-! ## 7. Arbitrary `(oo, eeee)` Interleaving After `ee` (`expandBlocks`) -/

def expandBlocks : List Bool → List StarParity
  | [] => []
  | false :: bs => .o :: .o :: expandBlocks bs
  | true  :: bs => .e :: .e :: .e :: .e :: expandBlocks bs

theorem expandBlocks_append (a b : List Bool) :
    expandBlocks (a ++ b) = expandBlocks a ++ expandBlocks b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [expandBlocks, ih]

theorem nice_expandBlocks_prefix (bs : List Bool) : NiceChain (expandBlocks bs) := by
  induction bs with
  | nil => exact NiceChain.nil
  | cons x xs ih =>
      cases x with
      | false => exact nice_o.append (nice_o.append ih)
      | true => exact nice_e4.append ih

/-- **Arbitrary `(oo, eeee)` Interleaving Theorem (`NiceChain`)**:
    For any tail `S` such that `∀ k, NiceChain (ee + o^{2k} + S)`, inserting ANY sequence
    `expandBlocks bs` of `oo` and `eeee` blocks after `ee + o^{2k}` preserves `NiceChain`! -/
theorem nice_ee_blocks_tail {S : List StarParity}
    (hS : ∀ k : Nat, NiceChain ([.e, .e] ++ List.replicate (2 * k) .o ++ S)) :
    ∀ (bs : List Bool) (k : Nat),
      NiceChain ([.e, .e] ++ List.replicate (2 * k) .o ++ expandBlocks bs ++ S)
  | [], k => by simpa [expandBlocks] using hS k
  | false :: bs, k => by
      have hr : List.replicate (2 * k) StarParity.o ++ [.o, .o] =
          List.replicate (2 * (k + 1)) .o := by
        have hadd : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hadd, replicate_add]; rfl
      have heq : ([.e, .e] ++ List.replicate (2 * k) .o ++ expandBlocks (false :: bs) ++ S) =
          ([.e, .e] ++ List.replicate (2 * (k + 1)) .o ++ expandBlocks bs ++ S) := by
        have hex : expandBlocks (false :: bs) = [.o, .o] ++ expandBlocks bs := rfl
        rw [hex, ← hr]; simp [List.append_assoc]
      rw [heq]; exact nice_ee_blocks_tail hS bs (k + 1)
  | true :: bs, k => by
      have heq : ([.e, .e] ++ List.replicate (2 * k) .o ++ expandBlocks (true :: bs) ++ S) =
          ([.e, .e] ++ List.replicate (2 * k) .o ++ [.e, .e]) ++
          ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs ++ S) := by
        dsimp [expandBlocks]; simp [List.append_assoc]
      rw [heq]
      exact (nice_ee_o2k_ee k).append (nice_ee_blocks_tail hS bs 0)

/-- **Arbitrary `(oo, eeee)` Interleaving Theorem (`Attainable`)**:
    For any tail `S` such that `∀ k, Attainable (ee + o^{2k} + S)`, inserting ANY sequence
    `expandBlocks bs` of `oo` and `eeee` blocks after `ee + o^{2k}` preserves `Attainable`! -/
theorem att_ee_blocks_tail {S : List StarParity}
    (hS : ∀ k : Nat, Attainable ([.e, .e] ++ List.replicate (2 * k) .o ++ S)) :
    ∀ (bs : List Bool) (k : Nat),
      Attainable ([.e, .e] ++ List.replicate (2 * k) .o ++ expandBlocks bs ++ S)
  | [], k => by simpa [expandBlocks] using hS k
  | false :: bs, k => by
      have hr : List.replicate (2 * k) StarParity.o ++ [.o, .o] =
          List.replicate (2 * (k + 1)) .o := by
        have hadd : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hadd, replicate_add]; rfl
      have heq : ([.e, .e] ++ List.replicate (2 * k) .o ++ expandBlocks (false :: bs) ++ S) =
          ([.e, .e] ++ List.replicate (2 * (k + 1)) .o ++ expandBlocks bs ++ S) := by
        have hex : expandBlocks (false :: bs) = [.o, .o] ++ expandBlocks bs := rfl
        rw [hex, ← hr]; simp [List.append_assoc]
      rw [heq]; exact att_ee_blocks_tail hS bs (k + 1)
  | true :: bs, k => by
      have heq : ([.e, .e] ++ List.replicate (2 * k) .o ++ expandBlocks (true :: bs) ++ S) =
          ([.e, .e] ++ List.replicate (2 * k) .o ++ [.e, .e]) ++
          ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs ++ S) := by
        dsimp [expandBlocks]; simp [List.append_assoc]
      rw [heq]
      exact (nice_ee_o2k_ee k).append_att (att_ee_blocks_tail hS bs 0)

end GracefulDiam6
