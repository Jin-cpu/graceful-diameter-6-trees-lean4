import GracefulDiam6.TwoCursorWalk

/-!
# Zero-Gap `c = 0` `k`-Cut Two-Cursor Automaton (`T1–T5`) (`TwoCursor`)

Formalizes the complete end-to-end Two-Cursor Automaton pipeline on `Diam6Tree`:
1. **Section 1**: Unified Stage-3 entry wrappers (`EntryKind`, `twoCursor_q3_entry_sound`,
   `twoCursor_q2_entry_sound`, `twoCursor_T5_entry_sound`, and syntactic non-degeneracy lemmas).
2. **Section 2**: Index-bijection permutation algebra (`ListPerm`) directly compatible with
   `RootedH3Tree.isoOfReindexA`, `isoOfReindexB`, and `isoOfReindexBranchStars`.
3. **Section 3**: Stage-2 Zero-Gap Skeleton (`Stage2Admissible`, `stage2_zero_gap_sound`)
   covering all odd `D ≥ 3` (`oddTail`) and all 6 even-`D` closed-form families
   (`G1, G2, G3, G5, G6, G7`), together with same-side consecutive-label `ConsecPat`
   certificates for every arm of degree `d_i ≥ 3`.
4. **Section 4**: Master `PartialGPT` -> `RootedH3Tree` bridge (`twocursor_core_graceful`).
5. **Section 5**: Exported `Diam6Tree` theorems (`twocursor_T1_syntactic`,
   `twocursor_T1b_graceful`, `twocursor_T2_graceful`, `twocursor_T2_syntactic`,
   `twocursor_T3_shallow`, `twocursor_T3_syntactic`, `twocursor_T4_shallow`,
   `twocursor_T4_syntactic`, `twocursor_T5_prefix`).
-/

namespace GracefulDiam6
namespace TwoCursor

open KCutClosure

/-! ## 1. Unified Stage-3 Entry Wrappers (`EntryKind`, `q_min = 3`, `q_min = 2`, `T5`) -/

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

/-- The five Stage-2 terminal / Stage-3 initial cursor-and-balance configurations. -/
inductive EntryKind where
  | R1   -- kR = kL + 1, cu = -1, cv = 0  (sid = 1)
  | L1   -- kL = kR + 1, cu = 0,  cv = -1 (mirror -> sid = 1)
  | R2E  -- kR = kL + 2, cu = -1, cv = 1  (sid = 14)
  | L2E  -- kL = kR + 2, cu = 1,  cv = -1 (mirror -> sid = 14)
  | L2Z  -- kL = kR + 2, cu = 0,  cv = -2 (mirror -> sid = 0)
deriving DecidableEq, Repr

def EntryKind.cu : EntryKind → Int
  | .R1 | .R2E => -1
  | .L1 | .L2Z => 0
  | .L2E => 1

def EntryKind.cv : EntryKind → Int
  | .R1 => 0
  | .L1 | .L2E => -1
  | .R2E => 1
  | .L2Z => -2

def EntryKind.lenOk : EntryKind → Nat → Nat → Prop
  | .R1, kL, kR => kR = kL + 1
  | .L1, kL, kR => kL = kR + 1
  | .R2E, kL, kR => kR = kL + 2
  | .L2E, kL, kR => kL = kR + 2
  | .L2Z, kL, kR => kL = kR + 2

theorem EntryKind.lenOk_of_cv_sub_cu (ek : EntryKind) (kL kR : Nat)
    (hdiff : (kR : Int) - (kL : Int) = ek.cv - ek.cu) :
    ek.lenOk kL kR := by
  cases ek <;> dsimp [EntryKind.cv, EntryKind.cu, EntryKind.lenOk] at hdiff ⊢ <;> omega

def isQ2DegenSeq (ek : EntryKind) (qL qR : List Nat) : Bool :=
  match ek with
  | .R1 | .L1 => false
  | .R2E => isQ2DegenEntry 14 (qL.map (· % 2)) (qR.map (· % 2))
  | .L2E => isQ2DegenEntry 14 (qR.map (· % 2)) (qL.map (· % 2))
  | .L2Z => isQ2DegenEntry 0 (qR.map (· % 2)) (qL.map (· % 2))

theorem not_isQ2DegenSeq_of_not_mod4 (ek : EntryKind) (qL qR : List Nat)
    (hmod : (qL.length + qR.length) % 4 ≠ 0) :
    isQ2DegenSeq ek qL qR = false := by
  cases ek with
  | R1 | L1 => rfl
  | R2E =>
      apply not_isQ2Degen_of_not_mod4
      simp only [List.length_map]; exact hmod
  | L2E =>
      apply not_isQ2Degen_of_not_mod4
      simp only [List.length_map]; omega
  | L2Z =>
      apply not_isQ2Degen_of_not_mod4
      simp only [List.length_map]; omega

theorem not_isQ2DegenSeq_of_all_even (ek : EntryKind) (qL qR : List Nat)
    (hL : ∀ x ∈ qL, x % 2 = 0) (hR : ∀ y ∈ qR, y % 2 = 0) :
    isQ2DegenSeq ek qL qR = false := by
  cases ek with
  | R1 | L1 => rfl
  | R2E => exact not_isQ2Degen_of_all_even 14 qL qR hR
  | L2E => exact not_isQ2Degen_of_all_even 14 qR qL hL
  | L2Z => exact not_isQ2Degen_of_all_even 0 qR qL hL

private theorem parOkSeq_cons_zero (qL qR : List Nat) (cu cv : Int) :
    parOkSeq (0 :: qL) (0 :: qR) (cu + 1) (cv + 1) = parOkSeq qL qR cu cv := by
  have hzL : allZeroList ((0 :: qL).take 1) = true := rfl
  have hzR : allZeroList ((0 :: qR).take 1) = true := rfl
  have h := parOkSeq_drop_zeros (du := 1) (dv := 1) (u := cu + 1) (v := cv + 1) hzL hzR
  simp only [List.drop_succ_cons, List.drop_zero] at h
  have h1 : (cu + 1) - ((1 : Nat) : Int) = cu := by omega
  have h2 : (cv + 1) - ((1 : Nat) : Int) = cv := by omega
  rw [h1, h2] at h
  exact h.symm

private theorem mirror_walk_zero {cu cv : Int} {qL qR : List Nat}
    (h : ∃ u_f v_f zL zR path,
      simWalk cv cu qR qL path = some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true) :
    ∃ u_f v_f zL zR path,
      simWalk cu cv qL qR path = some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true := by
  obtain ⟨uf, vf, zR, zL, p, hw, hzR, hzL⟩ := h
  refine ⟨vf, uf, zL, zR, p.map CMove.sym, ?_, hzL, hzR⟩
  rw [simWalk_sym, hw]

private theorem parOkSeq_sid_of_c0 {sid : Nat} {qL qR : List Nat}
    (hcL : (stateOfId sid).cL = 0) (hcR : (stateOfId sid).cR = 0)
    (h : parOkSeq qL qR (stateOfId sid).cu (stateOfId sid).cv = true) :
    parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
      ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true := by
  rw [hcL, hcR, parOkSeq_cons_zero]; exact h

/-- Unified Stage-3 soundness for `q_min = 3` across all 5 `EntryKind`s. -/
theorem twoCursor_q3_entry_sound (ek : EntryKind) {qL qR : List Nat}
    (hsum6 : 6 ≤ qL.length + qR.length)
    (hlen : ek.lenOk qL.length qR.length)
    (hqL : ValidQuotas 3 qL) (hqR : ValidQuotas 3 qR)
    (hpar : parOkSeq qL qR ek.cu ek.cv = true) :
    ∃ u_f v_f zL zR path,
      simWalk ek.cu ek.cv qL qR path = some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true := by
  cases ek with
  | R1 =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
      have hsol : SolvesState 1 qL qR :=
        q3_layer1_sound (by decide) (by omega) hlen hqL hqR
          (parOkSeq_sid_of_c0 (sid := 1) rfl rfl hpar)
      exact unshift_solvesState (sid := 1) rfl rfl hsol
  | L1 =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
      apply mirror_walk_zero
      rw [parOkSeq_sym] at hpar
      have hsol : SolvesState 1 qR qL :=
        q3_layer1_sound (by decide) (by omega) hlen hqR hqL
          (parOkSeq_sid_of_c0 (sid := 1) rfl rfl hpar)
      exact unshift_solvesState (sid := 1) rfl rfl hsol
  | R2E =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
      have hsol : SolvesState 14 qL qR :=
        q3_layer2_sound (by decide) (by omega) hlen hqL hqR
          (parOkSeq_sid_of_c0 (sid := 14) rfl rfl hpar)
      exact unshift_solvesState (sid := 14) rfl rfl hsol
  | L2E =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
      apply mirror_walk_zero
      rw [parOkSeq_sym] at hpar
      have hsol : SolvesState 14 qR qL :=
        q3_layer2_sound (by decide) (by omega) hlen hqR hqL
          (parOkSeq_sid_of_c0 (sid := 14) rfl rfl hpar)
      exact unshift_solvesState (sid := 14) rfl rfl hsol
  | L2Z =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
      apply mirror_walk_zero
      rw [parOkSeq_sym] at hpar
      have hsol : SolvesState 0 qR qL :=
        q3_layer2_sound (by decide) (by omega) hlen hqR hqL
          (parOkSeq_sid_of_c0 (sid := 0) rfl rfl hpar)
      exact unshift_solvesState (sid := 0) rfl rfl hsol

/-- Unified Stage-3 soundness for `q_min = 2` across all 5 `EntryKind`s. -/
theorem twoCursor_q2_entry_sound (ek : EntryKind) {qL qR : List Nat}
    (hsum6 : 6 ≤ qL.length + qR.length)
    (hlen : ek.lenOk qL.length qR.length)
    (hqL : ValidQuotas 2 qL) (hqR : ValidQuotas 2 qR)
    (hndeg : isQ2DegenSeq ek qL qR = false)
    (hpar : parOkSeq qL qR ek.cu ek.cv = true) :
    ∃ u_f v_f zL zR path,
      simWalk ek.cu ek.cv qL qR path = some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true := by
  cases ek with
  | R1 =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
      have hsol : SolvesState 1 qL qR :=
        q2_fast_sound (by decide) (by omega) hlen hqL hqR
          (parOkSeq_sid_of_c0 (sid := 1) rfl rfl hpar)
      exact unshift_solvesState (sid := 1) rfl rfl hsol
  | L1 =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
      apply mirror_walk_zero
      rw [parOkSeq_sym] at hpar
      have hsol : SolvesState 1 qR qL :=
        q2_fast_sound (by decide) (by omega) hlen hqR hqL
          (parOkSeq_sid_of_c0 (sid := 1) rfl rfl hpar)
      exact unshift_solvesState (sid := 1) rfl rfl hsol
  | R2E =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv, isQ2DegenSeq] at hlen hndeg hpar ⊢
      have hsol : SolvesState 14 qL qR :=
        q2_layer2_sound (by decide) (by omega) hlen hqL hqR hndeg
          (parOkSeq_sid_of_c0 (sid := 14) rfl rfl hpar)
      exact unshift_solvesState (sid := 14) rfl rfl hsol
  | L2E =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv, isQ2DegenSeq] at hlen hndeg hpar ⊢
      apply mirror_walk_zero
      rw [parOkSeq_sym] at hpar
      have hsol : SolvesState 14 qR qL :=
        q2_layer2_sound (by decide) (by omega) hlen hqR hqL hndeg
          (parOkSeq_sid_of_c0 (sid := 14) rfl rfl hpar)
      exact unshift_solvesState (sid := 14) rfl rfl hsol
  | L2Z =>
      dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv, isQ2DegenSeq] at hlen hndeg hpar ⊢
      apply mirror_walk_zero
      rw [parOkSeq_sym] at hpar
      have hsol : SolvesState 0 qR qL :=
        q2_layer2_sound (by decide) (by omega) hlen hqR hqL hndeg
          (parOkSeq_sid_of_c0 (sid := 0) rfl rfl hpar)
      exact unshift_solvesState (sid := 0) rfl rfl hsol

/-- Unified Stage-3 soundness for Corollary `T5` (`(1, 1)^t` prefix at `R1` or `L1` + `q_min = 2` tail). -/
theorem twoCursor_T5_entry_sound (ek : EntryKind) (t : Nat) {remL remR : List Nat}
    (hek : ek = .R1 ∨ ek = .L1)
    (hrem2L : 2 ≤ remL.length) (hrem2R : 2 ≤ remR.length)
    (hlen : ek.lenOk remL.length remR.length)
    (hqL : ValidQuotas 2 remL) (hqR : ValidQuotas 2 remR)
    (hpar : parOkSeq remL remR ek.cu ek.cv = true) :
    ∃ u_f v_f zL zR path,
      simWalk ek.cu ek.cv (List.replicate t 1 ++ remL) (List.replicate t 1 ++ remR) path =
        some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true := by
  rcases hek with rfl | rfl
  · dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
    have hsol : SolvesState 1 remL remR :=
      q2_fast_sound (by decide) hrem2L hlen hqL hqR
        (parOkSeq_sid_of_c0 (sid := 1) rfl rfl hpar)
    exact twoCursor_T5_prefix_sound t (unshift_solvesState (sid := 1) rfl rfl hsol)
  · dsimp [EntryKind.lenOk, EntryKind.cu, EntryKind.cv] at hlen hpar ⊢
    apply mirror_walk_zero
    rw [parOkSeq_sym] at hpar
    have hsol : SolvesState 1 remR remL :=
      q2_fast_sound (by decide) hrem2R hlen hqR hqL
        (parOkSeq_sid_of_c0 (sid := 1) rfl rfl hpar)
    exact twoCursor_T5_prefix_sound t (unshift_solvesState (sid := 1) rfl rfl hsol)

/-! ## 2. Index-Bijection Permutation Algebra (`ListPerm`) & List Indexing Helpers -/

/-- Exact index-bijection permutation predicate matching `RootedH3Tree.isoOfReindexA/B/BranchStars`. -/
def ListPerm {α : Type} (xs ys : List α) : Prop :=
  xs.length = ys.length ∧
  Nonempty { e : Equiv (Fin xs.length) (Fin ys.length) // ∀ i, ys[e.toFun i] = xs[i] }

theorem ListPerm.refl {α : Type} (xs : List α) : ListPerm xs xs :=
  ⟨rfl, ⟨⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl },
    fun _ => rfl⟩⟩⟩

theorem ListPerm.symm {α : Type} {xs ys : List α} (h : ListPerm xs ys) : ListPerm ys xs := by
  rcases h with ⟨hlen, ⟨⟨e, he⟩⟩⟩
  refine ⟨hlen.symm, ⟨⟨e.symm, fun j => ?_⟩⟩⟩
  simpa [Equiv.symm, e.right_inv] using (he (e.invFun j)).symm

theorem ListPerm.trans {α : Type} {xs ys zs : List α}
    (h1 : ListPerm xs ys) (h2 : ListPerm ys zs) : ListPerm xs zs := by
  rcases h1 with ⟨hl1, ⟨⟨e1, he1⟩⟩⟩
  rcases h2 with ⟨hl2, ⟨⟨e2, he2⟩⟩⟩
  exact ⟨hl1.trans hl2, ⟨⟨Equiv.trans e1 e2, fun i => (he2 (e1.toFun i)).trans (he1 i)⟩⟩⟩

theorem ListPerm.of_eq {α : Type} {xs ys : List α} (h : xs = ys) : ListPerm xs ys := by
  subst h; exact ListPerm.refl _

theorem ListPerm.length_eq {α : Type} {xs ys : List α} (h : ListPerm xs ys) :
    xs.length = ys.length := h.1

theorem ListPerm.mem_iff {α : Type} {xs ys : List α} (h : ListPerm xs ys) (x : α) :
    x ∈ xs ↔ x ∈ ys := by
  constructor
  · intro hx
    rcases h with ⟨_, ⟨⟨e, he⟩⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h1 := he ⟨i, hi⟩
    simp only [Fin.getElem_fin] at h1
    rw [← h1]
    exact List.getElem_mem _
  · intro hy
    rcases h.symm with ⟨_, ⟨⟨e, he⟩⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have h1 := he ⟨j, hj⟩
    simp only [Fin.getElem_fin] at h1
    rw [← h1]
    exact List.getElem_mem _

theorem ListPerm.cons {α : Type} (x : α) {xs ys : List α} (h : ListPerm xs ys) :
    ListPerm (x :: xs) (x :: ys) := by
  rcases h with ⟨hlen, ⟨⟨e, he⟩⟩⟩
  refine ⟨by simp [hlen], ?_⟩
  let toF : Fin (x :: xs).length → Fin (x :: ys).length := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨k + 1, hk⟩ =>
        let j := e.toFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  let invF : Fin (x :: ys).length → Fin (x :: xs).length := fun j =>
    match j with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨k + 1, hk⟩ =>
        let i := e.invFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  refine ⟨⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_ }, ?_⟩⟩
  · intro ⟨iv, hiv⟩
    cases iv with
    | zero => rfl
    | succ k =>
        apply Fin.ext; dsimp [toF, invF]
        exact congrArg (· + 1) (congrArg Fin.val (e.left_inv ⟨k, Nat.lt_of_succ_lt_succ hiv⟩))
  · intro ⟨jv, hjv⟩
    cases jv with
    | zero => rfl
    | succ k =>
        apply Fin.ext; dsimp [toF, invF]
        exact congrArg (· + 1) (congrArg Fin.val (e.right_inv ⟨k, Nat.lt_of_succ_lt_succ hjv⟩))
  · intro ⟨iv, hiv⟩
    cases iv with
    | zero => rfl
    | succ k => exact he ⟨k, Nat.lt_of_succ_lt_succ hiv⟩

theorem ListPerm.swap {α : Type} (a b : α) (xs : List α) :
    ListPerm (a :: b :: xs) (b :: a :: xs) := by
  let f : Fin (a :: b :: xs).length → Fin (b :: a :: xs).length := fun i =>
    if h0 : i.val = 0 then ⟨1, by simp⟩
    else if h1 : i.val = 1 then ⟨0, by simp⟩
    else ⟨i.val, i.isLt⟩
  let g : Fin (b :: a :: xs).length → Fin (a :: b :: xs).length := fun i =>
    if h0 : i.val = 0 then ⟨1, by simp⟩
    else if h1 : i.val = 1 then ⟨0, by simp⟩
    else ⟨i.val, i.isLt⟩
  refine ⟨rfl, ⟨⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }, ?_⟩⟩⟩
  · intro ⟨iv, hiv⟩; apply Fin.ext
    cases iv with
    | zero => rfl
    | succ k => cases k with | zero => rfl | succ k' => rfl
  · intro ⟨iv, hiv⟩; apply Fin.ext
    cases iv with
    | zero => rfl
    | succ k => cases k with | zero => rfl | succ k' => rfl
  · intro ⟨iv, hiv⟩
    cases iv with
    | zero => rfl
    | succ k => cases k with | zero => rfl | succ k' => rfl

theorem ListPerm.moveToFront_middle {α : Type} (pre : List α) (y : α) (suf : List α) :
    ListPerm (pre ++ y :: suf) (y :: (pre ++ suf)) := by
  induction pre with
  | nil => exact ListPerm.refl _
  | cons x pre' ih =>
      exact (ListPerm.cons x ih).trans (ListPerm.swap x y (pre' ++ suf))

theorem ListPerm.prepend {α : Type} (pre : List α) {b1 b2 : List α} (hb : ListPerm b1 b2) :
    ListPerm (pre ++ b1) (pre ++ b2) := by
  induction pre with
  | nil => exact hb
  | cons x pre' ih => exact ListPerm.cons x ih

theorem ListPerm.append_right {α : Type} {a1 a2 : List α} (b : List α) (ha : ListPerm a1 a2) :
    ListPerm (a1 ++ b) (a2 ++ b) := by
  induction b with
  | nil => simpa using ha
  | cons y b' ih =>
      exact (ListPerm.moveToFront_middle a1 y b').trans
        ((ListPerm.cons y ih).trans (ListPerm.moveToFront_middle a2 y b').symm)

theorem ListPerm.append {α : Type} {a1 a2 b1 b2 : List α}
    (ha : ListPerm a1 a2) (hb : ListPerm b1 b2) :
    ListPerm (a1 ++ b1) (a2 ++ b2) :=
  (ListPerm.append_right b1 ha).trans (ListPerm.prepend a2 hb)

theorem ListPerm.partition {α : Type} (p : α → Bool) :
    (xs : List α) → ListPerm xs (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => ListPerm.refl []
  | x :: xs => by
      have ih := ListPerm.partition p xs
      by_cases hp : p x = true
      · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, List.cons_append]
        exact ListPerm.cons x ih
      · have hpf : p x = false := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        exact (ListPerm.cons x ih).trans
          (ListPerm.moveToFront_middle (xs.filter p) x (xs.filter (fun y => !p y))).symm

theorem ListPerm.extract {α : Type} (p : α → Bool) :
    (xs : List α) → (∃ x ∈ xs, p x = true) →
    ∃ x rest, p x = true ∧ ListPerm xs (x :: rest)
  | [], ⟨_, hx, _⟩ => by cases hx
  | y :: ys, h => by
      by_cases hy : p y = true
      · exact ⟨y, ys, hy, ListPerm.refl _⟩
      · have hrest : ∃ x ∈ ys, p x = true := by
          rcases h with ⟨x, hx, hpx⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact absurd hpx hy
          · exact ⟨x, hmem, hpx⟩
        obtain ⟨x, rest, hpx, hp_ys⟩ := ListPerm.extract p ys hrest
        exact ⟨x, y :: rest, hpx,
          (ListPerm.cons y hp_ys).trans (ListPerm.swap y x rest)⟩

theorem ListPerm.move2Past {α : Type} (pre : List α) (a b : α) (suf : List α) :
    ListPerm (a :: b :: (pre ++ suf)) (pre ++ a :: b :: suf) := by
  induction pre with
  | nil => exact ListPerm.refl _
  | cons c pre' ih =>
      have h1 : ListPerm (a :: b :: c :: (pre' ++ suf)) (a :: c :: b :: (pre' ++ suf)) :=
        ListPerm.cons a (ListPerm.swap b c (pre' ++ suf))
      have h2 : ListPerm (a :: c :: b :: (pre' ++ suf)) (c :: a :: b :: (pre' ++ suf)) :=
        ListPerm.swap a c (b :: (pre' ++ suf))
      exact (h1.trans h2).trans (ListPerm.cons c ih)

def indexOfNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + indexOfNat x ys

theorem indexOfNat_getElem :
    {cs : List Nat} → cs.Nodup → (k : Nat) → (hk : k < cs.length) →
    indexOfNat (cs[k]'hk) cs = k
  | [], _, _, hk => by simp at hk
  | y :: ys, hn, 0, _ => by
      dsimp [indexOfNat]; simp
  | y :: ys, hn, k + 1, hk => by
      rw [List.nodup_cons] at hn
      have hk' : k < ys.length := Nat.lt_of_succ_lt_succ hk
      have hmem : ys[k]'hk' ∈ ys := List.getElem_mem hk'
      have hne : ys[k]'hk' ≠ y := fun he => hn.1 (he ▸ hmem)
      have hbf : (ys[k]'hk' == y) = false := beq_eq_false_iff_ne.mpr hne
      dsimp [indexOfNat]
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [indexOfNat_getElem hn.2 k hk']
      omega

theorem filter_range_consec_adj :
    (lo len x : Nat) → (p : Nat → Bool) →
    lo ≤ x → x + 1 < lo + len →
    p x = true → p (x + 1) = true →
    ∃ (k0 : Nat),
      k0 + 1 < ((List.range' lo len).filter p).length ∧
      ((List.range' lo len).filter p).getD k0 0 = x ∧
      ((List.range' lo len).filter p).getD (k0 + 1) 0 = x + 1
  | _, 0, _, _, _, hlt, _, _ => by omega
  | _, 1, _, _, _, hlt, _, _ => by omega
  | lo, r + 2, x, p, hlo, hlt, hpx, hpx1 => by
      by_cases heq : lo = x
      · subst heq
        change ∃ (k0 : Nat),
          k0 + 1 < ((lo :: (lo + 1) :: List.range' (lo + 2) r).filter p).length ∧
          ((lo :: (lo + 1) :: List.range' (lo + 2) r).filter p).getD k0 0 = lo ∧
          ((lo :: (lo + 1) :: List.range' (lo + 2) r).filter p).getD (k0 + 1) 0 = lo + 1
        simp only [List.filter_cons, hpx, hpx1, ↓reduceIte]
        exact ⟨0, by simp, rfl, rfl⟩
      · have hlo' : lo + 1 ≤ x := by omega
        have hlt' : x + 1 < (lo + 1) + (r + 1) := by omega
        obtain ⟨k0, hk1, he0, he1⟩ :=
          filter_range_consec_adj (lo + 1) (r + 1) x p hlo' hlt' hpx hpx1
        change ∃ (k : Nat),
          k + 1 < ((lo :: List.range' (lo + 1) (r + 1)).filter p).length ∧
          ((lo :: List.range' (lo + 1) (r + 1)).filter p).getD k 0 = x ∧
          ((lo :: List.range' (lo + 1) (r + 1)).filter p).getD (k + 1) 0 = x + 1
        by_cases hplo : p lo = true
        · simp only [List.filter_cons, hplo, ↓reduceIte]
          exact ⟨k0 + 1, by simp; omega, he0, he1⟩
        · have hpf : p lo = false := Bool.eq_false_iff.mpr hplo
          simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨k0, hk1, he0, he1⟩

/-! ## 3. Stage-2 Zero-Gap Skeleton (`Stage2Admissible`, `oddTail`, `G1–G7`, `stage2_zero_gap_sound`) -/

/-- Exact syntactic Stage-2 admissibility predicate on the list of deep-arm degrees `ds = [d_1, ..., d_D]`. -/
def Stage2Admissible (ds : List Nat) : Prop :=
  3 ≤ ds.length ∧
  (∀ d ∈ ds, 1 ≤ d) ∧
  (ds.length % 2 = 1 ∨
   ((∃ e ∈ ds, e % 2 = 0) ∧ 2 ≤ (ds.filter (· % 2 == 1)).length ∧ (∃ o ∈ ds, o % 2 = 1 ∧ 3 ≤ o)) ∨
   (6 ≤ ds.length ∧ 5 ≤ (ds.filter (· % 2 == 0)).length) ∨
   (6 ≤ ds.length ∧ 3 ≤ (ds.filter (· % 2 == 0)).length ∧ 2 ≤ (ds.filter (· % 2 == 1)).length) ∨
   (ds.length = 4 ∧ (∀ d ∈ ds, d % 2 = 0) ∧ (∃ e ∈ ds, 4 ≤ e)) ∨
   (ds.length = 4 ∧ (ds.filter (· % 2 == 0)).length = 3 ∧ (ds.filter (· % 2 == 1)).length = 1 ∧
     (∃ e ∈ ds, e % 2 = 0 ∧ 4 ≤ e)) ∨
   (ds.length = 8 ∧ (∀ d ∈ ds, d % 2 = 1) ∧ 4 ≤ (ds.filter (fun d => decide (3 ≤ d))).length))

/-- Witness that arm `(isLeft, idx)` receives a contiguous `ConsecPat` sub-walk inside `path`
    starting from `(u0, v0)` on `(qL0, qR0)`. -/
def HasArmConsec (u0 v0 : Int) (qL0 qR0 : List Nat) (path : List CMove)
    (isLeft : Bool) (idx : Nat) : Prop :=
  ∃ (pre suf : List CMove) (pat : ConsecPat) (u1 v1 : Int) (qL1 qR1 : List Nat),
    path = pre ++ pat.moves ++ suf ∧
    pat.isLeft = isLeft ∧
    simWalk u0 v0 qL0 qR0 pre = some (u1, v1, qL1, qR1) ∧
    (if isLeft then 0 ≤ u1 ∧ u1.toNat = idx else 0 ≤ v1 ∧ v1.toNat = idx)

private theorem hdec_middle : ∀ (pre0 suf0 : List Nat) (x : Nat),
    decAt (pre0 ++ (x + 1) :: suf0) pre0.length = some (pre0 ++ x :: suf0) := by
  intro pre0 suf0 x
  induction pre0 with
  | nil => simp [decAt]
  | cons a as ih => dsimp [decAt]; rw [ih]

private theorem simWalk_repUD_at (pre suf qR : List Nat) (v : Int) (r k : Nat) (rest : List CMove) :
    simWalk (pre.length : Int) v (pre ++ (r + 2 * k) :: suf) qR (repPair .U .D k ++ rest) =
    simWalk (pre.length : Int) v (pre ++ r :: suf) qR rest := by
  induction k with
  | zero => simp [repPair]
  | succ k' ih =>
      have hu : (0 : Int) ≤ (pre.length : Int) := by omega
      have htn : (pre.length : Int).toNat = pre.length := by omega
      have hr2 : r + 2 * (k' + 1) = (r + 2 * k' + 1) + 1 := by omega
      have hr1 : r + 2 * k' + 1 = (r + 2 * k') + 1 := by omega
      dsimp [repPair]
      simp only [simWalk, simStep, ite_true_tc2 hu, htn]
      rw [hr2, hdec_middle pre suf (r + 2 * k' + 1)]
      dsimp only
      rw [ite_true_tc2 hu, htn, hr1, hdec_middle pre suf (r + 2 * k')]
      dsimp only
      have hv_cancel : (v + 1) - 1 = v := by omega
      rw [hv_cancel]
      exact ih

private theorem simWalk_repRL_at (u : Int) (qL pre suf : List Nat) (r k : Nat) (rest : List CMove) :
    simWalk u (pre.length : Int) qL (pre ++ (r + 2 * k) :: suf) (repPair .R .L k ++ rest) =
    simWalk u (pre.length : Int) qL (pre ++ r :: suf) rest := by
  induction k with
  | zero => simp [repPair]
  | succ k' ih =>
      have hv : (0 : Int) ≤ (pre.length : Int) := by omega
      have htn : (pre.length : Int).toNat = pre.length := by omega
      have hr2 : r + 2 * (k' + 1) = (r + 2 * k' + 1) + 1 := by omega
      have hr1 : r + 2 * k' + 1 = (r + 2 * k') + 1 := by omega
      dsimp [repPair]
      simp only [simWalk, simStep, ite_true_tc2 hv, htn]
      rw [hr2, hdec_middle pre suf (r + 2 * k' + 1)]
      dsimp only
      rw [ite_true_tc2 hv, htn, hr1, hdec_middle pre suf (r + 2 * k')]
      dsimp only
      have hu_cancel : (u + 1) - 1 = u := by omega
      rw [hu_cancel]
      exact ih

private theorem repPair_snoc (a b : CMove) :
    (k : Nat) → repPair a b (k + 1) = repPair a b k ++ [a, b]
  | 0 => rfl
  | k + 1 => by
      change a :: b :: repPair a b (k + 1) = a :: b :: (repPair a b k ++ [a, b])
      rw [repPair_snoc a b k]

private theorem consec_of_repUD_U {u0 v0 v : Int} {qL0 qR0 pre suf qR : List Nat}
    {p_before rest : List CMove} {r k : Nat}
    (hpre : simWalk u0 v0 qL0 qR0 p_before = some ((pre.length : Int), v, pre ++ (r + 2 * k) :: suf, qR))
    (hk : 1 ≤ k) :
    HasArmConsec u0 v0 qL0 qR0 (p_before ++ repPair .U .D k ++ (.U :: rest)) true pre.length := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hpath : p_before ++ repPair .U .D (k' + 1) ++ (.U :: rest) =
      (p_before ++ repPair .U .D k') ++ ConsecPat.UDU.moves ++ rest := by
    rw [repPair_snoc]; simp [ConsecPat.moves, List.append_assoc]
  refine ⟨p_before ++ repPair .U .D k', rest, .UDU, (pre.length : Int), v,
          pre ++ (r + 2) :: suf, qR, hpath, rfl, ?_, ⟨by omega, by omega⟩⟩
  rw [simWalk_append, hpre]; dsimp only
  have hr_eq : r + 2 * (k' + 1) = (r + 2) + 2 * k' := by omega
  rw [hr_eq]
  have h1 := simWalk_repUD_at pre suf qR v (r + 2) k' []
  simp only [List.append_nil] at h1
  rw [h1]; rfl

private theorem consec_of_repUD_D {u0 v0 v : Int} {qL0 qR0 pre suf qR : List Nat}
    {p_before rest : List CMove} {r k : Nat}
    (hpre : simWalk u0 v0 qL0 qR0 p_before = some ((pre.length : Int), v, pre ++ (r + 2 * k) :: suf, qR))
    (hk : 1 ≤ k) :
    HasArmConsec u0 v0 qL0 qR0 (p_before ++ repPair .U .D k ++ (.D :: rest)) true pre.length := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hpath : p_before ++ repPair .U .D (k' + 1) ++ (.D :: rest) =
      (p_before ++ repPair .U .D k' ++ [.U]) ++ ConsecPat.DD.moves ++ rest := by
    rw [repPair_snoc]; simp [ConsecPat.moves, List.append_assoc]
  refine ⟨p_before ++ repPair .U .D k' ++ [.U], rest, .DD, (pre.length : Int), v + 1,
          pre ++ (r + 1) :: suf, qR, hpath, rfl, ?_, ⟨by omega, by omega⟩⟩
  rw [List.append_assoc, simWalk_append, hpre]; dsimp only
  have hr_eq : r + 2 * (k' + 1) = (r + 2) + 2 * k' := by omega
  rw [hr_eq, simWalk_repUD_at pre suf qR v (r + 2) k' [.U]]
  have hu : (0 : Int) ≤ (pre.length : Int) := by omega
  have htn : (pre.length : Int).toNat = pre.length := by omega
  simp only [simWalk, simStep, ite_true_tc2 hu, htn]
  have hr1 : r + 2 = (r + 1) + 1 := by omega
  rw [hr1, hdec_middle pre suf (r + 1)]

private theorem consec_of_repRL_R {u0 v0 u : Int} {qL0 qR0 qL pre suf : List Nat}
    {p_before rest : List CMove} {r k : Nat}
    (hpre : simWalk u0 v0 qL0 qR0 p_before = some (u, (pre.length : Int), qL, pre ++ (r + 2 * k) :: suf))
    (hk : 1 ≤ k) :
    HasArmConsec u0 v0 qL0 qR0 (p_before ++ repPair .R .L k ++ (.R :: rest)) false pre.length := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hpath : p_before ++ repPair .R .L (k' + 1) ++ (.R :: rest) =
      (p_before ++ repPair .R .L k') ++ ConsecPat.RLR.moves ++ rest := by
    rw [repPair_snoc]; simp [ConsecPat.moves, List.append_assoc]
  refine ⟨p_before ++ repPair .R .L k', rest, .RLR, u, (pre.length : Int),
          qL, pre ++ (r + 2) :: suf, hpath, rfl, ?_, ⟨by omega, by omega⟩⟩
  rw [simWalk_append, hpre]; dsimp only
  have hr_eq : r + 2 * (k' + 1) = (r + 2) + 2 * k' := by omega
  rw [hr_eq]
  have h1 := simWalk_repRL_at u qL pre suf (r + 2) k' []
  simp only [List.append_nil] at h1
  rw [h1]; rfl

private theorem consec_of_repRL_L {u0 v0 u : Int} {qL0 qR0 qL pre suf : List Nat}
    {p_before rest : List CMove} {r k : Nat}
    (hpre : simWalk u0 v0 qL0 qR0 p_before = some (u, (pre.length : Int), qL, pre ++ (r + 2 * k) :: suf))
    (hk : 1 ≤ k) :
    HasArmConsec u0 v0 qL0 qR0 (p_before ++ repPair .R .L k ++ (.L :: rest)) false pre.length := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hpath : p_before ++ repPair .R .L (k' + 1) ++ (.L :: rest) =
      (p_before ++ repPair .R .L k' ++ [.R]) ++ ConsecPat.LL.moves ++ rest := by
    rw [repPair_snoc]; simp [ConsecPat.moves, List.append_assoc]
  refine ⟨p_before ++ repPair .R .L k' ++ [.R], rest, .LL, u + 1, (pre.length : Int),
          qL, pre ++ (r + 1) :: suf, hpath, rfl, ?_, ⟨by omega, by omega⟩⟩
  rw [List.append_assoc, simWalk_append, hpre]; dsimp only
  have hr_eq : r + 2 * (k' + 1) = (r + 2) + 2 * k' := by omega
  rw [hr_eq, simWalk_repRL_at u qL pre suf (r + 2) k' [.R]]
  have hv : (0 : Int) ≤ (pre.length : Int) := by omega
  have htn : (pre.length : Int).toNat = pre.length := by omega
  simp only [simWalk, simStep, ite_true_tc2 hv, htn]
  have hr1 : r + 2 = (r + 1) + 1 := by omega
  rw [hr1, hdec_middle pre suf (r + 1)]

private theorem simWalk_repUD_0 (suf qR : List Nat) (v : Int) (r k : Nat) (rest : List CMove) :
    simWalk 0 v ((r + 2 * k) :: suf) qR (repPair .U .D k ++ rest) =
    simWalk 0 v (r :: suf) qR rest := simWalk_repUD_at [] suf qR v r k rest

private theorem simWalk_repUD_1 (a0 : Nat) (suf qR : List Nat) (v : Int) (r k : Nat) (rest : List CMove) :
    simWalk 1 v (a0 :: (r + 2 * k) :: suf) qR (repPair .U .D k ++ rest) =
    simWalk 1 v (a0 :: r :: suf) qR rest := simWalk_repUD_at [a0] suf qR v r k rest

private theorem simWalk_repUD_2 (a0 a1 : Nat) (suf qR : List Nat) (v : Int) (r k : Nat) (rest : List CMove) :
    simWalk 2 v (a0 :: a1 :: (r + 2 * k) :: suf) qR (repPair .U .D k ++ rest) =
    simWalk 2 v (a0 :: a1 :: r :: suf) qR rest := simWalk_repUD_at [a0, a1] suf qR v r k rest

private theorem simWalk_repRL_0 (u : Int) (qL suf : List Nat) (r k : Nat) (rest : List CMove) :
    simWalk u 0 qL ((r + 2 * k) :: suf) (repPair .R .L k ++ rest) =
    simWalk u 0 qL (r :: suf) rest := simWalk_repRL_at u qL [] suf r k rest

private theorem simWalk_repRL_1 (u : Int) (qL : List Nat) (b0 : Nat) (suf : List Nat) (r k : Nat) (rest : List CMove) :
    simWalk u 1 qL (b0 :: (r + 2 * k) :: suf) (repPair .R .L k ++ rest) =
    simWalk u 1 qL (b0 :: r :: suf) rest := simWalk_repRL_at u qL [b0] suf r k rest

private theorem simWalk_repRL_2 (u : Int) (qL : List Nat) (b0 b1 : Nat) (suf : List Nat) (r k : Nat) (rest : List CMove) :
    simWalk u 2 qL (b0 :: b1 :: (r + 2 * k) :: suf) (repPair .R .L k ++ rest) =
    simWalk u 2 qL (b0 :: b1 :: r :: suf) rest := simWalk_repRL_at u qL [b0, b1] suf r k rest

private theorem simWalk_repRL_3 (u : Int) (qL : List Nat) (b0 b1 b2 : Nat) (suf : List Nat) (r k : Nat) (rest : List CMove) :
    simWalk u 3 qL (b0 :: b1 :: b2 :: (r + 2 * k) :: suf) (repPair .R .L k ++ rest) =
    simWalk u 3 qL (b0 :: b1 :: b2 :: r :: suf) rest := simWalk_repRL_at u qL [b0, b1, b2] suf r k rest

private theorem simWalk_repRL_4 (u : Int) (qL : List Nat) (b0 b1 b2 b3 : Nat) (suf : List Nat) (r k : Nat) (rest : List CMove) :
    simWalk u 4 qL (b0 :: b1 :: b2 :: b3 :: (r + 2 * k) :: suf) (repPair .R .L k ++ rest) =
    simWalk u 4 qL (b0 :: b1 :: b2 :: b3 :: r :: suf) rest := simWalk_repRL_at u qL [b0, b1, b2, b3] suf r k rest

private theorem HasArmConsec.extend_suffix {u0 v0 : Int} {qL0 qR0 : List Nat}
    {p1 p2 : List CMove} {isLeft : Bool} {idx : Nat}
    (h : HasArmConsec u0 v0 qL0 qR0 p1 isLeft idx) :
    HasArmConsec u0 v0 qL0 qR0 (p1 ++ p2) isLeft idx := by
  rcases h with ⟨pre, suf, pat, u1, v1, qL1, qR1, hp, his, hw, hidx⟩
  refine ⟨pre, suf ++ p2, pat, u1, v1, qL1, qR1, ?_, his, hw, hidx⟩
  rw [hp]; simp [List.append_assoc]

private theorem HasArmConsec.lift_tail {u0 v0 u_tail v_tail : Int}
    {preL qL' preR qR' : List Nat} {p1 p2 : List CMove} {isLeft : Bool} {idx : Nat}
    (hp1 : simWalk u0 v0 (preL ++ qL') (preR ++ qR') p1 =
      some (u_tail + (preL.length : Int), v_tail + (preR.length : Int),
            List.replicate preL.length 0 ++ qL', List.replicate preR.length 0 ++ qR'))
    (h2 : HasArmConsec u_tail v_tail qL' qR' p2 isLeft idx) :
    HasArmConsec u0 v0 (preL ++ qL') (preR ++ qR') (p1 ++ p2) isLeft
      (if isLeft then preL.length + idx else preR.length + idx) := by
  rcases h2 with ⟨pre2, suf2, pat, u1, v1, qL1, qR1, hp2, his, hw2, hidx⟩
  refine ⟨p1 ++ pre2, suf2, pat, u1 + (preL.length : Int), v1 + (preR.length : Int),
          List.replicate preL.length 0 ++ qL1, List.replicate preR.length 0 ++ qR1,
          by rw [hp2]; simp [List.append_assoc], his, ?_, ?_⟩
  · rw [simWalk_append, hp1]; dsimp only
    rw [simWalk_prepend_zeros preL.length preR.length pre2 u_tail v_tail qL' qR', hw2]
  · cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hidx ⊢
      exact ⟨by omega, by omega⟩
    · simp only [↓reduceIte] at hidx ⊢
      exact ⟨by omega, by omega⟩

/-- Complete Stage-2 walk bundle for `(brL, brR)`. -/
structure Stage2Result (branches : List BranchA) where
  brL : List BranchA
  brR : List BranchA
  v_start : Int
  u_f : Int
  v_f : Int
  ek : EntryKind
  zL : List Nat
  zR : List Nat
  path : List CMove
  perm : ListPerm branches (brL ++ brR)
  shape : (brR.length = brL.length + 1 ∧ v_start = 0) ∨
          (brR.length = brL.length + 2 ∧ v_start = 1)
  walk_ok : simWalk (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path =
            some (u_f, v_f, zL, zR)
  zL_zero : allZeroList zL = true
  zR_zero : allZeroList zR = true
  cu_eq : u_f - (brL.length : Int) = ek.cu
  cv_eq : v_f - (brR.length : Int) = ek.cv
  consecL : ∀ (i : Nat) (hi : i < brL.length), 3 ≤ (brL[i]'hi).stars.length →
    HasArmConsec (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path true i
  consecR : ∀ (j : Nat) (hj : j < brR.length), 3 ≤ (brR[j]'hj).stars.length →
    HasArmConsec (-1) v_start (brL.map (·.stars.length)) (brR.map (·.stars.length)) path false j

/-- Reusable 4-even `(-1, 0) -> (-1, 0)` inductive step (`([e2, e3], [e1, e4])`). -/
private theorem peel4Evens_sound {src : List BranchA}
    (e1 e2 e3 e4 : BranchA) {tail : List BranchA}
    (he1 : 2 ≤ e1.stars.length ∧ e1.stars.length % 2 = 0)
    (he2 : 2 ≤ e2.stars.length ∧ e2.stars.length % 2 = 0)
    (he3 : 2 ≤ e3.stars.length ∧ e3.stars.length % 2 = 0)
    (he4 : 2 ≤ e4.stars.length ∧ e4.stars.length % 2 = 0)
    (sub : Stage2Result tail) (hvs0 : sub.v_start = 0)
    (hperm0 : ListPerm src ([e1, e2, e3, e4] ++ tail)) :
    ∃ res : Stage2Result src, res.v_start = 0 := by
  rcases sub.shape with ⟨hshapeR, _⟩ | ⟨_, hbad⟩
  · let k1 := (e1.stars.length - 2) / 2
    let k2 := (e2.stars.length - 2) / 2
    let k3 := (e3.stars.length - 2) / 2
    let k4 := (e4.stars.length - 2) / 2
    have hd1 : e1.stars.length = 2 + 2 * k1 := by dsimp [k1]; omega
    have hd2 : e2.stars.length = 2 + 2 * k2 := by dsimp [k2]; omega
    have hd3 : e3.stars.length = 2 + 2 * k3 := by dsimp [k3]; omega
    have hd4 : e4.stars.length = 2 + 2 * k4 := by dsimp [k4]; omega
    let qL' := sub.brL.map (·.stars.length)
    let qR' := sub.brR.map (·.stars.length)
    let pA := [.R] ++ repPair .U .D (k2 + 1)
    let pB := repPair .R .L k1 ++ [.R]
    let pC := [.U] ++ repPair .R .L (k4 + 1)
    let pD := repPair .U .D k3 ++ [.U]
    let p4 := ((pA ++ pB) ++ pC) ++ pD
    have hw1 : simWalk (-1) 0 (e2.stars.length :: e3.stars.length :: qL')
        (e1.stars.length :: e4.stars.length :: qR') [.R] =
        some (0, 0, (0 + 2 * (k2 + 1)) :: e3.stars.length :: qL',
                    (1 + 2 * k1) :: e4.stars.length :: qR') := by
      rw [hd1, hd2]
      have h1 : 2 + 2 * k1 = (1 + 2 * k1) + 1 := by omega
      have h2 : 2 + 2 * k2 = 0 + 2 * (k2 + 1) := by omega
      rw [h1, h2]; rfl
    have hwA : simWalk (-1) 0 (e2.stars.length :: e3.stars.length :: qL')
        (e1.stars.length :: e4.stars.length :: qR') pA =
        some (0, 0, 0 :: e3.stars.length :: qL', (1 + 2 * k1) :: e4.stars.length :: qR') := by
      change simWalk (-1) 0 _ _ ([.R] ++ repPair .U .D (k2 + 1)) = _
      rw [simWalk_append, hw1]; dsimp only
      have h := simWalk_repUD_0 (e3.stars.length :: qL') ((1 + 2 * k1) :: e4.stars.length :: qR') 0 0 (k2 + 1) []
      simp only [List.append_nil] at h
      rw [h]; rfl
    have hwAB : simWalk (-1) 0 (e2.stars.length :: e3.stars.length :: qL')
        (e1.stars.length :: e4.stars.length :: qR') (pA ++ pB) =
        some (1, 0, 0 :: e3.stars.length :: qL', 0 :: e4.stars.length :: qR') := by
      rw [simWalk_append, hwA]; dsimp only
      rw [simWalk_repRL_0]; rfl
    have hwAB_U : simWalk (-1) 0 (e2.stars.length :: e3.stars.length :: qL')
        (e1.stars.length :: e4.stars.length :: qR') ((pA ++ pB) ++ [.U]) =
        some (1, 1, 0 :: (1 + 2 * k3) :: qL', 0 :: (0 + 2 * (k4 + 1)) :: qR') := by
      rw [simWalk_append, hwAB]; dsimp only; rw [hd3, hd4]
      have h3 : 2 + 2 * k3 = (1 + 2 * k3) + 1 := by omega
      have h4 : 2 + 2 * k4 = 0 + 2 * (k4 + 1) := by omega
      rw [h3, h4]; rfl
    have hwABC : simWalk (-1) 0 (e2.stars.length :: e3.stars.length :: qL')
        (e1.stars.length :: e4.stars.length :: qR') ((pA ++ pB) ++ pC) =
        some (1, 1, 0 :: (1 + 2 * k3) :: qL', 0 :: 0 :: qR') := by
      have hass : (pA ++ pB) ++ pC = ((pA ++ pB) ++ [.U]) ++ repPair .R .L (k4 + 1) := by
        simp [pC, List.append_assoc]
      rw [hass, simWalk_append, hwAB_U]; dsimp only
      have h := simWalk_repRL_1 1 (0 :: (1 + 2 * k3) :: qL') 0 qR' 0 (k4 + 1) []
      simp only [List.append_nil] at h
      rw [h]; rfl
    have hp4 : simWalk (-1) 0 ([e2.stars.length, e3.stars.length] ++ qL')
        ([e1.stars.length, e4.stars.length] ++ qR') p4 =
        some ((-1 : Int) + 2, (0 : Int) + 2, [0, 0] ++ qL', [0, 0] ++ qR') := by
      simp only [List.cons_append, List.nil_append]
      dsimp [p4]; rw [simWalk_append, hwABC]; dsimp only
      rw [simWalk_repUD_1]; rfl
    have hw_sub := sub.walk_ok; rw [hvs0] at hw_sub
    have hwalk_all :
        simWalk (-1) 0 ((e2 :: e3 :: sub.brL).map (·.stars.length))
          ((e1 :: e4 :: sub.brR).map (·.stars.length)) (p4 ++ sub.path) =
        some (sub.u_f + 2, sub.v_f + 2, 0 :: 0 :: sub.zL, 0 :: 0 :: sub.zR) := by
      change simWalk (-1) 0 ([e2.stars.length, e3.stars.length] ++ qL')
        ([e1.stars.length, e4.stars.length] ++ qR') (p4 ++ sub.path) = _
      rw [simWalk_append, hp4]; dsimp only
      have hpre := simWalk_prepend_zeros 2 2 sub.path (-1) 0 qL' qR'
      simp only [List.replicate, List.cons_append, List.nil_append] at hpre
      rw [hw_sub] at hpre; exact hpre
    have hperm_all : ListPerm src ((e2 :: e3 :: sub.brL) ++ (e1 :: e4 :: sub.brR)) := by
      have h1 : ListPerm ([e1, e2, e3, e4] ++ tail) ([e2, e3, e1, e4] ++ (sub.brL ++ sub.brR)) := by
        refine ListPerm.append ?_ sub.perm
        exact (ListPerm.swap e1 e2 [e3, e4]).trans
          (ListPerm.cons e2 (ListPerm.swap e1 e3 [e4]))
      have h2 : ListPerm ([e2, e3, e1, e4] ++ (sub.brL ++ sub.brR))
          ((e2 :: e3 :: sub.brL) ++ (e1 :: e4 :: sub.brR)) :=
        ListPerm.cons e2 (ListPerm.cons e3 (ListPerm.move2Past sub.brL e1 e4 sub.brR))
      exact (hperm0.trans h1).trans h2
    refine ⟨{
      brL := e2 :: e3 :: sub.brL
      brR := e1 :: e4 :: sub.brR
      v_start := 0
      u_f := sub.u_f + 2
      v_f := sub.v_f + 2
      ek := sub.ek
      zL := 0 :: 0 :: sub.zL
      zR := 0 :: 0 :: sub.zR
      path := p4 ++ sub.path
      perm := hperm_all
      shape := Or.inl ⟨by simp [hshapeR], rfl⟩
      walk_ok := hwalk_all
      zL_zero := by simp [allZeroList, sub.zL_zero]
      zR_zero := by simp [allZeroList, sub.zR_zero]
      cu_eq := by have := sub.cu_eq; simp; omega
      cv_eq := by have := sub.cv_eq; simp; omega
      consecL := fun i hi hge3 => by
        cases i with
        | zero =>
            have hk2 : 1 ≤ k2 := by change 3 ≤ e2.stars.length at hge3; dsimp [k2]; omega
            obtain ⟨k2', hk2'⟩ : ∃ k2', k2 + 1 = (k2' + 1) + 1 := ⟨k2 - 1, by omega⟩
            have hsp : repPair .U .D (k2 + 1) = repPair .U .D (k2' + 1) ++ (.U :: [.D]) := by
              rw [hk2', repPair_snoc (k := k2' + 1)]
            have hp_eq : p4 ++ sub.path =
                (([.R] ++ repPair .U .D (k2' + 1) ++ (.U :: [.D])) ++ (pB ++ pC ++ pD ++ sub.path)) := by
              dsimp [p4, pA]; rw [hsp]; simp [List.append_assoc]
            rw [hp_eq]
            apply HasArmConsec.extend_suffix
            have hw1' : simWalk (-1) 0 ((e2 :: e3 :: sub.brL).map (·.stars.length))
                ((e1 :: e4 :: sub.brR).map (·.stars.length)) [.R] =
                some ((([] : List Nat).length : Int), 0,
                      [] ++ (2 + 2 * (k2' + 1)) :: e3.stars.length :: qL',
                      (1 + 2 * k1) :: e4.stars.length :: qR') := by
              have heq : 0 + 2 * (k2 + 1) = 2 + 2 * (k2' + 1) := by omega
              rw [← heq]; exact hw1
            exact consec_of_repUD_U hw1' (by omega)
        | succ i1 =>
            cases i1 with
            | zero =>
                have hk3 : 1 ≤ k3 := by change 3 ≤ e3.stars.length at hge3; dsimp [k3]; omega
                apply HasArmConsec.extend_suffix
                have hmid : simWalk (-1) 0 ((e2 :: e3 :: sub.brL).map (·.stars.length))
                    ((e1 :: e4 :: sub.brR).map (·.stars.length)) ((pA ++ pB) ++ pC) =
                    some ((([0] : List Nat).length : Int), 1,
                          [0] ++ (1 + 2 * k3) :: qL', 0 :: 0 :: qR') := hwABC
                simpa [p4, pD, List.append_assoc] using consec_of_repUD_U hmid hk3
            | succ i' =>
                have hi' : i' < sub.brL.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
                have hc := sub.consecL i' hi' hge3; rw [hvs0] at hc
                have hlt := HasArmConsec.lift_tail
                  (preL := [e2.stars.length, e3.stars.length])
                  (preR := [e1.stars.length, e4.stars.length]) hp4 hc
                have hidx : 2 + i' = i' + 1 + 1 := by omega
                simpa [hidx] using hlt
      consecR := fun j hj hge3 => by
        cases j with
        | zero =>
            have hk1 : 1 ≤ k1 := by change 3 ≤ e1.stars.length at hge3; dsimp [k1]; omega
            apply HasArmConsec.extend_suffix; apply HasArmConsec.extend_suffix; apply HasArmConsec.extend_suffix
            have hmid : simWalk (-1) 0 ((e2 :: e3 :: sub.brL).map (·.stars.length))
                ((e1 :: e4 :: sub.brR).map (·.stars.length)) pA =
                some (0, (([] : List Nat).length : Int),
                      0 :: e3.stars.length :: qL',
                      [] ++ (1 + 2 * k1) :: e4.stars.length :: qR') := hwA
            simpa [p4, pB, List.append_assoc] using consec_of_repRL_R hmid hk1
        | succ j1 =>
            cases j1 with
            | zero =>
                have hk4 : 1 ≤ k4 := by change 3 ≤ e4.stars.length at hge3; dsimp [k4]; omega
                obtain ⟨k4', hk4'⟩ : ∃ k4', k4 + 1 = (k4' + 1) + 1 := ⟨k4 - 1, by omega⟩
                have hsp : repPair .R .L (k4 + 1) = repPair .R .L (k4' + 1) ++ (.R :: [.L]) := by
                  rw [hk4', repPair_snoc (k := k4' + 1)]
                have hp_eq : p4 ++ sub.path =
                    ((((pA ++ pB) ++ [.U]) ++ repPair .R .L (k4' + 1) ++ (.R :: [.L])) ++ (pD ++ sub.path)) := by
                  dsimp [p4, pC]; rw [hsp]; simp [List.append_assoc]
                rw [hp_eq]
                apply HasArmConsec.extend_suffix
                have hmid : simWalk (-1) 0 ((e2 :: e3 :: sub.brL).map (·.stars.length))
                    ((e1 :: e4 :: sub.brR).map (·.stars.length)) ((pA ++ pB) ++ [.U]) =
                    some (1, (([0] : List Nat).length : Int),
                          0 :: (1 + 2 * k3) :: qL',
                          [0] ++ (2 + 2 * (k4' + 1)) :: qR') := by
                  have heq : 0 + 2 * (k4 + 1) = 2 + 2 * (k4' + 1) := by omega
                  rw [← heq]; exact hwAB_U
                exact consec_of_repRL_R hmid (by omega)
            | succ j' =>
                have hj' : j' < sub.brR.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
                have hc := sub.consecR j' hj' hge3; rw [hvs0] at hc
                have hlt := HasArmConsec.lift_tail
                  (preL := [e2.stars.length, e3.stars.length])
                  (preR := [e1.stars.length, e4.stars.length]) hp4 hc
                have hidx : 2 + j' = j' + 1 + 1 := by omega
                simpa [hidx] using hlt
    }, rfl⟩
  · omega

/-- Compositional `oddTail` recursion from `(-1, 0)` on `(odds, evens)` of odd total length `≥ 1`. -/
private theorem oddTail_sound (n : Nat) :
    ∀ (odds evens : List BranchA),
      odds.length + evens.length ≤ n →
      1 ≤ odds.length + evens.length →
      (odds.length + evens.length) % 2 = 1 →
      (∀ B ∈ odds, 1 ≤ B.stars.length ∧ B.stars.length % 2 = 1) →
      (∀ B ∈ evens, 2 ≤ B.stars.length ∧ B.stars.length % 2 = 0) →
      ∃ res : Stage2Result (odds ++ evens), res.v_start = 0 := by
  induction n with
  | zero =>
      intro odds evens hle hge; omega
  | succ n ih =>
      intro odds evens hle hge hodd_tot hodds hevens
      match odds with
      | o1 :: o2 :: odds' =>
          have hsub_len : odds'.length + evens.length ≥ 1 := by
            simp only [List.length_cons] at hodd_tot; omega
          have hsub_le : odds'.length + evens.length ≤ n := by
            simp only [List.length_cons] at hle; omega
          have hsub_odd : (odds'.length + evens.length) % 2 = 1 := by
            simp only [List.length_cons] at hodd_tot; omega
          obtain ⟨sub, hvs0⟩ := ih odds' evens hsub_le hsub_len hsub_odd
            (fun B hB => hodds B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB))) hevens
          rcases sub.shape with ⟨hshapeR, _⟩ | ⟨_, hbad⟩
          · have ho1 := hodds o1 List.mem_cons_self
            have ho2 := hodds o2 (List.mem_cons_of_mem _ List.mem_cons_self)
            let k1 := (o1.stars.length - 1) / 2
            let k2 := (o2.stars.length - 1) / 2
            have hd1 : o1.stars.length = 1 + 2 * k1 := by dsimp [k1]; omega
            have hd2 : o2.stars.length = 1 + 2 * k2 := by dsimp [k2]; omega
            let p1 : List CMove := (repPair .R .L k1 ++ [.R]) ++ (repPair .U .D k2 ++ [.U])
            let qL' := sub.brL.map (·.stars.length)
            let qR' := sub.brR.map (·.stars.length)
            have hp1_mid :
                simWalk (-1) 0 (o2.stars.length :: qL') (o1.stars.length :: qR')
                  (repPair .R .L k1 ++ [.R]) =
                some (0, 0, o2.stars.length :: qL', 0 :: qR') := by
              rw [hd1, simWalk_repRL_0]; rfl
            have hp1 :
                simWalk (-1) 0 ([o2.stars.length] ++ qL') ([o1.stars.length] ++ qR') p1 =
                some ((-1 : Int) + 1, (0 : Int) + 1, [0] ++ qL', [0] ++ qR') := by
              simp only [List.singleton_append]
              dsimp [p1]; rw [simWalk_append, hp1_mid]; dsimp only
              rw [hd2, simWalk_repUD_0]; rfl
            have hw_sub := sub.walk_ok; rw [hvs0] at hw_sub
            have hwalk_all :
                simWalk (-1) 0 ((o2 :: sub.brL).map (·.stars.length))
                  ((o1 :: sub.brR).map (·.stars.length)) (p1 ++ sub.path) =
                some (sub.u_f + 1, sub.v_f + 1, 0 :: sub.zL, 0 :: sub.zR) := by
              change simWalk (-1) 0 ([o2.stars.length] ++ qL') ([o1.stars.length] ++ qR') (p1 ++ sub.path) = _
              rw [simWalk_append, hp1]; dsimp only
              have hpre := simWalk_prepend_zeros 1 1 sub.path (-1) 0 qL' qR'
              simp only [List.replicate, List.cons_append, List.nil_append] at hpre
              rw [hw_sub] at hpre; exact hpre
            have hperm_all : ListPerm (o1 :: o2 :: odds' ++ evens) ((o2 :: sub.brL) ++ (o1 :: sub.brR)) := by
              have h1 : ListPerm (o1 :: o2 :: (odds' ++ evens)) (o2 :: o1 :: (odds' ++ evens)) :=
                ListPerm.swap o1 o2 (odds' ++ evens)
              have h2 : ListPerm (o2 :: o1 :: (odds' ++ evens)) (o2 :: o1 :: (sub.brL ++ sub.brR)) :=
                ListPerm.cons o2 (ListPerm.cons o1 sub.perm)
              have h3 : ListPerm (o2 :: o1 :: (sub.brL ++ sub.brR)) (o2 :: (sub.brL ++ o1 :: sub.brR)) :=
                ListPerm.cons o2 (ListPerm.moveToFront_middle sub.brL o1 sub.brR).symm
              exact (h1.trans h2).trans h3
            refine ⟨{
              brL := o2 :: sub.brL
              brR := o1 :: sub.brR
              v_start := 0
              u_f := sub.u_f + 1
              v_f := sub.v_f + 1
              ek := sub.ek
              zL := 0 :: sub.zL
              zR := 0 :: sub.zR
              path := p1 ++ sub.path
              perm := hperm_all
              shape := Or.inl ⟨by simp [hshapeR], rfl⟩
              walk_ok := hwalk_all
              zL_zero := by simp [allZeroList, sub.zL_zero]
              zR_zero := by simp [allZeroList, sub.zR_zero]
              cu_eq := by have := sub.cu_eq; simp; omega
              cv_eq := by have := sub.cv_eq; simp; omega
              consecL := fun i hi hd3 => by
                cases i with
                | zero =>
                    have hk2 : 1 ≤ k2 := by change 3 ≤ o2.stars.length at hd3; dsimp [k2]; omega
                    apply HasArmConsec.extend_suffix
                    have hmid' : simWalk (-1) 0 (o2.stars.length :: qL') (o1.stars.length :: qR')
                        (repPair .R .L k1 ++ [.R]) =
                        some ((([] : List Nat).length : Int), 0, [] ++ (1 + 2 * k2) :: qL', 0 :: qR') := by
                      rw [← hd2]; exact hp1_mid
                    simpa [p1, List.append_assoc] using consec_of_repUD_U hmid' hk2
                | succ i' =>
                    have hi' : i' < sub.brL.length := Nat.lt_of_succ_lt_succ hi
                    have hc := sub.consecL i' hi' hd3; rw [hvs0] at hc
                    have hlt := HasArmConsec.lift_tail (preL := [o2.stars.length]) (preR := [o1.stars.length]) hp1 hc
                    have hidx : 1 + i' = i' + 1 := by omega
                    simpa [hidx] using hlt
              consecR := fun j hj hd3 => by
                cases j with
                | zero =>
                    have hk1 : 1 ≤ k1 := by change 3 ≤ o1.stars.length at hd3; dsimp [k1]; omega
                    apply HasArmConsec.extend_suffix
                    have h0 : simWalk (-1) 0 (o2.stars.length :: qL') (o1.stars.length :: qR') [] =
                        some (-1, (([] : List Nat).length : Int), o2.stars.length :: qL', [] ++ (1 + 2 * k1) :: qR') := by
                      rw [← hd1]; rfl
                    simpa [p1, List.append_assoc] using consec_of_repRL_R h0 hk1
                | succ j' =>
                    have hj' : j' < sub.brR.length := Nat.lt_of_succ_lt_succ hj
                    have hc := sub.consecR j' hj' hd3; rw [hvs0] at hc
                    have hlt := HasArmConsec.lift_tail (preL := [o2.stars.length]) (preR := [o1.stars.length]) hp1 hc
                    have hidx : 1 + j' = j' + 1 := by omega
                    simpa [hidx] using hlt
            }, rfl⟩
          · omega
      | [o] =>
          match evens with
          | [] =>
              have ho := hodds o List.mem_cons_self
              let k := (o.stars.length - 1) / 2
              have hd : o.stars.length = 1 + 2 * k := by dsimp [k]; omega
              let path := repPair .R .L k ++ [.R]
              have hw : simWalk (-1) 0 [] [o.stars.length] path = some (0, 0, [], [0]) := by
                dsimp [path]; rw [hd, simWalk_repRL_0]; rfl
              refine ⟨{
                brL := []
                brR := [o]
                v_start := 0
                u_f := 0
                v_f := 0
                ek := .L1
                zL := []
                zR := [0]
                path := path
                perm := ListPerm.refl [o]
                shape := Or.inl ⟨rfl, rfl⟩
                walk_ok := hw
                zL_zero := rfl
                zR_zero := rfl
                cu_eq := rfl
                cv_eq := rfl
                consecL := fun _ hi _ => by simp at hi
                consecR := fun j hj hd3 => by
                  have hj0 : j = 0 := by simp at hj; omega
                  subst hj0
                  have hk : 1 ≤ k := by change 3 ≤ o.stars.length at hd3; dsimp [k]; omega
                  have h0 : simWalk (-1) 0 [] [o.stars.length] [] =
                      some (-1, (([] : List Nat).length : Int), [], [] ++ (1 + 2 * k) :: []) := by
                    rw [← hd]; rfl
                  simpa [path] using consec_of_repRL_R h0 hk
              }, rfl⟩
          | [_] => simp only [List.length_cons, List.length_nil] at hodd_tot; omega
          | [e1, e2] =>
              have ho := hodds o List.mem_cons_self
              have he1 := hevens e1 List.mem_cons_self
              have he2 := hevens e2 (List.mem_cons_of_mem _ List.mem_cons_self)
              let ko := (o.stars.length - 1) / 2
              let k1 := (e1.stars.length - 2) / 2
              let k2 := (e2.stars.length - 2) / 2
              have hdo : o.stars.length = 1 + 2 * ko := by dsimp [ko]; omega
              have hde1 : e1.stars.length = 2 + 2 * k1 := by dsimp [k1]; omega
              have hde2 : e2.stars.length = 2 + 2 * k2 := by dsimp [k2]; omega
              let pA := repPair .R .L ko ++ [.R]
              let pB := [.U] ++ repPair .R .L (k2 + 1)
              let pC := repPair .U .D k1 ++ [.U]
              let path := (pA ++ pB) ++ pC
              have hwA : simWalk (-1) 0 [e1.stars.length] [o.stars.length, e2.stars.length] pA =
                  some (0, 0, [e1.stars.length], [0, e2.stars.length]) := by
                dsimp [pA]; rw [hdo, simWalk_repRL_0]; rfl
              have hwAB : simWalk (-1) 0 [e1.stars.length] [o.stars.length, e2.stars.length] (pA ++ [.U]) =
                  some (0, 1, [1 + 2 * k1], [0, 0 + 2 * (k2 + 1)]) := by
                rw [simWalk_append, hwA]; dsimp only
                rw [hde1, hde2]
                have h1 : 2 + 2 * k1 = (1 + 2 * k1) + 1 := by omega
                have h2 : 2 + 2 * k2 = 0 + 2 * (k2 + 1) := by omega
                rw [h1, h2]; rfl
              have hwAB2 : simWalk (-1) 0 [e1.stars.length] [o.stars.length, e2.stars.length] (pA ++ pB) =
                  some (0, 1, [1 + 2 * k1], [0, 0]) := by
                have hassoc : pA ++ pB = (pA ++ [.U]) ++ repPair .R .L (k2 + 1) := by
                  simp [pB, List.append_assoc]
                rw [hassoc, simWalk_append, hwAB]; dsimp only
                have h := simWalk_repRL_1 0 [1 + 2 * k1] 0 [] 0 (k2 + 1) []
                simp only [List.append_nil] at h
                rw [h]; rfl
              have hw : simWalk (-1) 0 [e1.stars.length] [o.stars.length, e2.stars.length] path =
                  some (0, 2, [0], [0, 0]) := by
                dsimp [path]; rw [simWalk_append, hwAB2]; dsimp only
                rw [simWalk_repUD_0]; rfl
              refine ⟨{
                brL := [e1]
                brR := [o, e2]
                v_start := 0
                u_f := 0
                v_f := 2
                ek := .R1
                zL := [0]
                zR := [0, 0]
                path := path
                perm := ListPerm.swap o e1 [e2]
                shape := Or.inl ⟨rfl, rfl⟩
                walk_ok := hw
                zL_zero := rfl
                zR_zero := rfl
                cu_eq := rfl
                cv_eq := rfl
                consecL := fun i hi hd3 => by
                  have hi0 : i = 0 := by simp at hi; omega
                  subst hi0
                  have hk1 : 1 ≤ k1 := by change 3 ≤ e1.stars.length at hd3; dsimp [k1]; omega
                  have hmid : simWalk (-1) 0 [e1.stars.length] [o.stars.length, e2.stars.length] (pA ++ pB) =
                      some ((([] : List Nat).length : Int), 1, [] ++ (1 + 2 * k1) :: [], [0, 0]) := hwAB2
                  simpa [path, pC, List.append_assoc] using consec_of_repUD_U hmid hk1
                consecR := fun j hj hd3 => by
                  rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
                  · have hko : 1 ≤ ko := by change 3 ≤ o.stars.length at hd3; dsimp [ko]; omega
                    have hpath0 : path = pA ++ (pB ++ pC) := by simp [path, List.append_assoc]
                    rw [hpath0]; apply HasArmConsec.extend_suffix
                    have h0 : simWalk (-1) 0 [e1.stars.length] [o.stars.length, e2.stars.length] [] =
                        some (-1, (([] : List Nat).length : Int), [e1.stars.length],
                              [] ++ (1 + 2 * ko) :: [e2.stars.length]) := by
                      rw [← hdo]; rfl
                    simpa [pA] using consec_of_repRL_R h0 hko
                  · have hk2 : 1 ≤ k2 := by change 3 ≤ e2.stars.length at hd3; dsimp [k2]; omega
                    obtain ⟨k2', hk2'⟩ : ∃ k2', k2 + 1 = (k2' + 1) + 1 := ⟨k2 - 1, by omega⟩
                    have hsplit : repPair .R .L (k2 + 1) =
                        repPair .R .L (k2' + 1) ++ (.R :: [.L]) := by
                      rw [hk2', repPair_snoc (k := k2' + 1)]
                    have hpath_eq : path =
                        ((pA ++ [.U]) ++ repPair .R .L (k2' + 1) ++ (.R :: [.L])) ++ pC := by
                      dsimp [path, pB]; rw [hsplit]; simp [List.append_assoc]
                    rw [hpath_eq]; apply HasArmConsec.extend_suffix
                    have hwAB' : simWalk (-1) 0 [e1.stars.length] [o.stars.length, e2.stars.length] (pA ++ [.U]) =
                        some (0, (([0] : List Nat).length : Int), [1 + 2 * k1],
                              [0] ++ (2 + 2 * (k2' + 1)) :: []) := by
                      have heq : 0 + 2 * (k2 + 1) = 2 + 2 * (k2' + 1) := by omega
                      rw [← heq]; exact hwAB
                    exact consec_of_repRL_R hwAB' (by omega)
              }, rfl⟩
          | [_, _, _] => simp only [List.length_cons, List.length_nil] at hodd_tot; omega
          | e1 :: e2 :: e3 :: e4 :: evens' =>
              have hsub_le : [o].length + evens'.length ≤ n := by
                simp only [List.length_cons, List.length_nil] at hle ⊢; omega
              have hsub_ge : 1 ≤ [o].length + evens'.length := by simp
              have hsub_odd : ([o].length + evens'.length) % 2 = 1 := by
                simp only [List.length_cons, List.length_nil] at hodd_tot ⊢; omega
              obtain ⟨sub, hvs0⟩ := ih [o] evens' hsub_le hsub_ge hsub_odd hodds
                (fun B hB => hevens B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)))))
              exact peel4Evens_sound e1 e2 e3 e4
                (hevens e1 List.mem_cons_self)
                (hevens e2 (List.mem_cons_of_mem _ List.mem_cons_self))
                (hevens e3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                (hevens e4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                sub hvs0 (ListPerm.moveToFront_middle [e1, e2, e3, e4] o evens').symm
      | [] =>
          match evens with
          | [] => simp at hge
          | [e] =>
              have he := hevens e List.mem_cons_self
              let k := (e.stars.length - 2) / 2
              have hd : e.stars.length = 2 + 2 * k := by dsimp [k]; omega
              let path := repPair .R .L k ++ [.R, .R]
              have hw_pre : simWalk (-1) 0 [] [e.stars.length] (repPair .R .L k) =
                  some (-1, 0, [], [2]) := by
                have h := simWalk_repRL_0 (-1) [] [] 2 k []
                simp only [List.append_nil] at h
                rw [hd, h]; rfl
              have hw : simWalk (-1) 0 [] [e.stars.length] path = some (1, 0, [], [0]) := by
                dsimp [path]; rw [simWalk_append, hw_pre]; rfl
              refine ⟨{
                brL := []
                brR := [e]
                v_start := 0
                u_f := 1
                v_f := 0
                ek := .L2E
                zL := []
                zR := [0]
                path := path
                perm := ListPerm.refl [e]
                shape := Or.inl ⟨rfl, rfl⟩
                walk_ok := hw
                zL_zero := rfl
                zR_zero := rfl
                cu_eq := rfl
                cv_eq := rfl
                consecL := fun _ hi _ => by simp at hi
                consecR := fun j hj _ => by
                  have hj0 : j = 0 := by simp at hj; omega
                  subst hj0
                  exact ⟨repPair .R .L k, [], .RR, -1, 0, [], [2],
                    by simp [path, ConsecPat.moves], rfl, hw_pre, ⟨by omega, by omega⟩⟩
              }, rfl⟩
          | [_, _] => simp only [List.length_cons, List.length_nil] at hodd_tot; omega
          | [eL, eR0, eR1] =>
              have heL := hevens eL List.mem_cons_self
              have he0 := hevens eR0 (List.mem_cons_of_mem _ List.mem_cons_self)
              have he1 := hevens eR1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              let kL := (eL.stars.length - 2) / 2
              let k0 := (eR0.stars.length - 2) / 2
              let k1 := (eR1.stars.length - 2) / 2
              have hdL : eL.stars.length = 2 + 2 * kL := by dsimp [kL]; omega
              have hd0 : eR0.stars.length = 2 + 2 * k0 := by dsimp [k0]; omega
              have hd1 : eR1.stars.length = 2 + 2 * k1 := by dsimp [k1]; omega
              let pA := repPair .R .L k0 ++ [.R]
              let pB := repPair .U .D kL ++ [.U]
              let pC := repPair .R .L k1 ++ [.R, .L, .D, .R]
              let path := (pA ++ pB) ++ pC
              have hwA : simWalk (-1) 0 [eL.stars.length] [eR0.stars.length, eR1.stars.length] pA =
                  some (0, 0, [eL.stars.length], [1, eR1.stars.length]) := by
                dsimp [pA]; rw [hd0, simWalk_repRL_0]; rfl
              have hwAB : simWalk (-1) 0 [eL.stars.length] [eR0.stars.length, eR1.stars.length] (pA ++ pB) =
                  some (0, 1, [1], [1, eR1.stars.length]) := by
                rw [simWalk_append, hwA]; dsimp only
                dsimp [pB]; rw [hdL, simWalk_repUD_0]; rfl
              have hw : simWalk (-1) 0 [eL.stars.length] [eR0.stars.length, eR1.stars.length] path =
                  some (1, 0, [0], [0, 0]) := by
                dsimp [path]; rw [simWalk_append, hwAB]; dsimp only
                dsimp [pC]; rw [hd1, simWalk_repRL_1]; rfl
              refine ⟨{
                brL := [eL]
                brR := [eR0, eR1]
                v_start := 0
                u_f := 1
                v_f := 0
                ek := .L2Z
                zL := [0]
                zR := [0, 0]
                path := path
                perm := ListPerm.refl _
                shape := Or.inl ⟨rfl, rfl⟩
                walk_ok := hw
                zL_zero := rfl
                zR_zero := rfl
                cu_eq := rfl
                cv_eq := rfl
                consecL := fun i hi hge3 => by
                  have hi0 : i = 0 := by simp at hi; omega
                  subst hi0
                  have hkL : 1 ≤ kL := by change 3 ≤ eL.stars.length at hge3; dsimp [kL]; omega
                  apply HasArmConsec.extend_suffix
                  have hm : simWalk (-1) 0 [eL.stars.length] [eR0.stars.length, eR1.stars.length] pA =
                      some ((([] : List Nat).length : Int), 0, [] ++ (2 + 2 * kL) :: [], [1, eR1.stars.length]) := by
                    rw [← hdL]; exact hwA
                  simpa [path, pB, List.append_assoc] using consec_of_repUD_U hm hkL
                consecR := fun j hj hge3 => by
                  rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
                  · have hk0 : 1 ≤ k0 := by change 3 ≤ eR0.stars.length at hge3; dsimp [k0]; omega
                    have hpath0 : path = pA ++ (pB ++ pC) := by simp [path, List.append_assoc]
                    rw [hpath0]; apply HasArmConsec.extend_suffix
                    have h0 : simWalk (-1) 0 [eL.stars.length] [eR0.stars.length, eR1.stars.length] [] =
                        some (-1, (([] : List Nat).length : Int), [eL.stars.length],
                              [] ++ (2 + 2 * k0) :: [eR1.stars.length]) := by
                      rw [← hd0]; rfl
                    simpa [pA] using consec_of_repRL_R h0 hk0
                  · have hk1 : 1 ≤ k1 := by change 3 ≤ eR1.stars.length at hge3; dsimp [k1]; omega
                    have hm : simWalk (-1) 0 [eL.stars.length] [eR0.stars.length, eR1.stars.length] (pA ++ pB) =
                        some (0, (([1] : List Nat).length : Int), [1],
                              [1] ++ (2 + 2 * k1) :: []) := by
                      rw [← hd1]; exact hwAB
                    simpa [path, pC, List.append_assoc] using consec_of_repRL_R hm hk1
              }, rfl⟩
          | [_, _, _, _] => simp only [List.length_cons, List.length_nil] at hodd_tot; omega
          | e1 :: e2 :: e3 :: e4 :: e5 :: evens_tail =>
              let rest := e5 :: evens_tail
              have hsub_le : ([] : List BranchA).length + rest.length ≤ n := by
                dsimp [rest]; simp only [List.length_cons, List.length_nil] at hle ⊢; omega
              have hsub_ge : 1 ≤ ([] : List BranchA).length + rest.length := by dsimp [rest]; simp
              have hsub_odd : (([] : List BranchA).length + rest.length) % 2 = 1 := by
                dsimp [rest]; simp only [List.length_cons, List.length_nil] at hodd_tot ⊢; omega
              obtain ⟨sub, hvs0⟩ := ih [] rest hsub_le hsub_ge hsub_odd (fun _ h => by cases h)
                (fun B hB => hevens B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)))))
              exact peel4Evens_sound e1 e2 e3 e4
                (hevens e1 List.mem_cons_self)
                (hevens e2 (List.mem_cons_of_mem _ List.mem_cons_self))
                (hevens e3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                (hevens e4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                sub hvs0 (ListPerm.refl _)

/-- Shared prefix combiner for even-`D` gadgets `G1, G2, G3` (`(-1, 1) -> (-1, 0)` + `oddTail`). -/
private theorem attachEvenPrefix_sound {src tail : List BranchA}
    (preL preR : List BranchA) (p_pre : List CMove)
    (sub : Stage2Result tail) (hvs0 : sub.v_start = 0)
    (hlen_pre : preR.length = preL.length + 1)
    (hperm0 : ListPerm src ((preL ++ preR) ++ tail))
    (hp_pre : simWalk (-1) 1
        ((preL ++ sub.brL).map (·.stars.length))
        ((preR ++ sub.brR).map (·.stars.length)) p_pre =
      some ((-1 : Int) + (preL.length : Int), (0 : Int) + (preR.length : Int),
            List.replicate preL.length 0 ++ sub.brL.map (·.stars.length),
            List.replicate preR.length 0 ++ sub.brR.map (·.stars.length)))
    (hconsec_preL : ∀ (i : Nat) (hi : i < preL.length), 3 ≤ (preL[i]'hi).stars.length →
      HasArmConsec (-1) 1 ((preL ++ sub.brL).map (·.stars.length))
        ((preR ++ sub.brR).map (·.stars.length)) p_pre true i)
    (hconsec_preR : ∀ (j : Nat) (hj : j < preR.length), 3 ≤ (preR[j]'hj).stars.length →
      HasArmConsec (-1) 1 ((preL ++ sub.brL).map (·.stars.length))
        ((preR ++ sub.brR).map (·.stars.length)) p_pre false j) :
    Nonempty (Stage2Result src) := by
  rcases sub.shape with ⟨hshapeR, _⟩ | ⟨_, hbad⟩
  · have hw_sub := sub.walk_ok; rw [hvs0] at hw_sub
    have hwalk_all :
        simWalk (-1) 1 ((preL ++ sub.brL).map (·.stars.length))
          ((preR ++ sub.brR).map (·.stars.length)) (p_pre ++ sub.path) =
        some (sub.u_f + (preL.length : Int), sub.v_f + (preR.length : Int),
              List.replicate preL.length 0 ++ sub.zL,
              List.replicate preR.length 0 ++ sub.zR) := by
      rw [simWalk_append, hp_pre]; dsimp only
      have hpre := simWalk_prepend_zeros preL.length preR.length sub.path (-1) 0
        (sub.brL.map (·.stars.length)) (sub.brR.map (·.stars.length))
      rw [hw_sub] at hpre
      exact hpre
    have hperm_all : ListPerm src ((preL ++ sub.brL) ++ (preR ++ sub.brR)) := by
      have h1 : ListPerm ((preL ++ preR) ++ tail) ((preL ++ preR) ++ (sub.brL ++ sub.brR)) :=
        ListPerm.append (ListPerm.refl _) sub.perm
      have h2 : ListPerm ((preL ++ preR) ++ (sub.brL ++ sub.brR))
          ((preL ++ sub.brL) ++ (preR ++ sub.brR)) := by
        have hmid : ListPerm (preR ++ sub.brL) (sub.brL ++ preR) := by
          clear h1 hp_pre hconsec_preL hconsec_preR hwalk_all hperm0 hlen_pre
          induction preR with
          | nil => simp; exact ListPerm.refl _
          | cons r rs ih =>
              simp only [List.cons_append]
              exact (ListPerm.cons r ih).trans (ListPerm.moveToFront_middle sub.brL r rs).symm
        have ha : (preL ++ preR) ++ (sub.brL ++ sub.brR) = preL ++ ((preR ++ sub.brL) ++ sub.brR) := by
          simp [List.append_assoc]
        have hb : (preL ++ sub.brL) ++ (preR ++ sub.brR) = preL ++ ((sub.brL ++ preR) ++ sub.brR) := by
          simp [List.append_assoc]
        rw [ha, hb]
        exact ListPerm.prepend preL (ListPerm.append_right sub.brR hmid)
      exact (hperm0.trans h1).trans h2
    have hzL_all : allZeroList (List.replicate preL.length 0 ++ sub.zL) = true := by
      apply allZeroList_iff.mpr
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact (List.mem_replicate.mp h1).2
      · exact allZeroList_iff.mp sub.zL_zero x h2
    have hzR_all : allZeroList (List.replicate preR.length 0 ++ sub.zR) = true := by
      apply allZeroList_iff.mpr
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact (List.mem_replicate.mp h1).2
      · exact allZeroList_iff.mp sub.zR_zero x h2
    refine ⟨{
      brL := preL ++ sub.brL
      brR := preR ++ sub.brR
      v_start := 1
      u_f := sub.u_f + (preL.length : Int)
      v_f := sub.v_f + (preR.length : Int)
      ek := sub.ek
      zL := List.replicate preL.length 0 ++ sub.zL
      zR := List.replicate preR.length 0 ++ sub.zR
      path := p_pre ++ sub.path
      perm := hperm_all
      shape := Or.inr ⟨by simp [hlen_pre, hshapeR]; omega, rfl⟩
      walk_ok := hwalk_all
      zL_zero := hzL_all
      zR_zero := hzR_all
      cu_eq := by have := sub.cu_eq; simp; omega
      cv_eq := by have := sub.cv_eq; simp; omega
      consecL := fun i hi hge3 => by
        by_cases hlt : i < preL.length
        · rw [List.getElem_append_left hlt] at hge3
          exact HasArmConsec.extend_suffix (hconsec_preL i hlt hge3)
        · have hge : preL.length ≤ i := by omega
          have hi' : i - preL.length < sub.brL.length := by simp at hi; omega
          rw [List.getElem_append_right hge] at hge3
          have hc := sub.consecL (i - preL.length) hi' hge3; rw [hvs0] at hc
          have hp_pre' : simWalk (-1) 1
              (preL.map (·.stars.length) ++ sub.brL.map (·.stars.length))
              (preR.map (·.stars.length) ++ sub.brR.map (·.stars.length)) p_pre =
              some ((-1 : Int) + ((preL.map (·.stars.length)).length : Int),
                    (0 : Int) + ((preR.map (·.stars.length)).length : Int),
                    List.replicate (preL.map (·.stars.length)).length 0 ++ sub.brL.map (·.stars.length),
                    List.replicate (preR.map (·.stars.length)).length 0 ++ sub.brR.map (·.stars.length)) := by
            simpa [List.map_append] using hp_pre
          have hlift := HasArmConsec.lift_tail hp_pre' hc
          simp only [↓reduceIte, List.length_map] at hlift
          have hidx : preL.length + (i - preL.length) = i := by omega
          rw [hidx] at hlift
          simpa [List.map_append] using hlift
      consecR := fun j hj hge3 => by
        by_cases hlt : j < preR.length
        · rw [List.getElem_append_left hlt] at hge3
          exact HasArmConsec.extend_suffix (hconsec_preR j hlt hge3)
        · have hge : preR.length ≤ j := by omega
          have hj' : j - preR.length < sub.brR.length := by simp at hj; omega
          rw [List.getElem_append_right hge] at hge3
          have hc := sub.consecR (j - preR.length) hj' hge3; rw [hvs0] at hc
          have hp_pre' : simWalk (-1) 1
              (preL.map (·.stars.length) ++ sub.brL.map (·.stars.length))
              (preR.map (·.stars.length) ++ sub.brR.map (·.stars.length)) p_pre =
              some ((-1 : Int) + ((preL.map (·.stars.length)).length : Int),
                    (0 : Int) + ((preR.map (·.stars.length)).length : Int),
                    List.replicate (preL.map (·.stars.length)).length 0 ++ sub.brL.map (·.stars.length),
                    List.replicate (preR.map (·.stars.length)).length 0 ++ sub.brR.map (·.stars.length)) := by
            simpa [List.map_append] using hp_pre
          have hlift := HasArmConsec.lift_tail hp_pre' hc
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_map] at hlift
          have hidx : preR.length + (j - preR.length) = j := by omega
          rw [hidx] at hlift
          simpa [List.map_append] using hlift
    }⟩
  · omega

private theorem gadget_G1_sound {src tail : List BranchA}
    (o_big e_one o_sm : BranchA)
    (ho_big : 3 ≤ o_big.stars.length ∧ o_big.stars.length % 2 = 1)
    (he_one : 2 ≤ e_one.stars.length ∧ e_one.stars.length % 2 = 0)
    (ho_sm : 1 ≤ o_sm.stars.length ∧ o_sm.stars.length % 2 = 1)
    (sub : Stage2Result tail) (hvs0 : sub.v_start = 0)
    (hperm0 : ListPerm src ([o_big, e_one, o_sm] ++ tail)) :
    Nonempty (Stage2Result src) := by
  let a := (o_big.stars.length - 3) / 2
  let b := (e_one.stars.length - 2) / 2
  let c := (o_sm.stars.length - 1) / 2
  have hda : o_big.stars.length = 3 + 2 * a := by dsimp [a]; omega
  have hdb : e_one.stars.length = 2 + 2 * b := by dsimp [b]; omega
  have hdc : o_sm.stars.length = 1 + 2 * c := by dsimp [c]; omega
  let qL' := sub.brL.map (·.stars.length)
  let qR' := sub.brR.map (·.stars.length)
  let pA := repPair .R .L c ++ [.R]
  let pB := repPair .U .D a ++ [.D]
  let pC := repPair .R .L b ++ [.R, .L, .U, .U]
  let p_pre := (pA ++ pB) ++ pC
  have hwA : simWalk (-1) 1 (o_big.stars.length :: qL') (e_one.stars.length :: o_sm.stars.length :: qR') pA =
      some (0, 1, o_big.stars.length :: qL', e_one.stars.length :: 0 :: qR') := by
    dsimp [pA]; rw [hdc, simWalk_repRL_1]; rfl
  have hwAB : simWalk (-1) 1 (o_big.stars.length :: qL') (e_one.stars.length :: o_sm.stars.length :: qR') (pA ++ pB) =
      some (0, 0, 2 :: qL', e_one.stars.length :: 0 :: qR') := by
    rw [simWalk_append, hwA]; dsimp only
    dsimp [pB]; rw [hda, simWalk_repUD_0]; rfl
  have hp_pre : simWalk (-1) 1 (([o_big] ++ sub.brL).map (·.stars.length))
      (([e_one, o_sm] ++ sub.brR).map (·.stars.length)) p_pre =
      some ((-1 : Int) + 1, (0 : Int) + 2, [0] ++ qL', [0, 0] ++ qR') := by
    simp only [List.cons_append, List.nil_append, List.map_cons]
    dsimp [p_pre]; rw [simWalk_append, hwAB]; dsimp only
    dsimp [pC]; rw [hdb, simWalk_repRL_0]; rfl
  refine attachEvenPrefix_sound [o_big] [e_one, o_sm] p_pre sub hvs0 rfl hperm0 hp_pre ?_ ?_
  · intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hw_uu : simWalk (-1) 1 (o_big.stars.length :: qL') (e_one.stars.length :: o_sm.stars.length :: qR')
        ((pA ++ pB) ++ (repPair .R .L b ++ [.R, .L])) =
        some (0, 0, 2 :: qL', 0 :: 0 :: qR') := by
      rw [simWalk_append, hwAB]; dsimp only
      rw [hdb, simWalk_repRL_0]; rfl
    simp only [List.cons_append, List.nil_append, List.map_cons]
    exact ⟨(pA ++ pB) ++ (repPair .R .L b ++ [.R, .L]), [], .UU, 0, 0, 2 :: qL', 0 :: 0 :: qR',
      by simp [p_pre, pC, ConsecPat.moves, List.append_assoc], rfl, hw_uu, ⟨by omega, by omega⟩⟩
  · intro j hj hge3
    rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
    · have hb1 : 1 ≤ b := by change 3 ≤ e_one.stars.length at hge3; dsimp [b]; omega
      have hm : simWalk (-1) 1 (o_big.stars.length :: qL') (e_one.stars.length :: o_sm.stars.length :: qR') (pA ++ pB) =
          some (0, (([] : List Nat).length : Int), 2 :: qL', [] ++ (2 + 2 * b) :: 0 :: qR') := by
        rw [← hdb]; exact hwAB
      simpa [p_pre, pC, List.append_assoc] using consec_of_repRL_R hm hb1
    · have hc1 : 1 ≤ c := by change 3 ≤ o_sm.stars.length at hge3; dsimp [c]; omega
      have hp0 : p_pre = pA ++ (pB ++ pC) := by simp [p_pre, List.append_assoc]
      rw [hp0]; apply HasArmConsec.extend_suffix
      have h0 : simWalk (-1) 1 (o_big.stars.length :: qL') (e_one.stars.length :: o_sm.stars.length :: qR') [] =
          some (-1, (([e_one.stars.length] : List Nat).length : Int), o_big.stars.length :: qL',
                [e_one.stars.length] ++ (1 + 2 * c) :: qR') := by
        rw [← hdc]; rfl
      simpa [pA] using consec_of_repRL_R h0 hc1

private theorem gadget_G2_sound {src tail : List BranchA}
    (eL0 eL1 eR0 eR1 eR2 : BranchA)
    (hL0 : 2 ≤ eL0.stars.length ∧ eL0.stars.length % 2 = 0)
    (hL1 : 2 ≤ eL1.stars.length ∧ eL1.stars.length % 2 = 0)
    (hR0 : 2 ≤ eR0.stars.length ∧ eR0.stars.length % 2 = 0)
    (hR1 : 2 ≤ eR1.stars.length ∧ eR1.stars.length % 2 = 0)
    (hR2 : 2 ≤ eR2.stars.length ∧ eR2.stars.length % 2 = 0)
    (sub : Stage2Result tail) (hvs0 : sub.v_start = 0)
    (hperm0 : ListPerm src ([eL0, eL1, eR0, eR1, eR2] ++ tail)) :
    Nonempty (Stage2Result src) := by
  let a0 := (eL0.stars.length - 2) / 2
  let a1 := (eL1.stars.length - 2) / 2
  let b0 := (eR0.stars.length - 2) / 2
  let b1 := (eR1.stars.length - 2) / 2
  let b2 := (eR2.stars.length - 2) / 2
  have hda0 : eL0.stars.length = 2 + 2 * a0 := by dsimp [a0]; omega
  have hda1 : eL1.stars.length = 2 + 2 * a1 := by dsimp [a1]; omega
  have hdb0 : eR0.stars.length = 2 + 2 * b0 := by dsimp [b0]; omega
  have hdb1 : eR1.stars.length = 2 + 2 * b1 := by dsimp [b1]; omega
  have hdb2 : eR2.stars.length = 2 + 2 * b2 := by dsimp [b2]; omega
  let qL' := sub.brL.map (·.stars.length)
  let qR' := sub.brR.map (·.stars.length)
  let pA := repPair .R .L b1 ++ [.R]
  let pB := repPair .U .D a0 ++ [.D]
  let pC := repPair .R .L b0 ++ [.R, .L, .U, .R]
  let pD := repPair .U .D a1 ++ [.U]
  let pE := repPair .R .L b2 ++ [.R, .L, .U]
  let p_pre := (((pA ++ pB) ++ pC) ++ pD) ++ pE
  have hwA : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') pA =
      some (0, 1, eL0.stars.length :: eL1.stars.length :: qL',
                  eR0.stars.length :: 1 :: eR2.stars.length :: qR') := by
    dsimp [pA]; rw [hdb1, simWalk_repRL_1]; rfl
  have hwAB : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') (pA ++ pB) =
      some (0, 0, 1 :: eL1.stars.length :: qL',
                  eR0.stars.length :: 1 :: eR2.stars.length :: qR') := by
    rw [simWalk_append, hwA]; dsimp only
    dsimp [pB]; rw [hda0, simWalk_repUD_0]; rfl
  have hwABC : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') ((pA ++ pB) ++ pC) =
      some (1, 1, 0 :: eL1.stars.length :: qL', 0 :: 0 :: eR2.stars.length :: qR') := by
    rw [simWalk_append, hwAB]; dsimp only
    dsimp [pC]; rw [hdb0, simWalk_repRL_0]; rfl
  have hwABCD : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') (((pA ++ pB) ++ pC) ++ pD) =
      some (1, 2, 0 :: 1 :: qL', 0 :: 0 :: eR2.stars.length :: qR') := by
    rw [simWalk_append, hwABC]; dsimp only
    dsimp [pD]; rw [hda1, simWalk_repUD_1]; rfl
  have hp_pre : simWalk (-1) 1 (([eL0, eL1] ++ sub.brL).map (·.stars.length))
      (([eR0, eR1, eR2] ++ sub.brR).map (·.stars.length)) p_pre =
      some ((-1 : Int) + 2, (0 : Int) + 3, [0, 0] ++ qL', [0, 0, 0] ++ qR') := by
    simp only [List.cons_append, List.nil_append, List.map_cons]
    dsimp [p_pre]; rw [simWalk_append, hwABCD]; dsimp only
    dsimp [pE]; rw [hdb2, simWalk_repRL_2]; rfl
  refine attachEvenPrefix_sound [eL0, eL1] [eR0, eR1, eR2] p_pre sub hvs0 rfl hperm0 hp_pre ?_ ?_
  · intro i hi hge3
    rcases (show i = 0 ∨ i = 1 by simp at hi; omega) with rfl | rfl
    · have ha0 : 1 ≤ a0 := by change 3 ≤ eL0.stars.length at hge3; dsimp [a0]; omega
      have hp_eq : p_pre = (pA ++ pB) ++ (pC ++ pD ++ pE) := by simp [p_pre, List.append_assoc]
      rw [hp_eq]; apply HasArmConsec.extend_suffix
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') pA =
          some ((([] : List Nat).length : Int), 1, [] ++ (2 + 2 * a0) :: eL1.stars.length :: qL',
                eR0.stars.length :: 1 :: eR2.stars.length :: qR') := by
        rw [← hda0]; exact hwA
      simpa [pB] using consec_of_repUD_D hm ha0
    · have ha1 : 1 ≤ a1 := by change 3 ≤ eL1.stars.length at hge3; dsimp [a1]; omega
      apply HasArmConsec.extend_suffix
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') ((pA ++ pB) ++ pC) =
          some ((([0] : List Nat).length : Int), 1, [0] ++ (2 + 2 * a1) :: qL',
                0 :: 0 :: eR2.stars.length :: qR') := by
        rw [← hda1]; exact hwABC
      simpa [pD] using consec_of_repUD_U hm ha1
  · intro j hj hge3
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl
    · have hb0 : 1 ≤ b0 := by change 3 ≤ eR0.stars.length at hge3; dsimp [b0]; omega
      have hp_eq : p_pre = ((pA ++ pB) ++ pC) ++ (pD ++ pE) := by simp [p_pre, List.append_assoc]
      rw [hp_eq]; apply HasArmConsec.extend_suffix
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') (pA ++ pB) =
          some (0, (([] : List Nat).length : Int), 1 :: eL1.stars.length :: qL',
                [] ++ (2 + 2 * b0) :: 1 :: eR2.stars.length :: qR') := by
        rw [← hdb0]; exact hwAB
      simpa [pC] using consec_of_repRL_R hm hb0
    · have hb1 : 1 ≤ b1 := by change 3 ≤ eR1.stars.length at hge3; dsimp [b1]; omega
      have hp_eq : p_pre = pA ++ (pB ++ pC ++ pD ++ pE) := by simp [p_pre, List.append_assoc]
      rw [hp_eq]; apply HasArmConsec.extend_suffix
      have h0 : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') [] =
          some (-1, (([eR0.stars.length] : List Nat).length : Int), eL0.stars.length :: eL1.stars.length :: qL',
                [eR0.stars.length] ++ (2 + 2 * b1) :: eR2.stars.length :: qR') := by
        rw [← hdb1]; rfl
      simpa [pA] using consec_of_repRL_R h0 hb1
    · have hb2 : 1 ≤ b2 := by change 3 ≤ eR2.stars.length at hge3; dsimp [b2]; omega
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (eR0.stars.length :: eR1.stars.length :: eR2.stars.length :: qR') (((pA ++ pB) ++ pC) ++ pD) =
          some (1, (([0, 0] : List Nat).length : Int), 0 :: 1 :: qL',
                [0, 0] ++ (2 + 2 * b2) :: qR') := by
        rw [← hdb2]; exact hwABCD
      simpa [p_pre, pE, List.append_assoc] using consec_of_repRL_R hm hb2

private theorem gadget_G3_sound {src tail : List BranchA}
    (eL0 eL1 oR0 eR1 oR2 : BranchA)
    (hL0 : 2 ≤ eL0.stars.length ∧ eL0.stars.length % 2 = 0)
    (hL1 : 2 ≤ eL1.stars.length ∧ eL1.stars.length % 2 = 0)
    (hR0 : 1 ≤ oR0.stars.length ∧ oR0.stars.length % 2 = 1)
    (hR1 : 2 ≤ eR1.stars.length ∧ eR1.stars.length % 2 = 0)
    (hR2 : 1 ≤ oR2.stars.length ∧ oR2.stars.length % 2 = 1)
    (sub : Stage2Result tail) (hvs0 : sub.v_start = 0)
    (hperm0 : ListPerm src ([eL0, eL1, oR0, eR1, oR2] ++ tail)) :
    Nonempty (Stage2Result src) := by
  let a0 := (eL0.stars.length - 2) / 2
  let a1 := (eL1.stars.length - 2) / 2
  let b0 := (oR0.stars.length - 1) / 2
  let b1 := (eR1.stars.length - 2) / 2
  let b2 := (oR2.stars.length - 1) / 2
  have hda0 : eL0.stars.length = 2 + 2 * a0 := by dsimp [a0]; omega
  have hda1 : eL1.stars.length = 2 + 2 * a1 := by dsimp [a1]; omega
  have hdb0 : oR0.stars.length = 1 + 2 * b0 := by dsimp [b0]; omega
  have hdb1 : eR1.stars.length = 2 + 2 * b1 := by dsimp [b1]; omega
  have hdb2 : oR2.stars.length = 1 + 2 * b2 := by dsimp [b2]; omega
  let qL' := sub.brL.map (·.stars.length)
  let qR' := sub.brR.map (·.stars.length)
  let pA := repPair .R .L b1 ++ [.R]
  let pB := repPair .U .D a0 ++ [.D]
  let pC := repPair .R .L b0 ++ [.R]
  let pD := repPair .U .D a1 ++ [.U, .L, .U]
  let pE := repPair .R .L b2 ++ [.R, .U]
  let p_pre := (((pA ++ pB) ++ pC) ++ pD) ++ pE
  have hwA : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') pA =
      some (0, 1, eL0.stars.length :: eL1.stars.length :: qL',
                  oR0.stars.length :: 1 :: oR2.stars.length :: qR') := by
    dsimp [pA]; rw [hdb1, simWalk_repRL_1]; rfl
  have hwAB : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') (pA ++ pB) =
      some (0, 0, 1 :: eL1.stars.length :: qL',
                  oR0.stars.length :: 1 :: oR2.stars.length :: qR') := by
    rw [simWalk_append, hwA]; dsimp only
    dsimp [pB]; rw [hda0, simWalk_repUD_0]; rfl
  have hwABC : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') ((pA ++ pB) ++ pC) =
      some (1, 0, 1 :: eL1.stars.length :: qL', 0 :: 1 :: oR2.stars.length :: qR') := by
    rw [simWalk_append, hwAB]; dsimp only
    dsimp [pC]; rw [hdb0, simWalk_repRL_0]; rfl
  have hwABCD : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
      (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') (((pA ++ pB) ++ pC) ++ pD) =
      some (0, 2, 0 :: 1 :: qL', 0 :: 0 :: oR2.stars.length :: qR') := by
    rw [simWalk_append, hwABC]; dsimp only
    dsimp [pD]; rw [hda1, simWalk_repUD_1]; rfl
  have hp_pre : simWalk (-1) 1 (([eL0, eL1] ++ sub.brL).map (·.stars.length))
      (([oR0, eR1, oR2] ++ sub.brR).map (·.stars.length)) p_pre =
      some ((-1 : Int) + 2, (0 : Int) + 3, [0, 0] ++ qL', [0, 0, 0] ++ qR') := by
    simp only [List.cons_append, List.nil_append, List.map_cons]
    dsimp [p_pre]; rw [simWalk_append, hwABCD]; dsimp only
    dsimp [pE]; rw [hdb2, simWalk_repRL_2]; rfl
  refine attachEvenPrefix_sound [eL0, eL1] [oR0, eR1, oR2] p_pre sub hvs0 rfl hperm0 hp_pre ?_ ?_
  · intro i hi hge3
    rcases (show i = 0 ∨ i = 1 by simp at hi; omega) with rfl | rfl
    · have ha0 : 1 ≤ a0 := by change 3 ≤ eL0.stars.length at hge3; dsimp [a0]; omega
      have hp_eq : p_pre = (pA ++ pB) ++ (pC ++ pD ++ pE) := by simp [p_pre, List.append_assoc]
      rw [hp_eq]; apply HasArmConsec.extend_suffix
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') pA =
          some ((([] : List Nat).length : Int), 1, [] ++ (2 + 2 * a0) :: eL1.stars.length :: qL',
                oR0.stars.length :: 1 :: oR2.stars.length :: qR') := by
        rw [← hda0]; exact hwA
      simpa [pB] using consec_of_repUD_D hm ha0
    · have ha1 : 1 ≤ a1 := by change 3 ≤ eL1.stars.length at hge3; dsimp [a1]; omega
      apply HasArmConsec.extend_suffix
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') ((pA ++ pB) ++ pC) =
          some ((([1] : List Nat).length : Int), 0, [1] ++ (2 + 2 * a1) :: qL',
                0 :: 1 :: oR2.stars.length :: qR') := by
        rw [← hda1]; exact hwABC
      simpa [pD] using consec_of_repUD_U hm ha1
  · intro j hj hge3
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl
    · have hb0 : 1 ≤ b0 := by change 3 ≤ oR0.stars.length at hge3; dsimp [b0]; omega
      have hp_eq : p_pre = ((pA ++ pB) ++ pC) ++ (pD ++ pE) := by simp [p_pre, List.append_assoc]
      rw [hp_eq]; apply HasArmConsec.extend_suffix
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') (pA ++ pB) =
          some (0, (([] : List Nat).length : Int), 1 :: eL1.stars.length :: qL',
                [] ++ (1 + 2 * b0) :: 1 :: oR2.stars.length :: qR') := by
        rw [← hdb0]; exact hwAB
      simpa [pC] using consec_of_repRL_R hm hb0
    · have hb1 : 1 ≤ b1 := by change 3 ≤ eR1.stars.length at hge3; dsimp [b1]; omega
      have hp_eq : p_pre = pA ++ (pB ++ pC ++ pD ++ pE) := by simp [p_pre, List.append_assoc]
      rw [hp_eq]; apply HasArmConsec.extend_suffix
      have h0 : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') [] =
          some (-1, (([oR0.stars.length] : List Nat).length : Int), eL0.stars.length :: eL1.stars.length :: qL',
                [oR0.stars.length] ++ (2 + 2 * b1) :: oR2.stars.length :: qR') := by
        rw [← hdb1]; rfl
      simpa [pA] using consec_of_repRL_R h0 hb1
    · have hb2 : 1 ≤ b2 := by change 3 ≤ oR2.stars.length at hge3; dsimp [b2]; omega
      have hm : simWalk (-1) 1 (eL0.stars.length :: eL1.stars.length :: qL')
          (oR0.stars.length :: eR1.stars.length :: oR2.stars.length :: qR') (((pA ++ pB) ++ pC) ++ pD) =
          some (0, (([0, 0] : List Nat).length : Int), 0 :: 1 :: qL',
                [0, 0] ++ (1 + 2 * b2) :: qR') := by
        rw [← hdb2]; exact hwABCD
      simpa [p_pre, pE, List.append_assoc] using consec_of_repRL_R hm hb2

private theorem gadget_G5_sound {src : List BranchA}
    (e_big e0 e1 e2 : BranchA)
    (hbig : 4 ≤ e_big.stars.length ∧ e_big.stars.length % 2 = 0)
    (he0 : 2 ≤ e0.stars.length ∧ e0.stars.length % 2 = 0)
    (he1 : 2 ≤ e1.stars.length ∧ e1.stars.length % 2 = 0)
    (he2 : 2 ≤ e2.stars.length ∧ e2.stars.length % 2 = 0)
    (hperm : ListPerm src [e_big, e0, e1, e2]) :
    Nonempty (Stage2Result src) := by
  let a := (e_big.stars.length - 4) / 2
  let b0 := (e0.stars.length - 2) / 2
  let b1 := (e1.stars.length - 2) / 2
  let b2 := (e2.stars.length - 2) / 2
  have hda : e_big.stars.length = 4 + 2 * a := by dsimp [a]; omega
  have hdb0 : e0.stars.length = 2 + 2 * b0 := by dsimp [b0]; omega
  have hdb1 : e1.stars.length = 2 + 2 * b1 := by dsimp [b1]; omega
  have hdb2 : e2.stars.length = 2 + 2 * b2 := by dsimp [b2]; omega
  let pA := repPair .R .L b1 ++ [.R]
  let pB := repPair .U .D a ++ [.U]
  let pC := repPair .R .L b2 ++ [.R, .L, .D, .D]
  let pD := repPair .R .L b0 ++ [.R, .L, .U, .R]
  let path := ((pA ++ pB) ++ pC) ++ pD
  have hwA : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length] pA =
      some (0, 1, [e_big.stars.length], [e0.stars.length, 1, e2.stars.length]) := by
    dsimp [pA]; rw [hdb1, simWalk_repRL_1]; rfl
  have hwAB : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length] (pA ++ pB) =
      some (0, 2, [3], [e0.stars.length, 1, e2.stars.length]) := by
    rw [simWalk_append, hwA]; dsimp only
    dsimp [pB]; rw [hda, simWalk_repUD_0]; rfl
  have hwABC : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length] ((pA ++ pB) ++ pC) =
      some (0, 0, [1], [e0.stars.length, 1, 0]) := by
    rw [simWalk_append, hwAB]; dsimp only
    dsimp [pC]; rw [hdb2, simWalk_repRL_2]; rfl
  have hw : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length] path =
      some (1, 1, [0], [0, 0, 0]) := by
    dsimp [path]; rw [simWalk_append, hwABC]; dsimp only
    dsimp [pD]; rw [hdb0, simWalk_repRL_0]; rfl
  refine ⟨{
    brL := [e_big]
    brR := [e0, e1, e2]
    v_start := 1
    u_f := 1
    v_f := 1
    ek := .L2Z
    zL := [0]
    zR := [0, 0, 0]
    path := path
    perm := hperm
    shape := Or.inr ⟨rfl, rfl⟩
    walk_ok := hw
    zL_zero := rfl
    zR_zero := rfl
    cu_eq := rfl
    cv_eq := rfl
    consecL := fun i hi _ => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      have hw_dd : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length]
          ((pA ++ pB) ++ (repPair .R .L b2 ++ [.R, .L])) =
          some (0, 2, [3], [e0.stars.length, 1, 0]) := by
        rw [simWalk_append, hwAB]; dsimp only
        rw [hdb2, simWalk_repRL_2]; rfl
      simp only [List.map_cons, List.map_nil]
      exact ⟨(pA ++ pB) ++ (repPair .R .L b2 ++ [.R, .L]), pD, .DD, 0, 2, [3], [e0.stars.length, 1, 0],
        by simp [path, pC, ConsecPat.moves, List.append_assoc], rfl, hw_dd, ⟨by omega, by omega⟩⟩
    consecR := fun j hj hge3 => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl
      · have hb0 : 1 ≤ b0 := by change 3 ≤ e0.stars.length at hge3; dsimp [b0]; omega
        have hm : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length] ((pA ++ pB) ++ pC) =
            some (0, (([] : List Nat).length : Int), [1], [] ++ (2 + 2 * b0) :: [1, 0]) := by
          rw [← hdb0]; exact hwABC
        simpa [path, pD, List.append_assoc] using consec_of_repRL_R hm hb0
      · have hb1 : 1 ≤ b1 := by change 3 ≤ e1.stars.length at hge3; dsimp [b1]; omega
        have hp_eq : path = pA ++ (pB ++ pC ++ pD) := by simp [path, List.append_assoc]
        rw [hp_eq]; apply HasArmConsec.extend_suffix
        have h0 : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length] [] =
            some (-1, (([e0.stars.length] : List Nat).length : Int), [e_big.stars.length],
                  [e0.stars.length] ++ (2 + 2 * b1) :: [e2.stars.length]) := by
          rw [← hdb1]; rfl
        simpa [pA] using consec_of_repRL_R h0 hb1
      · have hb2 : 1 ≤ b2 := by change 3 ≤ e2.stars.length at hge3; dsimp [b2]; omega
        apply HasArmConsec.extend_suffix
        have hm : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, e1.stars.length, e2.stars.length] (pA ++ pB) =
            some (0, (([e0.stars.length, 1] : List Nat).length : Int), [3],
                  [e0.stars.length, 1] ++ (2 + 2 * b2) :: []) := by
          rw [← hdb2]; exact hwAB
        simpa [pC] using consec_of_repRL_R hm hb2
  }⟩

private theorem gadget_G7_sound {src : List BranchA}
    (e_big e0 o0 e1 : BranchA)
    (hbig : 4 ≤ e_big.stars.length ∧ e_big.stars.length % 2 = 0)
    (he0 : 2 ≤ e0.stars.length ∧ e0.stars.length % 2 = 0)
    (ho0 : 1 ≤ o0.stars.length ∧ o0.stars.length % 2 = 1)
    (he1 : 2 ≤ e1.stars.length ∧ e1.stars.length % 2 = 0)
    (hperm : ListPerm src [e_big, e0, o0, e1]) :
    Nonempty (Stage2Result src) := by
  let a := (e_big.stars.length - 4) / 2
  let b0 := (e0.stars.length - 2) / 2
  let b1 := (o0.stars.length - 1) / 2
  let b2 := (e1.stars.length - 2) / 2
  have hda : e_big.stars.length = 4 + 2 * a := by dsimp [a]; omega
  have hdb0 : e0.stars.length = 2 + 2 * b0 := by dsimp [b0]; omega
  have hdb1 : o0.stars.length = 1 + 2 * b1 := by dsimp [b1]; omega
  have hdb2 : e1.stars.length = 2 + 2 * b2 := by dsimp [b2]; omega
  let pA := repPair .R .L b1 ++ [.R]
  let pB := repPair .U .D a ++ [.D]
  let pC := repPair .R .L b0 ++ [.R, .L, .U, .U]
  let pD := repPair .R .L b2 ++ [.R, .L, .U]
  let path := ((pA ++ pB) ++ pC) ++ pD
  have hwA : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length] pA =
      some (0, 1, [e_big.stars.length], [e0.stars.length, 0, e1.stars.length]) := by
    dsimp [pA]; rw [hdb1, simWalk_repRL_1]; rfl
  have hwAB : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length] (pA ++ pB) =
      some (0, 0, [3], [e0.stars.length, 0, e1.stars.length]) := by
    rw [simWalk_append, hwA]; dsimp only
    dsimp [pB]; rw [hda, simWalk_repUD_0]; rfl
  have hwABC : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length] ((pA ++ pB) ++ pC) =
      some (0, 2, [1], [0, 0, e1.stars.length]) := by
    rw [simWalk_append, hwAB]; dsimp only
    dsimp [pC]; rw [hdb0, simWalk_repRL_0]; rfl
  have hw : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length] path =
      some (0, 3, [0], [0, 0, 0]) := by
    dsimp [path]; rw [simWalk_append, hwABC]; dsimp only
    dsimp [pD]; rw [hdb2, simWalk_repRL_2]; rfl
  refine ⟨{
    brL := [e_big]
    brR := [e0, o0, e1]
    v_start := 1
    u_f := 0
    v_f := 3
    ek := .R1
    zL := [0]
    zR := [0, 0, 0]
    path := path
    perm := hperm
    shape := Or.inr ⟨rfl, rfl⟩
    walk_ok := hw
    zL_zero := rfl
    zR_zero := rfl
    cu_eq := rfl
    cv_eq := rfl
    consecL := fun i hi _ => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      have hw_uu : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length]
          ((pA ++ pB) ++ (repPair .R .L b0 ++ [.R, .L])) =
          some (0, 0, [3], [0, 0, e1.stars.length]) := by
        rw [simWalk_append, hwAB]; dsimp only
        rw [hdb0, simWalk_repRL_0]; rfl
      simp only [List.map_cons, List.map_nil]
      exact ⟨(pA ++ pB) ++ (repPair .R .L b0 ++ [.R, .L]), pD, .UU, 0, 0, [3], [0, 0, e1.stars.length],
        by simp [path, pC, ConsecPat.moves, List.append_assoc], rfl, hw_uu, ⟨by omega, by omega⟩⟩
    consecR := fun j hj hge3 => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl
      · have hb0 : 1 ≤ b0 := by change 3 ≤ e0.stars.length at hge3; dsimp [b0]; omega
        apply HasArmConsec.extend_suffix
        have hm : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length] (pA ++ pB) =
            some (0, (([] : List Nat).length : Int), [3], [] ++ (2 + 2 * b0) :: [0, e1.stars.length]) := by
          rw [← hdb0]; exact hwAB
        simpa [pC] using consec_of_repRL_R hm hb0
      · have hb1 : 1 ≤ b1 := by change 3 ≤ o0.stars.length at hge3; dsimp [b1]; omega
        have hp_eq : path = pA ++ (pB ++ pC ++ pD) := by simp [path, List.append_assoc]
        rw [hp_eq]; apply HasArmConsec.extend_suffix
        have h0 : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length] [] =
            some (-1, (([e0.stars.length] : List Nat).length : Int), [e_big.stars.length],
                  [e0.stars.length] ++ (1 + 2 * b1) :: [e1.stars.length]) := by
          rw [← hdb1]; rfl
        simpa [pA] using consec_of_repRL_R h0 hb1
      · have hb2 : 1 ≤ b2 := by change 3 ≤ e1.stars.length at hge3; dsimp [b2]; omega
        have hm : simWalk (-1) 1 [e_big.stars.length] [e0.stars.length, o0.stars.length, e1.stars.length] ((pA ++ pB) ++ pC) =
            some (0, (([0, 0] : List Nat).length : Int), [1],
                  [0, 0] ++ (2 + 2 * b2) :: []) := by
          rw [← hdb2]; exact hwABC
        simpa [path, pD, List.append_assoc] using consec_of_repRL_R hm hb2
  }⟩

private theorem gadget_G6_sound {src : List BranchA}
    (o1 o2 o3 s0 s1 s2 s3 r4 : BranchA)
    (ho1 : 3 ≤ o1.stars.length ∧ o1.stars.length % 2 = 1)
    (ho2 : 3 ≤ o2.stars.length ∧ o2.stars.length % 2 = 1)
    (ho3 : 3 ≤ o3.stars.length ∧ o3.stars.length % 2 = 1)
    (hs0 : 1 ≤ s0.stars.length ∧ s0.stars.length % 2 = 1)
    (hs1 : 1 ≤ s1.stars.length ∧ s1.stars.length % 2 = 1)
    (hs2 : 1 ≤ s2.stars.length ∧ s2.stars.length % 2 = 1)
    (hs3 : 1 ≤ s3.stars.length ∧ s3.stars.length % 2 = 1)
    (hr4 : 3 ≤ r4.stars.length ∧ r4.stars.length % 2 = 1)
    (hperm : ListPerm src [o1, o2, o3, s0, s1, s2, s3, r4]) :
    Nonempty (Stage2Result src) := by
  let a0 := (o1.stars.length - 3) / 2
  let a1 := (o2.stars.length - 3) / 2
  let a2 := (o3.stars.length - 3) / 2
  let b0 := (s0.stars.length - 1) / 2
  let b1 := (s1.stars.length - 1) / 2
  let b2 := (s2.stars.length - 1) / 2
  let b3 := (s3.stars.length - 1) / 2
  let b4 := (r4.stars.length - 3) / 2
  have hda0 : o1.stars.length = 3 + 2 * a0 := by dsimp [a0]; omega
  have hda1 : o2.stars.length = 3 + 2 * a1 := by dsimp [a1]; omega
  have hda2 : o3.stars.length = 3 + 2 * a2 := by dsimp [a2]; omega
  have hdb0 : s0.stars.length = 1 + 2 * b0 := by dsimp [b0]; omega
  have hdb1 : s1.stars.length = 1 + 2 * b1 := by dsimp [b1]; omega
  have hdb2 : s2.stars.length = 1 + 2 * b2 := by dsimp [b2]; omega
  have hdb3 : s3.stars.length = 1 + 2 * b3 := by dsimp [b3]; omega
  have hdb4 : r4.stars.length = 3 + 2 * b4 := by dsimp [b4]; omega
  let qL0 := [o1.stars.length, o2.stars.length, o3.stars.length]
  let qR0 := [s0.stars.length, s1.stars.length, s2.stars.length, s3.stars.length, r4.stars.length]
  let p1 := repPair .R .L b1 ++ [.R]
  let p2 := repPair .U .D a0 ++ [.U, .U, .D]
  let p3 := repPair .R .L b2 ++ [.R]
  let p4 := repPair .U .D a1 ++ [.D, .D]
  let p5 := repPair .R .L b0 ++ [.R]
  let p6 := repPair .U .D a2 ++ [.U, .U, .U]
  let p7 := repPair .R .L b3 ++ [.L, .U]
  let p8 := repPair .R .L b4 ++ [.R, .R, .R]
  let path := ((((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7) ++ p8
  have hw1 : simWalk (-1) 1 qL0 qR0 p1 =
      some (0, 1, qL0, [s0.stars.length, 0, s2.stars.length, s3.stars.length, r4.stars.length]) := by
    dsimp [p1, qR0]; rw [hdb1, simWalk_repRL_1]; rfl
  have hw2 : simWalk (-1) 1 qL0 qR0 (p1 ++ p2) =
      some (0, 2, [0, o2.stars.length, o3.stars.length],
                  [s0.stars.length, 0, s2.stars.length, s3.stars.length, r4.stars.length]) := by
    rw [simWalk_append, hw1]; dsimp only
    dsimp [p2, qL0]; rw [hda0, simWalk_repUD_0]; rfl
  have hw3 : simWalk (-1) 1 qL0 qR0 ((p1 ++ p2) ++ p3) =
      some (1, 2, [0, o2.stars.length, o3.stars.length],
                  [s0.stars.length, 0, 0, s3.stars.length, r4.stars.length]) := by
    rw [simWalk_append, hw2]; dsimp only
    dsimp [p3]; rw [hdb2, simWalk_repRL_2]; rfl
  have hw4 : simWalk (-1) 1 qL0 qR0 (((p1 ++ p2) ++ p3) ++ p4) =
      some (1, 0, [0, 1, o3.stars.length],
                  [s0.stars.length, 0, 0, s3.stars.length, r4.stars.length]) := by
    rw [simWalk_append, hw3]; dsimp only
    dsimp [p4]; rw [hda1, simWalk_repUD_1]; rfl
  have hw5 : simWalk (-1) 1 qL0 qR0 ((((p1 ++ p2) ++ p3) ++ p4) ++ p5) =
      some (2, 0, [0, 1, o3.stars.length],
                  [0, 0, 0, s3.stars.length, r4.stars.length]) := by
    rw [simWalk_append, hw4]; dsimp only
    dsimp [p5]; rw [hdb0, simWalk_repRL_0]; rfl
  have hw6 : simWalk (-1) 1 qL0 qR0 (((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) =
      some (2, 3, [0, 1, 0], [0, 0, 0, s3.stars.length, r4.stars.length]) := by
    rw [simWalk_append, hw5]; dsimp only
    dsimp [p6]; rw [hda2, simWalk_repUD_2]; rfl
  have hw7 : simWalk (-1) 1 qL0 qR0 ((((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7) =
      some (1, 4, [0, 0, 0], [0, 0, 0, 0, r4.stars.length]) := by
    rw [simWalk_append, hw6]; dsimp only
    dsimp [p7]; rw [hdb3, simWalk_repRL_3]; rfl
  have hw : simWalk (-1) 1 qL0 qR0 path = some (4, 4, [0, 0, 0], [0, 0, 0, 0, 0]) := by
    dsimp [path]; rw [simWalk_append, hw7]; dsimp only
    dsimp [p8]; rw [hdb4, simWalk_repRL_4]; rfl
  refine ⟨{
    brL := [o1, o2, o3]
    brR := [s0, s1, s2, s3, r4]
    v_start := 1
    u_f := 4
    v_f := 4
    ek := .L2E
    zL := [0, 0, 0]
    zR := [0, 0, 0, 0, 0]
    path := path
    perm := hperm
    shape := Or.inr ⟨rfl, rfl⟩
    walk_ok := hw
    zL_zero := rfl
    zR_zero := rfl
    cu_eq := rfl
    cv_eq := rfl
    consecL := fun i hi _ => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by simp at hi; omega) with rfl | rfl | rfl
      · have hw_p : simWalk (-1) 1 qL0 qR0 (p1 ++ repPair .U .D a0) =
            some (0, 1, [3, o2.stars.length, o3.stars.length],
                  [s0.stars.length, 0, s2.stars.length, s3.stars.length, r4.stars.length]) := by
          rw [simWalk_append, hw1]; dsimp only
          have h := simWalk_repUD_0 [o2.stars.length, o3.stars.length]
            [s0.stars.length, 0, s2.stars.length, s3.stars.length, r4.stars.length] 1 3 a0 []
          simp only [List.append_nil] at h
          dsimp [qL0]; rw [hda0, h]; rfl
        exact ⟨p1 ++ repPair .U .D a0, [.D] ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8, .UU,
          0, 1, [3, o2.stars.length, o3.stars.length],
          [s0.stars.length, 0, s2.stars.length, s3.stars.length, r4.stars.length],
          by simp [path, p2, ConsecPat.moves, List.append_assoc], rfl, hw_p, ⟨by omega, by omega⟩⟩
      · have hw_p : simWalk (-1) 1 qL0 qR0 (((p1 ++ p2) ++ p3) ++ repPair .U .D a1) =
            some (1, 2, [0, 3, o3.stars.length],
                  [s0.stars.length, 0, 0, s3.stars.length, r4.stars.length]) := by
          rw [simWalk_append, hw3]; dsimp only
          have h := simWalk_repUD_1 0 [o3.stars.length]
            [s0.stars.length, 0, 0, s3.stars.length, r4.stars.length] 2 3 a1 []
          simp only [List.append_nil] at h
          rw [hda1, h]; rfl
        exact ⟨((p1 ++ p2) ++ p3) ++ repPair .U .D a1, p5 ++ p6 ++ p7 ++ p8, .DD,
          1, 2, [0, 3, o3.stars.length],
          [s0.stars.length, 0, 0, s3.stars.length, r4.stars.length],
          by simp [path, p4, ConsecPat.moves, List.append_assoc], rfl, hw_p, ⟨by omega, by omega⟩⟩
      · have hw_p : simWalk (-1) 1 qL0 qR0 (((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ repPair .U .D a2) =
            some (2, 0, [0, 1, 3], [0, 0, 0, s3.stars.length, r4.stars.length]) := by
          rw [simWalk_append, hw5]; dsimp only
          have h := simWalk_repUD_2 0 1 [] [0, 0, 0, s3.stars.length, r4.stars.length] 0 3 a2 []
          simp only [List.append_nil] at h
          rw [hda2, h]; rfl
        exact ⟨((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ repPair .U .D a2, [.U] ++ p7 ++ p8, .UU,
          2, 0, [0, 1, 3], [0, 0, 0, s3.stars.length, r4.stars.length],
          by simp [path, p6, ConsecPat.moves, List.append_assoc], rfl, hw_p, ⟨by omega, by omega⟩⟩
    consecR := fun j hj hge3 => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by simp at hj; omega) with rfl | rfl | rfl | rfl | rfl
      · have hb0 : 1 ≤ b0 := by change 3 ≤ s0.stars.length at hge3; dsimp [b0]; omega
        have hp_eq : path = ((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ (p6 ++ p7 ++ p8) := by
          simp [path, List.append_assoc]
        rw [hp_eq]; apply HasArmConsec.extend_suffix
        have hm : simWalk (-1) 1 qL0 qR0 (((p1 ++ p2) ++ p3) ++ p4) =
            some (1, (([] : List Nat).length : Int), [0, 1, o3.stars.length],
                  [] ++ (1 + 2 * b0) :: [0, 0, s3.stars.length, r4.stars.length]) := by
          rw [← hdb0]; exact hw4
        simpa [p5] using consec_of_repRL_R hm hb0
      · have hb1 : 1 ≤ b1 := by change 3 ≤ s1.stars.length at hge3; dsimp [b1]; omega
        have hp_eq : path = p1 ++ (p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8) := by
          simp [path, List.append_assoc]
        rw [hp_eq]; apply HasArmConsec.extend_suffix
        have h0 : simWalk (-1) 1 qL0 qR0 [] =
            some (-1, (([s0.stars.length] : List Nat).length : Int), qL0,
                  [s0.stars.length] ++ (1 + 2 * b1) :: [s2.stars.length, s3.stars.length, r4.stars.length]) := by
          rw [← hdb1]; rfl
        simpa [p1] using consec_of_repRL_R h0 hb1
      · have hb2 : 1 ≤ b2 := by change 3 ≤ s2.stars.length at hge3; dsimp [b2]; omega
        have hp_eq : path = ((p1 ++ p2) ++ p3) ++ (p4 ++ p5 ++ p6 ++ p7 ++ p8) := by
          simp [path, List.append_assoc]
        rw [hp_eq]; apply HasArmConsec.extend_suffix
        have hm : simWalk (-1) 1 qL0 qR0 (p1 ++ p2) =
            some (0, (([s0.stars.length, 0] : List Nat).length : Int), [0, o2.stars.length, o3.stars.length],
                  [s0.stars.length, 0] ++ (1 + 2 * b2) :: [s3.stars.length, r4.stars.length]) := by
          rw [← hdb2]; exact hw2
        simpa [p3] using consec_of_repRL_R hm hb2
      · have hb3 : 1 ≤ b3 := by change 3 ≤ s3.stars.length at hge3; dsimp [b3]; omega
        apply HasArmConsec.extend_suffix
        have hm : simWalk (-1) 1 qL0 qR0 (((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) =
            some (2, (([0, 0, 0] : List Nat).length : Int), [0, 1, 0],
                  [0, 0, 0] ++ (1 + 2 * b3) :: [r4.stars.length]) := by
          rw [← hdb3]; exact hw6
        simpa [p7] using consec_of_repRL_L hm hb3
      · have hw_p : simWalk (-1) 1 qL0 qR0 (((((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7) ++ repPair .R .L b4) =
            some (1, 4, [0, 0, 0], [0, 0, 0, 0, 3]) := by
          rw [simWalk_append, hw7]; dsimp only
          have h := simWalk_repRL_4 1 [0, 0, 0] 0 0 0 0 [] 3 b4 []
          simp only [List.append_nil] at h
          rw [hdb4, h]; rfl
        exact ⟨((((((p1 ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7) ++ repPair .R .L b4, [.R], .RR,
          1, 4, [0, 0, 0], [0, 0, 0, 0, 3],
          by simp [path, p8, ConsecPat.moves, List.append_assoc], rfl, hw_p, ⟨by omega, by omega⟩⟩
  }⟩

private theorem filter_map_tc {α β : Type} (f : α → β) (p : β → Bool) :
    (xs : List α) → (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.filter_cons]
      by_cases hp : p (f x) = true
      · simp [hp, filter_map_tc f p xs]
      · have hf : p (f x) = false := Bool.eq_false_iff.mpr hp
        simp [hf, filter_map_tc f p xs]

/-- **Stage-2 Zero-Gap Skeleton Soundness (`stage2_zero_gap_sound`)**:
    Every `branches : List BranchA` whose degree list `ds = branches.map (·.stars.length)`
    satisfies `Stage2Admissible ds` admits a zero-gap `c = 0` Stage-2 construction with
    same-side consecutive-pair `ConsecPat` certificates on every arm of degree `≥ 3`! -/
theorem stage2_zero_gap_sound (branches : List BranchA)
    (hadm : Stage2Admissible (branches.map (·.stars.length))) :
    Nonempty (Stage2Result branches) := by
  rcases hadm with ⟨hD3, hpos_all, hcases⟩
  simp only [List.length_map] at hD3
  have hposB : ∀ B ∈ branches, 1 ≤ B.stars.length := fun B hB =>
    hpos_all B.stars.length (List.mem_map.mpr ⟨B, hB, rfl⟩)
  let isOdd : BranchA → Bool := fun B => B.stars.length % 2 == 1
  let odds := branches.filter isOdd
  let evens := branches.filter (fun B => !isOdd B)
  have hpart : ListPerm branches (odds ++ evens) := ListPerm.partition isOdd branches
  have hlen_tot : odds.length + evens.length = branches.length := by
    have := hpart.length_eq; simp at this; omega
  have hodds_prop : ∀ B ∈ odds, 1 ≤ B.stars.length ∧ B.stars.length % 2 = 1 := by
    intro B hB
    obtain ⟨hmem, hp⟩ := List.mem_filter.mp hB
    exact ⟨hposB B hmem, beq_iff_eq.mp hp⟩
  have hevens_prop : ∀ B ∈ evens, 2 ≤ B.stars.length ∧ B.stars.length % 2 = 0 := by
    intro B hB
    obtain ⟨hmem, hp⟩ := List.mem_filter.mp hB
    have hp1 := hposB B hmem
    have hno : ¬(B.stars.length % 2 = 1) := by
      intro h1; have hbt : isOdd B = true := beq_iff_eq.mpr h1
      rw [hbt] at hp; cases hp
    exact ⟨by omega, by omega⟩
  have hodds_len : ((branches.map (·.stars.length)).filter (· % 2 == 1)).length = odds.length := by
    rw [filter_map_tc]; simp [odds, isOdd]
  have hevens_len : ((branches.map (·.stars.length)).filter (· % 2 == 0)).length = evens.length := by
    rw [filter_map_tc]; simp only [List.length_map]
    congr 1; apply List.filter_congr
    intro B _; dsimp [isOdd]
    by_cases h1 : B.stars.length % 2 = 1
    · have ht : (B.stars.length % 2 == 1) = true := beq_iff_eq.mpr h1
      have hf : (B.stars.length % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [ht, hf]; rfl
    · have hf : (B.stars.length % 2 == 1) = false := beq_eq_false_iff_ne.mpr h1
      have ht : (B.stars.length % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      rw [hf, ht]; rfl
  rcases hcases with hoddD | hG1 | hG2 | hG3 | hG5 | hG7 | hG6
  · -- Odd `D ≥ 3`
    simp only [List.length_map] at hoddD
    obtain ⟨res, _⟩ := oddTail_sound (odds.length + evens.length) odds evens (Nat.le_refl _)
      (by omega) (by omega) hodds_prop hevens_prop
    exact ⟨{ res with perm := hpart.trans res.perm }⟩
  · -- `G1`: `≥ 1` even, `≥ 2` odd, `∃ odd ≥ 3` (only needed when `D` is even; if `D` is odd, `oddTail` also works!)
    by_cases hoddD : branches.length % 2 = 1
    · obtain ⟨res, _⟩ := oddTail_sound (odds.length + evens.length) odds evens (Nat.le_refl _)
        (by omega) (by omega) hodds_prop hevens_prop
      exact ⟨{ res with perm := hpart.trans res.perm }⟩
    · rcases hG1 with ⟨⟨de, hde_mem, hde_ev⟩, h2odds, ⟨do_, hdo_mem, hdo_odd, hdo_3⟩⟩
      rw [hodds_len] at h2odds
      obtain ⟨Be, hBe, rfl⟩ := List.mem_map.mp hde_mem
      have hBe_ev : Be ∈ evens := List.mem_filter.mpr ⟨hBe, by
        dsimp [isOdd]; rw [beq_eq_false_iff_ne.mpr (by omega)]; rfl⟩
      cases hev_eq : evens with
      | nil => rw [hev_eq] at hBe_ev; cases hBe_ev
      | cons e_one evens' =>
          obtain ⟨Bo, hBo, hBo_eq⟩ := List.mem_map.mp hdo_mem
          have hBo_in : Bo ∈ odds := List.mem_filter.mpr ⟨hBo, beq_iff_eq.mpr (by omega)⟩
          have hex_o := ListPerm.extract (fun (B : BranchA) => decide (3 ≤ B.stars.length)) odds
            ⟨Bo, hBo_in, decide_eq_true_iff.mpr (by omega)⟩
          rcases hex_o with ⟨o_big, odds1, ho_big3, hp_odds⟩
          have hlen_o1 : 1 ≤ odds1.length := by have := hp_odds.length_eq; simp at this; omega
          cases hod1 : odds1 with
          | nil => rw [hod1] at hlen_o1; simp at hlen_o1
          | cons o_sm odds' =>
              rw [hod1] at hp_odds
              have hrem_odd : (odds'.length + evens'.length) % 2 = 1 ∧ 1 ≤ odds'.length + evens'.length := by
                have ho_len := hp_odds.length_eq
                rw [hev_eq] at hlen_tot
                simp at ho_len hlen_tot
                omega
              have ho_big_mem : o_big ∈ odds := (hp_odds.mem_iff o_big).mpr List.mem_cons_self
              have ho_sm_mem : o_sm ∈ odds :=
                (hp_odds.mem_iff o_sm).mpr (List.mem_cons_of_mem _ List.mem_cons_self)
              obtain ⟨sub, hvs0⟩ := oddTail_sound (odds'.length + evens'.length) odds' evens'
                (Nat.le_refl _) hrem_odd.2 hrem_odd.1
                (fun B hB => hodds_prop B ((hp_odds.mem_iff B).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB))))
                (fun B hB => hevens_prop B (by rw [hev_eq]; exact List.mem_cons_of_mem _ hB))
              have hperm0 : ListPerm branches ([o_big, e_one, o_sm] ++ (odds' ++ evens')) := by
                have h1 : ListPerm (odds ++ evens) ((o_big :: o_sm :: odds') ++ (e_one :: evens')) := by
                  rw [hev_eq]; exact ListPerm.append hp_odds (ListPerm.refl _)
                have h2 : ListPerm ((o_big :: o_sm :: odds') ++ (e_one :: evens'))
                    (o_big :: e_one :: o_sm :: (odds' ++ evens')) := by
                  simp only [List.cons_append]
                  apply ListPerm.cons o_big
                  exact (ListPerm.cons o_sm (ListPerm.moveToFront_middle odds' e_one evens')).trans
                    (ListPerm.swap o_sm e_one (odds' ++ evens'))
                exact (hpart.trans h1).trans h2
              exact gadget_G1_sound o_big e_one o_sm
                ⟨decide_eq_true_iff.mp ho_big3, (hodds_prop o_big ho_big_mem).2⟩
                (hevens_prop e_one (by rw [hev_eq]; exact List.mem_cons_self))
                (hodds_prop o_sm ho_sm_mem) sub hvs0 hperm0
  · -- `G2`: `6 ≤ D ∧ 5 ≤ evens.length`
    by_cases hoddD : branches.length % 2 = 1
    · obtain ⟨res, _⟩ := oddTail_sound (odds.length + evens.length) odds evens (Nat.le_refl _)
        (by omega) (by omega) hodds_prop hevens_prop
      exact ⟨{ res with perm := hpart.trans res.perm }⟩
    · rcases hG2 with ⟨hD6, h5ev⟩
      simp only [List.length_map] at hD6
      rw [hevens_len] at h5ev
      match hev_eq : evens with
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
          rw [hev_eq] at h5ev; simp at h5ev
      | e0 :: e1 :: e2 :: e3 :: e4 :: evens' =>
          have hrem : (odds.length + evens'.length) % 2 = 1 ∧ 1 ≤ odds.length + evens'.length := by
            rw [hev_eq] at hlen_tot; simp at hlen_tot; omega
          obtain ⟨sub, hvs0⟩ := oddTail_sound (odds.length + evens'.length) odds evens'
            (Nat.le_refl _) hrem.2 hrem.1 hodds_prop
            (fun B hB => hevens_prop B (by
              rw [hev_eq]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB))))))
          have hperm0 : ListPerm branches ([e0, e1, e2, e3, e4] ++ (odds ++ evens')) := by
            have hmid : ListPerm (odds ++ ([e0, e1, e2, e3, e4] ++ evens'))
                ([e0, e1, e2, e3, e4] ++ (odds ++ evens')) := by
              have move5 : ∀ (xs : List BranchA),
                  ListPerm (xs ++ ([e0, e1, e2, e3, e4] ++ evens'))
                    ([e0, e1, e2, e3, e4] ++ (xs ++ evens')) := by
                intro xs; induction xs with
                | nil => exact ListPerm.refl _
                | cons x xs' ihx =>
                    simp only [List.cons_append]
                    exact (ListPerm.cons x ihx).trans
                      (ListPerm.moveToFront_middle [e0, e1, e2, e3, e4] x (xs' ++ evens')).symm
              exact move5 odds
            have hev_app : odds ++ evens = odds ++ ([e0, e1, e2, e3, e4] ++ evens') := by
              rw [hev_eq]; rfl
            rw [hev_app] at hpart
            exact hpart.trans hmid
          have he_mem : ∀ x ∈ [e0, e1, e2, e3, e4], x ∈ evens := by
            intro x hx; rw [hev_eq]
            simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
          exact gadget_G2_sound e0 e1 e2 e3 e4
            (hevens_prop e0 (he_mem e0 (by simp)))
            (hevens_prop e1 (he_mem e1 (by simp)))
            (hevens_prop e2 (he_mem e2 (by simp)))
            (hevens_prop e3 (he_mem e3 (by simp)))
            (hevens_prop e4 (he_mem e4 (by simp)))
            sub hvs0 hperm0
  · -- `G3`: `6 ≤ D ∧ 3 ≤ evens.length ∧ 2 ≤ odds.length`
    by_cases hoddD : branches.length % 2 = 1
    · obtain ⟨res, _⟩ := oddTail_sound (odds.length + evens.length) odds evens (Nat.le_refl _)
        (by omega) (by omega) hodds_prop hevens_prop
      exact ⟨{ res with perm := hpart.trans res.perm }⟩
    · rcases hG3 with ⟨hD6, h3ev, h2od⟩
      simp only [List.length_map] at hD6
      rw [hevens_len] at h3ev; rw [hodds_len] at h2od
      match hev_eq : evens, hod_eq : odds with
      | [], _ | [_], _ | [_, _], _ => rw [hev_eq] at h3ev; simp at h3ev
      | _, [] | _, [_] => rw [hod_eq] at h2od; simp at h2od
      | e0 :: e1 :: e2 :: evens', o0 :: o1 :: odds' =>
          have hrem : (odds'.length + evens'.length) % 2 = 1 ∧ 1 ≤ odds'.length + evens'.length := by
            rw [hev_eq, hod_eq] at hlen_tot; simp at hlen_tot; omega
          obtain ⟨sub, hvs0⟩ := oddTail_sound (odds'.length + evens'.length) odds' evens'
            (Nat.le_refl _) hrem.2 hrem.1
            (fun B hB => hodds_prop B (by rw [hod_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)))
            (fun B hB => hevens_prop B (by rw [hev_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB))))
          have hperm0 : ListPerm branches ([e0, e1, o0, e2, o1] ++ (odds' ++ evens')) := by
            have h1 : ListPerm (odds ++ evens) (([o0, o1] ++ odds') ++ ([e0, e1, e2] ++ evens')) := by
              rw [hod_eq, hev_eq]; exact ListPerm.refl _
            have h2 : ListPerm (([o0, o1] ++ odds') ++ ([e0, e1, e2] ++ evens'))
                ([o0, o1, e0, e1, e2] ++ (odds' ++ evens')) := by
              simp only [List.cons_append, List.nil_append]
              apply ListPerm.cons o0; apply ListPerm.cons o1
              have move3 : ∀ (xs : List BranchA),
                  ListPerm (xs ++ (e0 :: e1 :: e2 :: evens'))
                    ([e0, e1, e2] ++ (xs ++ evens')) := by
                intro xs; induction xs with
                | nil => exact ListPerm.refl _
                | cons x xs' ihx =>
                    simp only [List.cons_append]
                    exact (ListPerm.cons x ihx).trans
                      (ListPerm.moveToFront_middle [e0, e1, e2] x (xs' ++ evens')).symm
              exact move3 odds'
            have h3 : ListPerm ([o0, o1, e0, e1, e2] ++ (odds' ++ evens'))
                ([e0, e1, o0, e2, o1] ++ (odds' ++ evens')) := by
              refine ListPerm.append_right (odds' ++ evens') ?_
              have s1 : ListPerm [o0, o1, e0, e1, e2] (e0 :: [o0, o1, e1, e2]) :=
                ListPerm.moveToFront_middle [o0, o1] e0 [e1, e2]
              have s2 : ListPerm [o0, o1, e1, e2] (e1 :: [o0, o1, e2]) :=
                ListPerm.moveToFront_middle [o0, o1] e1 [e2]
              have s3 : ListPerm [o0, o1, e2] [o0, e2, o1] :=
                ListPerm.cons o0 (ListPerm.swap o1 e2 [])
              exact s1.trans (ListPerm.cons e0 (s2.trans (ListPerm.cons e1 s3)))
            exact ((hpart.trans h1).trans h2).trans h3
          exact gadget_G3_sound e0 e1 o0 e2 o1
            (hevens_prop e0 (by rw [hev_eq]; simp))
            (hevens_prop e1 (by rw [hev_eq]; simp))
            (hodds_prop o0 (by rw [hod_eq]; simp))
            (hevens_prop e2 (by rw [hev_eq]; simp))
            (hodds_prop o1 (by rw [hod_eq]; simp))
            sub hvs0 hperm0
  · -- `G5`: `D = 4`, all 4 even, `∃ even ≥ 4`
    rcases hG5 with ⟨hD4, hall_ev, ⟨de, hde_mem, hde4⟩⟩
    simp only [List.length_map] at hD4
    have hodds_nil : odds = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro B hB
      have h1 := (hodds_prop B hB).2
      have h0 := hall_ev B.stars.length (List.mem_map.mpr ⟨B, (List.mem_filter.mp hB).1, rfl⟩)
      omega
    obtain ⟨Be, hBe, hBe_eq⟩ := List.mem_map.mp hde_mem
    have hBe_ev : Be ∈ evens := List.mem_filter.mpr ⟨hBe, by
      have h0 := hall_ev Be.stars.length (List.mem_map.mpr ⟨Be, hBe, rfl⟩)
      dsimp [isOdd]; rw [beq_eq_false_iff_ne.mpr (by omega)]; rfl⟩
    have hex_ev := ListPerm.extract (fun (B : BranchA) => decide (4 ≤ B.stars.length)) evens
      ⟨Be, hBe_ev, decide_eq_true_iff.mpr (by omega)⟩
    rcases hex_ev with ⟨e_big, rest3, hbig4, hp_ev⟩
    have hlen3 : rest3.length = 3 := by
      have h1 := hp_ev.length_eq
      rw [hodds_nil] at hlen_tot
      simp at h1 hlen_tot; omega
    match hr3 : rest3 with
    | [e0, e1, e2] =>
        have hperm0 : ListPerm branches [e_big, e0, e1, e2] := by
          rw [hodds_nil, List.nil_append] at hpart
          exact hpart.trans hp_ev
        exact gadget_G5_sound e_big e0 e1 e2
          ⟨decide_eq_true_iff.mp hbig4, (hevens_prop e_big ((hp_ev.mem_iff e_big).mpr (by simp))).2⟩
          (hevens_prop e0 ((hp_ev.mem_iff e0).mpr (by simp)))
          (hevens_prop e1 ((hp_ev.mem_iff e1).mpr (by simp)))
          (hevens_prop e2 ((hp_ev.mem_iff e2).mpr (by simp)))
          hperm0
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
        simp at hlen3
  · -- `G7`: `D = 4`, 3 even + 1 odd, `∃ even ≥ 4`
    rcases hG7 with ⟨hD4, hev3, hod1, ⟨de, hde_mem, hde_ev, hde4⟩⟩
    simp only [List.length_map] at hD4
    rw [hevens_len] at hev3; rw [hodds_len] at hod1
    obtain ⟨Be, hBe, hBe_eq⟩ := List.mem_map.mp hde_mem
    have hBe_ev : Be ∈ evens := List.mem_filter.mpr ⟨hBe, by
      dsimp [isOdd]; rw [beq_eq_false_iff_ne.mpr (by omega)]; rfl⟩
    have hex_ev := ListPerm.extract (fun (B : BranchA) => decide (4 ≤ B.stars.length)) evens
      ⟨Be, hBe_ev, decide_eq_true_iff.mpr (by omega)⟩
    rcases hex_ev with ⟨e_big, rest2, hbig4, hp_ev⟩
    have hlen2 : rest2.length = 2 := by have := hp_ev.length_eq; simp at this; omega
    cases hod_eq : odds with
    | nil => rw [hod_eq] at hod1; simp at hod1
    | cons o0 odds_tail =>
      cases hod_tl : odds_tail with
      | cons _ _ => rw [hod_eq, hod_tl] at hod1; simp at hod1
      | nil =>
        cases hr2 : rest2 with
        | nil => rw [hr2] at hlen2; simp at hlen2
        | cons e0 r2_tl =>
          cases hr2_tl : r2_tl with
          | nil => rw [hr2, hr2_tl] at hlen2; simp at hlen2
          | cons e1 r2_tl2 =>
            cases hr2_tl2 : r2_tl2 with
            | cons _ _ => rw [hr2, hr2_tl, hr2_tl2] at hlen2; simp at hlen2
            | nil =>
              rw [hr2, hr2_tl, hr2_tl2] at hp_ev
              have hperm0 : ListPerm branches [e_big, e0, o0, e1] := by
                have h1 : ListPerm (odds ++ evens) ([o0] ++ [e_big, e0, e1]) := by
                  rw [hod_eq, hod_tl]; exact ListPerm.append (ListPerm.refl _) hp_ev
                have h2 : ListPerm [o0, e_big, e0, e1] [e_big, e0, o0, e1] :=
                  (ListPerm.swap o0 e_big [e0, e1]).trans (ListPerm.cons e_big (ListPerm.swap o0 e0 [e1]))
                exact (hpart.trans h1).trans h2
              exact gadget_G7_sound e_big e0 o0 e1
                ⟨decide_eq_true_iff.mp hbig4, (hevens_prop e_big ((hp_ev.mem_iff e_big).mpr (by simp))).2⟩
                (hevens_prop e0 ((hp_ev.mem_iff e0).mpr (by simp)))
                (hodds_prop o0 (by rw [hod_eq]; simp))
                (hevens_prop e1 ((hp_ev.mem_iff e1).mpr (by simp)))
                hperm0
  · -- `G6`: `D = 8`, all 8 odd, `≥ 4` with `d ≥ 3`
    rcases hG6 with ⟨hD8, hall_od, h4big⟩
    simp only [List.length_map] at hD8
    have hevens_nil : evens = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro B hB
      have h0 := (hevens_prop B hB).2
      have h1 := hall_od B.stars.length (List.mem_map.mpr ⟨B, (List.mem_filter.mp hB).1, rfl⟩)
      omega
    have hodds8 : odds.length = 8 := by rw [hevens_nil] at hlen_tot; simp at hlen_tot; omega
    have hbigs_ex : ∃ bigs smalls : List BranchA,
        bigs = odds.filter (fun B => decide (3 ≤ B.stars.length)) ∧
        smalls = odds.filter (fun B => !decide (3 ≤ B.stars.length)) := ⟨_, _, rfl, rfl⟩
    rcases hbigs_ex with ⟨bigs, smalls, hbigs_def, hsmalls_def⟩
    have hp_bs : ListPerm odds (bigs ++ smalls) := by
      rw [hbigs_def, hsmalls_def]
      exact ListPerm.partition (fun B => decide (3 ≤ B.stars.length)) odds
    have hbigs4 : 4 ≤ bigs.length := by
      have hfl : ((branches.map (·.stars.length)).filter (fun d => decide (3 ≤ d))).length =
          (branches.filter (fun B => decide (3 ≤ B.stars.length))).length := by
        rw [filter_map_tc]; simp
      have hall_in_odds : branches.filter (fun B => decide (3 ≤ B.stars.length)) = bigs := by
        rw [hbigs_def]; dsimp [odds]
        rw [List.filter_filter]
        apply List.filter_congr
        intro B hB
        have h1 := hall_od B.stars.length (List.mem_map.mpr ⟨B, hB, rfl⟩)
        have ht : isOdd B = true := beq_iff_eq.mpr h1
        simp [ht]
      rw [hfl, hall_in_odds] at h4big
      exact h4big
    cases hb_eq : bigs with
    | nil => rw [hb_eq] at hbigs4; simp at hbigs4
    | cons o1 b1 =>
      cases hb1 : b1 with
      | nil => rw [hb_eq, hb1] at hbigs4; simp at hbigs4
      | cons o2 b2 =>
        cases hb2 : b2 with
        | nil => rw [hb_eq, hb1, hb2] at hbigs4; simp at hbigs4
        | cons o3 b3 =>
          cases hb3 : b3 with
          | nil => rw [hb_eq, hb1, hb2, hb3] at hbigs4; simp at hbigs4
          | cons r4 bigs' =>
            have hrem_ex : ∃ rem4 : List BranchA, rem4 = bigs' ++ smalls := ⟨_, rfl⟩
            rcases hrem_ex with ⟨rem4, hrem_def⟩
            have hrem4_len : rem4.length = 4 := by
              have hl := hp_bs.length_eq
              rw [hb_eq, hb1, hb2, hb3] at hl
              rw [hrem_def]; simp at hl ⊢; omega
            match hr4_eq : rem4 with
            | [s0, s1, s2, s3] =>
                have hp_odds8 : ListPerm odds [o1, o2, o3, s0, s1, s2, s3, r4] := by
                  have h1 : ListPerm odds ([o1, o2, o3, r4] ++ [s0, s1, s2, s3]) := by
                    have heq_bs : bigs ++ smalls = [o1, o2, o3, r4] ++ [s0, s1, s2, s3] := by
                      rw [hb_eq, hb1, hb2, hb3]
                      simp only [List.cons_append, List.nil_append, ← hrem_def]
                    rw [heq_bs] at hp_bs
                    exact hp_bs
                  have h2 : ListPerm [o1, o2, o3, r4, s0, s1, s2, s3] [o1, o2, o3, s0, s1, s2, s3, r4] := by
                    apply ListPerm.cons o1; apply ListPerm.cons o2; apply ListPerm.cons o3
                    exact (ListPerm.moveToFront_middle [s0, s1, s2, s3] r4 []).symm
                  exact h1.trans h2
                have hperm0 : ListPerm branches [o1, o2, o3, s0, s1, s2, s3, r4] := by
                  rw [hevens_nil, List.append_nil] at hpart
                  exact hpart.trans hp_odds8
                have hbig_prop : ∀ B ∈ [o1, o2, o3, r4], 3 ≤ B.stars.length ∧ B.stars.length % 2 = 1 := by
                  intro B hB
                  have hin : B ∈ bigs := by
                    rw [hb_eq, hb1, hb2, hb3]; simp at hB
                    rcases hB with rfl | rfl | rfl | rfl <;> simp
                  rw [hbigs_def] at hin
                  obtain ⟨ho, hd⟩ := List.mem_filter.mp hin
                  exact ⟨decide_eq_true_iff.mp hd, (hodds_prop B ho).2⟩
                have hsm_prop : ∀ B ∈ [s0, s1, s2, s3], 1 ≤ B.stars.length ∧ B.stars.length % 2 = 1 := by
                  intro B hB
                  have hin : B ∈ odds := (hp_odds8.mem_iff B).mpr (by
                    simp at hB; rcases hB with rfl | rfl | rfl | rfl <;> simp)
                  exact hodds_prop B hin
                exact gadget_G6_sound o1 o2 o3 s0 s1 s2 s3 r4
                  (hbig_prop o1 (by simp)) (hbig_prop o2 (by simp)) (hbig_prop o3 (by simp))
                  (hsm_prop s0 (by simp)) (hsm_prop s1 (by simp))
                  (hsm_prop s2 (by simp)) (hsm_prop s3 (by simp))
                  (hbig_prop r4 (by simp)) hperm0
            | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
                simp at hrem4_len


end TwoCursor
end GracefulDiam6
