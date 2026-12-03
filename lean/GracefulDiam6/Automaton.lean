import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Stage2
import GracefulDiam6.Theorems1

namespace GracefulDiam6

/-!
# Lemma 7 (4-State Reflection-Transfer Automaton) & Shared Helpers for Theorems 2A–2C

Lightweight standalone module (zero dependency on `Theorems1B` or `Obstructions`), containing:
- `BagExtends.refl`, `AssignedSlice.nil`
- Lemma 7: `AutoState`, `autoBal`, `autoStepOddState`, `autoTransition`, `AutoInv`, `lemma7_runGroup`
- Shared helpers: `listLookup`, `sortBranchStarsOddFirst`, `RootedH3Tree.zeroCentered_of_sortAllBranchStars`,
  `mem_altChainL_iff`, `mem_altChainR_iff`, `mem_slice_iff_of_nodup`
-/

/-! ## 0. Small General Helpers -/

private theorem assignedSlice_reindex_local {n : Nat} {st0 st1 : BagState n} {ds ds' : List Nat}
    {P : Fin (n + 1) → Prop} (e : Equiv (Fin ds.length) (Fin ds'.length))
    (hds : ∀ i, ds'[e.toFun i] = ds[i]) (h : AssignedSlice st0 st1 ds' P) :
    AssignedSlice st0 st1 ds P := by
  obtain ⟨hext, lbls', kids', hinj', hP', hlen', hnd', hpar'⟩ := h
  exact ⟨hext, fun i => lbls' (e.toFun i), fun i => kids' (e.toFun i),
    fun i1 i2 heq => e.bijective.1 (hinj' _ _ heq), fun i => hP' (e.toFun i),
    fun i => by rw [hlen' (e.toFun i), hds i], fun i => hnd' (e.toFun i), fun i x hx => hpar' (e.toFun i) x hx⟩

private theorem list_drop_append_cons_auto {α : Type} (xs ys : List α) (a : α) :
    (xs ++ a :: ys).drop (xs.length + 1) = ys := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp [List.length_cons, Nat.add_assoc, ih]

private theorem auto_range_disj {n q l0 l1 l2 r0 r1 r2 : Nat}
    (_hl01 : l0 ≤ l1) (hl12 : l1 ≤ l2) (hl2q : l2 ≤ q + 1)
    (hqr2 : n - q - 1 ≤ r2) (hr21 : r2 ≤ r1) (_hr10 : r1 ≤ r0)
    (hq : q + 1 ≤ n - q - 1) (x : Fin (n + 1))
    (h1 : (l0 ≤ x.val ∧ x.val < l1) ∨ (r1 < x.val ∧ x.val ≤ r0))
    (h2 : (l1 ≤ x.val ∧ x.val < l2) ∨ (r2 < x.val ∧ x.val ≤ r1)) : False := by
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem list_getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

/-! ## 1. Lemma 7 (The 4-State Reflection-Transfer Automaton) -/

/-- The four invariant states `Σ = {R_0, L_1, R_{-1}, L_0}` of Lemma 7. -/
inductive AutoState
  | R0
  | L1
  | Rm1
  | L0
  deriving DecidableEq, Repr

/-- Cumulative Stage-1 balance `|W_L| - |W_R|` in each automaton state. -/
def autoBal : AutoState → Int
  | .R0  => 0
  | .L1  => 1
  | .Rm1 => -1
  | .L0  => 0

/-- Single odd-degree branch state transition (`R0 ↔ L1`, `Rm1 ↔ L0`). -/
def autoStepOddState : AutoState → AutoState
  | .R0  => .L1
  | .L1  => .R0
  | .Rm1 => .L0
  | .L0  => .Rm1

/-- Closed-form group transition function `τ(s; O_g, E_g)` of Lemma 7(2). -/
def autoTransition (s : AutoState) (O E : Nat) : Option AutoState :=
  if E % 2 ≠ 0 then none
  else if E % 4 = 0 then
    some (if O % 2 = 0 then s else autoStepOddState s)
  else
    match s with
    | .L1  => some (if O % 2 = 0 then .Rm1 else .L0)
    | .Rm1 => some (if O % 2 = 0 then .L1  else .R0)
    | .R0  => if O = 0 then none else some (if O % 2 = 1 then .Rm1 else .L0)
    | .L0  => if O = 0 then none else some (if O % 2 = 1 then .L1  else .R0)

/-- Automaton invariant for state `s ∈ Σ` at pointers `(lLo, rHi)` and bag `st`. -/
def AutoInv {n : Nat} (q : Nat) (st : BagState n) (lLo rHi : Nat) (s : AutoState) : Prop :=
  1 ≤ lLo ∧ lLo ≤ q + 1 ∧ n - q - 1 ≤ rHi ∧ rHi ≤ n ∧
  q + 1 ≤ st.L ∧ st.R ≤ n - q - 1 ∧
  match s with
  | .R0  => st.cur.val = rHi ∧ lLo + rHi = n + 1 ∧ st.L + st.R = n ∧ st.L - (q + 1) = (n - q - 1) - st.R
  | .L1  => st.cur.val = lLo ∧ lLo + rHi = n     ∧ st.L + st.R = n + 1 ∧ st.L - (q + 1) = (n - q - 1) - st.R + 1
  | .Rm1 => st.cur.val = rHi ∧ lLo + rHi = n     ∧ st.L + st.R + 1 = n ∧ (n - q - 1) - st.R = st.L - (q + 1) + 1
  | .L0  => st.cur.val = lLo ∧ lLo + rHi + 1 = n ∧ st.L + st.R = n ∧ st.L - (q + 1) = (n - q - 1) - st.R

/-- Atomic odd-branch transition (`s → autoStepOddState s`) of Lemma 7(1). -/
private theorem auto_stepOdd {n : Nat} (q : Nat) (st : BagState n) (lLo rHi d : Nat) (s : AutoState)
    (hinv : AutoInv q st lLo rHi s)
    (hd : 1 ≤ d ∧ d % 2 = 1)
    (hrem : 1 ≤ (q + 1 - lLo) + (rHi - (n - q - 1)))
    (hfit : d < st.R - st.L + 1) :
    ∃ st' lLo' rHi',
      AutoInv q st' lLo' rHi' (autoStepOddState s) ∧
      lLo ≤ lLo' ∧ rHi' ≤ rHi ∧
      (lLo' - lLo) + (rHi - rHi') = 1 ∧
      (st'.L - st.L) + (st.R - st'.R) = d ∧
      AssignedSlice st st' [d] (fun x => (lLo ≤ x.val ∧ x.val < lLo') ∨ (rHi' < x.val ∧ x.val ≤ rHi)) := by
  have hLR := st.hLR; have hRn := st.hRn
  rcases hinv with ⟨hl1, hlq, hrq, hrn, hLq, hRq, hs⟩
  cases s with
  | R0 =>
    rcases hs with ⟨hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1StepOddRL st ⟨lLo, by omega⟩ d n hd.1 hd.2 hfit hsum (by rw [hcur]; dsimp; omega) (Or.inl (by dsimp; omega))
    refine ⟨st', lLo, rHi - 1, ⟨hl1, hlq, by omega, by omega, by omega, by omega,
      by rw [hcur'], by omega, hsum', by omega⟩, Nat.le_refl _, by omega, by omega, by omega,
      hsl.weaken (fun x hx => by subst hx; right; rw [hcur]; omega)⟩
  | L1 =>
    rcases hs with ⟨hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1StepOddLR st ⟨rHi, by omega⟩ d n hd.1 hd.2 hfit hsum (by rw [hcur]; dsimp; omega) (Or.inr (by dsimp; omega))
    refine ⟨st', lLo + 1, rHi, ⟨by omega, by omega, hrq, hrn, by omega, by omega,
      by rw [hcur'], by omega, hsum', by omega⟩, by omega, Nat.le_refl _, by omega, by omega,
      hsl.weaken (fun x hx => by subst hx; left; rw [hcur]; omega)⟩
  | Rm1 =>
    rcases hs with ⟨hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1StepOddRL st ⟨lLo, by omega⟩ d (n - 1) hd.1 hd.2 hfit (by omega) (by rw [hcur]; dsimp; omega) (Or.inl (by dsimp; omega))
    refine ⟨st', lLo, rHi - 1, ⟨hl1, hlq, by omega, by omega, by omega, by omega,
      by rw [hcur'], by omega, by omega, by omega⟩, Nat.le_refl _, by omega, by omega, by omega,
      hsl.weaken (fun x hx => by subst hx; right; rw [hcur]; omega)⟩
  | L0 =>
    rcases hs with ⟨hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1StepOddLR st ⟨rHi, by omega⟩ d (n - 1) hd.1 hd.2 hfit (by omega) (by rw [hcur]; dsimp; omega) (Or.inr (by dsimp; omega))
    refine ⟨st', lLo + 1, rHi, ⟨by omega, by omega, hrq, hrn, by omega, by omega,
      by rw [hcur'], by omega, by omega, by omega⟩, by omega, Nat.le_refl _, by omega, by omega,
      hsl.weaken (fun x hx => by subst hx; left; rw [hcur]; omega)⟩

/-- Arbitrary list of odd-degree branches (`s → if dsO.length % 2 = 0 then s else autoStepOddState s`). -/
private theorem auto_stepOddList {n : Nat} (q : Nat) :
    ∀ (dsO : List Nat) (st : BagState n) (lLo rHi : Nat) (s : AutoState),
      AutoInv q st lLo rHi s →
      (∀ d ∈ dsO, 1 ≤ d ∧ d % 2 = 1) →
      dsO.length ≤ (q + 1 - lLo) + (rHi - (n - q - 1)) →
      dsO.sum < st.R - st.L + 1 →
      ∃ st' lLo' rHi',
        AutoInv q st' lLo' rHi' (if dsO.length % 2 = 0 then s else autoStepOddState s) ∧
        lLo ≤ lLo' ∧ rHi' ≤ rHi ∧
        (lLo' - lLo) + (rHi - rHi') = dsO.length ∧
        (st'.L - st.L) + (st.R - st'.R) = dsO.sum ∧
        AssignedSlice st st' dsO (fun x => (lLo ≤ x.val ∧ x.val < lLo') ∨ (rHi' < x.val ∧ x.val ≤ rHi))
  | [], st, lLo, rHi, s, hinv, _, _, _ =>
    ⟨st, lLo, rHi, by simpa using hinv, Nat.le_refl _, Nat.le_refl _, by simp, by simp,
      AssignedSlice.nil st _⟩
  | d :: rest, st, lLo, rHi, s, hinv, hodd, hrem, hfit => by
    have hd := hodd d List.mem_cons_self
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x % 2 = 1 := fun x hx => hodd x (List.mem_cons_of_mem _ hx)
    have hq_le : q + 1 ≤ n - q - 1 := by have := st.hLR; have := hinv.2.2.2.2.1; have := hinv.2.2.2.2.2.1; omega
    simp only [List.length_cons, List.sum_cons] at hrem hfit
    obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
      auto_stepOdd q st lLo rHi d s hinv hd (by omega) (by omega)
    have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
    obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
      auto_stepOddList q rest st1 l1 r1 (autoStepOddState s) hinv1 hrest (by omega) (by omega)
    have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
    have hst_eq : (if rest.length % 2 = 0 then autoStepOddState s else autoStepOddState (autoStepOddState s)) =
        (if (d :: rest).length % 2 = 0 then s else autoStepOddState s) := by
      have hinv_s : autoStepOddState (autoStepOddState s) = s := by cases s <;> rfl
      rw [hinv_s]; simp only [List.length_cons]
      by_cases h : rest.length % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_left (by omega)]
    rw [hst_eq] at hinv2
    refine ⟨st2, l2, r2, hinv2, by omega, by omega, by simp; omega, by simp; omega,
      hsl1.append hsl2
        (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
        (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩

/-- Atomic even-pair transition (`L1 ↔ Rm1`) of Lemma 7(1). -/
private theorem auto_stepEvenPair {n : Nat} (q : Nat) (st : BagState n) (lLo rHi d1 d2 : Nat)
    (s : AutoState) (hs_bal : s = .L1 ∨ s = .Rm1)
    (hinv : AutoInv q st lLo rHi s)
    (hd1 : 2 ≤ d1 ∧ d1 % 2 = 0) (hd2 : 2 ≤ d2 ∧ d2 % 2 = 0)
    (hrem : 2 ≤ (q + 1 - lLo) + (rHi - (n - q - 1)))
    (hfit : d1 + d2 < st.R - st.L + 1) :
    let s' := match s with | .L1 => AutoState.Rm1 | _ => AutoState.L1
    ∃ st' lLo' rHi',
      AutoInv q st' lLo' rHi' s' ∧
      lLo ≤ lLo' ∧ rHi' ≤ rHi ∧
      (lLo' - lLo) + (rHi - rHi') = 2 ∧
      (st'.L - st.L) + (st.R - st'.R) = d1 + d2 ∧
      AssignedSlice st st' [d1, d2] (fun x => (lLo ≤ x.val ∧ x.val < lLo') ∨ (rHi' < x.val ∧ x.val ≤ rHi)) := by
  have hLR := st.hLR; have hRn := st.hRn
  rcases hinv with ⟨hl1, hlq, hrq, hrn, hLq, hRq, hs⟩
  rcases hs_bal with rfl | rfl
  · rcases hs with ⟨hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1StepEvenPairLR st ⟨rHi, by omega⟩ ⟨rHi - 1, by omega⟩ d1 d2 hd1.1 hd1.2 hd2.1 hd2.2
        hfit (by rw [hcur]; dsimp; omega) (by rw [hcur]; dsimp; omega)
        (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega))
        (by intro h; have := congrArg Fin.val h; rw [hcur] at this; dsimp at this; omega)
    refine ⟨st', lLo + 1, rHi - 1, ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [hcur'], by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega,
      hsl.weaken (fun x hx => hx.elim (fun h => Or.inl (by subst h; rw [hcur]; omega))
        (fun h => Or.inr (by subst h; dsimp; omega)))⟩
  · rcases hs with ⟨hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1StepEvenPairRL st ⟨lLo, by omega⟩ ⟨lLo + 1, by omega⟩ d1 d2 hd1.1 hd1.2 hd2.1 hd2.2
        hfit (by rw [hcur]; dsimp; omega) (by rw [hcur]; dsimp; omega)
        (Or.inl (by dsimp; omega)) (Or.inl (by dsimp; omega))
        (by intro h; have := congrArg Fin.val h; rw [hcur] at this; dsimp at this; omega)
    refine ⟨st', lLo + 1, rHi - 1, ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [hcur'], by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega,
      hsl.weaken (fun x hx => hx.elim (fun h => Or.inr (by subst h; rw [hcur]; omega))
        (fun h => Or.inl (by subst h; dsimp; omega)))⟩

/-- Atomic 4-tuple of even branches (`s → s` for ALL 4 states `s ∈ Σ`) of Lemma 7(1). -/
private theorem auto_stepEven4 {n : Nat} (q : Nat) (st : BagState n) (lLo rHi d1 d2 d3 d4 : Nat)
    (s : AutoState) (hinv : AutoInv q st lLo rHi s)
    (h1 : 2 ≤ d1 ∧ d1 % 2 = 0) (h2 : 2 ≤ d2 ∧ d2 % 2 = 0)
    (h3 : 2 ≤ d3 ∧ d3 % 2 = 0) (h4 : 2 ≤ d4 ∧ d4 % 2 = 0)
    (hrem : 4 ≤ (q + 1 - lLo) + (rHi - (n - q - 1)))
    (hfit : d1 + d2 + d3 + d4 < st.R - st.L + 1) :
    ∃ st' lLo' rHi',
      AutoInv q st' lLo' rHi' s ∧
      lLo ≤ lLo' ∧ rHi' ≤ rHi ∧
      (lLo' - lLo) + (rHi - rHi') = 4 ∧
      (st'.L - st.L) + (st.R - st'.R) = d1 + d2 + d3 + d4 ∧
      AssignedSlice st st' [d1, d2, d3, d4] (fun x => (lLo ≤ x.val ∧ x.val < lLo') ∨ (rHi' < x.val ∧ x.val ≤ rHi)) := by
  have hLR := st.hLR; have hRn := st.hRn
  have hq_le : q + 1 ≤ n - q - 1 := by have := hinv.2.2.2.2.1; have := hinv.2.2.2.2.2.1; omega
  cases s with
  | L1 =>
    obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
      auto_stepEvenPair q st lLo rHi d1 d2 .L1 (Or.inl rfl) hinv h1 h2 (by omega) (by omega)
    have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
    obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
      auto_stepEvenPair q st1 l1 r1 d3 d4 .Rm1 (Or.inr rfl) hinv1 h3 h4 (by omega) (by omega)
    have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
    exact ⟨st2, l2, r2, hinv2, by omega, by omega, by omega, by omega,
      hsl1.append hsl2
        (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
        (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩
  | Rm1 =>
    obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
      auto_stepEvenPair q st lLo rHi d1 d2 .Rm1 (Or.inr rfl) hinv h1 h2 (by omega) (by omega)
    have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
    obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
      auto_stepEvenPair q st1 l1 r1 d3 d4 .L1 (Or.inl rfl) hinv1 h3 h4 (by omega) (by omega)
    have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
    exact ⟨st2, l2, r2, hinv2, by omega, by omega, by omega, by omega,
      hsl1.append hsl2
        (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
        (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩
  | R0 =>
    rcases hinv with ⟨hl1, hlq, hrq, hrn, hLq, hRq, hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1Even4TuplesRL 1 st lLo rHi n [d1, d2, d3, d4] rfl
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (by simp; omega) (by omega) (by omega) hrn hcur hsum (by omega)
    exact ⟨st', lLo + 2, rHi - 2, ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hsum', by omega⟩, by omega, by omega, by omega, by simp at hL' hR' ⊢; omega,
      hsl.weaken (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩
  | L0 =>
    rcases hinv with ⟨hl1, hlq, hrq, hrn, hLq, hRq, hcur, hlr, hsum, hbal⟩
    obtain ⟨st', hcur', hL', hR', hsum', hsl⟩ :=
      stage1Even4TuplesLR 1 st lLo rHi n [d1, d2, d3, d4] rfl
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (by simp; omega) (by omega) (by omega) hrn hcur hsum (by omega)
    exact ⟨st', lLo + 2, rHi - 2, ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hsum', by omega⟩, by omega, by omega, by omega, by simp at hL' hR' ⊢; omega,
      hsl.weaken (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩

/-- `4*k` even branches preserve any state `s ∈ Σ`. -/
private theorem auto_stepEven4List {n : Nat} (q : Nat) :
    ∀ (k : Nat) (dsE : List Nat) (st : BagState n) (lLo rHi : Nat) (s : AutoState),
      dsE.length = 4 * k →
      AutoInv q st lLo rHi s →
      (∀ d ∈ dsE, 2 ≤ d ∧ d % 2 = 0) →
      dsE.length ≤ (q + 1 - lLo) + (rHi - (n - q - 1)) →
      dsE.sum < st.R - st.L + 1 →
      ∃ st' lLo' rHi',
        AutoInv q st' lLo' rHi' s ∧
        lLo ≤ lLo' ∧ rHi' ≤ rHi ∧
        (lLo' - lLo) + (rHi - rHi') = dsE.length ∧
        (st'.L - st.L) + (st.R - st'.R) = dsE.sum ∧
        AssignedSlice st st' dsE (fun x => (lLo ≤ x.val ∧ x.val < lLo') ∨ (rHi' < x.val ∧ x.val ≤ rHi))
  | 0, dsE, st, lLo, rHi, s, hlen, hinv, _, _, _ => by
    have hnil : dsE = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact ⟨st, lLo, rHi, hinv, Nat.le_refl _, Nat.le_refl _, by simp, by simp,
      AssignedSlice.nil st _⟩
  | k + 1, dsE, st, lLo, rHi, s, hlen, hinv, hev, hrem, hfit => by
    have hq_le : q + 1 ≤ n - q - 1 := by have := st.hLR; have := hinv.2.2.2.2.1; have := hinv.2.2.2.2.2.1; omega
    rcases dsE with _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    · simp only [List.length_cons, List.sum_cons] at hlen hrem hfit
      have h1 := hev d1 (by simp); have h2 := hev d2 (by simp)
      have h3 := hev d3 (by simp); have h4 := hev d4 (by simp)
      have hrest : ∀ x ∈ rest, 2 ≤ x ∧ x % 2 = 0 := fun x hx => hev x (by simp [hx])
      obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
        auto_stepEven4 q st lLo rHi d1 d2 d3 d4 s hinv h1 h2 h3 h4 (by omega) (by omega)
      have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
      obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
        auto_stepEven4List q k rest st1 l1 r1 s (by omega) hinv1 hrest (by omega) (by omega)
      have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
      exact ⟨st2, l2, r2, hinv2, by omega, by omega, by simp; omega, by simp; omega,
        hsl1.append hsl2
          (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
          (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩

/-- Factored `ev.length % 4 = 2` balanced-state runner (`sB ∈ {L1, Rm1}`): runs `ev ++ odB`. -/
private theorem auto_runBal_E2 {n : Nat} (q : Nat) (stB : BagState n) (lB rB : Nat)
    (sB : AutoState) (ev odB : List Nat)
    (hsB : sB = .L1 ∨ sB = .Rm1) (hinvB : AutoInv q stB lB rB sB)
    (hE2 : ev.length % 4 = 2)
    (hev_p : ∀ d ∈ ev, 2 ≤ d ∧ d % 2 = 0) (hodB : ∀ d ∈ odB, 1 ≤ d ∧ d % 2 = 1)
    (hremB : ev.length + odB.length ≤ (q + 1 - lB) + (rB - (n - q - 1)))
    (hfitB : ev.sum + odB.sum < stB.R - stB.L + 1) :
    let sMid := match sB with | .L1 => AutoState.Rm1 | _ => AutoState.L1
    ∃ st' l' r',
      AutoInv q st' l' r' (if odB.length % 2 = 0 then sMid else autoStepOddState sMid) ∧
      lB ≤ l' ∧ r' ≤ rB ∧
      (l' - lB) + (rB - r') = ev.length + odB.length ∧
      (st'.L - stB.L) + (stB.R - st'.R) = ev.sum + odB.sum ∧
      AssignedSlice stB st' (ev ++ odB) (fun x => (lB ≤ x.val ∧ x.val < l') ∨ (r' < x.val ∧ x.val ≤ rB)) := by
  intro sMid
  let kE := ev.length / 4
  let evPre := ev.take (4 * kE)
  let e1 := ev[4 * kE]'(by omega)
  let e2 := ev[4 * kE + 1]'(by omega)
  have hev_sp : evPre ++ [e1, e2] = ev := by
    have h1' := List.take_append_drop (4 * kE) ev
    have h2' : ev.drop (4 * kE) = [e1, e2] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      congr 2; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
    rw [h2'] at h1'; exact h1'
  have hevPre_len : evPre.length = 4 * kE := by dsimp [evPre]; rw [List.length_take]; omega
  have hev_sum : evPre.sum + e1 + e2 = ev.sum := by have := congrArg List.sum hev_sp; simp at this; omega
  have hevPre_p : ∀ d ∈ evPre, 2 ≤ d ∧ d % 2 = 0 := fun d hd => hev_p d (hev_sp ▸ List.mem_append_left _ hd)
  obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
    auto_stepEven4List q kE evPre stB lB rB sB hevPre_len hinvB hevPre_p (by omega) (by omega)
  have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
  obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
    auto_stepEvenPair q st1 l1 r1 e1 e2 sB hsB hinv1 (hev_p e1 (List.getElem_mem _)) (hev_p e2 (List.getElem_mem _))
      (by omega) (by omega)
  have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
  have hinv2' : AutoInv q st2 l2 r2 sMid := by
    rcases hsB with rfl | rfl <;> exact hinv2
  obtain ⟨st3, l3, r3, hinv3, hl23, hr23, hlen3, hsum3, hsl3⟩ :=
    auto_stepOddList q odB st2 l2 r2 sMid hinv2' hodB (by omega) (by omega)
  have hL23 := hsl3.1.L_le; have hR23 := hsl3.1.R_le; have hLR3 := st3.hLR
  have hq_le : q + 1 ≤ n - q - 1 := by have := stB.hLR; have := hinvB.2.2.2.2.1; have := hinvB.2.2.2.2.2.1; omega
  have hsl12 : AssignedSlice stB st2 ev (fun x => (lB ≤ x.val ∧ x.val < l2) ∨ (r2 < x.val ∧ x.val ≤ rB)) := by
    rw [← hev_sp]
    exact hsl1.append hsl2
      (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl13 : AssignedSlice stB st3 (ev ++ odB) (fun x => (lB ≤ x.val ∧ x.val < l3) ∨ (r3 < x.val ∧ x.val ≤ rB)) :=
    hsl12.append hsl3
      (auto_range_disj (by omega) hl23 hinv3.2.1 hinv3.2.2.1 hr23 (by omega) hq_le)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st3, l3, r3, hinv3, by omega, by omega, by omega, by omega, hsl13⟩

/-- **Lemma 7(2) (Exact Group Transition Engine)**:
    Executes ANY group `ds` (in its original order) whenever `autoTransition s O_g E_g = some s'`,
    preserving zero holes and exact balance invariants. -/
theorem lemma7_runGroup {n : Nat} (q : Nat) (st : BagState n) (lLo rHi : Nat)
    (s s' : AutoState) (ds : List Nat)
    (hinv : AutoInv q st lLo rHi s)
    (hpos : ∀ d ∈ ds, 1 ≤ d)
    (hrem : ds.length ≤ (q + 1 - lLo) + (rHi - (n - q - 1)))
    (hfit : ds.sum < st.R - st.L + 1)
    (htrans : autoTransition s (ds.filter (fun d => !(d % 2 == 0))).length
                               (ds.filter (fun d => d % 2 == 0)).length = some s') :
    ∃ st' lLo' rHi',
      AutoInv q st' lLo' rHi' s' ∧
      lLo ≤ lLo' ∧ rHi' ≤ rHi ∧
      (lLo' - lLo) + (rHi - rHi') = ds.length ∧
      (st'.L - st.L) + (st.R - st'.R) = ds.sum ∧
      AssignedSlice st st' ds (fun x => (lLo ≤ x.val ∧ x.val < lLo') ∨ (rHi' < x.val ∧ x.val ≤ rHi)) := by
  let isEven : Nat → Bool := fun d => d % 2 == 0
  let ev := ds.filter isEven
  let od := ds.filter (fun d => !isEven d)
  have hEO_len : ev.length + od.length = ds.length := by
    have h := listFilterPartition_length ds isEven; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : ev.sum + od.sum = ds.sum := by
    have h := listFilterPartition_sum ds isEven id; simp [listFilterPartition] at h; exact h
  have hev_p : ∀ d ∈ ev, 2 ≤ d ∧ d % 2 = 0 := fun d hd => by
    rw [List.mem_filter] at hd; have hp := hpos d hd.1; have hm := beq_iff_eq.mp hd.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ d ∈ od, 1 ≤ d ∧ d % 2 = 1 := fun d hd => by
    rw [List.mem_filter] at hd; have hp := hpos d hd.1; have hm := hd.2; dsimp [isEven] at hm; simp at hm; exact ⟨hp, hm⟩
  have hq_le : q + 1 ≤ n - q - 1 := by have := st.hLR; have := hinv.2.2.2.2.1; have := hinv.2.2.2.2.2.1; omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv ds isEven
  have htrans' : autoTransition s od.length ev.length = some s' := htrans
  unfold autoTransition at htrans'
  by_cases hE_odd : ev.length % 2 ≠ 0
  · rw [ite_eq_left hE_odd] at htrans'; cases htrans'
  · rw [ite_eq_right hE_odd] at htrans'
    by_cases hE4 : ev.length % 4 = 0
    · rw [ite_eq_left hE4] at htrans'
      have hs'_eq : (if od.length % 2 = 0 then s else autoStepOddState s) = s' := Option.some.inj htrans'
      obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
        auto_stepEven4List q (ev.length / 4) ev st lLo rHi s (by omega) hinv hev_p (by omega) (by omega)
      have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
      obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
        auto_stepOddList q od st1 l1 r1 s hinv1 hod_p (by omega) (by omega)
      have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
      rw [hs'_eq] at hinv2
      have hsl_all : AssignedSlice st st2 (listFilterPartition ds isEven)
          (fun x => (lLo ≤ x.val ∧ x.val < l2) ∨ (r2 < x.val ∧ x.val ≤ rHi)) :=
        hsl1.append hsl2
          (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
          (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      exact ⟨st2, l2, r2, hinv2, by omega, by omega, by omega, by omega, assignedSlice_reindex_local eP heP hsl_all⟩
    · rw [ite_eq_right hE4] at htrans'
      have hE2 : ev.length % 4 = 2 := by omega
      cases s with
      | L1 =>
        have hs'_eq : (if od.length % 2 = 0 then AutoState.Rm1 else AutoState.L0) = s' := Option.some.inj htrans'
        obtain ⟨st', l', r', hinv', hl', hr', hlen', hsum', hsl'⟩ :=
          auto_runBal_E2 q st lLo rHi .L1 ev od (Or.inl rfl) hinv hE2 hev_p hod_p (by omega) (by omega)
        rw [show autoStepOddState .Rm1 = .L0 from rfl, hs'_eq] at hinv'
        exact ⟨st', l', r', hinv', hl', hr', by omega, by omega, assignedSlice_reindex_local eP heP hsl'⟩
      | Rm1 =>
        have hs'_eq : (if od.length % 2 = 0 then AutoState.L1 else AutoState.R0) = s' := Option.some.inj htrans'
        obtain ⟨st', l', r', hinv', hl', hr', hlen', hsum', hsl'⟩ :=
          auto_runBal_E2 q st lLo rHi .Rm1 ev od (Or.inr rfl) hinv hE2 hev_p hod_p (by omega) (by omega)
        rw [show autoStepOddState .L1 = .R0 from rfl, hs'_eq] at hinv'
        exact ⟨st', l', r', hinv', hl', hr', by omega, by omega, assignedSlice_reindex_local eP heP hsl'⟩
      | R0 =>
        rcases ho_eq : od with _ | ⟨o0, odRest⟩
        · simp [ho_eq] at htrans'
        · rw [ho_eq] at htrans'; simp only [List.length_cons, Nat.add_one_ne_zero, ite_false] at htrans'
          have hs'_eq : (if (odRest.length + 1) % 2 = 1 then AutoState.Rm1 else AutoState.L0) = s' := Option.some.inj htrans'
          have hsum_sp : o0 + ev.sum + odRest.sum = ds.sum := by rw [ho_eq] at hpart_sum; simp at hpart_sum; omega
          have hlen_sp : 1 + ev.length + odRest.length = ds.length := by rw [ho_eq] at hEO_len; simp at hEO_len; omega
          let Lpart := listFilterPartition ds isEven
          let idxO0 : Fin Lpart.length := ⟨ev.length, by dsimp [Lpart]; rw [listFilterPartition_length]; omega⟩
          have hmtf : listMoveToFront Lpart idxO0 = o0 :: (ev ++ odRest) := by
            dsimp [listMoveToFront, Lpart, listFilterPartition, idxO0]
            have hget : (ev ++ od)[ev.length]'(by rw [List.length_append, ho_eq]; simp) = o0 := by
              rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
            have htk : (ev ++ od).take ev.length = ev := List.take_left
            have hdr : (ev ++ od).drop (ev.length + 1) = odRest := by rw [ho_eq]; exact list_drop_append_cons_auto ev odRest o0
            change (ev ++ od)[ev.length]'(by rw [List.length_append, ho_eq]; simp) ::
              ((ev ++ od).take ev.length ++ (ev ++ od).drop (ev.length + 1)) = _
            rw [hget, htk, hdr]
          have ho0_p := hod_p o0 (by rw [ho_eq]; simp)
          have hodR_p : ∀ d ∈ odRest, 1 ≤ d ∧ d % 2 = 1 := fun d hd => hod_p d (by rw [ho_eq]; simp [hd])
          obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
            auto_stepOdd q st lLo rHi o0 .R0 hinv ho0_p (by omega) (by omega)
          have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
          obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
            auto_runBal_E2 q st1 l1 r1 .L1 ev odRest (Or.inl rfl) hinv1 hE2 hev_p hodR_p (by omega) (by omega)
          have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
          have hst_match : (if odRest.length % 2 = 0 then AutoState.Rm1 else autoStepOddState .Rm1) = s' := by
            rw [← hs'_eq]; by_cases h : odRest.length % 2 = 0
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
          rw [hst_match] at hinv2
          have hsl12 : AssignedSlice st st2 (o0 :: (ev ++ odRest))
              (fun x => (lLo ≤ x.val ∧ x.val < l2) ∨ (r2 < x.val ∧ x.val ≤ rHi)) :=
            hsl1.append hsl2
              (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
              (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
              (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          rw [← hmtf] at hsl12
          exact ⟨st2, l2, r2, hinv2, by omega, by omega, by omega, by omega,
            assignedSlice_reindex_local eP heP (assignedSlice_reindex_local (listMoveToFrontEquiv Lpart idxO0) (listMoveToFront_getElem Lpart idxO0) hsl12)⟩
      | L0 =>
        rcases ho_eq : od with _ | ⟨o0, odRest⟩
        · simp [ho_eq] at htrans'
        · rw [ho_eq] at htrans'; simp only [List.length_cons, Nat.add_one_ne_zero, ite_false] at htrans'
          have hs'_eq : (if (odRest.length + 1) % 2 = 1 then AutoState.L1 else AutoState.R0) = s' := Option.some.inj htrans'
          have hsum_sp : o0 + ev.sum + odRest.sum = ds.sum := by rw [ho_eq] at hpart_sum; simp at hpart_sum; omega
          have hlen_sp : 1 + ev.length + odRest.length = ds.length := by rw [ho_eq] at hEO_len; simp at hEO_len; omega
          let Lpart := listFilterPartition ds isEven
          let idxO0 : Fin Lpart.length := ⟨ev.length, by dsimp [Lpart]; rw [listFilterPartition_length]; omega⟩
          have hmtf : listMoveToFront Lpart idxO0 = o0 :: (ev ++ odRest) := by
            dsimp [listMoveToFront, Lpart, listFilterPartition, idxO0]
            have hget : (ev ++ od)[ev.length]'(by rw [List.length_append, ho_eq]; simp) = o0 := by
              rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
            have htk : (ev ++ od).take ev.length = ev := List.take_left
            have hdr : (ev ++ od).drop (ev.length + 1) = odRest := by rw [ho_eq]; exact list_drop_append_cons_auto ev odRest o0
            change (ev ++ od)[ev.length]'(by rw [List.length_append, ho_eq]; simp) ::
              ((ev ++ od).take ev.length ++ (ev ++ od).drop (ev.length + 1)) = _
            rw [hget, htk, hdr]
          have ho0_p := hod_p o0 (by rw [ho_eq]; simp)
          have hodR_p : ∀ d ∈ odRest, 1 ≤ d ∧ d % 2 = 1 := fun d hd => hod_p d (by rw [ho_eq]; simp [hd])
          obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
            auto_stepOdd q st lLo rHi o0 .L0 hinv ho0_p (by omega) (by omega)
          have hL01 := hsl1.1.L_le; have hR01 := hsl1.1.R_le; have hLR1 := st1.hLR
          obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
            auto_runBal_E2 q st1 l1 r1 .Rm1 ev odRest (Or.inr rfl) hinv1 hE2 hev_p hodR_p (by omega) (by omega)
          have hL12 := hsl2.1.L_le; have hR12 := hsl2.1.R_le; have hLR2 := st2.hLR
          have hst_match : (if odRest.length % 2 = 0 then AutoState.L1 else autoStepOddState .L1) = s' := by
            rw [← hs'_eq]; by_cases h : odRest.length % 2 = 0
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
          rw [hst_match] at hinv2
          have hsl12 : AssignedSlice st st2 (o0 :: (ev ++ odRest))
              (fun x => (lLo ≤ x.val ∧ x.val < l2) ∨ (r2 < x.val ∧ x.val ≤ rHi)) :=
            hsl1.append hsl2
              (auto_range_disj hl01 hl12 hinv2.2.1 hinv2.2.2.1 hr12 hr01 hq_le)
              (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
              (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          rw [← hmtf] at hsl12
          exact ⟨st2, l2, r2, hinv2, by omega, by omega, by omega, by omega,
            assignedSlice_reindex_local eP heP (assignedSlice_reindex_local (listMoveToFrontEquiv Lpart idxO0) (listMoveToFront_getElem Lpart idxO0) hsl12)⟩

/-! ## 2. Shared Helpers (`listLookup`, Star Sorting, `altChain` Prefix Sets) -/

/-- Exact value lookup on a duplicate-free list of vertex labels paired with star sizes. -/
def listLookup {n : Nat} : List (Fin (n + 1)) → List Nat → Fin (n + 1) → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | x :: xs, v :: vs, w => if w = x then v else listLookup xs vs w

theorem listLookup_getElem {n : Nat} :
    ∀ (xs : List (Fin (n + 1))) (vs : List Nat) (_hnd : xs.Nodup) (_hlen : xs.length = vs.length)
      (i : Nat) (hi : i < xs.length),
      listLookup xs vs (xs[i]'hi) = vs[i]'(by omega)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | x :: xs, v :: vs, hnd, hlen, 0, _ => by simp [listLookup]
  | x :: xs, v :: vs, hnd, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hne : xs[i]'(by simp at hi; omega) ≠ x := fun heq => hnd.1 (heq ▸ List.getElem_mem _)
    simp only [List.getElem_cons_succ, listLookup, ite_eq_right hne]
    exact listLookup_getElem xs vs hnd.2 (by simp at hlen; exact hlen) i (by simp at hi; omega)

theorem listLookup_map_eq {n : Nat} (xs : List (Fin (n + 1))) (vs : List Nat)
    (hnd : xs.Nodup) (hlen : xs.length = vs.length) :
    xs.map (listLookup xs vs) = vs := by
  apply List.ext_getElem (by rw [List.length_map]; exact hlen)
  intro i hi1 hi2
  rw [List.getElem_map]
  exact listLookup_getElem xs vs hnd hlen i (by rw [List.length_map] at hi1; exact hi1)

theorem listLookup_mem_vals {n : Nat} (xs : List (Fin (n + 1))) (vs : List Nat)
    (hnd : xs.Nodup) (hlen : xs.length = vs.length) (w : Fin (n + 1)) (hw : w ∈ xs) :
    listLookup xs vs w ∈ vs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [listLookup_getElem xs vs hnd hlen i hi]
  exact List.getElem_mem _

theorem listLookup_not_mem {n : Nat} :
    ∀ (xs : List (Fin (n + 1))) (vs : List Nat) (w : Fin (n + 1)),
      w ∉ xs → listLookup xs vs w = 0
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, _ :: vs, w, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [listLookup, ite_eq_right hnot.1]
    exact listLookup_not_mem xs vs w hnot.2

theorem listLookup_append_left {n : Nat} :
    ∀ (xs1 xs2 : List (Fin (n + 1))) (vs1 vs2 : List Nat) (_hlen1 : xs1.length = vs1.length)
      (w : Fin (n + 1)) (_hw : w ∈ xs1),
      listLookup (xs1 ++ xs2) (vs1 ++ vs2) w = listLookup xs1 vs1 w
  | [], _, _, _, _, _, hw => by simp at hw
  | _ :: _, _, [], _, hlen1, _, _ => by simp at hlen1
  | x :: xs1, xs2, v :: vs1, vs2, hlen1, w, hw => by
    simp only [List.cons_append, listLookup]
    by_cases hwx : w = x
    · simp [hwx]
    · simp only [ite_eq_right hwx]
      rw [List.mem_cons] at hw
      exact listLookup_append_left xs1 xs2 vs1 vs2 (by simp at hlen1; exact hlen1) w (hw.resolve_left hwx)

theorem listLookup_append_right {n : Nat} :
    ∀ (xs1 xs2 : List (Fin (n + 1))) (vs1 vs2 : List Nat) (_hlen1 : xs1.length = vs1.length)
      (w : Fin (n + 1)) (_hw : w ∉ xs1),
      listLookup (xs1 ++ xs2) (vs1 ++ vs2) w = listLookup xs2 vs2 w
  | [], _, [], _, _, _, _ => rfl
  | [], _, _ :: _, _, hlen1, _, _ => by simp at hlen1
  | _ :: _, _, [], _, hlen1, _, _ => by simp at hlen1
  | x :: xs1, xs2, v :: vs1, vs2, hlen1, w, hw => by
    simp only [List.mem_cons, not_or] at hw
    simp only [List.cons_append, listLookup, ite_eq_right hw.1]
    exact listLookup_append_right xs1 xs2 vs1 vs2 (by simp at hlen1; exact hlen1) w hw.2

/-- Reorder the `stars` list inside a `BranchA` by placing odd entries before even entries. -/
def sortBranchStarsOddFirst (b : BranchA) : BranchA where
  p := b.p
  stars := listFilterPartition b.stars (fun s => !(s % 2 == 0))
  stars_ne := by
    intro hnil
    have hlen := listFilterPartition_length b.stars (fun s => !(s % 2 == 0))
    rw [hnil] at hlen
    exact b.stars_ne (List.eq_nil_of_length_eq_zero hlen.symm)
  stars_pos := fun s hs => by
    dsimp [listFilterPartition] at hs
    rw [List.mem_append, List.mem_filter, List.mem_filter] at hs
    rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact b.stars_pos s h

theorem sortBranchStarsOddFirst_length (b : BranchA) :
    (sortBranchStarsOddFirst b).stars.length = b.stars.length :=
  listFilterPartition_length b.stars (fun s => !(s % 2 == 0))

theorem sortBranchStarsOddFirst_sum (b : BranchA) :
    (sortBranchStarsOddFirst b).stars.sum = b.stars.sum := by
  have h := listFilterPartition_sum b.stars (fun s => !(s % 2 == 0)) id
  simpa [sortBranchStarsOddFirst] using h

theorem sortBranchStarsOddFirst_numEdges (b : BranchA) :
    (sortBranchStarsOddFirst b).numEdges = b.numEdges := by
  unfold BranchA.numEdges BranchA.numL2 BranchA.numL3
  rw [sortBranchStarsOddFirst_length, sortBranchStarsOddFirst_sum]; rfl

/-- Sorting every `BranchA`'s `stars` into odd-first order preserves `HasZeroCenteredGraceful`. -/
theorem RootedH3Tree.zeroCentered_of_sortAllBranchStars (T : RootedH3Tree) :
    let T' : RootedH3Tree :=
      { branchesA := T.branchesA.map sortBranchStarsOddFirst,
        starsB := T.starsB, starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
    HasZeroCenteredGraceful T'.numEdges T'.toGraph .center →
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  intro T' hT'
  have hnum : T'.numEdges = T.numEdges := by
    unfold RootedH3Tree.numEdges; dsimp [T']
    rw [List.map_map]
    have hEq : T.branchesA.map (BranchA.numEdges ∘ sortBranchStarsOddFirst) = T.branchesA.map BranchA.numEdges :=
      List.map_congr_left (fun b _ => sortBranchStarsOddFirst_numEdges b)
    rw [hEq]
  have hlen : T.branchesA.length = T'.branchesA.length := by dsimp [T']; rw [List.length_map]
  let eS : ∀ i : Fin T.branchesA.length,
      Equiv (Fin (T.branchesA[i]).stars.length) (Fin (T'.branchesA[i.val]'(hlen ▸ i.isLt)).stars.length) :=
    fun i =>
      let eqv := (listFilterPartitionEquiv (T.branchesA[i]).stars (fun s => !(s % 2 == 0))).1
      have hget : T'.branchesA[i.val]'(hlen ▸ i.isLt) = sortBranchStarsOddFirst (T.branchesA[i]) := by
        dsimp [T']; rw [List.getElem_map]
      have hstars : (T'.branchesA[i.val]'(hlen ▸ i.isLt)).stars =
          listFilterPartition (T.branchesA[i]).stars (fun s => !(s % 2 == 0)) := congrArg BranchA.stars hget
      { toFun := fun j => ⟨(eqv.toFun j).val, by rw [hstars]; exact (eqv.toFun j).isLt⟩
        invFun := fun j => eqv.invFun ⟨j.val, by rw [← hstars]; exact j.isLt⟩
        left_inv := fun j => by simpa using eqv.left_inv j
        right_inv := fun j => Fin.ext (by
          have h := congrArg Fin.val (eqv.right_inv ⟨j.val, by rw [← hstars]; exact j.isLt⟩)
          exact h) }
  have hS : ∀ (i : Fin T.branchesA.length) (j : Fin (T.branchesA[i]).stars.length),
      (T'.branchesA[i.val]'(hlen ▸ i.isLt)).stars[(eS i).toFun j] = (T.branchesA[i]).stars[j] := fun i j => by
    have hget : T'.branchesA[i.val]'(hlen ▸ i.isLt) = sortBranchStarsOddFirst (T.branchesA[i]) := by
      dsimp [T']; rw [List.getElem_map]
    have hstars : (T'.branchesA[i.val]'(hlen ▸ i.isLt)).stars =
        listFilterPartition (T.branchesA[i]).stars (fun s => !(s % 2 == 0)) := congrArg BranchA.stars hget
    have hspec := (listFilterPartitionEquiv (T.branchesA[i]).stars (fun s => !(s % 2 == 0))).2 j
    have h1 := list_getElem_eq_of_eq hstars ((eS i).toFun j).val ((eS i).toFun j).isLt (by rw [← hstars]; exact ((eS i).toFun j).isLt)
    exact h1.trans hspec
  let ⟨iso, hiso_c⟩ := T.isoOfReindexBranchStars T' hlen
    (fun i => by dsimp [T']; rw [List.getElem_map]; rfl) eS hS rfl rfl
  rw [← hnum]
  exact iso.preserves_zeroCentered hiso_c hT'

/-- Exact membership characterization of `altChainL`: `w ∈ altChainL n wL0 wR0 a` iff `w` lies in
    the balanced prefix `[wL0, wL0 + (a+1)/2) ∪ (wR0 - a/2, wR0]`. -/
theorem mem_altChainL_iff (n wL0 wR0 a : Nat)
    (hL : wL0 + (a + 1) / 2 ≤ n + 1) (hR : wR0 ≤ n)
    (_hdisj : wL0 + (a + 1) / 2 ≤ wR0 + 1 - a / 2) (hsep : a / 2 ≤ wR0) (w : Fin (n + 1)) :
    w ∈ altChainL n wL0 wR0 a hL hR ↔
      (wL0 ≤ w.val ∧ w.val < wL0 + (a + 1) / 2) ∨ (wR0 + 1 - a / 2 ≤ w.val ∧ w.val ≤ wR0) :=
  mem_altChainL n a wL0 wR0 hL hR hsep w

/-- Exact membership characterization of `altChainR`: `w ∈ altChainR n wL0 wR0 a` iff `w` lies in
    the balanced prefix `[wL0, wL0 + a/2) ∪ (wR0 - (a+1)/2, wR0]`. -/
theorem mem_altChainR_iff (n wL0 wR0 a : Nat)
    (hL : wL0 + a / 2 ≤ n + 1) (hR : wR0 ≤ n)
    (_hdisj : wL0 + a / 2 ≤ wR0 + 1 - (a + 1) / 2) (hsep : (a + 1) / 2 ≤ wR0) (w : Fin (n + 1)) :
    w ∈ altChainR n wL0 wR0 a hL hR ↔
      (wL0 ≤ w.val ∧ w.val < wL0 + a / 2) ∨ (wR0 + 1 - (a + 1) / 2 ≤ w.val ∧ w.val ≤ wR0) :=
  mem_altChainR n wL0 wR0 a hL hR hsep w

/-- Helper: elements of `(C.drop a).take (b - a)` on a `Nodup` list `C` (`a ≤ b ≤ C.length`)
    are exactly those in `C.take b` and not in `C.take a`. -/
theorem mem_slice_iff_of_nodup {α : Type} (C : List α) (a b : Nat)
    (hnd : C.Nodup) (hab : a ≤ b) (_hb : b ≤ C.length) (x : α) :
    x ∈ (C.drop a).take (b - a) ↔ x ∈ C.take b ∧ x ∉ C.take a := by
  have hsp : C.take b = C.take a ++ (C.drop a).take (b - a) := by
    have h1 := List.take_append_drop a (C.take b)
    rw [List.take_take, Nat.min_eq_left hab, List.drop_take] at h1
    exact h1.symm
  have hnd_b : (C.take b).Nodup := hnd.sublist (List.take_sublist b C)
  rw [hsp] at hnd_b ⊢
  rw [List.nodup_append] at hnd_b
  rw [List.mem_append]
  constructor
  · intro hseg
    refine ⟨Or.inr hseg, fun ha => hnd_b.2.2 x ha x hseg rfl⟩
  · rintro ⟨ha | hseg, hna⟩
    · exact absurd ha hna
    · exact hseg

end GracefulDiam6
