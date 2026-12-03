/-
  GracefulDiam6.Theorems1B
  ========================
  Zero-sorry Lean 4 formalization of Theorem 1B (Section 3 of `proofs/main_proof.md`) and
  reusable Stage-1 A-block / B-block engines shared with Theorem 2A:
  - Part 1: Left-dominant odd-block (`stage1_oddBlockLR_*`) & even-block (`stage1_evenBlock*`)
    Stage-1 engines (mirrors of `stage1_oddBlock_*` in `Theorems1.lean`).
  - Part 2: The 4 A-block Stage-1 engines (`stage1_A_B1`, `stage1_A_B2`, `stage1_A_B3`, `stage1_A_B4`).
  - Part 3: Zero-hole pure-AB Stage-2 finishers (`pureAB_finish_altL`, `pureAB_finish_altR`,
    `pureAB_finish_plus2`, `pureAB_finish_minus2`, `pureAB_finish_shellBounce_R`,
    `pureAB_finish_shellBounce_L`) — supporting BOTH all-even `s` (Thm 1B) AND all-odd `s` (Thm 2A).
  - Part 4: Theorem 1B (`theorem1B_B_stars_all_even_s`, Cases B1–B4, arbitrary `r ≥ 0`).
-/

import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Stage2
import GracefulDiam6.Theorems1

namespace GracefulDiam6

/-! ## 1. Reusable Stage-1 Odd-Block (LR) & Even-Block (LR / RL) Engines -/

private theorem list_getElem_eq_of_eq' {α : Type} {l1 l2 : List α} (h : l1 = l2)
    (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

private theorem hasChildren_congr' {n : Nat} {G : GracefulParentTree n}
    {w1 w2 : Fin (n + 1)} {d1 d2 : Nat} (hw : w1 = w2) (hd : d1 = d2)
    (h : HasChildren G w1 d1) : HasChildren G w2 d2 := by
  subst hw; subst hd; exact h

private theorem list_drop_append_cons' {α : Type} (xs ys : List α) (a : α) :
    (xs ++ a :: ys).drop (xs.length + 1) = ys := by
  induction xs with
  | nil => simp
  | cons _ t ih => simp [ih]

private theorem list_getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

private theorem assignedSlice_map_unpack' {n : Nat} {st0 st1 : BagState n}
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

/-- Left-dominant odd-block Stage-1 engine (`E % 4 = 0`): processes `dsE ++ dsO1 ++ [mLast]`
    from `cur = L_start` (`L_start + d + 1 = wL0`, `R_end = wR0 + d`, `L_start + R_end + 1 = wL0 + wR0`),
    landing at `cur = wR0`, `L' + R' + 1 = wL0 + wR0`. -/
theorem stage1_oddBlockLR_E0 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d k j : Nat)
    (dsE dsO1 : List Nat) (mLast : Nat)
    (heLen : dsE.length = 4 * k) (hoLen : dsO1.length = 2 * j)
    (hd_eq : 2 * d + 1 = 4 * k + 2 * j + 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (ho_odd : ∀ x ∈ dsO1, 1 ≤ x ∧ x % 2 = 1)
    (hmLast : 1 ≤ mLast ∧ mLast % 2 = 1)
    (hfit : dsE.sum + dsO1.sum + mLast < st.R - st.L + 1)
    (hL_start : L_start + d + 1 = wL0) (hR_end : R_end = wR0 + d) (hRn : R_end ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = L_start) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wR0 ∧
      stEnd.L = st.L + (dsE.sum + dsO1.sum + mLast - 1) / 2 ∧
      stEnd.R = st.R - (dsE.sum + dsO1.sum + mLast + 1) / 2 ∧
      stEnd.L + stEnd.R + 1 = wL0 + wR0 ∧
      AssignedSlice st stEnd (dsE ++ dsO1 ++ [mLast])
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO1_ev : dsO1.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO1 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1Even4TuplesLR k st L_start R_end (wL0 + wR0) dsE heLen he_ev (by omega)
      (by omega) (by omega) hRn hcur hsum (by omega)
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1OddPairsLR j st1 (L_start + 2 * k) (R_end - 2 * k) (wL0 + wR0) dsO1 hoLen ho_odd (by omega)
      (by omega) (by omega) (by omega) hcur1 hsum1 (by omega)
  have hLR2 := st2.hLR
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl3⟩ :=
    stage1StepOddLR st2 ⟨wR0, by omega⟩ mLast (wL0 + wR0 - 1) hmLast.1 hmLast.2 (by omega) (by omega)
      (by rw [hcur2]; dsimp; omega) (Or.inr (by dsimp; omega))
  have hsl12 : AssignedSlice st st2 (dsE ++ dsO1)
      (fun x => (L_start ≤ x.val ∧ x.val < wL0 - 1) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl_all : AssignedSlice st st3 (dsE ++ dsO1 ++ [mLast])
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by subst hx2; rw [hcur2] at hx1; rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => by subst hx; left; rw [hcur2]; omega)
  exact ⟨st3, by rw [hcur3], by omega, by omega, by omega, hsl_all⟩

/-- Left-dominant odd-block Stage-1 engine (`E % 4 = 2`): processes `m0 :: (dsE ++ dsO)`
    from `cur = L_start`, landing at `cur = wL0`, `L' + R' = wL0 + wR0 + 1`. -/
theorem stage1_oddBlockLR_E2 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d k j : Nat)
    (m0 : Nat) (dsE dsO : List Nat)
    (heLen : dsE.length = 4 * k + 2) (hoLen : dsO.length = 2 * j)
    (hd_eq : 2 * d + 1 = 1 + (4 * k + 2) + 2 * j)
    (hm0 : 1 ≤ m0 ∧ m0 % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (hfit : m0 + dsE.sum + dsO.sum < st.R - st.L + 1)
    (hL_start : L_start + d + 1 = wL0) (hR_end : R_end = wR0 + d) (hRn : R_end ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = L_start) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wL0 ∧
      stEnd.L = st.L + (m0 + dsE.sum + dsO.sum + 1) / 2 ∧
      stEnd.R = st.R - (m0 + dsE.sum + dsO.sum - 1) / 2 ∧
      stEnd.L + stEnd.R = wL0 + wR0 + 1 ∧
      AssignedSlice st stEnd (m0 :: (dsE ++ dsO))
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1StepOddLR st ⟨R_end, by omega⟩ m0 (wL0 + wR0 - 1) hm0.1 hm0.2 (by omega)
      (by omega) (by rw [hcur]; dsimp; omega) (Or.inr (by dsimp; omega))
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1EvenAltOddCountRL k st1 (L_start + 1) R_end (wL0 + wR0 - 1) dsE heLen he_ev (by omega)
      (by omega) (by omega) hRn (by rw [hcur1]) hsum1 (by omega)
  have hLR2 := st2.hLR
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl3⟩ :=
    stage1OddPairsLR j st2 (L_start + 1 + (2 * k + 1)) (R_end - (2 * k + 1)) (wL0 + wR0 + 1) dsO hoLen ho_odd (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsl12 : AssignedSlice st st2 (m0 :: dsE)
      (fun x => (L_start ≤ x.val ∧ x.val < L_start + 2 * k + 2) ∨ (R_end + 1 - (2 * k + 1) ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by subst hx1; rw [hcur] at hx2; rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => by subst hx; left; rw [hcur]; omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl_all : AssignedSlice st st3 (m0 :: (dsE ++ dsO))
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st3, by omega, by omega, by omega, hsum3, hsl_all⟩

/-- Left-dominant odd-block Stage-1 engine (`E % 4 = 1`): processes `dsO ++ dsE ++ [mL]`
    from `cur = L_start`, landing at `cur = wR0 - 1`, `L' + R' + 2 = wL0 + wR0`. -/
theorem stage1_oddBlockLR_E1 {n : Nat} (st : BagState n)
    (wL0 wR0 L_start R_end d k j : Nat)
    (dsO dsE : List Nat) (mL : Nat)
    (hoLen : dsO.length = 2 * j) (heLen : dsE.length = 4 * k)
    (hd_eq : 2 * d + 1 = 2 * j + 4 * k + 1)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (hmL : 2 ≤ mL ∧ mL % 2 = 0)
    (hfit : dsO.sum + dsE.sum + mL < st.R - st.L + 1)
    (hL_start : L_start + d + 1 = wL0) (hR_end : R_end = wR0 + d) (hRn : R_end ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = L_start) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wR0 - 1 ∧
      stEnd.L = st.L + ((dsO.sum + dsE.sum + mL) / 2 - 1) ∧
      stEnd.R = st.R - ((dsO.sum + dsE.sum + mL) / 2 + 1) ∧
      stEnd.L + stEnd.R + 2 = wL0 + wR0 ∧
      AssignedSlice st stEnd (dsO ++ dsE ++ [mL])
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1OddPairsLR j st L_start R_end (wL0 + wR0) dsO hoLen ho_odd (by omega)
      (by omega) (by omega) hRn hcur hsum (by omega)
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1Even4TuplesLR k st1 (L_start + j) (R_end - j) (wL0 + wR0) dsE heLen he_ev (by omega)
      (by omega) (by omega) (by omega) hcur1 hsum1 (by omega)
  have hLR2 := st2.hLR
  obtain ⟨st3, kLast, hext23, hcur3, hL3, hR3, hkL_len, hkL_nd, hkL_par⟩ :=
    stepRaw_bundle st2 ⟨wR0 - 1, by omega⟩ (st2.L + (mL / 2 - 1)) (st2.R - (mL / 2 + 1))
      (by omega) (by omega) (by omega) (by rw [hcur2]; dsimp; omega) (Or.inr (by dsimp; omega))
  have hsl3 : AssignedSlice st2 st3 [mL] (fun x => x = st2.cur) :=
    AssignedSlice.singleton hext23 st2.cur rfl kLast (by omega) hkL_nd (fun x hx => by
      have p := hkL_par x hx; exact ⟨p.1, p.2.1, by rw [hL3, hR3]; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)
  have hsl12 : AssignedSlice st st2 (dsO ++ dsE)
      (fun x => (L_start ≤ x.val ∧ x.val < wL0 - 1) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl_all : AssignedSlice st st3 (dsO ++ dsE ++ [mL])
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by subst hx2; rw [hcur2] at hx1; rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => by subst hx; left; rw [hcur2]; omega)
  exact ⟨st3, by rw [hcur3], by omega, by omega, by omega, hsl_all⟩

private theorem stage1_oddBlockLR_E3_O2_tail {n : Nat} (st3 : BagState n)
    (wL0 wR0 moL meL : Nat)
    (hmoL : 1 ≤ moL ∧ moL % 2 = 1) (hmeL : 2 ≤ meL ∧ meL % 2 = 0)
    (hfit : moL + meL < st3.R - st3.L + 1)
    (hwL0_pos : 1 ≤ wL0) (hRn : wR0 + 1 ≤ n)
    (_hL_ge : wL0 ≤ st3.L) (_hR_le : st3.R ≤ wR0)
    (hsum3 : st3.L + st3.R = wL0 + wR0 + 1) (hcur3 : st3.cur.val = wL0 - 1) :
    ∃ st5 : BagState n,
      st5.cur.val = wL0 + 1 ∧
      st5.L = st3.L + (moL + meL + 1) / 2 ∧
      st5.R = st3.R - (moL + meL - 1) / 2 ∧
      st5.L + st5.R = wL0 + wR0 + 2 ∧
      AssignedSlice st3 st5 [moL, meL] (fun x => x.val = wL0 - 1 ∨ x.val = wR0 + 1) := by
  have hLR3 := st3.hLR; have hRn3 := st3.hRn
  obtain ⟨st4, hcur4, hL4, hR4, hsum4, hsl4⟩ :=
    stage1StepOddLR st3 ⟨wR0 + 1, by omega⟩ moL (wL0 + wR0) hmoL.1 hmoL.2 (by omega)
      hsum3 (by rw [hcur3]; dsimp; omega) (Or.inr (by dsimp; omega))
  have hLR4 := st4.hLR
  obtain ⟨st5, kLast, hext45, hcur5, hL5, hR5, hkL_len, hkL_nd, hkL_par⟩ :=
    stepRaw_bundle st4 ⟨wL0 + 1, by omega⟩ (st4.L + (meL / 2 + 1)) (st4.R - (meL / 2 - 1))
      (by omega) (by omega) (by omega) (by rw [hcur4]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hsl5 : AssignedSlice st4 st5 [meL] (fun x => x = st4.cur) :=
    AssignedSlice.singleton hext45 st4.cur rfl kLast (by omega) hkL_nd (fun x hx => by
      have p := hkL_par x hx; exact ⟨p.1, p.2.1, by rw [hL5, hR5]; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)
  have hsl45 : AssignedSlice st3 st5 [moL, meL] (fun x => x.val = wL0 - 1 ∨ x.val = wR0 + 1) :=
    hsl4.append hsl5
      (fun x hx1 hx2 => by subst hx1; have := congrArg Fin.val hx2; rw [hcur3, hcur4] at this; dsimp at this; omega)
      (fun x hx => by subst hx; left; omega)
      (fun x hx => by subst hx; right; rw [hcur4])
  exact ⟨st5, by rw [hcur5], by omega, by omega, by omega, hsl45⟩

/-- Left-dominant odd-block Stage-1 engine (`E % 4 = 3, O ≥ 2`): processes `m0 :: dsE ++ dsO ++ [moL, meL]`
    from `cur = L_start`, landing at `cur = wL0 + 1`, `L' + R' = wL0 + wR0 + 2`. -/
theorem stage1_oddBlockLR_E3_O2 {n : Nat} (st : BagState n)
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
    (hL_start : L_start + d + 1 = wL0) (hR_end : R_end = wR0 + d) (hRn : R_end ≤ n)
    (_hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0) (hcur : st.cur.val = L_start) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wL0 + 1 ∧
      stEnd.L = st.L + (m0 + dsE.sum + dsO.sum + moL + meL) / 2 + 1 ∧
      stEnd.R = st.R - ((m0 + dsE.sum + dsO.sum + moL + meL) / 2 - 1) ∧
      stEnd.L + stEnd.R = wL0 + wR0 + 2 ∧
      AssignedSlice st stEnd (m0 :: dsE ++ dsO ++ [moL, meL])
        (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ge : 4 ≤ dsE.sum := by have := list_sum_ge_mul 2 dsE (fun x hx => (he_ev x hx).1); omega
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl13⟩ :=
    stage1_oddBlockLR_E2 st (wL0 - 1) (wR0 + 1) L_start R_end (d - 1) k j m0 dsE dsO
      heLen hoLen (by omega) hm0 he_ev ho_odd (by omega)
      (by omega) (by omega) hRn (by omega) (by omega) (by omega) hcur
  obtain ⟨st5, hcur5, hL5, hR5, hsum5, hsl45⟩ :=
    stage1_oddBlockLR_E3_O2_tail st3 wL0 wR0 moL meL hmoL hmeL (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hcur3
  have hsl_all : AssignedSlice st st5 (m0 :: dsE ++ dsO ++ [moL, meL])
      (fun x => (L_start ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ R_end)) :=
    hsl13.append hsl45
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with h | h <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st5, hcur5, by omega, by omega, hsum5, hsl_all⟩

/-- Even-block Stage-1 engine from Left (`cur = l0`, `L + R = S + 1`, `l0 + r0 = S`), `E % 4 = 0`.
    Lands at `cur = wL0`, `L' + R' = S + 1`. Reused by B3 & Theorem 2A Case 3a. -/
theorem stage1_evenBlockLR_E0 {n : Nat} (st : BagState n)
    (wL0 wR0 l0 r0 d k j : Nat) (dsO dsE : List Nat)
    (hoLen : dsO.length = 2 * j) (heLen : dsE.length = 4 * k)
    (hd_eq : 2 * d = 2 * j + 4 * k)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1) (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (hfit : dsO.sum + dsE.sum < st.R - st.L + 1)
    (hl0 : l0 + d = wL0) (hr0 : r0 = wR0 + d) (hRn : r0 ≤ n)
    (_hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0 + 1) (hcur : st.cur.val = l0) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wL0 ∧
      stEnd.L = st.L + (dsO.sum + dsE.sum) / 2 ∧
      stEnd.R = st.R - (dsO.sum + dsE.sum) / 2 ∧
      stEnd.L + stEnd.R = wL0 + wR0 + 1 ∧
      AssignedSlice st stEnd (dsO ++ dsE)
        (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1OddPairsLR j st l0 r0 (wL0 + wR0 + 1) dsO hoLen ho_odd (by omega)
      (by omega) (by omega) hRn hcur hsum (by omega)
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1Even4TuplesLR k st1 (l0 + j) (r0 - j) (wL0 + wR0 + 1) dsE heLen he_ev (by omega)
      (by omega) (by omega) (by omega) hcur1 hsum1 (by omega)
  have hsl_all : AssignedSlice st st2 (dsO ++ dsE)
      (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st2, by omega, by omega, by omega, hsum2, hsl_all⟩

/-- Even-block Stage-1 engine from Left, `E % 4 = 1` (for B3): processes `dsO ++ dsE ++ [moL, meL]`,
    landing at `cur = wL0 + 1`, `L' + R' = wL0 + wR0 + 2`. -/
theorem stage1_evenBlockLR_E1 {n : Nat} (st : BagState n)
    (wL0 wR0 l0 r0 d k j : Nat) (dsO dsE : List Nat) (moL meL : Nat)
    (hoLen : dsO.length = 2 * j) (heLen : dsE.length = 4 * k)
    (hd_eq : 2 * d = 2 * j + 4 * k + 2)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1) (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (hmoL : 1 ≤ moL ∧ moL % 2 = 1) (hmeL : 2 ≤ meL ∧ meL % 2 = 0)
    (hfit : dsO.sum + dsE.sum + moL + meL < st.R - st.L + 1)
    (hl0 : l0 + d = wL0) (hr0 : r0 = wR0 + d) (hRn : r0 ≤ n)
    (_hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R = wL0 + wR0 + 1) (hcur : st.cur.val = l0) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wL0 + 1 ∧
      stEnd.L = st.L + (dsO.sum + dsE.sum + moL + meL + 1) / 2 ∧
      stEnd.R = st.R - (dsO.sum + dsE.sum + moL + meL - 1) / 2 ∧
      stEnd.L + stEnd.R = wL0 + wR0 + 2 ∧
      AssignedSlice st stEnd (dsO ++ dsE ++ [moL, meL])
        (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl12⟩ :=
    stage1_evenBlockLR_E0 st (wL0 - 1) (wR0 + 1) l0 r0 (d - 1) k j dsO dsE
      hoLen heLen (by omega) ho_odd he_ev (by omega)
      (by omega) (by omega) hRn (by omega) (by omega) (by omega) hcur
  obtain ⟨st5, hcur5, hL5, hR5, hsum5, hsl45⟩ :=
    stage1_oddBlockLR_E3_O2_tail st2 wL0 wR0 moL meL hmoL hmeL (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hcur2
  have hsl_all : AssignedSlice st st5 (dsO ++ dsE ++ [moL, meL])
      (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) :=
    hsl12.append hsl45
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with h | h <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st5, hcur5, by omega, by omega, hsum5, hsl_all⟩

/-- Even-block Stage-1 engine from Right (`cur = r0`, `L + R + 1 = S`, `l0 + r0 = S`), `E % 4 = 0`.
    Lands at `cur = wR0`, `L' + R' + 1 = S`. Reused by B4 & Theorem 2A Case 3b. -/
theorem stage1_evenBlockRL_E0 {n : Nat} (st : BagState n)
    (wL0 wR0 l0 r0 d k j : Nat) (dsO dsE : List Nat)
    (hoLen : dsO.length = 2 * j) (heLen : dsE.length = 4 * k)
    (hd_eq : 2 * d = 2 * j + 4 * k)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1) (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (hfit : dsO.sum + dsE.sum < st.R - st.L + 1)
    (hl0 : l0 + d = wL0) (hr0 : r0 = wR0 + d) (hRn : r0 ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R + 1 = wL0 + wR0) (hcur : st.cur.val = r0) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wR0 ∧
      stEnd.L = st.L + (dsO.sum + dsE.sum) / 2 ∧
      stEnd.R = st.R - (dsO.sum + dsE.sum) / 2 ∧
      stEnd.L + stEnd.R + 1 = wL0 + wR0 ∧
      AssignedSlice st stEnd (dsO ++ dsE)
        (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1OddPairsRL j st l0 r0 (wL0 + wR0 - 1) dsO hoLen ho_odd (by omega)
      (by omega) (by omega) hRn hcur (by omega) (by omega)
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1Even4TuplesRL k st1 (l0 + j) (r0 - j) (wL0 + wR0 - 1) dsE heLen he_ev (by omega)
      (by omega) (by omega) (by omega) hcur1 hsum1 (by omega)
  have hsl_all : AssignedSlice st st2 (dsO ++ dsE)
      (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st2, by omega, by omega, by omega, by omega, hsl_all⟩

private theorem stage1_evenBlockRL_E1_tail {n : Nat} (st2 : BagState n)
    (wL0 wR0 moL meL : Nat)
    (hmoL : 1 ≤ moL ∧ moL % 2 = 1) (hmeL : 2 ≤ meL ∧ meL % 2 = 0)
    (hfit : moL + meL < st2.R - st2.L + 1)
    (hwL0_pos : 1 ≤ wL0) (hRn : wR0 + 1 ≤ n)
    (hL_ge : wL0 ≤ st2.L) (_hR_le : st2.R ≤ wR0)
    (hsum2 : st2.L + st2.R + 1 = wL0 + wR0) (hcur2 : st2.cur.val = wR0 + 1) :
    ∃ st5 : BagState n,
      st5.cur.val = wR0 - 1 ∧
      st5.L = st2.L + (moL + meL - 1) / 2 ∧
      st5.R = st2.R - (moL + meL + 1) / 2 ∧
      st5.L + st5.R + 2 = wL0 + wR0 ∧
      AssignedSlice st2 st5 [moL, meL] (fun x => x.val = wR0 + 1 ∨ x.val = wL0 - 1) := by
  have hLR2 := st2.hLR; have hRn2 := st2.hRn
  obtain ⟨st4, hcur4, hL4, hR4, hsum4, hsl4⟩ :=
    stage1StepOddRL st2 ⟨wL0 - 1, by omega⟩ moL (wL0 + wR0 - 1) hmoL.1 hmoL.2 (by omega)
      (by omega) (by rw [hcur2]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hLR4 := st4.hLR
  obtain ⟨st5, kLast, hext45, hcur5, hL5, hR5, hkL_len, hkL_nd, hkL_par⟩ :=
    stepRaw_bundle st4 ⟨wR0 - 1, by omega⟩ (st4.L + (meL / 2 - 1)) (st4.R - (meL / 2 + 1))
      (by omega) (by omega) (by omega) (by rw [hcur4]; dsimp; omega) (Or.inr (by dsimp; omega))
  have hsl5 : AssignedSlice st4 st5 [meL] (fun x => x = st4.cur) :=
    AssignedSlice.singleton hext45 st4.cur rfl kLast (by omega) hkL_nd (fun x hx => by
      have p := hkL_par x hx; exact ⟨p.1, p.2.1, by rw [hL5, hR5]; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)
  have hsl45 : AssignedSlice st2 st5 [moL, meL] (fun x => x.val = wR0 + 1 ∨ x.val = wL0 - 1) :=
    hsl4.append hsl5
      (fun x hx1 hx2 => by subst hx1; have := congrArg Fin.val hx2; rw [hcur2, hcur4] at this; dsimp at this; omega)
      (fun x hx => by subst hx; left; omega)
      (fun x hx => by subst hx; right; rw [hcur4])
  exact ⟨st5, by rw [hcur5], by omega, by omega, by omega, hsl45⟩

/-- Even-block Stage-1 engine from Right, `E % 4 = 1` (for B4): processes `dsO ++ dsE ++ [moL, meL]`,
    landing at `cur = wR0 - 1`, `L' + R' + 2 = wL0 + wR0`. -/
theorem stage1_evenBlockRL_E1 {n : Nat} (st : BagState n)
    (wL0 wR0 l0 r0 d k j : Nat) (dsO dsE : List Nat) (moL meL : Nat)
    (hoLen : dsO.length = 2 * j) (heLen : dsE.length = 4 * k)
    (hd_eq : 2 * d = 2 * j + 4 * k + 2)
    (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1) (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (hmoL : 1 ≤ moL ∧ moL % 2 = 1) (hmeL : 2 ≤ meL ∧ meL % 2 = 0)
    (hfit : dsO.sum + dsE.sum + moL + meL < st.R - st.L + 1)
    (hl0 : l0 + d = wL0) (hr0 : r0 = wR0 + d) (hRn : r0 ≤ n)
    (hL_ge : wL0 ≤ st.L) (_hR_le : st.R ≤ wR0)
    (hsum : st.L + st.R + 1 = wL0 + wR0) (hcur : st.cur.val = r0) :
    ∃ stEnd : BagState n,
      stEnd.cur.val = wR0 - 1 ∧
      stEnd.L = st.L + (dsO.sum + dsE.sum + moL + meL - 1) / 2 ∧
      stEnd.R = st.R - (dsO.sum + dsE.sum + moL + meL + 1) / 2 ∧
      stEnd.L + stEnd.R + 2 = wL0 + wR0 ∧
      AssignedSlice st stEnd (dsO ++ dsE ++ [moL, meL])
        (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) := by
  have hLR := st.hLR; have hRn' := st.hRn
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl12⟩ :=
    stage1_evenBlockRL_E0 st (wL0 - 1) (wR0 + 1) l0 r0 (d - 1) k j dsO dsE
      hoLen heLen (by omega) ho_odd he_ev (by omega)
      (by omega) (by omega) hRn (by omega) (by omega) (by omega) hcur
  obtain ⟨st5, hcur5, hL5, hR5, hsum5, hsl45⟩ :=
    stage1_evenBlockRL_E1_tail st2 wL0 wR0 moL meL hmoL hmeL (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hcur2
  have hsl_all : AssignedSlice st st5 (dsO ++ dsE ++ [moL, meL])
      (fun x => (l0 ≤ x.val ∧ x.val < wL0) ∨ (wR0 + 1 ≤ x.val ∧ x.val ≤ r0)) :=
    hsl12.append hsl45
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with h | h <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => hx.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
  exact ⟨st5, hcur5, by omega, by omega, hsum5, hsl_all⟩

/-! ## 2. The 4 Reusable Stage-1 A-Block Engines (B1–B4, Shared with Theorem 2A) -/

/-- A-Block B1 (`E_A = 4*kA`, `O_A = 2*jA`): processes `dsE ++ dsO` from `initStar` (`cur = n`),
    landing at `cur = n - b` (`b = 2*kA + jA`), `L = q+1+M_A/2`, `R = n-q-1-M_A/2`, `L + R = n`. -/
theorem stage1_A_B1 {n : Nat} (st0 : BagState n) (q kA jA : Nat) (dsE dsO : List Nat)
    (heLen : dsE.length = 4 * kA) (hoLen : dsO.length = 2 * jA)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0) (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (hb_le : 2 * kA + jA ≤ q)
    (hfit : dsE.sum + dsO.sum < st0.R - st0.L + 1)
    (hL0 : st0.L = q + 1) (hR0 : st0.R = n - q - 1) (hcur0 : st0.cur.val = n) :
    let b := 2 * kA + jA
    ∃ stA : BagState n,
      stA.cur.val = n - b ∧
      stA.L = q + 1 + (dsE.sum + dsO.sum) / 2 ∧
      stA.R = n - q - 1 - (dsE.sum + dsO.sum) / 2 ∧
      stA.L + stA.R = n ∧
      AssignedSlice st0 stA (dsE ++ dsO)
        (fun x => (1 ≤ x.val ∧ x.val < 1 + b) ∨ (n + 1 - b ≤ x.val ∧ x.val ≤ n)) := by
  intro b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1Even4TuplesRL kA st0 1 n n dsE heLen he_ev (by omega)
      (by omega) (by omega) (Nat.le_refl _) hcur0 (by omega) (by omega)
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1OddPairsRL jA st1 (1 + 2 * kA) (n - 2 * kA) n dsO hoLen ho_odd (by omega)
      (by omega) (by omega) (by omega) hcur1 hsum1 (by omega)
  have hsl : AssignedSlice st0 st2 (dsE ++ dsO)
      (fun x => (1 ≤ x.val ∧ x.val < 1 + b) ∨ (n + 1 - b ≤ x.val ∧ x.val ≤ n)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by dsimp [b]; omega)) (fun h => Or.inr (by dsimp [b]; omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by dsimp [b]; omega)) (fun h => Or.inr (by dsimp [b]; omega)))
  exact ⟨st2, by dsimp [b]; omega, by omega, by omega, hsum2, hsl⟩

private theorem stage1_A_B2_head {n : Nat} (st0 : BagState n) (q kA : Nat)
    (m0 : Nat) (dsE : List Nat)
    (heLen : dsE.length = 4 * kA + 2) (hm0 : 1 ≤ m0 ∧ m0 % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0)
    (hb_le : 2 * kA + 2 ≤ q) (hfit : m0 + dsE.sum < st0.R - st0.L + 1)
    (hL0 : st0.L = q + 1) (hR0 : st0.R = n - q - 1) (hcur0 : st0.cur.val = n) :
    ∃ st2 : BagState n,
      st2.cur.val = n - 2 * kA - 2 ∧
      st2.L = q + 1 + (m0 + dsE.sum - 1) / 2 ∧
      st2.R = n - q - 1 - (m0 + dsE.sum + 1) / 2 ∧
      st2.L + st2.R + 1 = n ∧
      AssignedSlice st0 st2 (m0 :: dsE)
        (fun x => (1 ≤ x.val ∧ x.val < 2 * kA + 2) ∨ (n - 2 * kA - 1 ≤ x.val ∧ x.val ≤ n)) := by
  have hLR0 := st0.hLR; have hRn0 := st0.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1StepOddRL st0 ⟨1, by omega⟩ m0 n hm0.1 hm0.2 (by omega)
      (by omega) (by rw [hcur0]) (Or.inl (by dsimp; omega))
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1EvenAltOddCountLR kA st1 1 (n - 1) (n + 1) dsE heLen he_ev (by omega)
      (by omega) (by omega) (by omega) (by rw [hcur1]) hsum1 (by omega)
  have hsl12 : AssignedSlice st0 st2 (m0 :: dsE)
      (fun x => (1 ≤ x.val ∧ x.val < 2 * kA + 2) ∨ (n - 2 * kA - 1 ≤ x.val ∧ x.val ≤ n)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by subst hx1; rw [hcur0] at hx2; rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => by subst hx; right; rw [hcur0]; omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  exact ⟨st2, by omega, by omega, by omega, by omega, hsl12⟩

/-- A-Block B2 (`E_A = 4*kA + 2`, `O_A = 2*jA + 2`): processes `m0 :: dsE ++ [m1] ++ dsO` from `initStar`,
    landing at `cur = bL` (`bL = 2*kA + 2 + jA`), `L = q+1+M_A/2`, `R = n-q-1-M_A/2`, `L + R = n`. -/
theorem stage1_A_B2 {n : Nat} (st0 : BagState n) (q kA jA : Nat)
    (m0 m1 : Nat) (dsE dsO : List Nat)
    (heLen : dsE.length = 4 * kA + 2) (hoLen : dsO.length = 2 * jA)
    (hm0 : 1 ≤ m0 ∧ m0 % 2 = 1) (hm1 : 1 ≤ m1 ∧ m1 % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0) (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (hb_le : 2 * kA + 2 + jA ≤ q)
    (hfit : m0 + dsE.sum + m1 + dsO.sum < st0.R - st0.L + 1)
    (hL0 : st0.L = q + 1) (hR0 : st0.R = n - q - 1) (hcur0 : st0.cur.val = n) :
    let bL := 2 * kA + 2 + jA
    ∃ stA : BagState n,
      stA.cur.val = bL ∧
      stA.L = q + 1 + (m0 + dsE.sum + m1 + dsO.sum) / 2 ∧
      stA.R = n - q - 1 - (m0 + dsE.sum + m1 + dsO.sum) / 2 ∧
      stA.L + stA.R = n ∧
      AssignedSlice st0 stA (m0 :: dsE ++ [m1] ++ dsO)
        (fun x => (1 ≤ x.val ∧ x.val < bL) ∨ (n - bL ≤ x.val ∧ x.val ≤ n)) := by
  intro bL
  have hLR0 := st0.hLR; have hRn0 := st0.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl12⟩ :=
    stage1_A_B2_head st0 q kA m0 dsE heLen hm0 he_ev (by omega) (by omega) hL0 hR0 hcur0
  have hLR2 := st2.hLR
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl3⟩ :=
    stage1StepOddRL st2 ⟨2 * kA + 2, by omega⟩ m1 (n - 1) hm1.1 hm1.2 (by omega)
      (by omega) (by rw [hcur2]; dsimp; omega) (Or.inl (by dsimp; omega))
  have hLR3 := st3.hLR
  obtain ⟨st4, hcur4, hL4, hR4, hsum4, hsl4⟩ :=
    stage1OddPairsLR jA st3 (2 * kA + 2) (n - 2 * kA - 3) n dsO hoLen ho_odd (by omega)
      (by omega) (by omega) (by omega) (by rw [hcur3]) (by omega) (by omega)
  have hsl13 : AssignedSlice st0 st3 (m0 :: dsE ++ [m1])
      (fun x => (1 ≤ x.val ∧ x.val < 2 * kA + 2) ∨ (n - 2 * kA - 2 ≤ x.val ∧ x.val ≤ n)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by subst hx2; rw [hcur2] at hx1; rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun x hx => by subst hx; right; rw [hcur2]; omega)
  have hsl14 : AssignedSlice st0 st4 (m0 :: dsE ++ [m1] ++ dsO)
      (fun x => (1 ≤ x.val ∧ x.val < bL) ∨ (n - bL ≤ x.val ∧ x.val ≤ n)) :=
    hsl13.append hsl4
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by dsimp [bL]; omega)) (fun h => Or.inr (by dsimp [bL]; omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by dsimp [bL]; omega)) (fun h => Or.inr (by dsimp [bL]; omega)))
  exact ⟨st4, by dsimp [bL]; omega, by omega, by omega, hsum4, hsl14⟩

/-- A-Block B3 (`E_A = 4*kA`, `O_A = 2*jA + 1`, `k` even ≥ 2): processes `dsE ++ dsO1 ++ [mLast]`,
    landing at `cur = b + 1` (`b = 2*kA + jA`), `L = q+1+(M_A+1)/2`, `R = n-q-1-(M_A-1)/2`, `L + R = n + 1`. -/
theorem stage1_A_B3 {n : Nat} (st0 : BagState n) (q kA jA : Nat)
    (dsE dsO1 : List Nat) (mLast : Nat)
    (heLen : dsE.length = 4 * kA) (hoLen : dsO1.length = 2 * jA)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0) (ho_odd : ∀ x ∈ dsO1, 1 ≤ x ∧ x % 2 = 1)
    (hmLast : 1 ≤ mLast ∧ mLast % 2 = 1)
    (hb_lt : 2 * kA + jA + 1 ≤ q)
    (hfit : dsE.sum + dsO1.sum + mLast < st0.R - st0.L + 1)
    (hL0 : st0.L = q + 1) (hR0 : st0.R = n - q - 1) (hcur0 : st0.cur.val = n) :
    let b := 2 * kA + jA
    ∃ stA : BagState n,
      stA.cur.val = b + 1 ∧
      stA.L = q + 1 + (dsE.sum + dsO1.sum + mLast + 1) / 2 ∧
      stA.R = n - q - 1 - (dsE.sum + dsO1.sum + mLast - 1) / 2 ∧
      stA.L + stA.R = n + 1 ∧
      AssignedSlice st0 stA (dsE ++ dsO1 ++ [mLast])
        (fun x => (1 ≤ x.val ∧ x.val < b + 1) ∨ (n - b ≤ x.val ∧ x.val ≤ n)) := by
  intro b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO1_ev : dsO1.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO1 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl12⟩ :=
    stage1_A_B1 st0 q kA jA dsE dsO1 heLen hoLen he_ev ho_odd (by omega) (by omega) hL0 hR0 hcur0
  have hLR2 := st2.hLR
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl3⟩ :=
    stage1StepOddRL st2 ⟨b + 1, by dsimp [b]; omega⟩ mLast n hmLast.1 hmLast.2 (by omega)
      hsum2 (by rw [hcur2]; dsimp [b]; omega) (Or.inl (by dsimp [b]; omega))
  have hsl : AssignedSlice st0 st3 (dsE ++ dsO1 ++ [mLast])
      (fun x => (1 ≤ x.val ∧ x.val < b + 1) ∨ (n - b ≤ x.val ∧ x.val ≤ n)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by subst hx2; rw [hcur2] at hx1; rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [b] at * <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by dsimp [b] at *; omega)) (fun h => Or.inr (by dsimp [b] at *; omega)))
      (fun x hx => by subst hx; right; rw [hcur2]; dsimp [b]; omega)
  exact ⟨st3, by rw [hcur3], by omega, by omega, hsum3, hsl⟩

/-- A-Block B4 (`E_A = 4*kA + 2`, `O_A = 2*jA + 1`, `k` even ≥ 2): processes `m0 :: dsE ++ dsO`,
    landing at `cur = n - b - 1` (`b = 2*kA + 1 + jA`), `L = q+1+(M_A-1)/2`, `R = n-q-1-(M_A+1)/2`, `L + R = n - 1`. -/
theorem stage1_A_B4 {n : Nat} (st0 : BagState n) (q kA jA : Nat)
    (m0 : Nat) (dsE dsO : List Nat)
    (heLen : dsE.length = 4 * kA + 2) (hoLen : dsO.length = 2 * jA)
    (hm0 : 1 ≤ m0 ∧ m0 % 2 = 1)
    (he_ev : ∀ x ∈ dsE, 2 ≤ x ∧ x % 2 = 0) (ho_odd : ∀ x ∈ dsO, 1 ≤ x ∧ x % 2 = 1)
    (hb_lt : 2 * kA + 1 + jA + 1 ≤ q)
    (hfit : m0 + dsE.sum + dsO.sum < st0.R - st0.L + 1)
    (hL0 : st0.L = q + 1) (hR0 : st0.R = n - q - 1) (hcur0 : st0.cur.val = n) :
    let b := 2 * kA + 1 + jA
    ∃ stA : BagState n,
      stA.cur.val = n - b - 1 ∧
      stA.L = q + 1 + (m0 + dsE.sum + dsO.sum - 1) / 2 ∧
      stA.R = n - q - 1 - (m0 + dsE.sum + dsO.sum + 1) / 2 ∧
      stA.L + stA.R + 1 = n ∧
      AssignedSlice st0 stA (m0 :: (dsE ++ dsO))
        (fun x => (1 ≤ x.val ∧ x.val < b + 1) ∨ (n - b ≤ x.val ∧ x.val ≤ n)) := by
  intro b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn
  have hdsE_ev : dsE.sum % 2 = 0 := by have := list_sum_half_eq_half_sum dsE (fun x hx => (he_ev x hx).2); omega
  have hdsO_ev : dsO.sum % 2 = 0 := by have := list_sum_map_mod2_const dsO 1 (fun x hx => (ho_odd x hx).2); omega
  obtain ⟨st1, hcur1, hL1, hR1, hsum1, hsl1⟩ :=
    stage1StepOddRL st0 ⟨1, by omega⟩ m0 n hm0.1 hm0.2 (by omega)
      (by omega) (by rw [hcur0]) (Or.inl (by dsimp; omega))
  have hLR1 := st1.hLR
  obtain ⟨st2, hcur2, hL2, hR2, hsum2, hsl2⟩ :=
    stage1EvenAltOddCountLR kA st1 1 (n - 1) (n + 1) dsE heLen he_ev (by omega)
      (by omega) (by omega) (by omega) (by rw [hcur1]) hsum1 (by omega)
  have hLR2 := st2.hLR
  obtain ⟨st3, hcur3, hL3, hR3, hsum3, hsl3⟩ :=
    stage1OddPairsRL jA st2 (2 * kA + 2) (n - 2 * kA - 2) (n - 1) dsO hoLen ho_odd (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsl12 : AssignedSlice st0 st2 (m0 :: dsE)
      (fun x => (1 ≤ x.val ∧ x.val < 2 * kA + 2) ∨ (n - 2 * kA - 1 ≤ x.val ∧ x.val ≤ n)) :=
    hsl1.append hsl2
      (fun x hx1 hx2 => by subst hx1; rw [hcur0] at hx2; rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => by subst hx; right; rw [hcur0]; omega)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hsl13 : AssignedSlice st0 st3 (m0 :: (dsE ++ dsO))
      (fun x => (1 ≤ x.val ∧ x.val < b + 1) ∨ (n - b ≤ x.val ∧ x.val ≤ n)) :=
    hsl12.append hsl3
      (fun x hx1 hx2 => by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun x hx => hx.elim (fun h => Or.inl (by dsimp [b]; omega)) (fun h => Or.inr (by dsimp [b]; omega)))
      (fun x hx => hx.elim (fun h => Or.inl (by dsimp [b]; omega)) (fun h => Or.inr (by dsimp [b]; omega)))
  exact ⟨st3, by dsimp [b]; omega, by omega, by omega, by omega, hsl13⟩

/-! ## 3. Zero-Hole Pure-AB Finishers (Shared by Theorem 1B & Theorem 2A) -/

/-- Master zero-hole pure-AB bridge: combines `hslA` (on `T.branchesA`), `hslB` (on `T.starsB`),
    and a `Stage2Spec` covering `W_L(A) ∪ W_R(A)` into `HasZeroCenteredGraceful`. -/
theorem pureAB_finish_from_stage2 (T : RootedH3Tree) (q : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (st0 stA stB : BagState T.numEdges)
    (P_A P_B : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hdisj : ∀ x, P_A x → ¬ P_B x)
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun b => b.stars.length)) P_A)
    (hslB : AssignedSlice stA stB T.starsB P_B)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun b => b.stars.length)).sum)
    (hstage2 : ∀ (sA : Fin (T.numEdges + 1) → Nat),
      (∀ w ∈ finInterval T.numEdges st0.L (stA.L - st0.L) (by have := stA.hLR; have := stA.hRn; have := hslA.1.L_le; omega) ++
             finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by have := st0.hRn; have := hslA.1.R_le; omega),
             ∀ P : Nat → Prop, (∀ b ∈ T.branchesA, ∀ s ∈ b.stars, P s) → P (sA w)) →
      ((finInterval T.numEdges st0.L (stA.L - st0.L) (by have := stA.hLR; have := stA.hRn; have := hslA.1.L_le; omega)).map sA).sum +
      ((finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by have := st0.hRn; have := hslA.1.R_le; omega)).map sA).sum =
        (T.branchesA.map (fun b => b.stars.sum)).sum →
      ∃ G : GracefulParentTree T.numEdges,
        TreeExtendsBag stB G ∧
        ∀ w ∈ finInterval T.numEdges st0.L (stA.L - st0.L) (by have := stA.hLR; have := stA.hRn; have := hslA.1.L_le; omega) ++
              finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by have := st0.hRn; have := hslA.1.R_le; omega),
              HasChildren G w (sA w)) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges
  obtain ⟨hext0A, aLbl, aKids, haInj, haP, haLen, haNd, haPar⟩ := assignedSlice_map_unpack' hslA
  obtain ⟨hextAB, bLbl, bKids, hbInj, hbP, hbLen, hbNd, hbPar⟩ := hslB
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLle := hext0A.L_le; have hRle := hext0A.R_le
  let U_A := finInterval n st0.L (stA.L - st0.L) (by omega) ++
             finInterval n (stA.R + 1) (st0.R - stA.R) (by omega)
  have hUA_nd : U_A.Nodup := by
    dsimp [U_A]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  obtain ⟨sA, hsA_sum, hsA_P, hsA_get⟩ :=
    assignedSlice_pigeonhole T.branchesA stA.tree.par aLbl aKids U_A hUA_nd
      (by simp [U_A, finInterval_length]; omega) haInj haLen haNd
      (fun i x hx => let p := haPar i x hx; ⟨by simp only [U_A, List.mem_append, mem_finInterval]; omega, p.2.2.2.2⟩)
  simp only [U_A, List.map_append, List.sum_append] at hsA_sum
  obtain ⟨G, hextBG, hchA⟩ := hstage2 sA (fun w hw P hP => hsA_P P hP w hw) hsA_sum
  have hextAG := hextBG.trans_bag hextAB
  have hext0G := hextAG.trans_bag hext0A
  have hrootG : G.root.val = 0 := by rw [hext0G.root_eq]; exact hst0_root
  apply T.zeroCentered_of_children hr rfl G (Or.inl hrootG) aLbl
    (fun i1 i2 heq => haInj i1 i2 heq)
    (fun i => by
      have hl := hPA_L1 _ (haP i)
      refine ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; omega, ?_⟩
      rw [hext0G.par_out (aLbl i) (by omega), hext0G.root_eq]
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hst0_parL (aLbl i) h1 h2
      · exact hst0_parR (aLbl i) h1 h2)
    bLbl (fun j1 j2 heq => hbInj j1 j2 heq)
    (fun j => by
      have hl := hPB_L1 _ (hbP j)
      refine ⟨fun h => by have := congrArg Fin.val h; rw [hrootG] at this; omega, ?_⟩
      rw [hext0G.par_out (bLbl j) (by omega), hext0G.root_eq]
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hst0_parL (bLbl j) h1 h2
      · exact hst0_parR (bLbl j) h1 h2)
    (fun i j heq => hdisj (aLbl i) (haP i) (heq ▸ hbP j))
    (fun j => ⟨bKids j, hbLen j, hbNd j, fun x hx =>
      let p := hbPar j x hx
      ⟨by rw [hextBG.root_eq]; exact p.2.2.2.1, by rw [hextBG.par_out x p.2.2.1]; exact p.2.2.2.2⟩⟩)
    (fun _ => []) (fun i => (hp (T.branchesA[i]) (List.getElem_mem _)).symm)
    (fun _ => by simp) (fun _ _ hx => by simp at hx)
    aKids haLen haNd
    (fun i x hx => let p := haPar i x hx
      ⟨by rw [hextAG.root_eq]; exact p.2.2.2.1, by rw [hextAG.par_out x p.2.2.1]; exact p.2.2.2.2⟩)
    (fun _ _ hx => by simp at hx)
    (fun i j => by
      have hkj : j.val < (aKids i).length := by rw [haLen i]; exact j.isLt
      have p := haPar i _ (List.getElem_mem hkj)
      have hmem : (aKids i)[j.val]'hkj ∈ U_A := by simp only [U_A, List.mem_append, mem_finInterval]; omega
      exact hasChildren_congr' rfl (hsA_get i j hkj) (hchA _ hmem))

/-- Reusable pure-AB Stage-2 finisher (`stage2Left`): handles BOTH all-odd `s` (Thm 2A)
    AND all-even `s` (Thm 1B)! -/
theorem pureAB_finish_altL (T : RootedH3Tree) (q : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_par : (∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA stB : BagState T.numEdges)
    (P_A P_B : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hdisj : ∀ x, P_A x → ¬ P_B x)
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun b => b.stars.length)) P_A)
    (hslB : AssignedSlice stA stB T.starsB P_B)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun b => b.stars.length)).sum)
    (hkL_pos : 1 ≤ stA.L - st0.L)
    (hbal : st0.R - stA.R ≤ stA.L - st0.L ∧ stA.L - st0.L ≤ (st0.R - stA.R) + 1)
    (hcurB : stB.cur.val = q + 1) (hsumB : stB.L + stB.R = T.numEdges + 1)
    (hszB : stB.R - stB.L + 1 = (T.branchesA.map (fun b => b.stars.sum)).sum) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply pureAB_finish_from_stage2 T q hr hp st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
    hPA_L1 hPB_L1 hdisj hslA hslB hconsA
  intro sA hsA_P hsA_sum
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLRB := stB.hLR; have hRnB := stB.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le; have hLB := hslB.1.L_le; have hRB := hslB.1.R_le
  let M_A := (stA.L - st0.L) + (st0.R - stA.R)
  let wL0 := q + 1; let wR0 := T.numEdges - q - 1
  let C := altChainL T.numEdges wL0 wR0 M_A (by dsimp [wL0, M_A]; omega) (by dsimp [wR0]; omega)
  have hsub_C : ∀ x ∈ C,
      x ∈ finInterval T.numEdges st0.L (stA.L - st0.L) (by omega) ++
          finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega) := fun x hx => by
    rw [mem_altChainL T.numEdges M_A wL0 wR0 _ _ (by dsimp [M_A]; omega)] at hx
    simp only [List.mem_append, mem_finInterval]; dsimp [wL0, wR0, M_A] at hx; omega
  have hC_perm := list_perm_props_of_sub_eq_len C
    (finInterval T.numEdges st0.L (stA.L - st0.L) (by omega) ++ finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega))
    (altChainL_nodup T.numEdges M_A wL0 wR0 _ _ (by dsimp [wL0, wR0, M_A]; omega) (by dsimp [M_A]; omega))
    (by rw [List.nodup_append]; refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
        rw [mem_finInterval] at ha hb; subst hab; omega)
    (by rw [altChainL_length, List.length_append, finInterval_length, finInterval_length])
    hsub_C
  have hC_sum : (C.map sA).sum = stB.R - stB.L + 1 := by
    rw [hC_perm.2 sA, List.map_append, List.sum_append]; omega
  rcases hs_par with hodd | heven
  · obtain ⟨G, hextBG, hch⟩ := stage2Left stB wL0 wR0 M_A M_A sA (by dsimp [M_A]; omega) (Nat.le_refl _)
      (by dsimp [wL0, M_A]; omega) (by dsimp [wR0, M_A]; omega) (by dsimp [wR0]; omega) hcurB
      (by dsimp [wL0, wR0]; omega)
      (fun w hw => hsA_P w (hsub_C w (by rw [List.take_of_length_le (by rw [altChainL_length]; exact Nat.le_refl _)] at hw; exact hw)) _ hodd)
      (fun w hw => by rw [List.drop_eq_nil_of_le (by rw [altChainL_length]; exact Nat.le_refl _)] at hw; simp at hw)
      hC_sum.symm
    exact ⟨G, hextBG, fun w hw => let ⟨ls, hl, hnd, hp⟩ := hch w (hC_perm.1 w hw); ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩⟩
  · obtain ⟨G, hextBG, hch⟩ := stage2Left stB wL0 wR0 M_A 0 sA (by dsimp [M_A]; omega) (Nat.zero_le _)
      (by dsimp [wL0, M_A]; omega) (by dsimp [wR0, M_A]; omega) (by dsimp [wR0]; omega) hcurB
      (by dsimp [wL0, wR0]; omega)
      (fun w hw => by simp at hw)
      (fun w hw => by rw [List.drop_zero] at hw; exact hsA_P w (hsub_C w hw) _ heven)
      hC_sum.symm
    exact ⟨G, hextBG, fun w hw => let ⟨ls, hl, hnd, hp⟩ := hch w (hC_perm.1 w hw); ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩⟩

/-- Reusable pure-AB Stage-2 finisher (`stage2Right`): handles BOTH all-odd `s` (Thm 2A)
    AND all-even `s` (Thm 1B)! -/
theorem pureAB_finish_altR (T : RootedH3Tree) (q : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_par : (∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA stB : BagState T.numEdges)
    (P_A P_B : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hdisj : ∀ x, P_A x → ¬ P_B x)
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun b => b.stars.length)) P_A)
    (hslB : AssignedSlice stA stB T.starsB P_B)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun b => b.stars.length)).sum)
    (hkR_pos : 1 ≤ st0.R - stA.R)
    (hbal : stA.L - st0.L ≤ st0.R - stA.R ∧ st0.R - stA.R ≤ (stA.L - st0.L) + 1)
    (hcurB : stB.cur.val = T.numEdges - q - 1) (hsumB : stB.L + stB.R + 1 = T.numEdges)
    (hszB : stB.R - stB.L + 1 = (T.branchesA.map (fun b => b.stars.sum)).sum) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply pureAB_finish_from_stage2 T q hr hp st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
    hPA_L1 hPB_L1 hdisj hslA hslB hconsA
  intro sA hsA_P hsA_sum
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLRB := stB.hLR; have hRnB := stB.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le; have hLB := hslB.1.L_le; have hRB := hslB.1.R_le
  let M_A := (stA.L - st0.L) + (st0.R - stA.R)
  let wL0 := q + 1; let wR0 := T.numEdges - q - 1
  let C := altChainR T.numEdges wL0 wR0 M_A (by dsimp [wL0, M_A]; omega) (by dsimp [wR0]; omega)
  have hsub_C : ∀ x ∈ C,
      x ∈ finInterval T.numEdges st0.L (stA.L - st0.L) (by omega) ++
          finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega) := fun x hx => by
    rw [mem_altChainR T.numEdges wL0 wR0 M_A _ _ (by dsimp [M_A]; omega)] at hx
    simp only [List.mem_append, mem_finInterval]; dsimp [wL0, wR0, M_A] at hx; omega
  have hC_perm := list_perm_props_of_sub_eq_len C
    (finInterval T.numEdges st0.L (stA.L - st0.L) (by omega) ++ finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega))
    (altChainR_nodup T.numEdges wL0 wR0 M_A _ _ (by dsimp [wL0, wR0, M_A]; omega) (by dsimp [M_A]; omega))
    (by rw [List.nodup_append]; refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
        rw [mem_finInterval] at ha hb; subst hab; omega)
    (by rw [altChainR_length, List.length_append, finInterval_length, finInterval_length])
    hsub_C
  have hC_sum : (C.map sA).sum = stB.R - stB.L + 1 := by
    rw [hC_perm.2 sA, List.map_append, List.sum_append]; omega
  rcases hs_par with hodd | heven
  · obtain ⟨G, hextBG, hch⟩ := stage2Right stB wL0 wR0 M_A M_A sA (by dsimp [M_A]; omega) (Nat.le_refl _)
      (by dsimp [wL0, M_A]; omega) (by dsimp [wR0, M_A]; omega) (by dsimp [wR0]; omega) hcurB
      (by dsimp [wL0, wR0]; omega)
      (fun w hw => hsA_P w (hsub_C w (by rw [List.take_of_length_le (by rw [altChainR_length]; exact Nat.le_refl _)] at hw; exact hw)) _ hodd)
      (fun w hw => by rw [List.drop_eq_nil_of_le (by rw [altChainR_length]; exact Nat.le_refl _)] at hw; simp at hw)
      hC_sum.symm
    exact ⟨G, hextBG, fun w hw => let ⟨ls, hl, hnd, hp⟩ := hch w (hC_perm.1 w hw); ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩⟩
  · obtain ⟨G, hextBG, hch⟩ := stage2Right stB wL0 wR0 M_A 0 sA (by dsimp [M_A]; omega) (Nat.zero_le _)
      (by dsimp [wL0, M_A]; omega) (by dsimp [wR0, M_A]; omega) (by dsimp [wR0]; omega) hcurB
      (by dsimp [wL0, wR0]; omega)
      (fun w hw => by simp at hw)
      (fun w hw => by rw [List.drop_zero] at hw; exact hsA_P w (hsub_C w hw) _ heven)
      hC_sum.symm
    exact ⟨G, hextBG, fun w hw => let ⟨ls, hl, hnd, hp⟩ := hch w (hC_perm.1 w hw); ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩⟩

/-- Pure-AB Stage-2 finisher via Lemma 5b Left (`cur = q + 2`, `sum = n + 2`, `kL ≥ 2, kR ≥ 1, bal ∈ {0, 1}`). -/
private theorem pureAB_finish_plus2 (T : RootedH3Tree) (q : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (st0 stA stB : BagState T.numEdges) (P_A P_B : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hdisj : ∀ x, P_A x → ¬ P_B x)
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun b => b.stars.length)) P_A)
    (hslB : AssignedSlice stA stB T.starsB P_B)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun b => b.stars.length)).sum)
    (hkL_ge2 : 2 ≤ stA.L - st0.L) (hkR_ge1 : 1 ≤ st0.R - stA.R)
    (hbal : st0.R - stA.R ≤ stA.L - st0.L ∧ stA.L - st0.L ≤ (st0.R - stA.R) + 1)
    (hcurB : stB.cur.val = q + 2) (hsumB : stB.L + stB.R = T.numEdges + 2)
    (hszB : stB.R - stB.L + 1 = (T.branchesA.map (fun b => b.stars.sum)).sum) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply pureAB_finish_from_stage2 T q hr hp st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
    hPA_L1 hPB_L1 hdisj hslA hslB hconsA
  intro sA hsA_P hsA_sum
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLRB := stB.hLR; have hRnB := stB.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le; have hLB := hslB.1.L_le; have hRB := hslB.1.R_le
  let kL := stA.L - st0.L; let kR := st0.R - stA.R
  have hEqL : finInterval T.numEdges (q + 1) kL (by dsimp [kL]; omega) = finInterval T.numEdges st0.L kL (by dsimp [kL]; omega) :=
    finInterval_eq_of_eq _ _ hst0_L.symm rfl
  have hEqR : finInterval T.numEdges (T.numEdges - q - 1 + 1 - kR) kR (by dsimp [kR]; omega) = finInterval T.numEdges (stA.R + 1) kR (by dsimp [kR]; omega) :=
    finInterval_eq_of_eq _ _ (by dsimp [kR]; omega) rfl
  obtain ⟨G, hextBG, hch⟩ := stage2FromLeftPlus2 stB (q + 1) (T.numEdges - q - 1) kL kR sA
    hkL_ge2 hkR_ge1 (by dsimp [kL, kR]; omega) (by dsimp [kL]; omega) (by dsimp [kR]; omega) (by omega)
    (by omega) (by omega)
    (fun w hw => hsA_P w (by rw [hEqL, hEqR] at hw; exact hw) _ hs_ev)
    (by rw [hEqL, hEqR]; dsimp [kL, kR]; omega)
    (fun h3 h1 => by dsimp [kL, kR] at h3 h1; omega)
  exact ⟨G, hextBG, fun w hw => let ⟨ls, hl, hnd, hp⟩ := hch w (by
      simp only [List.mem_append, mem_finInterval] at hw ⊢; dsimp [kL, kR]; omega);
    ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩⟩

/-- Pure-AB Stage-2 finisher via Lemma 5b Right Mirror (`cur = n - q - 2`, `sum = n - 2`, `kL ≥ 1, kR ≥ 2, bal ∈ {-1, 0}`). -/
private theorem pureAB_finish_minus2 (T : RootedH3Tree) (q : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (st0 stA stB : BagState T.numEdges) (P_A P_B : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hdisj : ∀ x, P_A x → ¬ P_B x)
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun b => b.stars.length)) P_A)
    (hslB : AssignedSlice stA stB T.starsB P_B)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun b => b.stars.length)).sum)
    (hkL_ge1 : 1 ≤ stA.L - st0.L) (hkR_ge2 : 2 ≤ st0.R - stA.R)
    (hbal : stA.L - st0.L ≤ st0.R - stA.R ∧ st0.R - stA.R ≤ (stA.L - st0.L) + 1)
    (hcurB : stB.cur.val = T.numEdges - q - 2) (hsumB : stB.L + stB.R + 2 = T.numEdges)
    (hszB : stB.R - stB.L + 1 = (T.branchesA.map (fun b => b.stars.sum)).sum) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply pureAB_finish_from_stage2 T q hr hp st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
    hPA_L1 hPB_L1 hdisj hslA hslB hconsA
  intro sA hsA_P hsA_sum
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLRB := stB.hLR; have hRnB := stB.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le; have hLB := hslB.1.L_le; have hRB := hslB.1.R_le
  let kL := stA.L - st0.L; let kR := st0.R - stA.R
  have hEqL : finInterval T.numEdges (q + 1) kL (by dsimp [kL]; omega) = finInterval T.numEdges st0.L kL (by dsimp [kL]; omega) :=
    finInterval_eq_of_eq _ _ hst0_L.symm rfl
  have hEqR : finInterval T.numEdges (T.numEdges - q - 1 + 1 - kR) kR (by dsimp [kR]; omega) = finInterval T.numEdges (stA.R + 1) kR (by dsimp [kR]; omega) :=
    finInterval_eq_of_eq _ _ (by dsimp [kR]; omega) rfl
  obtain ⟨G, hextBG, hch⟩ := stage2FromRightMinus2 stB (q + 1) (T.numEdges - q - 1) kL kR sA
    hkL_ge1 hkR_ge2 (by dsimp [kL, kR]; omega) (by dsimp [kL]; omega) (by dsimp [kR]; omega) (by omega)
    (by omega) (by omega)
    (fun w hw => hsA_P w (by rw [hEqL, hEqR] at hw; exact hw) _ hs_ev)
    (by rw [hEqL, hEqR]; dsimp [kL, kR]; omega)
    (fun h1 h3 => by dsimp [kL, kR] at h1 h3; omega)
  exact ⟨G, hextBG, fun w hw => let ⟨ls, hl, hnd, hp⟩ := hch w (by
      simp only [List.mem_append, mem_finInterval] at hw ⊢; dsimp [kL, kR]; omega);
    ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩⟩

/-- Zero-hole B1 Shell-Bounce finisher (`E_B % 4 = 3, O_B = 0`): executes
    `q+1 --1--> n-q --tLast--> q+1 --(s(q+1)-1)--> n-q-1`, then `stage2Right` on
    `[q+2, q+kA] ∪ [n-q-kA, n-q-1]` (zero holes in `W_R(A)`!). -/
private theorem pureAB_finish_shellBounce_R (T : RootedH3Tree) (q : Nat)
    (preB : List Nat) (tLast : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hBsp : T.starsB = preB ++ [tLast]) (htL : 2 ≤ tLast ∧ tLast % 2 = 0)
    (st0 stA stPre : BagState T.numEdges) (P_A P_Bpre : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPB_L1 : ∀ x, P_Bpre x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q + 1 ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPA_not_nq : ¬ P_A ⟨T.numEdges - q, by have := st0.hRn; omega⟩)
    (hPB_not_nq : ¬ P_Bpre ⟨T.numEdges - q, by have := st0.hRn; omega⟩)
    (hdisj : ∀ x, P_A x → ¬ P_Bpre x)
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun b => b.stars.length)) P_A)
    (hslPre : AssignedSlice stA stPre preB P_Bpre)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun b => b.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurPre : stPre.cur.val = q + 1) (hsumPre : stPre.L + stPre.R = T.numEdges + 2)
    (hszPre : stPre.R - stPre.L + 1 = tLast + (T.branchesA.map (fun b => b.stars.sum)).sum) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLRp := stPre.hLR; have hRnp := stPre.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le; have hLp := hslPre.1.L_le; have hRp := hslPre.1.R_le
  have hL3_ge : 4 ≤ (T.branchesA.map (fun b => b.stars.sum)).sum := by
    have h1 := list_sum_ge_mul 2 (T.branchesA.map (fun b => b.stars.sum)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
      have ha := list_sum_ge_mul 2 b.stars (fun s hs => (hs_ev b hb s hs).1)
      have hb' := list_length_pos_of_ne_nil b.stars_ne; omega)
    have hM_ge : 4 ≤ (T.branchesA.map (fun b => b.stars.length)).sum := by omega
    have h2 : ∀ (bs : List BranchA), (∀ b ∈ bs, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0) →
        2 * (bs.map (fun b => b.stars.length)).sum ≤ (bs.map (fun b => b.stars.sum)).sum := by
      intro bs hbs; induction bs with
      | nil => simp
      | cons b t ih =>
        have ha := list_sum_ge_mul 2 b.stars (fun s hs => (hbs b List.mem_cons_self s hs).1)
        have ht := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA hs_ev; omega
  let vNQ : Fin (n + 1) := ⟨n - q, by omega⟩
  let vWL0 : Fin (n + 1) := ⟨q + 1, by omega⟩
  let stB1 := stPre.stepRaw vNQ stPre.L (stPre.R - 1) (Nat.le_refl _) (by omega) (by omega)
    (by rw [hcurPre]; dsimp [vNQ]; omega) (Or.inr (by dsimp [vNQ]; omega))
  let stB2 := stB1.stepRaw vWL0 (stB1.L + tLast / 2) (stB1.R - tLast / 2)
    (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw]; omega)
    (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw, vNQ, vWL0]; omega)
    (Or.inl (by dsimp [stB1, BagState.stepRaw, vWL0]; omega))
  have hextPreB2 : BagExtends stPre stB2 :=
    { root_eq := rfl
      L_le := by dsimp [stB2, stB1, BagState.stepRaw]; omega
      R_le := by dsimp [stB2, stB1, BagState.stepRaw]; omega
      par_out := fun x hx => by
        dsimp [stB2, stB1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [BagState.stepRaw]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega)] }
  let kLast := finInterval n stPre.L (tLast / 2) (by omega) ++
               finInterval n (stPre.R - tLast / 2) (tLast / 2) (by omega)
  have hkL_nd : kLast.Nodup := by
    dsimp [kLast]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  have hslLast : AssignedSlice stPre stB2 [tLast] (fun x => x = vNQ) :=
    AssignedSlice.singleton hextPreB2 vNQ rfl kLast (by simp [kLast, finInterval_length]; omega) hkL_nd (fun x hx => by
      simp only [kLast, List.mem_append, mem_finInterval] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by omega, by omega, Or.inl (by dsimp [stB2, stB1, BagState.stepRaw]; omega),
          (stPre.hbag_leaf x (by omega) (by omega)).1, ?_⟩
        dsimp [stB2]; exact stB1.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw]; omega)
      · refine ⟨by omega, by omega, Or.inr (by dsimp [stB2, stB1, BagState.stepRaw]; omega),
          (stPre.hbag_leaf x (by omega) (by omega)).1, ?_⟩
        dsimp [stB2]; exact stB1.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw]; omega))
  have hslB : AssignedSlice stA stB2 T.starsB (fun x => P_Bpre x ∨ x = vNQ) := by
    rw [hBsp]
    exact hslPre.append hslLast (fun x hx1 hx2 => by subst hx2; exact hPB_not_nq hx1)
      (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have hhole_par : stB2.tree.par ⟨stPre.R, by omega⟩ = vWL0 := by
    dsimp [stB2, stB1]
    rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inr (by dsimp [BagState.stepRaw]; omega)),
        BagState.stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ _ (by dsimp; omega) (Nat.le_refl _)]
    exact Fin.ext hcurPre
  have hhole_neroot : (⟨stPre.R, by omega⟩ : Fin (n + 1)) ≠ stB2.tree.root :=
    (stPre.hbag_leaf ⟨stPre.R, by omega⟩ (by omega) (Nat.le_refl _)).1
  apply pureAB_finish_from_stage2 T q hr hp st0 stA stB2 P_A (fun x => P_Bpre x ∨ x = vNQ)
    hst0_root hst0_L hst0_R hst0_parL hst0_parR hPA_L1
    (fun x hx => hx.elim (fun h => let p := hPB_L1 x h; p.elim Or.inl (fun h2 => Or.inr (by omega)))
                         (fun h => Or.inr (by rw [h]; dsimp [vNQ]; omega)))
    (fun x hxA hxB => hxB.elim (hdisj x hxA) (fun h => by subst h; exact hPA_not_nq hxA))
    hslA hslB hconsA
  intro sA hsA_P hsA_sum
  let s0 := sA vWL0; let kA := stA.L - st0.L
  have hs0 : 2 ≤ s0 ∧ s0 % 2 = 0 :=
    hsA_P vWL0 (by simp only [List.mem_append, mem_finInterval]; dsimp [vWL0]; omega) _ hs_ev
  have hLB2 : stB2.L = stPre.L + tLast / 2 := rfl
  have hRB2 : stB2.R = stPre.R - 1 - tLast / 2 := rfl
  have hcurB2 : stB2.cur.val = q + 1 := rfl
  have hL_sp : finInterval T.numEdges st0.L kA (by dsimp [kA]; omega) =
      vWL0 :: finInterval T.numEdges (q + 2) (kA - 1) (by dsimp [kA]; omega) := by
    rw [finInterval_eq_of_eq (by dsimp [kA]; omega) (by dsimp [kA]; omega) hst0_L (show kA = (kA - 1) + 1 by dsimp [kA]; omega),
        finInterval_succ_left (by dsimp [kA]; omega)]
  have hsum_rem : s0 + ((finInterval T.numEdges (q + 2) (kA - 1) (by dsimp [kA]; omega)).map sA).sum +
      ((finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega)).map sA).sum = stB2.R - stB2.L + 2 := by
    have hL_sp' := hL_sp; dsimp [kA] at hL_sp'
    rw [hL_sp', List.map_cons, List.sum_cons] at hsA_sum
    change s0 + _ + _ = _ at hsA_sum; dsimp [kA]; omega
  have hrem_pos : 2 ≤ ((finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega)).map sA).sum := by
    have hsp : finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega) =
        ⟨stA.R + 1, by omega⟩ :: finInterval T.numEdges (stA.R + 2) (st0.R - stA.R - 1) (by omega) := by
      rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show st0.R - stA.R = (st0.R - stA.R - 1) + 1 by omega),
          finInterval_succ_left (by omega)]
    rw [hsp, List.map_cons, List.sum_cons]
    have hge := (hsA_P ⟨stA.R + 1, by omega⟩ (by simp only [List.mem_append, mem_finInterval]; omega) _ hs_ev).1
    omega
  obtain ⟨stB3, kB3, hextB3, hcurB3, hLB3, hRB3, hkB3_len, hkB3_nd, hkB3_par⟩ :=
    stepRaw_bundle stB2 ⟨T.numEdges - q - 1, by omega⟩ (stB2.L + (s0 - 2) / 2) (stB2.R - s0 / 2)
      (by omega) (by omega) (by omega)
      (by dsimp; omega) (Or.inr (by dsimp; omega))
  have hEqR : finInterval T.numEdges (T.numEdges - q - 1 + 1 - kA) kA (by dsimp [kA]; omega) =
      finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega) :=
    finInterval_eq_of_eq _ _ (by dsimp [kA]; omega) (by dsimp [kA]; omega)
  obtain ⟨G, hext3G, hch3⟩ := stage2AllEvenRightIntervals stB3 (q + 2) (T.numEdges - q - 1) (kA - 1) kA sA
    (by dsimp [kA]; omega) (by dsimp [kA]; omega)
    (by dsimp [kA] at hLB3 ⊢; omega)
    (by dsimp [kA] at hRB3 ⊢; omega) (by omega)
    (by rw [hcurB3]) (by omega)
    (fun w hw => hsA_P w (by rw [hL_sp, hEqR] at *; simp only [List.mem_append, List.mem_cons] at hw ⊢; rcases hw with h | h; exact Or.inl (Or.inr h); exact Or.inr h) _ hs_ev)
    (by rw [hEqR]; omega)
  have hextB2G := hext3G.trans_bag hextB3
  refine ⟨G, hextB2G, fun w hw => ?_⟩
  by_cases hw0 : w = vWL0
  · subst hw0
    let vHole : Fin (T.numEdges + 1) := ⟨stPre.R, by omega⟩
    refine ⟨vHole :: kB3, by simp only [List.length_cons, hkB3_len]; change _ + 1 = s0; omega, ?_, ?_⟩
    · rw [List.nodup_cons]; refine ⟨fun hm => ?_, hkB3_nd⟩
      have p := hkB3_par vHole hm; dsimp [vHole] at p; omega
    · intro x hx; rw [List.mem_cons] at hx
      rcases hx with rfl | hx3
      · exact ⟨by rw [hextB2G.root_eq]; exact hhole_neroot,
          by rw [hextB2G.par_out vHole (Or.inr (by dsimp [vHole]; omega))]; exact hhole_par⟩
      · have p := hkB3_par x hx3
        have hout3 : x.val < stB3.L ∨ stB3.R < x.val := by rw [hLB3, hRB3]; exact p.2.2.1
        exact ⟨by rw [hext3G.root_eq]; exact p.2.2.2.1,
          by rw [hext3G.par_out x hout3, p.2.2.2.2]; rfl⟩
  · have hw_in : w ∈ finInterval T.numEdges (q + 2) (kA - 1) (by dsimp [kA]; omega) ++
                     finInterval T.numEdges (T.numEdges - q - 1 + 1 - kA) kA (by dsimp [kA]; omega) := by
      rw [hEqR]; rw [hL_sp] at hw
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with (rfl | h) | h
      · exact absurd rfl hw0
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨ls, hl, hnd, hp⟩ := hch3 w hw_in
    exact ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩

/-- Factored Stage-2 body of `pureAB_finish_shellBounce_L` (abstract `stB2` prevents `whnf` expansion). -/
private theorem pureAB_finish_shellBounce_L_stage2 (T : RootedH3Tree) (q : Nat)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (st0 stA stB2 : BagState T.numEdges) (vHole : Fin (T.numEdges + 1))
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hLA : st0.L ≤ stA.L) (hRA : stA.R ≤ st0.R)
    (hLB2_ge : stA.L < stB2.L) (hRB2_le : stB2.R ≤ stA.R)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurB2 : stB2.cur.val = T.numEdges - q - 1) (hsumB2 : stB2.L + stB2.R + 1 = T.numEdges)
    (hB2_sz : stB2.R - stB2.L + 2 = (T.branchesA.map (fun b => b.stars.sum)).sum)
    (hhole_lt : vHole.val < stB2.L)
    (hhole_neroot : vHole ≠ stB2.tree.root)
    (hhole_par : stB2.tree.par vHole = ⟨T.numEdges - q - 1, by have := st0.hRn; omega⟩)
    (sA : Fin (T.numEdges + 1) → Nat)
    (hsA_P : ∀ w ∈ finInterval T.numEdges st0.L (stA.L - st0.L) (by have := stA.hLR; have := stA.hRn; omega) ++
                   finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by have := st0.hRn; omega),
      ∀ P : Nat → Prop, (∀ b ∈ T.branchesA, ∀ s ∈ b.stars, P s) → P (sA w))
    (hsA_sum : ((finInterval T.numEdges st0.L (stA.L - st0.L) (by have := stA.hLR; have := stA.hRn; omega)).map sA).sum +
               ((finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by have := st0.hRn; omega)).map sA).sum =
               (T.branchesA.map (fun b => b.stars.sum)).sum) :
    ∃ G : GracefulParentTree T.numEdges,
      TreeExtendsBag stB2 G ∧
      ∀ w ∈ finInterval T.numEdges st0.L (stA.L - st0.L) (by have := stA.hLR; have := stA.hRn; omega) ++
            finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by have := st0.hRn; omega),
        HasChildren G w (sA w) := by
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLR2 := stB2.hLR; have hRn2 := stB2.hRn
  let vWR0 : Fin (T.numEdges + 1) := ⟨T.numEdges - q - 1, by omega⟩
  let s0 := sA vWR0; let kA := stA.L - st0.L
  have hs0 : 2 ≤ s0 ∧ s0 % 2 = 0 :=
    hsA_P vWR0 (by simp only [List.mem_append, mem_finInterval]; dsimp [vWR0]; omega) _ hs_ev
  have hR_sp : finInterval T.numEdges (stA.R + 1) (st0.R - stA.R) (by omega) =
      finInterval T.numEdges (stA.R + 1) (kA - 1) (by dsimp [kA]; omega) ++ [vWR0] := by
    rw [finInterval_eq_of_eq (by omega) (by omega) rfl (show st0.R - stA.R = (kA - 1) + 1 by dsimp [kA]; omega),
        finInterval_append (by dsimp [kA]; omega),
        finInterval_eq_of_eq (by dsimp [kA]; omega) (by omega) (show stA.R + 1 + (kA - 1) = T.numEdges - q - 1 by dsimp [kA]; omega) rfl,
        finInterval_succ_left (by omega), finInterval_zero]
  have hsum_rem : s0 + ((finInterval T.numEdges st0.L kA (by dsimp [kA]; omega)).map sA).sum +
      ((finInterval T.numEdges (stA.R + 1) (kA - 1) (by dsimp [kA]; omega)).map sA).sum = stB2.R - stB2.L + 2 := by
    rw [hB2_sz, ← hsA_sum, hR_sp, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change s0 + ((finInterval T.numEdges st0.L (stA.L - st0.L) _).map sA).sum + _ =
      ((finInterval T.numEdges st0.L (stA.L - st0.L) _).map sA).sum + (_ + s0)
    rw [Nat.add_assoc, Nat.add_comm s0, Nat.add_assoc]
  have hrem_pos : 2 ≤ ((finInterval T.numEdges st0.L kA (by dsimp [kA]; omega)).map sA).sum := by
    have hsp : finInterval T.numEdges st0.L kA (by dsimp [kA]; omega) =
        ⟨st0.L, by omega⟩ :: finInterval T.numEdges (st0.L + 1) (kA - 1) (by dsimp [kA]; omega) := by
      rw [finInterval_eq_of_eq (by dsimp [kA]; omega) (by dsimp [kA]; omega) rfl (show kA = (kA - 1) + 1 by dsimp [kA]; omega),
          finInterval_succ_left (by dsimp [kA]; omega)]
    rw [hsp, List.map_cons, List.sum_cons]
    have hge := (hsA_P ⟨st0.L, by omega⟩ (by simp only [List.mem_append, mem_finInterval]; omega) _ hs_ev).1
    omega
  obtain ⟨stB3, kB3, hextB3, hcurB3, hLB3, hRB3, hkB3_len, hkB3_nd, hkB3_par⟩ :=
    stepRaw_bundle stB2 ⟨q + 1, by omega⟩ (stB2.L + s0 / 2) (stB2.R - (s0 - 2) / 2)
      (by omega) (by omega) (by omega)
      (by dsimp; omega) (Or.inl (by dsimp; omega))
  have hEqL : finInterval T.numEdges (q + 1) kA (by dsimp [kA]; omega) = finInterval T.numEdges st0.L kA (by dsimp [kA]; omega) :=
    finInterval_eq_of_eq _ _ hst0_L.symm rfl
  have hEqR : finInterval T.numEdges (T.numEdges - q - 2 + 1 - (kA - 1)) (kA - 1) (by dsimp [kA]; omega) =
      finInterval T.numEdges (stA.R + 1) (kA - 1) (by dsimp [kA]; omega) :=
    finInterval_eq_of_eq _ _ (by dsimp [kA]; omega) rfl
  obtain ⟨G, hext3G, hch3⟩ := stage2AllEvenLeftIntervals stB3 (q + 1) (T.numEdges - q - 2) kA (kA - 1) sA
    (by dsimp [kA]; omega) (by dsimp [kA]; omega)
    (by dsimp [kA] at hLB3 ⊢; omega)
    (by dsimp [kA] at hRB3 ⊢; omega) (by omega)
    (by rw [hcurB3]) (by omega)
    (fun w hw => hsA_P w (by simp only [List.mem_append, mem_finInterval] at hw ⊢; dsimp [kA] at hw; omega) _ hs_ev)
    (by rw [hEqL, hEqR]; omega)
  have hextB2G := hext3G.trans_bag hextB3
  refine ⟨G, hextB2G, fun w hw => ?_⟩
  by_cases hw0 : w = vWR0
  · subst hw0
    refine ⟨vHole :: kB3, by simp only [List.length_cons, hkB3_len]; change _ + 1 = s0; omega, ?_, ?_⟩
    · rw [List.nodup_cons]; refine ⟨fun hm => ?_, hkB3_nd⟩
      have p := hkB3_par vHole hm; omega
    · intro x hx; rw [List.mem_cons] at hx
      rcases hx with rfl | hx3
      · exact ⟨by rw [hextB2G.root_eq]; exact hhole_neroot,
          by rw [hextB2G.par_out x (Or.inl hhole_lt)]; exact hhole_par⟩
      · have p := hkB3_par x hx3
        have hout3 : x.val < stB3.L ∨ stB3.R < x.val := by rw [hLB3, hRB3]; exact p.2.2.1
        exact ⟨by rw [hext3G.root_eq]; exact p.2.2.2.1,
          by rw [hext3G.par_out x hout3, p.2.2.2.2]; exact Fin.ext hcurB2⟩
  · have hw_in : w ∈ finInterval T.numEdges (q + 1) kA (by dsimp [kA]; omega) ++
                     finInterval T.numEdges (T.numEdges - q - 2 + 1 - (kA - 1)) (kA - 1) (by dsimp [kA]; omega) := by
      rw [hEqL, hEqR, List.mem_append, mem_finInterval, mem_finInterval]
      rw [List.mem_append, mem_finInterval, mem_finInterval] at hw
      have hne : w.val ≠ T.numEdges - q - 1 := fun h => hw0 (Fin.ext h)
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, by dsimp [kA]; omega⟩
    obtain ⟨ls, hl, hnd, hp⟩ := hch3 w hw_in
    exact ⟨ls, hl, hnd, fun x hx => ⟨(hp x hx).2.2.1, (hp x hx).2.2.2⟩⟩

/-- Zero-hole B2 Shell-Bounce finisher (`E_B % 4 = 3, O_B = 0`): executes
    `n-q-1 --1--> q --tLast--> n-q-1 --(s(n-q-1)-1)--> q+1`, then `stage2Left` on
    `[q+1, q+kA] ∪ [n-q-kA, n-q-2]` (zero holes in `W_L(A)`!). -/
private theorem pureAB_finish_shellBounce_L (T : RootedH3Tree) (q : Nat)
    (preB : List Nat) (tLast : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ b ∈ T.branchesA, b.p = 0)
    (hs_ev : ∀ b ∈ T.branchesA, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (hBsp : T.starsB = preB ++ [tLast]) (htL : 2 ≤ tLast ∧ tLast % 2 = 0)
    (st0 stA stPre : BagState T.numEdges) (P_A P_Bpre : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPB_L1 : ∀ x, P_Bpre x → (1 ≤ x.val ∧ x.val < q) ∨ (T.numEdges - q ≤ x.val ∧ x.val ≤ T.numEdges))
    (hPA_not_q : ¬ P_A ⟨q, by have := st0.hLR; have := st0.hRn; omega⟩)
    (hPB_not_q : ¬ P_Bpre ⟨q, by have := st0.hLR; have := st0.hRn; omega⟩)
    (hdisj : ∀ x, P_A x → ¬ P_Bpre x)
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun b => b.stars.length)) P_A)
    (hslPre : AssignedSlice stA stPre preB P_Bpre)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun b => b.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L) (hq_pos : 1 ≤ q)
    (hcurPre : stPre.cur.val = T.numEdges - q - 1) (hsumPre : stPre.L + stPre.R + 2 = T.numEdges)
    (hszPre : stPre.R - stPre.L + 1 = tLast + (T.branchesA.map (fun b => b.stars.sum)).sum) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLRp := stPre.hLR; have hRnp := stPre.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le; have hLp := hslPre.1.L_le; have hRp := hslPre.1.R_le
  have hL3_ge : 4 ≤ (T.branchesA.map (fun b => b.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (∀ b ∈ bs, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0) →
        2 * (bs.map (fun b => b.stars.length)).sum ≤ (bs.map (fun b => b.stars.sum)).sum := by
      intro bs hbs; induction bs with
      | nil => simp
      | cons b t ih =>
        have ha := list_sum_ge_mul 2 b.stars (fun s hs => (hbs b List.mem_cons_self s hs).1)
        have ht := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA hs_ev; omega
  let vQ : Fin (n + 1) := ⟨q, by omega⟩
  let vWR0 : Fin (n + 1) := ⟨n - q - 1, by omega⟩
  let stB1 := stPre.stepRaw vQ (stPre.L + 1) stPre.R (by omega) (by omega) (Nat.le_refl _)
    (by rw [hcurPre]; dsimp [vQ]; omega) (Or.inl (by dsimp [vQ]; omega))
  let stB2 := stB1.stepRaw vWR0 (stB1.L + tLast / 2) (stB1.R - tLast / 2)
    (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw]; omega)
    (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw, vQ, vWR0]; omega)
    (Or.inr (by dsimp [stB1, BagState.stepRaw, vWR0]; omega))
  have hextPreB2 : BagExtends stPre stB2 :=
    { root_eq := rfl
      L_le := by dsimp [stB2, stB1, BagState.stepRaw]; omega
      R_le := by dsimp [stB2, stB1, BagState.stepRaw]; omega
      par_out := fun x hx => by
        dsimp [stB2, stB1]
        rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by dsimp [BagState.stepRaw]; omega),
            BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega)] }
  let kLast := finInterval n (stPre.L + 1) (tLast / 2) (by omega) ++
               finInterval n (stPre.R + 1 - tLast / 2) (tLast / 2) (by omega)
  have hkL_nd : kLast.Nodup := by
    dsimp [kLast]; rw [List.nodup_append]
    refine ⟨finInterval_nodup _ _ _ _, finInterval_nodup _ _ _ _, fun a ha b hb hab => ?_⟩
    rw [mem_finInterval] at ha hb; subst hab; omega
  have hslLast : AssignedSlice stPre stB2 [tLast] (fun x => x = vQ) :=
    AssignedSlice.singleton hextPreB2 vQ rfl kLast (by simp [kLast, finInterval_length]; omega) hkL_nd (fun x hx => by
      simp only [kLast, List.mem_append, mem_finInterval] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by omega, by omega, Or.inl (by dsimp [stB2, stB1, BagState.stepRaw]; omega),
          (stPre.hbag_leaf x (by omega) (by omega)).1, ?_⟩
        dsimp [stB2]; exact stB1.stepRaw_par_kept_left _ _ _ _ _ _ _ _ x (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw]; omega)
      · refine ⟨by omega, by omega, Or.inr (by dsimp [stB2, stB1, BagState.stepRaw]; omega),
          (stPre.hbag_leaf x (by omega) (by omega)).1, ?_⟩
        dsimp [stB2]; exact stB1.stepRaw_par_kept_right _ _ _ _ _ _ _ _ x (by dsimp [stB1, BagState.stepRaw]; omega) (by dsimp [stB1, BagState.stepRaw]; omega))
  have hslB : AssignedSlice stA stB2 T.starsB (fun x => P_Bpre x ∨ x = vQ) := by
    rw [hBsp]
    exact hslPre.append hslLast (fun x hx1 hx2 => by subst hx2; exact hPB_not_q hx1)
      (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have hhole_par : stB2.tree.par ⟨stPre.L, by omega⟩ = vWR0 := by
    dsimp [stB2, stB1]
    rw [BagState.stepRaw_par_outside _ _ _ _ _ _ _ _ _ _ (Or.inl (by dsimp [BagState.stepRaw]; omega)),
        BagState.stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _) (by dsimp; omega)]
    exact Fin.ext hcurPre
  have hhole_neroot : (⟨stPre.L, by omega⟩ : Fin (n + 1)) ≠ stB2.tree.root :=
    (stPre.hbag_leaf ⟨stPre.L, by omega⟩ (Nat.le_refl _) (by omega)).1
  apply pureAB_finish_from_stage2 T q hr hp st0 stA stB2 P_A (fun x => P_Bpre x ∨ x = vQ)
    hst0_root hst0_L hst0_R hst0_parL hst0_parR hPA_L1
    (fun x hx => hx.elim (fun h => let p := hPB_L1 x h; p.elim (fun h1 => Or.inl (by omega)) Or.inr)
                         (fun h => Or.inl (by rw [h]; dsimp [vQ]; omega)))
    (fun x hxA hxB => hxB.elim (hdisj x hxA) (fun h => by subst h; exact hPA_not_q hxA))
    hslA hslB hconsA
  intro sA hsA_P hsA_sum
  exact pureAB_finish_shellBounce_L_stage2 T q hs_ev st0 stA stB2 ⟨stPre.L, by omega⟩
    hst0_L hst0_R hLA hRA (by dsimp [stB2, stB1, BagState.stepRaw]; omega)
    (by dsimp [stB2, stB1, BagState.stepRaw]; omega) hkA_eq hkA_ge2 rfl
    (by dsimp [stB2, stB1, BagState.stepRaw]; omega)
    (by dsimp [stB2, stB1, BagState.stepRaw]; omega)
    (by dsimp [stB2, stB1, BagState.stepRaw]; omega) hhole_neroot hhole_par sA hsA_P hsA_sum

/-! ## 4. Theorem 1B (Arbitrary Height-2 Stars with All-Even `s(w) ≥ 2`) -/

private theorem starsB_ge1_sum (T : RootedH3Tree) (l : List Nat) (hsub : ∀ t ∈ l, t ∈ T.starsB) :
    l.length ≤ l.sum := by
  have h := list_sum_ge_mul 1 l (fun x hx => T.starsB_pos x (hsub x hx)); omega

/-- Reusable `B`-star reindex helper: lift `AssignedSlice stA stB (listFilterPartition ...)` back to `T.starsB`. -/
theorem AssignedSlice.reindex {n : Nat} {st0 st1 : BagState n} {ds ds' : List Nat}
    {P : Fin (n + 1) → Prop} (e : Equiv (Fin ds.length) (Fin ds'.length))
    (hds : ∀ i, ds'[e.toFun i] = ds[i]) (h : AssignedSlice st0 st1 ds' P) :
    AssignedSlice st0 st1 ds P := by
  obtain ⟨hext, lbls', kids', hinj', hP', hlen', hnd', hpar'⟩ := h
  exact ⟨hext, fun i => lbls' (e.toFun i), fun i => kids' (e.toFun i),
    fun i1 i2 heq => e.bijective.1 (hinj' _ _ heq), fun i => hP' (e.toFun i),
    fun i => by rw [hlen' (e.toFun i), hds i], fun i => hnd' (e.toFun i), fun i x hx => hpar' (e.toFun i) x hx⟩

/-- Factored `E_B % 4 = 1` case of `finish_B_oddBlock_R`. -/
private theorem finish_B_oddBlock_R_E1 (T : RootedH3Tree) (q b : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_ev : ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0)
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < b + 1) ∨ (T.numEdges + 1 - b ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - b) + 1) (hb_le : b ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = T.numEdges - b) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (h1 : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (b + 1 ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - b)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  change evB.length % 4 = 1 at h1
  let isOddB : Nat → Bool := fun t => !isEvenB t
  let ⟨eP2, heP2⟩ := listFilterPartitionEquiv T.starsB isOddB
  have hpart2 : listFilterPartition T.starsB isOddB = odB ++ evB := by
    dsimp [listFilterPartition, isOddB, odB, evB]; congr 1; apply List.filter_congr; intro x _; simp
  let evPre := evB.take (evB.length - 1); let eLast := evB[evB.length - 1]'(by omega)
  have hev_sp : evPre ++ [eLast] = evB := by
    have h1' := List.take_append_drop (evB.length - 1) evB
    have h2' : evB.drop (evB.length - 1) = [eLast] := by
      rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
    rw [h2'] at h1'; exact h1'
  have hlist_eq : odB ++ evPre ++ [eLast] = listFilterPartition T.starsB isOddB := by
    rw [List.append_assoc, hev_sp, hpart2]
  have hsum_eq : odB.sum + evPre.sum + eLast = T.starsB.sum := by
    have h := congrArg List.sum hev_sp; simp at h; omega
  obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
    stage1_oddBlock_E1 stA (q + 1) (n - q - 1) (b + 1) (n - b) dB (evB.length / 4) (odB.length / 2) odB evPre eLast
      (by omega) (by dsimp [evPre]; rw [List.length_take]; omega) (by dsimp [dB]; omega)
      hod_p (fun x hx => hev_p x (hev_sp ▸ List.mem_append_left _ hx)) (hev_p eLast (List.getElem_mem _))
      (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
  rw [hlist_eq] at hslB0
  exact pureAB_finish_plus2 T q hr hp hs_ev st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
    hPA_L1 hPB_L1 hdisj hslA (hslB0.reindex eP2 heP2) hconsA hkA_ge2 (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Factored `E_B % 4 = 2` case of `finish_B_oddBlock_R`. -/
private theorem finish_B_oddBlock_R_E2 (T : RootedH3Tree) (q b : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_par : (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < b + 1) ∨ (T.numEdges + 1 - b ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - b) + 1) (hb_le : b ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_pos : 1 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = T.numEdges - b) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (h2 : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 2) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2' : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2' T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (b + 1 ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - b)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isEvenB
  change evB.length % 4 = 2 at h2
  rcases ho_eq : odB with _ | ⟨o0, odRest⟩
  · rw [ho_eq] at hEO_len; simp at hEO_len; omega
  · let L1 := listFilterPartition T.starsB isEvenB
    let idxO : Fin L1.length := ⟨evB.length, by dsimp [L1]; rw [listFilterPartition_length]; omega⟩
    have hmtf : listMoveToFront L1 idxO = o0 :: (evB ++ odRest) := by
      dsimp [listMoveToFront, L1, listFilterPartition, idxO]
      have hget : (evB ++ odB)[evB.length]'(by rw [List.length_append]; omega) = o0 := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
      have htk : (evB ++ odB).take evB.length = evB := List.take_left
      have hdr : (evB ++ odB).drop (evB.length + 1) = odRest := by rw [ho_eq]; exact list_drop_append_cons' evB odRest o0
      simp [evB, odB, hget, htk, hdr]
    have hsum_eq : o0 + evB.sum + odRest.sum = T.starsB.sum := by
      rw [ho_eq] at hpart_sum; simp at hpart_sum; omega
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_oddBlock_E2 stA (q + 1) (n - q - 1) (b + 1) (n - b) dB (evB.length / 4) (odRest.length / 2) o0 evB odRest
        (by omega) (by rw [ho_eq] at hEO_len; simp at hEO_len; omega) (by rw [ho_eq] at hEO_len; simp at hEO_len; dsimp [dB]; omega)
        (hod_p o0 (by rw [ho_eq]; simp)) hev_p (fun x hx => hod_p x (by rw [ho_eq]; simp [hx]))
        (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    rw [← hmtf] at hslB0
    have hslB1 := (hslB0.reindex (listMoveToFrontEquiv L1 idxO) (listMoveToFront_getElem L1 idxO)).reindex eP heP
    exact pureAB_finish_altR T q hr hp hs_par st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA hslB1 hconsA (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Factored `E_B % 4 = 3` case of `finish_B_oddBlock_R` (Shell-Bounce R or `stage1_oddBlock_E3_O2`). -/
private theorem finish_B_oddBlock_R_E3 (T : RootedH3Tree) (q b : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_ev : ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0)
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < b + 1) ∨ (T.numEdges + 1 - b ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - b) + 1) (hb_le : b ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = T.numEdges - b) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (h3 : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 3) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (b + 1 ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - b)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isEvenB
  change evB.length % 4 = 3 at h3
  by_cases ho0 : odB.length = 0
  · have hall_ev : ∀ t ∈ T.starsB, 2 ≤ t ∧ t % 2 = 0 := fun t ht => by
      by_cases he : isEvenB t = true
      · exact hev_p t (List.mem_filter.mpr ⟨ht, he⟩)
      · exfalso; have hm : t ∈ odB := List.mem_filter.mpr ⟨ht, by simp [he]⟩
        rw [List.eq_nil_of_length_eq_zero ho0] at hm; simp at hm
    let preB := T.starsB.take (T.starsB.length - 1); let tLast := T.starsB[T.starsB.length - 1]'(by omega)
    have hBsp : T.starsB = preB ++ [tLast] := by
      have h1' := List.take_append_drop (T.starsB.length - 1) T.starsB
      have h2' : T.starsB.drop (T.starsB.length - 1) = [tLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'.symm
    have hpre_len : preB.length = 4 * (evB.length / 4) + 2 := by dsimp [preB]; rw [List.length_take]; omega
    have hpre_ev : ∀ x ∈ preB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => hall_ev x (List.mem_of_mem_take hx)
    have hsum_sp : preB.sum + tLast = T.starsB.sum := by have := congrArg List.sum hBsp; simp at this; omega
    have hpre_sum_ev : preB.sum % 2 = 0 := by have := list_sum_half_eq_half_sum preB (fun x hx => (hpre_ev x hx).2); omega
    obtain ⟨stPre, hcurPre, hLPre, hRPre, hsumPre, hslPre⟩ :=
      stage1EvenAltOddCountRL (evB.length / 4) stA (b + 1) (n - b) n preB hpre_len hpre_ev (by omega)
        (by omega) (by omega) (by omega) hcurA hsumA (by omega)
    exact pureAB_finish_shellBounce_R T q preB tLast hr hp hs_ev hBsp (hall_ev tLast (List.getElem_mem _))
      st0 stA stPre P_A (fun x => (b + 1 ≤ x.val ∧ x.val < q + 1) ∨ (n - q + 1 ≤ x.val ∧ x.val ≤ n - b))
      hst0_root hst0_L hst0_R hst0_parL hst0_parR hPA_L1
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun h => by rcases hPA_bounds _ h with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp at * <;> omega)
      (fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp at * <;> omega)
      (fun x hxA hxB => by rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      hslA (hslPre.weaken (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
      hconsA hkA_eq hkA_ge2 (by omega) hsumPre (by omega)
  · rcases ho_eq : odB with _ | ⟨o0, odTail⟩
    · rw [ho_eq] at ho0; simp at ho0
    · have hot_pos : 1 ≤ odTail.length := by rw [ho_eq] at hEO_len; simp at hEO_len; omega
      let evPre := evB.take (evB.length - 1); let eLast := evB[evB.length - 1]'(by omega)
      let odMid := odTail.take (odTail.length - 1); let oLast := odTail[odTail.length - 1]'(by omega)
      have hev_sp : evPre ++ [eLast] = evB := by
        have h1' := List.take_append_drop (evB.length - 1) evB
        have h2' : evB.drop (evB.length - 1) = [eLast] := by
          rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
        rw [h2'] at h1'; exact h1'
      have hot_sp : odMid ++ [oLast] = odTail := by
        have h1' := List.take_append_drop (odTail.length - 1) odTail
        have h2' : odTail.drop (odTail.length - 1) = [oLast] := by
          rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
        rw [h2'] at h1'; exact h1'
      let idxO : Fin (listFilterPartition T.starsB isEvenB).length := ⟨evB.length, by rw [listFilterPartition_length]; omega⟩
      have hmtf : listMoveToFront (listFilterPartition T.starsB isEvenB) idxO = o0 :: (evB ++ odTail) := by
        dsimp [listMoveToFront, listFilterPartition, idxO]
        have hget : (evB ++ odB)[evB.length]'(by rw [List.length_append]; omega) = o0 := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
        have htk : (evB ++ odB).take evB.length = evB := List.take_left
        have hdr : (evB ++ odB).drop (evB.length + 1) = odTail := by rw [ho_eq]; exact list_drop_append_cons' evB odTail o0
        simp [evB, odB, hget, htk, hdr]
      let idxE : Fin (o0 :: (evB ++ odTail)).length := ⟨evB.length, by simp; omega⟩
      have hmtb : listMoveToBack (o0 :: (evB ++ odTail)) idxE = o0 :: evPre ++ odMid ++ [oLast, eLast] := by
        have hev_succ : evB.length = evPre.length + 1 := by dsimp [evPre]; rw [List.length_take]; omega
        dsimp [listMoveToBack, idxE]
        have hget : (o0 :: (evB ++ odTail))[evB.length]'(by simp; omega) = eLast := by
          have h1 := list_getElem_eq_of_eq (show o0 :: (evB ++ odTail) = o0 :: ((evPre ++ [eLast]) ++ odTail) by rw [hev_sp])
            evB.length (by simp; omega) (by rw [← hev_sp]; simp)
          rw [h1]; simp only [hev_succ, List.getElem_cons_succ, List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append_right (Nat.le_refl _)]; simp
        have htk : (o0 :: (evB ++ odTail)).take evB.length = o0 :: evPre := by
          rw [hev_succ, List.take_succ_cons, List.take_append_of_le_length (by omega), show evPre.length = evB.length - 1 by omega]
        have hdr : (o0 :: (evB ++ odTail)).drop (evB.length + 1) = odTail := by
          simp only [List.drop_succ_cons]; exact List.drop_left
        rw [hget, htk, hdr, ← hot_sp]; simp [List.append_assoc]
      have hsum_eq : o0 + evPre.sum + odMid.sum + oLast + eLast = T.starsB.sum := by
        have h1' := congrArg List.sum hev_sp; have h2' := congrArg List.sum hot_sp
        rw [ho_eq] at hpart_sum; simp at h1' h2' hpart_sum; omega
      obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
        stage1_oddBlock_E3_O2 stA (q + 1) (n - q - 1) (b + 1) (n - b) dB (evB.length / 4) (odMid.length / 2)
          o0 evPre odMid oLast eLast (by dsimp [evPre]; rw [List.length_take]; omega)
          (by dsimp [odMid]; rw [List.length_take]; rw [ho_eq] at hEO_len; simp at hEO_len; omega)
          (by dsimp [odMid, dB]; rw [List.length_take]; rw [ho_eq] at hEO_len; simp at hEO_len; omega)
          (hod_p o0 (by rw [ho_eq]; simp)) (fun x hx => hev_p x (hev_sp ▸ List.mem_append_left _ hx))
          (fun x hx => hod_p x (by rw [ho_eq]; exact List.mem_cons_of_mem _ (hot_sp ▸ List.mem_append_left _ hx)))
          (hod_p oLast (by rw [ho_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem _)))
          (hev_p eLast (List.getElem_mem _))
          (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
      rw [← hmtb] at hslB0
      have hslB1 := hslB0.reindex (listMoveToBackEquiv _ idxE) (listMoveToBack_getElem _ idxE)
      rw [← hmtf] at hslB1
      have hslB2 := (hslB1.reindex (listMoveToFrontEquiv _ idxO) (listMoveToFront_getElem _ idxO)).reindex eP heP
      exact pureAB_finish_minus2 T q hr hp hs_ev st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
        hPA_L1 hPB_L1 hdisj hslA hslB2 hconsA (by omega) (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Reusable odd-`k` B-star dispatcher from Right-dominant block (`cur = n - b`, `sum = n`, `kL = kR = kA`).
    Handles ALL 5 residues of `E_B mod 4` for all-even `s`, AND `E_B % 2 = 0` for all-odd `s` (Thm 2A)! -/
theorem finish_B_oddBlock_R (T : RootedH3Tree) (q b : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_par : (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < b + 1) ∨ (T.numEdges + 1 - b ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - b) + 1) (hb_le : b ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_pos : 1 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = T.numEdges - b) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (hEB_odd_ok : (T.starsB.filter (fun t => t % 2 == 0)).length % 2 = 1 →
      (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) ∧ 2 ≤ stA.L - st0.L) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih =>
        have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs)
        simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (b + 1 ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - b)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isEvenB
  have hmod4 : evB.length % 4 = 0 ∨ evB.length % 4 = 1 ∨ evB.length % 4 = 2 ∨ evB.length % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · -- E_B % 4 = 0 -> stage1_oddBlock_E0 -> pureAB_finish_altL
    let jB := odB.length / 2
    let odPre := odB.take (2 * jB); let odLast := odB[2 * jB]'(by omega)
    have hod_sp : odPre ++ [odLast] = odB := by
      have h1' := List.take_append_drop (2 * jB) odB
      have h2' : odB.drop (2 * jB) = [odLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    have hlist_eq : evB ++ odPre ++ [odLast] = listFilterPartition T.starsB isEvenB := by
      rw [List.append_assoc, hod_sp]; rfl
    have hsum_eq : evB.sum + odPre.sum + odLast = T.starsB.sum := by
      have h := congrArg List.sum hod_sp; simp at h; omega
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_oddBlock_E0 stA (q + 1) (n - q - 1) (b + 1) (n - b) dB (evB.length / 4) jB evB odPre odLast
        (by omega) (by dsimp [odPre]; rw [List.length_take]; omega) (by dsimp [dB]; omega)
        hev_p (fun x hx => hod_p x (hod_sp ▸ List.mem_append_left _ hx)) (hod_p odLast (List.getElem_mem _))
        (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    rw [hlist_eq] at hslB0
    exact pureAB_finish_altL T q hr hp hs_par st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA (hslB0.reindex eP heP) hconsA hkA_pos (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)
  · -- E_B % 4 = 1 -> delegated to finish_B_oddBlock_R_E1
    obtain ⟨hs_ev, hkA_ge2⟩ := hEB_odd_ok (by dsimp [evB, isEvenB] at h1; omega)
    exact finish_B_oddBlock_R_E1 T q b hr hp hs_ev st0 stA P_A hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_bounds hslA hk_len hb_le hconsA hkA_eq hkA_ge2 hcurA hsumA hszA h1
  · -- E_B % 4 = 2 -> delegated to finish_B_oddBlock_R_E2
    exact finish_B_oddBlock_R_E2 T q b hr hp hs_par st0 stA P_A hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_bounds hslA hk_len hb_le hconsA hkA_eq hkA_pos hcurA hsumA hszA h2
  · -- E_B % 4 = 3 -> delegated to finish_B_oddBlock_R_E3
    obtain ⟨hs_ev, hkA_ge2⟩ := hEB_odd_ok (by dsimp [evB, isEvenB] at h3; omega)
    exact finish_B_oddBlock_R_E3 T q b hr hp hs_ev st0 stA P_A hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_bounds hslA hk_len hb_le hconsA hkA_eq hkA_ge2 hcurA hsumA hszA h3

/-- Factored `E_B % 4 = 1` case of `finish_B_oddBlock_L`. -/
private theorem finish_B_oddBlock_L_E1 (T : RootedH3Tree) (q bL : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_ev : ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0)
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < bL) ∨ (T.numEdges - bL ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - bL) + 1) (hbL_pos : 2 ≤ bL) (hbL_le : bL ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = bL) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (h1 : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - bL
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (bL ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - bL - 1)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  change evB.length % 4 = 1 at h1
  let isOddB : Nat → Bool := fun t => !isEvenB t
  let ⟨eP2, heP2⟩ := listFilterPartitionEquiv T.starsB isOddB
  have hpart2 : listFilterPartition T.starsB isOddB = odB ++ evB := by
    dsimp [listFilterPartition, isOddB, odB, evB]; congr 1; apply List.filter_congr; intro x _; simp
  let evPre := evB.take (evB.length - 1); let eLast := evB[evB.length - 1]'(by omega)
  have hev_sp : evPre ++ [eLast] = evB := by
    have h1' := List.take_append_drop (evB.length - 1) evB
    have h2' : evB.drop (evB.length - 1) = [eLast] := by
      rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
    rw [h2'] at h1'; exact h1'
  have hlist_eq : odB ++ evPre ++ [eLast] = listFilterPartition T.starsB isOddB := by
    rw [List.append_assoc, hev_sp, hpart2]
  have hsum_eq : odB.sum + evPre.sum + eLast = T.starsB.sum := by
    have h := congrArg List.sum hev_sp; simp at h; omega
  obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
    stage1_oddBlockLR_E1 stA (q + 1) (n - q - 1) bL (n - bL - 1) dB (evB.length / 4) (odB.length / 2) odB evPre eLast
      (by omega) (by dsimp [evPre]; rw [List.length_take]; omega) (by dsimp [dB]; omega)
      hod_p (fun x hx => hev_p x (hev_sp ▸ List.mem_append_left _ hx)) (hev_p eLast (List.getElem_mem _))
      (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
  rw [hlist_eq] at hslB0
  exact pureAB_finish_minus2 T q hr hp hs_ev st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
    hPA_L1 hPB_L1 hdisj hslA (hslB0.reindex eP2 heP2) hconsA (by omega) (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Factored `E_B % 4 = 2` case of `finish_B_oddBlock_L`. -/
private theorem finish_B_oddBlock_L_E2 (T : RootedH3Tree) (q bL : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_par : (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < bL) ∨ (T.numEdges - bL ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - bL) + 1) (hbL_pos : 2 ≤ bL) (hbL_le : bL ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = bL) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (h2 : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 2) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - bL
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2' : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2' T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (bL ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - bL - 1)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isEvenB
  change evB.length % 4 = 2 at h2
  rcases ho_eq : odB with _ | ⟨o0, odRest⟩
  · rw [ho_eq] at hEO_len; simp at hEO_len; omega
  · let L1 := listFilterPartition T.starsB isEvenB
    let idxO : Fin L1.length := ⟨evB.length, by dsimp [L1]; rw [listFilterPartition_length]; omega⟩
    have hmtf : listMoveToFront L1 idxO = o0 :: (evB ++ odRest) := by
      dsimp [listMoveToFront, L1, listFilterPartition, idxO]
      have hget : (evB ++ odB)[evB.length]'(by rw [List.length_append]; omega) = o0 := by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
      have htk : (evB ++ odB).take evB.length = evB := List.take_left
      have hdr : (evB ++ odB).drop (evB.length + 1) = odRest := by rw [ho_eq]; exact list_drop_append_cons' evB odRest o0
      simp [evB, odB, hget, htk, hdr]
    have hsum_eq : o0 + evB.sum + odRest.sum = T.starsB.sum := by
      rw [ho_eq] at hpart_sum; simp at hpart_sum; omega
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_oddBlockLR_E2 stA (q + 1) (n - q - 1) bL (n - bL - 1) dB (evB.length / 4) (odRest.length / 2) o0 evB odRest
        (by omega) (by rw [ho_eq] at hEO_len; simp at hEO_len; omega) (by rw [ho_eq] at hEO_len; simp at hEO_len; dsimp [dB]; omega)
        (hod_p o0 (by rw [ho_eq]; simp)) hev_p (fun x hx => hod_p x (by rw [ho_eq]; simp [hx]))
        (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    rw [← hmtf] at hslB0
    have hslB1 := (hslB0.reindex (listMoveToFrontEquiv L1 idxO) (listMoveToFront_getElem L1 idxO)).reindex eP heP
    exact pureAB_finish_altL T q hr hp hs_par st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA hslB1 hconsA (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Factored `E_B % 4 = 3` case of `finish_B_oddBlock_L` (Shell-Bounce L or `stage1_oddBlockLR_E3_O2`). -/
private theorem finish_B_oddBlock_L_E3 (T : RootedH3Tree) (q bL : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_ev : ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0)
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < bL) ∨ (T.numEdges - bL ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - bL) + 1) (hbL_pos : 2 ≤ bL) (hbL_le : bL ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = bL) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (h3 : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 3) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - bL
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (bL ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - bL - 1)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isEvenB
  change evB.length % 4 = 3 at h3
  by_cases ho0 : odB.length = 0
  · have hall_ev : ∀ t ∈ T.starsB, 2 ≤ t ∧ t % 2 = 0 := fun t ht => by
      by_cases he : isEvenB t = true
      · exact hev_p t (List.mem_filter.mpr ⟨ht, he⟩)
      · exfalso; have hm : t ∈ odB := List.mem_filter.mpr ⟨ht, by simp [he]⟩
        rw [List.eq_nil_of_length_eq_zero ho0] at hm; simp at hm
    let preB := T.starsB.take (T.starsB.length - 1); let tLast := T.starsB[T.starsB.length - 1]'(by omega)
    have hBsp : T.starsB = preB ++ [tLast] := by
      have h1' := List.take_append_drop (T.starsB.length - 1) T.starsB
      have h2' : T.starsB.drop (T.starsB.length - 1) = [tLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'.symm
    have hpre_len : preB.length = 4 * (evB.length / 4) + 2 := by dsimp [preB]; rw [List.length_take]; omega
    have hpre_ev : ∀ x ∈ preB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => hall_ev x (List.mem_of_mem_take hx)
    have hsum_sp : preB.sum + tLast = T.starsB.sum := by have := congrArg List.sum hBsp; simp at this; omega
    have hpre_sum_ev : preB.sum % 2 = 0 := by have := list_sum_half_eq_half_sum preB (fun x hx => (hpre_ev x hx).2); omega
    obtain ⟨stPre, hcurPre, hLPre, hRPre, hsumPre, hslPre⟩ :=
      stage1EvenAltOddCountLR (evB.length / 4) stA bL (n - bL - 1) n preB hpre_len hpre_ev (by omega)
        (by omega) (by omega) (by omega) hcurA hsumA (by omega)
    exact pureAB_finish_shellBounce_L T q preB tLast hr hp hs_ev hBsp (hall_ev tLast (List.getElem_mem _))
      st0 stA stPre P_A (fun x => (bL ≤ x.val ∧ x.val < q) ∨ (n - q ≤ x.val ∧ x.val ≤ n - bL - 1))
      hst0_root hst0_L hst0_R hst0_parL hst0_parR hPA_L1
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (fun h => by rcases hPA_bounds _ h with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp at * <;> omega)
      (fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp at * <;> omega)
      (fun x hxA hxB => by rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      hslA (hslPre.weaken (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
      hconsA hkA_eq hkA_ge2 (by omega) (by dsimp [n] at hcurPre; omega) (by dsimp [n] at hsumPre; omega) (by omega)
  · rcases ho_eq : odB with _ | ⟨o0, odTail⟩
    · rw [ho_eq] at ho0; simp at ho0
    · have hot_pos : 1 ≤ odTail.length := by rw [ho_eq] at hEO_len; simp at hEO_len; omega
      let evPre := evB.take (evB.length - 1); let eLast := evB[evB.length - 1]'(by omega)
      let odMid := odTail.take (odTail.length - 1); let oLast := odTail[odTail.length - 1]'(by omega)
      have hev_sp : evPre ++ [eLast] = evB := by
        have h1' := List.take_append_drop (evB.length - 1) evB
        have h2' : evB.drop (evB.length - 1) = [eLast] := by
          rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
        rw [h2'] at h1'; exact h1'
      have hot_sp : odMid ++ [oLast] = odTail := by
        have h1' := List.take_append_drop (odTail.length - 1) odTail
        have h2' : odTail.drop (odTail.length - 1) = [oLast] := by
          rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
        rw [h2'] at h1'; exact h1'
      let idxO : Fin (listFilterPartition T.starsB isEvenB).length := ⟨evB.length, by rw [listFilterPartition_length]; omega⟩
      have hmtf : listMoveToFront (listFilterPartition T.starsB isEvenB) idxO = o0 :: (evB ++ odTail) := by
        dsimp [listMoveToFront, listFilterPartition, idxO]
        have hget : (evB ++ odB)[evB.length]'(by rw [List.length_append]; omega) = o0 := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp [ho_eq]
        have htk : (evB ++ odB).take evB.length = evB := List.take_left
        have hdr : (evB ++ odB).drop (evB.length + 1) = odTail := by rw [ho_eq]; exact list_drop_append_cons' evB odTail o0
        simp [evB, odB, hget, htk, hdr]
      let idxE : Fin (o0 :: (evB ++ odTail)).length := ⟨evB.length, by simp; omega⟩
      have hmtb : listMoveToBack (o0 :: (evB ++ odTail)) idxE = o0 :: evPre ++ odMid ++ [oLast, eLast] := by
        have hev_succ : evB.length = evPre.length + 1 := by dsimp [evPre]; rw [List.length_take]; omega
        dsimp [listMoveToBack, idxE]
        have hget : (o0 :: (evB ++ odTail))[evB.length]'(by simp; omega) = eLast := by
          have h1 := list_getElem_eq_of_eq (show o0 :: (evB ++ odTail) = o0 :: ((evPre ++ [eLast]) ++ odTail) by rw [hev_sp])
            evB.length (by simp; omega) (by rw [← hev_sp]; simp)
          rw [h1]; simp only [hev_succ, List.getElem_cons_succ, List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append_right (Nat.le_refl _)]; simp
        have htk : (o0 :: (evB ++ odTail)).take evB.length = o0 :: evPre := by
          rw [hev_succ, List.take_succ_cons, List.take_append_of_le_length (by omega), show evPre.length = evB.length - 1 by omega]
        have hdr : (o0 :: (evB ++ odTail)).drop (evB.length + 1) = odTail := by
          simp only [List.drop_succ_cons]; exact List.drop_left
        rw [hget, htk, hdr, ← hot_sp]; simp [List.append_assoc]
      have hsum_eq : o0 + evPre.sum + odMid.sum + oLast + eLast = T.starsB.sum := by
        have h1' := congrArg List.sum hev_sp; have h2' := congrArg List.sum hot_sp
        rw [ho_eq] at hpart_sum; simp at h1' h2' hpart_sum; omega
      obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
        stage1_oddBlockLR_E3_O2 stA (q + 1) (n - q - 1) bL (n - bL - 1) dB (evB.length / 4) (odMid.length / 2)
          o0 evPre odMid oLast eLast (by dsimp [evPre]; rw [List.length_take]; omega)
          (by dsimp [odMid]; rw [List.length_take]; rw [ho_eq] at hEO_len; simp at hEO_len; omega)
          (by dsimp [odMid, dB]; rw [List.length_take]; rw [ho_eq] at hEO_len; simp at hEO_len; omega)
          (hod_p o0 (by rw [ho_eq]; simp)) (fun x hx => hev_p x (hev_sp ▸ List.mem_append_left _ hx))
          (fun x hx => hod_p x (by rw [ho_eq]; exact List.mem_cons_of_mem _ (hot_sp ▸ List.mem_append_left _ hx)))
          (hod_p oLast (by rw [ho_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem _)))
          (hev_p eLast (List.getElem_mem _))
          (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
      rw [← hmtb] at hslB0
      have hslB1 := hslB0.reindex (listMoveToBackEquiv _ idxE) (listMoveToBack_getElem _ idxE)
      rw [← hmtf] at hslB1
      have hslB2 := (hslB1.reindex (listMoveToFrontEquiv _ idxO) (listMoveToFront_getElem _ idxO)).reindex eP heP
      exact pureAB_finish_plus2 T q hr hp hs_ev st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
        hPA_L1 hPB_L1 hdisj hslA hslB2 hconsA hkA_ge2 (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Reusable odd-`k` B-star dispatcher from Left-dominant block (`cur = bL`, `sum = n`, `kL = kR = kA ≥ 2`).
    Handles ALL 5 residues of `E_B mod 4` for all-even `s`, AND `E_B % 2 = 0` for all-odd `s` (Thm 2A)! -/
theorem finish_B_oddBlock_L (T : RootedH3Tree) (q bL : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_par : (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < bL) ∨ (T.numEdges - bL ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - bL) + 1) (hbL_pos : 2 ≤ bL) (hbL_le : bL ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hkA_eq : stA.L - st0.L = st0.R - stA.R) (hkA_ge2 : 2 ≤ stA.L - st0.L)
    (hcurA : stA.cur.val = bL) (hsumA : stA.L + stA.R = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (hEB_odd_ok : (T.starsB.filter (fun t => t % 2 == 0)).length % 2 = 1 →
      ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - bL
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih =>
        have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs)
        simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isEvenB : Nat → Bool := fun t => t % 2 == 0
  let evB := T.starsB.filter isEvenB
  let odB := T.starsB.filter (fun t => !isEvenB t)
  have hEO_len : evB.length + odB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isEvenB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : evB.sum + odB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isEvenB id; simpa [listFilterPartition, evB, odB] using h
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isEvenB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (bL ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - bL - 1)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isEvenB
  have hmod4 : evB.length % 4 = 0 ∨ evB.length % 4 = 1 ∨ evB.length % 4 = 2 ∨ evB.length % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · -- E_B % 4 = 0 -> stage1_oddBlockLR_E0 -> pureAB_finish_altR
    let jB := odB.length / 2
    let odPre := odB.take (2 * jB); let odLast := odB[2 * jB]'(by omega)
    have hod_sp : odPre ++ [odLast] = odB := by
      have h1' := List.take_append_drop (2 * jB) odB
      have h2' : odB.drop (2 * jB) = [odLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    have hlist_eq : evB ++ odPre ++ [odLast] = listFilterPartition T.starsB isEvenB := by
      rw [List.append_assoc, hod_sp]; rfl
    have hsum_eq : evB.sum + odPre.sum + odLast = T.starsB.sum := by
      have h := congrArg List.sum hod_sp; simp at h; omega
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_oddBlockLR_E0 stA (q + 1) (n - q - 1) bL (n - bL - 1) dB (evB.length / 4) jB evB odPre odLast
        (by omega) (by dsimp [odPre]; rw [List.length_take]; omega) (by dsimp [dB]; omega)
        hev_p (fun x hx => hod_p x (hod_sp ▸ List.mem_append_left _ hx)) (hod_p odLast (List.getElem_mem _))
        (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    rw [hlist_eq] at hslB0
    exact pureAB_finish_altR T q hr hp hs_par st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA (hslB0.reindex eP heP) hconsA (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)
  · -- E_B % 4 = 1 -> delegated to finish_B_oddBlock_L_E1
    have hs_ev := hEB_odd_ok (by dsimp [evB, isEvenB] at h1; omega)
    exact finish_B_oddBlock_L_E1 T q bL hr hp hs_ev st0 stA P_A hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_bounds hslA hk_len hbL_pos hbL_le hconsA hkA_eq hkA_ge2 hcurA hsumA hszA h1
  · -- E_B % 4 = 2 -> delegated to finish_B_oddBlock_L_E2
    exact finish_B_oddBlock_L_E2 T q bL hr hp hs_par st0 stA P_A hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_bounds hslA hk_len hbL_pos hbL_le hconsA hkA_eq hkA_ge2 hcurA hsumA hszA h2
  · -- E_B % 4 = 3 -> delegated to finish_B_oddBlock_L_E3
    have hs_ev := hEB_odd_ok (by dsimp [evB, isEvenB] at h3; omega)
    exact finish_B_oddBlock_L_E3 T q bL hr hp hs_ev st0 stA P_A hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_bounds hslA hk_len hbL_pos hbL_le hconsA hkA_eq hkA_ge2 hcurA hsumA hszA h3

/-- Reusable even-`k` B-star dispatcher for Case B3 & Theorem 2A Case 3a (`cur = b + 1`, `sum = n + 1`, `bal = +1`). -/
theorem finish_B_evenBlock_L (T : RootedH3Tree) (q b : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_par : (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < b + 1) ∨ (T.numEdges - b ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - b)) (hb_lt : b + 1 ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hbal : stA.L - st0.L = (st0.R - stA.R) + 1)
    (hcurA : stA.cur.val = b + 1) (hsumA : stA.L + stA.R = T.numEdges + 1)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (hEB : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0 ∨
           ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1 ∧
            (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) ∧ 1 ≤ st0.R - stA.R)) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isOddB : Nat → Bool := fun t => !(t % 2 == 0)
  let odB := T.starsB.filter isOddB
  let evB := T.starsB.filter (fun t => !isOddB t)
  have hev_eq : evB = T.starsB.filter (fun t => t % 2 == 0) := List.filter_congr (fun t _ => by simp [isOddB])
  have hEO_len : odB.length + evB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isOddB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : odB.sum + evB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isOddB id; simpa [listFilterPartition, odB, evB] using h
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isOddB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [hev_eq, List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (b + 1 ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - b - 1)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isOddB
  rcases hEB with hE0 | ⟨hE1, hs_ev, hkR_ge1⟩
  · rw [← hev_eq] at hE0
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_evenBlockLR_E0 stA (q + 1) (n - q - 1) (b + 1) (n - b - 1) dB (evB.length / 4) (odB.length / 2) odB evB
        (by omega) (by omega) (by dsimp [dB]; omega) hod_p hev_p (by omega)
        (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    exact pureAB_finish_altL T q hr hp hs_par st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA (hslB0.reindex eP heP) hconsA (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)
  · rw [← hev_eq] at hE1
    let odPre := odB.take (odB.length - 1); let oLast := odB[odB.length - 1]'(by omega)
    let evPre := evB.take (evB.length - 1); let eLast := evB[evB.length - 1]'(by omega)
    have hod_sp : odPre ++ [oLast] = odB := by
      have h1' := List.take_append_drop (odB.length - 1) odB
      have h2' : odB.drop (odB.length - 1) = [oLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    have hev_sp : evPre ++ [eLast] = evB := by
      have h1' := List.take_append_drop (evB.length - 1) evB
      have h2' : evB.drop (evB.length - 1) = [eLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    let L1 := listFilterPartition T.starsB isOddB
    let idxO : Fin L1.length := ⟨odB.length - 1, by dsimp [L1]; rw [listFilterPartition_length]; omega⟩
    have hmtb1 : listMoveToBack L1 idxO = (odPre ++ evPre) ++ eLast :: [oLast] := by
      dsimp [listMoveToBack, L1, listFilterPartition, idxO]
      have hget : (odB ++ evB)[odB.length - 1]'(by rw [List.length_append]; omega) = oLast := by
        rw [List.getElem_append_left (by omega)]
      have htk : (odB ++ evB).take (odB.length - 1) = odPre := List.take_append_of_le_length (by omega)
      have hdr : (odB ++ evB).drop (odB.length - 1 + 1) = evB := by
        have hidx : odB.length - 1 + 1 = odB.length := by omega
        rw [hidx]; exact List.drop_left
      rw [hget, htk, hdr, ← hev_sp]; simp [List.append_assoc]
    let L2 := listMoveToBack L1 idxO
    let idxE : Fin L2.length := ⟨L2.length - 2, by dsimp [L2]; rw [listMoveToBack_length]; dsimp [L1]; rw [listFilterPartition_length]; omega⟩
    have hmtb2 : listMoveToBack L2 idxE = odPre ++ evPre ++ [oLast, eLast] := by
      have hL2 : L2 = (odPre ++ evPre) ++ eLast :: [oLast] := hmtb1
      have hL2_len : L2.length = odPre.length + evPre.length + 2 := by rw [hL2]; simp; omega
      have hidx_eq : L2.length - 2 = (odPre ++ evPre).length := by simp [hL2_len]
      dsimp [listMoveToBack, idxE]
      have hget : L2[L2.length - 2]'(by omega) = eLast := by
        have h1 := list_getElem_eq_of_eq hL2 (L2.length - 2) (by omega) (by rw [← hL2]; omega)
        rw [h1]; simp only [hidx_eq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have htk : L2.take (L2.length - 2) = odPre ++ evPre := by
        rw [hidx_eq, hL2]; exact List.take_left
      have hdr : L2.drop (L2.length - 2 + 1) = [oLast] := by
        rw [hidx_eq, hL2]; exact list_drop_append_cons' (odPre ++ evPre) [oLast] eLast
      rw [hget, htk, hdr]; simp [List.append_assoc]
    have hsum_eq : odPre.sum + evPre.sum + oLast + eLast = T.starsB.sum := by
      have h1' := congrArg List.sum hod_sp; have h2' := congrArg List.sum hev_sp; simp at h1' h2'; omega
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_evenBlockLR_E1 stA (q + 1) (n - q - 1) (b + 1) (n - b - 1) dB (evB.length / 4) (odPre.length / 2)
        odPre evPre oLast eLast (by dsimp [odPre]; rw [List.length_take]; omega)
        (by dsimp [evPre]; rw [List.length_take]; omega)
        (by dsimp [odPre, dB]; rw [List.length_take]; omega)
        (fun x hx => hod_p x (hod_sp ▸ List.mem_append_left _ hx))
        (fun x hx => hev_p x (hev_sp ▸ List.mem_append_left _ hx))
        (hod_p oLast (List.getElem_mem _)) (hev_p eLast (List.getElem_mem _))
        (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    rw [← hmtb2] at hslB0
    have hslB1 := (hslB0.reindex (listMoveToBackEquiv L2 idxE) (listMoveToBack_getElem L2 idxE)).reindex
      (listMoveToBackEquiv L1 idxO) (listMoveToBack_getElem L1 idxO)
    exact pureAB_finish_plus2 T q hr hp hs_ev st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA (hslB1.reindex eP heP) hconsA (by omega) hkR_ge1 (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Reusable even-`k` B-star dispatcher for Case B4 & Theorem 2A Case 3b (`cur = n - b - 1`, `sum = n - 1`, `bal = -1`). -/
theorem finish_B_evenBlock_R (T : RootedH3Tree) (q b : Nat)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_par : (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (st0 stA : BagState T.numEdges) (P_A : Fin (T.numEdges + 1) → Prop)
    (hst0_root : st0.tree.root.val = 0)
    (hst0_L : st0.L = q + 1) (hst0_R : st0.R = T.numEdges - q - 1)
    (hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root)
    (hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root)
    (hPA_bounds : ∀ x, P_A x → (1 ≤ x.val ∧ x.val < b + 1) ∨ (T.numEdges - b ≤ x.val ∧ x.val ≤ T.numEdges))
    (hslA : AssignedSlice st0 stA (T.branchesA.map (fun a => a.stars.length)) P_A)
    (hk_len : T.starsB.length = 2 * (q - b)) (hb_lt : b + 1 ≤ q)
    (hconsA : (stA.L - st0.L) + (st0.R - stA.R) = (T.branchesA.map (fun a => a.stars.length)).sum)
    (hbal : st0.R - stA.R = (stA.L - st0.L) + 1)
    (hcurA : stA.cur.val = T.numEdges - b - 1) (hsumA : stA.L + stA.R + 1 = T.numEdges)
    (hszA : stA.R - stA.L + 1 = T.starsB.sum + (T.branchesA.map (fun a => a.stars.sum)).sum)
    (hEB : (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0 ∨
           ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1 ∧
            (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) ∧ 1 ≤ stA.L - st0.L)) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let n := T.numEdges; let dB := q - b
  have hLR0 := st0.hLR; have hRn0 := st0.hRn; have hLRA := stA.hLR; have hRnA := stA.hRn
  have hLA := hslA.1.L_le; have hRA := hslA.1.R_le
  have hL3_pos : 1 ≤ (T.branchesA.map (fun a => a.stars.sum)).sum := by
    have h2 : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
      intro bs; induction bs with
      | nil => simp
      | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
    have := h2 T.branchesA; omega
  have hPA_L1 : ∀ x, P_A x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    (hPA_bounds x hx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  let isOddB : Nat → Bool := fun t => !(t % 2 == 0)
  let odB := T.starsB.filter isOddB
  let evB := T.starsB.filter (fun t => !isOddB t)
  have hev_eq : evB = T.starsB.filter (fun t => t % 2 == 0) := List.filter_congr (fun t _ => by simp [isOddB])
  have hEO_len : odB.length + evB.length = T.starsB.length := by
    have h := listFilterPartition_length T.starsB isOddB; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hpart_sum : odB.sum + evB.sum = T.starsB.sum := by
    have h := listFilterPartition_sum T.starsB isOddB id; simpa [listFilterPartition, odB, evB] using h
  have hod_p : ∀ x ∈ odB, 1 ≤ x ∧ x % 2 = 1 := fun x hx => by
    rw [List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := hx.2; dsimp [isOddB] at hm; simp at hm; exact ⟨hp', hm⟩
  have hev_p : ∀ x ∈ evB, 2 ≤ x ∧ x % 2 = 0 := fun x hx => by
    rw [hev_eq, List.mem_filter] at hx; have hp' := T.starsB_pos x hx.1; have hm := beq_iff_eq.mp hx.2; exact ⟨by omega, hm⟩
  have hevB_sum_ev : evB.sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum evB (fun x hx => (hev_p x hx).2); omega
  have hodB_sum_par : odB.sum % 2 = odB.length % 2 := by
    have := list_sum_map_mod2_const odB 1 (fun x hx => (hod_p x hx).2); omega
  let P_B : Fin (n + 1) → Prop := fun x => (b + 1 ≤ x.val ∧ x.val < q + 1) ∨ (n - q - 1 + 1 ≤ x.val ∧ x.val ≤ n - b - 1)
  have hPB_L1 : ∀ x, P_B x → (1 ≤ x.val ∧ x.val ≤ q) ∨ (n - q ≤ x.val ∧ x.val ≤ n) := fun x hx =>
    hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hdisj : ∀ x, P_A x → ¬ P_B x := fun x hxA hxB => by
    rcases hPA_bounds x hxA with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hxB with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let ⟨eP, heP⟩ := listFilterPartitionEquiv T.starsB isOddB
  rcases hEB with hE0 | ⟨hE1, hs_ev, hkL_ge1⟩
  · rw [← hev_eq] at hE0
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_evenBlockRL_E0 stA (q + 1) (n - q - 1) (b + 1) (n - b - 1) dB (evB.length / 4) (odB.length / 2) odB evB
        (by omega) (by omega) (by dsimp [dB]; omega) hod_p hev_p (by omega)
        (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    exact pureAB_finish_altR T q hr hp hs_par st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA (hslB0.reindex eP heP) hconsA (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)
  · rw [← hev_eq] at hE1
    let odPre := odB.take (odB.length - 1); let oLast := odB[odB.length - 1]'(by omega)
    let evPre := evB.take (evB.length - 1); let eLast := evB[evB.length - 1]'(by omega)
    have hod_sp : odPre ++ [oLast] = odB := by
      have h1' := List.take_append_drop (odB.length - 1) odB
      have h2' : odB.drop (odB.length - 1) = [oLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    have hev_sp : evPre ++ [eLast] = evB := by
      have h1' := List.take_append_drop (evB.length - 1) evB
      have h2' : evB.drop (evB.length - 1) = [eLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    let L1 := listFilterPartition T.starsB isOddB
    let idxO : Fin L1.length := ⟨odB.length - 1, by dsimp [L1]; rw [listFilterPartition_length]; omega⟩
    have hmtb1 : listMoveToBack L1 idxO = (odPre ++ evPre) ++ eLast :: [oLast] := by
      dsimp [listMoveToBack, L1, listFilterPartition, idxO]
      have hget : (odB ++ evB)[odB.length - 1]'(by rw [List.length_append]; omega) = oLast := by
        rw [List.getElem_append_left (by omega)]
      have htk : (odB ++ evB).take (odB.length - 1) = odPre := List.take_append_of_le_length (by omega)
      have hdr : (odB ++ evB).drop (odB.length - 1 + 1) = evB := by
        have hidx : odB.length - 1 + 1 = odB.length := by omega
        rw [hidx]; exact List.drop_left
      rw [hget, htk, hdr, ← hev_sp]; simp [List.append_assoc]
    let L2 := listMoveToBack L1 idxO
    let idxE : Fin L2.length := ⟨L2.length - 2, by dsimp [L2]; rw [listMoveToBack_length]; dsimp [L1]; rw [listFilterPartition_length]; omega⟩
    have hmtb2 : listMoveToBack L2 idxE = odPre ++ evPre ++ [oLast, eLast] := by
      have hL2 : L2 = (odPre ++ evPre) ++ eLast :: [oLast] := hmtb1
      have hL2_len : L2.length = odPre.length + evPre.length + 2 := by rw [hL2]; simp; omega
      have hidx_eq : L2.length - 2 = (odPre ++ evPre).length := by simp [hL2_len]
      dsimp [listMoveToBack, idxE]
      have hget : L2[L2.length - 2]'(by omega) = eLast := by
        have h1 := list_getElem_eq_of_eq hL2 (L2.length - 2) (by omega) (by rw [← hL2]; omega)
        rw [h1]; simp only [hidx_eq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have htk : L2.take (L2.length - 2) = odPre ++ evPre := by
        rw [hidx_eq, hL2]; exact List.take_left
      have hdr : L2.drop (L2.length - 2 + 1) = [oLast] := by
        rw [hidx_eq, hL2]; exact list_drop_append_cons' (odPre ++ evPre) [oLast] eLast
      rw [hget, htk, hdr]; simp [List.append_assoc]
    have hsum_eq : odPre.sum + evPre.sum + oLast + eLast = T.starsB.sum := by
      have h1' := congrArg List.sum hod_sp; have h2' := congrArg List.sum hev_sp; simp at h1' h2'; omega
    obtain ⟨stB, hcurB, hLB, hRB, hsumB, hslB0⟩ :=
      stage1_evenBlockRL_E1 stA (q + 1) (n - q - 1) (b + 1) (n - b - 1) dB (evB.length / 4) (odPre.length / 2)
        odPre evPre oLast eLast (by dsimp [odPre]; rw [List.length_take]; omega)
        (by dsimp [evPre]; rw [List.length_take]; omega)
        (by dsimp [odPre, dB]; rw [List.length_take]; omega)
        (fun x hx => hod_p x (hod_sp ▸ List.mem_append_left _ hx))
        (fun x hx => hev_p x (hev_sp ▸ List.mem_append_left _ hx))
        (hod_p oLast (List.getElem_mem _)) (hev_p eLast (List.getElem_mem _))
        (by omega) (by dsimp [dB]; omega) (by dsimp [dB]; omega) (by omega) (by omega) (by omega) (by omega) hcurA
    rw [← hmtb2] at hslB0
    have hslB1 := (hslB0.reindex (listMoveToBackEquiv L2 idxE) (listMoveToBack_getElem L2 idxE)).reindex
      (listMoveToBackEquiv L1 idxO) (listMoveToBack_getElem L1 idxO)
    exact pureAB_finish_minus2 T q hr hp hs_ev st0 stA stB P_A P_B hst0_root hst0_L hst0_R hst0_parL hst0_parR
      hPA_L1 hPB_L1 hdisj hslA (hslB1.reindex eP heP) hconsA hkL_ge1 (by omega) (by omega) hcurB (by dsimp [n] at hsumB; omega) (by dsimp [n] at hsumB; omega)

/-- Factored Case (B4) helper (`T2` abstract so `whnf` never unfolds `listMoveToFront`/`listFilterPartition`). -/
private theorem pureAB_caseB4 (T2 : RootedH3Tree) (q : Nat)
    (o0 : BranchA) (evA odRest : List BranchA)
    (hr : T2.centerLeaves = 0) (hp2 : ∀ a ∈ T2.branchesA, a.p = 0)
    (hs2 : (∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
           (∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (hA2_eq : T2.branchesA = o0 :: (evA ++ odRest))
    (hq_eq : T2.branchesA.length + T2.starsB.length = 2 * q + 1)
    (hk_pos : 1 ≤ T2.starsB.length)
    (hEA2 : evA.length % 4 = 2) (hodR_ev : odRest.length % 2 = 0)
    (ho0_p : 1 ≤ o0.stars.length ∧ o0.stars.length % 2 = 1)
    (hev_p : ∀ a ∈ evA, 2 ≤ a.stars.length ∧ a.stars.length % 2 = 0)
    (hodR_p : ∀ a ∈ odRest, 1 ≤ a.stars.length ∧ a.stars.length % 2 = 1)
    (hEB_ok : (T2.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0 ∨
              ((T2.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1 ∧
               (∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))) :
    HasZeroCenteredGraceful T2.numEdges T2.toGraph .center := by
  have hMA_le_SA : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
    intro bs; induction bs with
    | nil => simp
    | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
  have hlenA : T2.branchesA.length = 1 + evA.length + odRest.length := by rw [hA2_eq]; simp; omega
  have hn_eq : T2.numEdges = 2 * q + 1 + (T2.branchesA.map (fun a => a.stars.length)).sum +
      (T2.branchesA.map (fun a => a.stars.sum)).sum + T2.starsB.sum := by
    have h := T2.numEdges_pure_eq hr hp2; omega
  have hSA_pos : 1 ≤ (T2.branchesA.map (fun a => a.stars.sum)).sum := by
    have := hMA_le_SA T2.branchesA
    have h2 := list_sum_ge_mul 1 (T2.branchesA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact list_length_pos_of_ne_nil a.stars_ne)
    rw [List.length_map] at h2; omega
  let st0 := BagState.initStar T2.numEdges ⟨T2.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst0 := BagState.initStar_props T2.numEdges ⟨T2.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hL0 : st0.L = q + 1 := by have := hst0.2.2.1; change st0.L = 1 + q at this; omega
  have hR0 : st0.R = T2.numEdges - q - 1 := by have := hst0.2.2.2.1; change st0.R = T2.numEdges - (q + 1) at this; omega
  have hcur0 : st0.cur.val = T2.numEdges := by have := hst0.2.1; change st0.cur = ⟨T2.numEdges, _⟩ at this; rw [this]
  let kA := evA.length / 4; let jA := odRest.length / 2; let b := 2 * kA + 1 + jA
  have hmap_sp : o0.stars.length :: ((evA.map (fun a => a.stars.length)) ++ (odRest.map (fun a => a.stars.length))) =
      T2.branchesA.map (fun a => a.stars.length) := by rw [hA2_eq]; simp
  have hsum_sp : o0.stars.length + (evA.map (fun a => a.stars.length)).sum + (odRest.map (fun a => a.stars.length)).sum =
      (T2.branchesA.map (fun a => a.stars.length)).sum := by have := congrArg List.sum hmap_sp; simp at this; omega
  have hdsE_ev : (evA.map (fun a => a.stars.length)).sum % 2 = 0 := by
    have := list_sum_half_eq_half_sum (evA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).2); omega
  have hdsE_ge : 4 ≤ (evA.map (fun a => a.stars.length)).sum := by
    have h := list_sum_ge_mul 2 (evA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).1)
    rw [List.length_map] at h; omega
  have hdsO_ev : (odRest.map (fun a => a.stars.length)).sum % 2 = 0 := by
    have h := list_sum_map_mod2_const (odRest.map (fun a => a.stars.length)) 1 (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hodR_p a ha).2)
    rw [List.length_map] at h; omega
  obtain ⟨stA, hcurA, hLA, hRA, hsumA, hslA0⟩ :=
    stage1_A_B4 st0 q kA jA o0.stars.length (evA.map (fun a => a.stars.length)) (odRest.map (fun a => a.stars.length))
      (by rw [List.length_map]; dsimp [kA]; omega)
      (by rw [List.length_map]; dsimp [jA]; omega) ho0_p
      (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hev_p a ha)
      (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hodR_p a ha)
      (by dsimp [kA, jA]; omega) (by omega) hL0 hR0 hcur0
  rw [hmap_sp] at hslA0
  exact finish_B_evenBlock_R T2 q b hr hp2 hs2 st0 stA
    (fun x => (1 ≤ x.val ∧ x.val < b + 1) ∨ (T2.numEdges - b ≤ x.val ∧ x.val ≤ T2.numEdges))
    hst0.1 hL0 hR0 (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2) (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
    (fun x hx => hx) hslA0
    (by dsimp [b, kA, jA]; omega)
    (by dsimp [b, kA, jA]; omega)
    (by omega) (by omega) hcurA hsumA (by omega)
    (hEB_ok.elim Or.inl (fun ⟨h1, hev⟩ => Or.inr ⟨h1, hev, by omega⟩))

/-! ## 5. Unified 4-Case Pure-AB Engine (Theorem 1B & Theorem 2A Cases 2–3) -/

/-- Unified `r = 0` four-case pure-AB engine handling BOTH all-even `s` (Theorem 1B)
    AND all-odd `s` (Theorem 2A Cases 2 & 3). -/
theorem pureAB_fourCases_core (T : RootedH3Tree)
    (hr : T.centerLeaves = 0) (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_par : (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
              (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))
    (hm_pos : 1 ≤ T.branchesA.length) (hk_pos : 1 ≤ T.starsB.length)
    (hD_odd : (T.branchesA.length + T.starsB.length) % 2 = 1)
    (hcase :
      -- (B1): E_A % 4 = 0, O_A even (k odd)
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 0 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 0 ∧
       ((T.starsB.filter (fun t => t % 2 == 0)).length % 2 = 1 →
         (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) ∧
         4 ≤ (T.branchesA.map (fun a => a.stars.length)).sum)) ∨
      -- (B2): E_A % 4 = 2, O_A ≥ 2 even (k odd)
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 2 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 0 ∧
       2 ≤ (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length ∧
       ((T.starsB.filter (fun t => t % 2 == 0)).length % 2 = 1 →
         ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0)) ∨
      -- (B3): E_A % 4 = 0, O_A odd (k even)
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 0 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 1 ∧
       ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0 ∨
        ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1 ∧
         (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) ∧
         3 ≤ (T.branchesA.map (fun a => a.stars.length)).sum))) ∨
      -- (B4): E_A % 4 = 2, O_A odd (k even)
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 2 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 1 ∧
       ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0 ∨
        ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1 ∧
         (∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0))))) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let isEvenA : BranchA → Bool := fun a => a.stars.length % 2 == 0
  let evA := T.branchesA.filter isEvenA
  let odA := T.branchesA.filter (fun a => !isEvenA a)
  have hEO_len : evA.length + odA.length = T.branchesA.length := by
    have h := listFilterPartition_length T.branchesA isEvenA; dsimp [listFilterPartition] at h; rw [List.length_append] at h; exact h
  have hev_p : ∀ a ∈ evA, 2 ≤ a.stars.length ∧ a.stars.length % 2 = 0 := fun a ha => by
    rw [List.mem_filter] at ha; have hpos := list_length_pos_of_ne_nil a.stars_ne; have hm := beq_iff_eq.mp ha.2; exact ⟨by omega, hm⟩
  have hod_p : ∀ a ∈ odA, 1 ≤ a.stars.length ∧ a.stars.length % 2 = 1 := fun a ha => by
    rw [List.mem_filter] at ha; have hpos := list_length_pos_of_ne_nil a.stars_ne; have hm := ha.2; dsimp [isEvenA] at hm; simp at hm; exact ⟨hpos, hm⟩
  have hMA_le_SA : ∀ (bs : List BranchA), (bs.map (fun a => a.stars.length)).sum ≤ (bs.map (fun a => a.stars.sum)).sum := by
    intro bs; induction bs with
    | nil => simp
    | cons a t ih => have ha := list_sum_ge_mul 1 a.stars (fun s hs => a.stars_pos s hs); simp only [List.map_cons, List.sum_cons]; omega
  have hBsum_ge : T.starsB.length ≤ T.starsB.sum := by
    have := list_sum_ge_mul 1 T.starsB (fun t ht => T.starsB_pos t ht); omega
  -- Partition T.branchesA into evA ++ odA once for all 4 cases!
  apply T.zeroCentered_of_partitionA isEvenA
  let T1 : RootedH3Tree := { branchesA := listFilterPartition T.branchesA isEvenA, starsB := T.starsB,
                             starsB_pos := T.starsB_pos, centerLeaves := T.centerLeaves }
  have hA1_eq : T1.branchesA = evA ++ odA := rfl
  have hmem1 : ∀ a ∈ T1.branchesA, a ∈ T.branchesA := fun a ha => by
    rw [hA1_eq, List.mem_append] at ha
    rcases ha with h | h <;> exact (List.mem_filter.mp h).1
  have hp1 : ∀ a ∈ T1.branchesA, a.p = 0 := fun a ha => hp a (hmem1 a ha)
  have hs1 : (∀ a ∈ T1.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
             (∀ a ∈ T1.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) :=
    hs_par.elim (fun h => Or.inl (fun a ha => h a (hmem1 a ha))) (fun h => Or.inr (fun a ha => h a (hmem1 a ha)))
  have hlen1 : T1.branchesA.length = T.branchesA.length := listFilterPartition_length T.branchesA isEvenA
  have hM1_eq : (T1.branchesA.map (fun a => a.stars.length)).sum = (T.branchesA.map (fun a => a.stars.length)).sum :=
    listFilterPartition_sum T.branchesA isEvenA (fun a => a.stars.length)
  have hMA_ge_m : T.branchesA.length ≤ (T.branchesA.map (fun a => a.stars.length)).sum := by
    have h := list_sum_ge_mul 1 (T.branchesA.map (fun a => a.stars.length)) (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact list_length_pos_of_ne_nil a.stars_ne)
    rw [List.length_map] at h; omega
  let q := (T.branchesA.length + T.starsB.length) / 2
  have hD_eq : T1.branchesA.length + T1.starsB.length = 2 * q + 1 := by dsimp [q, T1]; rw [listFilterPartition_length]; omega
  rcases hcase with ⟨hEA0, hOA0, hEB_ok⟩ | ⟨hEA2, hOA0, hOA2, hEB_ok⟩ | ⟨hEA0, hOA1, hEB_ok⟩ | ⟨hEA2, hOA1, hEB_ok⟩
  · -- Case (B1)
    change evA.length % 4 = 0 at hEA0
    change odA.length % 2 = 0 at hOA0
    let n := T1.numEdges
    have hB1_eq : T1.starsB = T.starsB := rfl
    have hn_eq : n = 2 * q + 1 + (T1.branchesA.map (fun a => a.stars.length)).sum +
        (T1.branchesA.map (fun a => a.stars.sum)).sum + T1.starsB.sum := by
      have h := T1.numEdges_pure_eq hr hp1; dsimp [n]; omega
    have hSA_pos : 1 ≤ (T1.branchesA.map (fun a => a.stars.sum)).sum := by have := hMA_le_SA T1.branchesA; omega
    let st0 := BagState.initStar n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hst0 := BagState.initStar_props n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hL0 : st0.L = q + 1 := by have := hst0.2.2.1; change st0.L = 1 + q at this; omega
    have hR0 : st0.R = n - q - 1 := by have := hst0.2.2.2.1; change st0.R = n - (q + 1) at this; omega
    have hcur0 : st0.cur.val = n := by have := hst0.2.1; change st0.cur = ⟨n, _⟩ at this; rw [this]
    let kA := evA.length / 4; let jA := odA.length / 2; let b := 2 * kA + jA
    have hmap_sp : (evA.map (fun a => a.stars.length)) ++ (odA.map (fun a => a.stars.length)) =
        T1.branchesA.map (fun a => a.stars.length) := by rw [hA1_eq, List.map_append]
    have hsum_sp : (evA.map (fun a => a.stars.length)).sum + (odA.map (fun a => a.stars.length)).sum =
        (T1.branchesA.map (fun a => a.stars.length)).sum := by rw [← hmap_sp, List.sum_append]
    have hMA_ev : (T1.branchesA.map (fun a => a.stars.length)).sum % 2 = 0 := by
      have h1 := list_sum_half_eq_half_sum (evA.map (fun a => a.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).2)
      have h2 := list_sum_map_mod2_const (odA.map (fun a => a.stars.length)) 1 (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hod_p a ha).2)
      rw [List.length_map] at h2; omega
    obtain ⟨stA, hcurA, hLA, hRA, hsumA, hslA0⟩ :=
      stage1_A_B1 st0 q kA jA (evA.map (fun a => a.stars.length)) (odA.map (fun a => a.stars.length))
        (by rw [List.length_map]; dsimp [kA]; omega)
        (by rw [List.length_map]; dsimp [jA]; omega)
        (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hev_p a ha)
        (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hod_p a ha)
        (by dsimp [kA, jA]; omega) (by omega) hL0 hR0 hcur0
    rw [hmap_sp] at hslA0
    exact finish_B_oddBlock_R T1 q b hr hp1 hs1 st0 stA
      (fun x => (1 ≤ x.val ∧ x.val < 1 + b) ∨ (n + 1 - b ≤ x.val ∧ x.val ≤ n))
      hst0.1 hL0 hR0 (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2) (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
      (fun x hx => hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hslA0 (by dsimp [b, kA, jA]; rw [hB1_eq]; omega) (by dsimp [b, kA, jA]; omega)
      (by omega) (by omega) (by omega) hcurA hsumA (by omega)
      (fun hodd => let ⟨hev, h4⟩ := hEB_ok hodd; ⟨fun a ha => hev a (hmem1 a ha), by omega⟩)
  · -- Case (B2): move o0 (at evA.length) to front of T1
    change evA.length % 4 = 2 at hEA2
    change odA.length % 2 = 0 at hOA0
    change 2 ≤ odA.length at hOA2
    rcases ho_eq : odA with _ | ⟨o0, _ | ⟨o1, odRest⟩⟩
    · rw [ho_eq] at hOA2; simp at hOA2
    · rw [ho_eq] at hOA2; simp at hOA2
    · let idxO0 : Fin T1.branchesA.length := ⟨evA.length, by rw [hA1_eq, ho_eq]; simp⟩
      apply T1.zeroCentered_of_moveToFrontA idxO0
      let T2 : RootedH3Tree := { branchesA := listMoveToFront T1.branchesA idxO0, starsB := T1.starsB,
                                 starsB_pos := T1.starsB_pos, centerLeaves := T1.centerLeaves }
      have hB2_eq : T2.starsB = T.starsB := rfl
      have hA2_eq : T2.branchesA = o0 :: (evA ++ [o1] ++ odRest) := by
        dsimp [T2, listMoveToFront, idxO0]
        have hget : T1.branchesA[evA.length]'(by rw [hA1_eq, ho_eq]; simp) = o0 := by
          have h1 := list_getElem_eq_of_eq (show T1.branchesA = evA ++ o0 :: o1 :: odRest by rw [hA1_eq, ho_eq])
            evA.length (by rw [hA1_eq, ho_eq]; simp) (by simp)
          rw [h1, List.getElem_append_right (Nat.le_refl _)]; simp
        have htk : T1.branchesA.take evA.length = evA := by rw [hA1_eq]; exact List.take_left
        have hdr : T1.branchesA.drop (evA.length + 1) = o1 :: odRest := by
          rw [hA1_eq, ho_eq]; exact list_drop_append_cons' evA (o1 :: odRest) o0
        rw [hget, htk, hdr]; simp [List.append_assoc]
      have hmem2 : ∀ a ∈ T2.branchesA, a ∈ T.branchesA := fun a ha => by
        rw [hA2_eq] at ha; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
        rcases ha with ha | (h | ha) | h
        · subst ha; exact hmem1 a (by rw [hA1_eq, ho_eq]; simp)
        · exact hmem1 a (by rw [hA1_eq]; exact List.mem_append_left _ h)
        · subst ha; exact hmem1 a (by rw [hA1_eq, ho_eq]; simp)
        · exact hmem1 a (by rw [hA1_eq, ho_eq]; simp [h])
      have hp2 : ∀ a ∈ T2.branchesA, a.p = 0 := fun a ha => hp a (hmem2 a ha)
      have hs2 : (∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
                 (∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) :=
        hs_par.elim (fun h => Or.inl (fun a ha => h a (hmem2 a ha))) (fun h => Or.inr (fun a ha => h a (hmem2 a ha)))
      have hlen2 : T2.branchesA.length = T.branchesA.length := by
        dsimp [T2]; rw [listMoveToFront_length, hlen1]
      let n := T2.numEdges
      have hn_eq : n = 2 * q + 1 + (T2.branchesA.map (fun a => a.stars.length)).sum +
          (T2.branchesA.map (fun a => a.stars.sum)).sum + T2.starsB.sum := by
        have h := T2.numEdges_pure_eq hr hp2; rw [hB2_eq] at h ⊢; dsimp [n]; omega
      have hSA_pos : 1 ≤ (T2.branchesA.map (fun a => a.stars.sum)).sum := by
        have := hMA_le_SA T2.branchesA
        have h2 := list_sum_ge_mul 1 (T2.branchesA.map (fun a => a.stars.length)) (fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact list_length_pos_of_ne_nil a.stars_ne)
        rw [List.length_map] at h2; omega
      let st0 := BagState.initStar n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
      have hst0 := BagState.initStar_props n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
      have hL0 : st0.L = q + 1 := by have := hst0.2.2.1; change st0.L = 1 + q at this; omega
      have hR0 : st0.R = n - q - 1 := by have := hst0.2.2.2.1; change st0.R = n - (q + 1) at this; omega
      have hcur0 : st0.cur.val = n := by have := hst0.2.1; change st0.cur = ⟨n, _⟩ at this; rw [this]
      let kA := evA.length / 4; let jA := odRest.length / 2; let bL := 2 * kA + 2 + jA
      have hodR_len : odRest.length = 2 * jA := by rw [ho_eq] at hOA0; simp at hOA0; dsimp [jA]; omega
      have hmap_sp : o0.stars.length :: (evA.map (fun a => a.stars.length)) ++ [o1.stars.length] ++ (odRest.map (fun a => a.stars.length)) =
          T2.branchesA.map (fun a => a.stars.length) := by rw [hA2_eq]; simp [List.append_assoc]
      have hsum_sp : o0.stars.length + (evA.map (fun a => a.stars.length)).sum + o1.stars.length + (odRest.map (fun a => a.stars.length)).sum =
          (T2.branchesA.map (fun a => a.stars.length)).sum := by have := congrArg List.sum hmap_sp; simp at this; omega
      have hdsE_ev : (evA.map (fun a => a.stars.length)).sum % 2 = 0 := by
        have := list_sum_half_eq_half_sum (evA.map (fun a => a.stars.length)) (fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).2); omega
      have hdsE_ge : 4 ≤ (evA.map (fun a => a.stars.length)).sum := by
        have h := list_sum_ge_mul 2 (evA.map (fun a => a.stars.length)) (fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).1)
        rw [List.length_map] at h; omega
      have hdsO_ev : (odRest.map (fun a => a.stars.length)).sum % 2 = 0 := by
        have h := list_sum_map_mod2_const (odRest.map (fun a => a.stars.length)) 1 (fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hod_p a (by rw [ho_eq]; simp [ha])).2)
        rw [List.length_map] at h; omega
      have ho0_p := hod_p o0 (by rw [ho_eq]; simp)
      have ho1_p := hod_p o1 (by rw [ho_eq]; simp)
      obtain ⟨stA, hcurA, hLA, hRA, hsumA, hslA0⟩ :=
        stage1_A_B2 st0 q kA jA o0.stars.length o1.stars.length (evA.map (fun a => a.stars.length)) (odRest.map (fun a => a.stars.length))
          (by rw [List.length_map]; dsimp [kA]; omega)
          (by rw [List.length_map]; exact hodR_len) ho0_p ho1_p
          (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hev_p a ha)
          (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hod_p a (by rw [ho_eq]; simp [ha]))
          (by rw [ho_eq] at hEO_len; simp at hEO_len; dsimp [kA, jA]; omega)
          (by omega) hL0 hR0 hcur0
      rw [hmap_sp] at hslA0
      exact finish_B_oddBlock_L T2 q bL hr hp2 hs2 st0 stA
        (fun x => (1 ≤ x.val ∧ x.val < bL) ∨ (n - bL ≤ x.val ∧ x.val ≤ n))
        hst0.1 hL0 hR0 (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2) (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
        (fun x hx => hx) hslA0
        (by rw [ho_eq] at hEO_len; simp at hEO_len; dsimp [bL, kA, jA]; rw [hB2_eq]; omega)
        (by dsimp [bL]; omega) (by rw [ho_eq] at hEO_len; simp at hEO_len; dsimp [bL, kA, jA]; omega)
        (by omega) (by omega) (by omega) hcurA hsumA (by omega)
        (fun hodd a ha => hEB_ok hodd a (hmem2 a ha))
  · -- Case (B3)
    change evA.length % 4 = 0 at hEA0
    change odA.length % 2 = 1 at hOA1
    let odPre := odA.take (odA.length - 1); let oLast := odA[odA.length - 1]'(by omega)
    have hod_sp : odPre ++ [oLast] = odA := by
      have h1' := List.take_append_drop (odA.length - 1) odA
      have h2' : odA.drop (odA.length - 1) = [oLast] := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
      rw [h2'] at h1'; exact h1'
    let n := T1.numEdges
    have hB1_eq : T1.starsB = T.starsB := rfl
    have hn_eq : n = 2 * q + 1 + (T1.branchesA.map (fun a => a.stars.length)).sum +
        (T1.branchesA.map (fun a => a.stars.sum)).sum + T1.starsB.sum := by
      have h := T1.numEdges_pure_eq hr hp1; dsimp [n]; omega
    have hSA_pos : 1 ≤ (T1.branchesA.map (fun a => a.stars.sum)).sum := by have := hMA_le_SA T1.branchesA; omega
    let st0 := BagState.initStar n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hst0 := BagState.initStar_props n ⟨n, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
    have hL0 : st0.L = q + 1 := by have := hst0.2.2.1; change st0.L = 1 + q at this; omega
    have hR0 : st0.R = n - q - 1 := by have := hst0.2.2.2.1; change st0.R = n - (q + 1) at this; omega
    have hcur0 : st0.cur.val = n := by have := hst0.2.1; change st0.cur = ⟨n, _⟩ at this; rw [this]
    let kA := evA.length / 4; let jA := odPre.length / 2; let b := 2 * kA + jA
    have hodP_len : odPre.length = 2 * jA := by dsimp [odPre, jA]; rw [List.length_take]; omega
    have hmap_sp : (evA.map (fun a => a.stars.length)) ++ (odPre.map (fun a => a.stars.length)) ++ [oLast.stars.length] =
        T1.branchesA.map (fun a => a.stars.length) := by rw [hA1_eq, ← hod_sp]; simp [List.append_assoc]
    have hsum_sp : (evA.map (fun a => a.stars.length)).sum + (odPre.map (fun a => a.stars.length)).sum + oLast.stars.length =
        (T1.branchesA.map (fun a => a.stars.length)).sum := by have := congrArg List.sum hmap_sp; simp at this; omega
    have hdsE_ev : (evA.map (fun a => a.stars.length)).sum % 2 = 0 := by
      have := list_sum_half_eq_half_sum (evA.map (fun a => a.stars.length)) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hev_p a ha).2); omega
    have hdsO_ev : (odPre.map (fun a => a.stars.length)).sum % 2 = 0 := by
      have h := list_sum_map_mod2_const (odPre.map (fun a => a.stars.length)) 1 (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact (hod_p a (hod_sp ▸ List.mem_append_left _ ha)).2)
      rw [List.length_map] at h; omega
    have hoL_p := hod_p oLast (List.getElem_mem _)
    obtain ⟨stA, hcurA, hLA, hRA, hsumA, hslA0⟩ :=
      stage1_A_B3 st0 q kA jA (evA.map (fun a => a.stars.length)) (odPre.map (fun a => a.stars.length)) oLast.stars.length
        (by rw [List.length_map]; dsimp [kA]; omega)
        (by rw [List.length_map]; exact hodP_len)
        (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hev_p a ha)
        (fun x hx => by rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hod_p a (hod_sp ▸ List.mem_append_left _ ha))
        hoL_p (by dsimp [kA, jA, odPre]; rw [List.length_take]; omega) (by omega) hL0 hR0 hcur0
    rw [hmap_sp] at hslA0
    exact finish_B_evenBlock_L T1 q b hr hp1 hs1 st0 stA
      (fun x => (1 ≤ x.val ∧ x.val < b + 1) ∨ (n - b ≤ x.val ∧ x.val ≤ n))
      hst0.1 hL0 hR0 (fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2) (fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2)
      (fun x hx => hx) hslA0
      (by dsimp [b, kA, jA, odPre]; rw [List.length_take, hB1_eq]; omega)
      (by dsimp [b, kA, jA, odPre]; rw [List.length_take]; omega)
      (by omega) (by omega) hcurA hsumA (by omega)
      (hEB_ok.elim Or.inl (fun ⟨h1, hev, h3⟩ => Or.inr ⟨h1, fun a ha => hev a (hmem1 a ha), by omega⟩))
  · -- Case (B4): move o0 (at evA.length) to front of T1
    change evA.length % 4 = 2 at hEA2
    change odA.length % 2 = 1 at hOA1
    rcases ho_eq : odA with _ | ⟨o0, odRest⟩
    · rw [ho_eq] at hOA1; simp at hOA1
    · let idxO0 : Fin T1.branchesA.length := ⟨evA.length, by rw [hA1_eq, ho_eq]; simp⟩
      apply T1.zeroCentered_of_moveToFrontA idxO0
      let T2 : RootedH3Tree := { branchesA := listMoveToFront T1.branchesA idxO0, starsB := T1.starsB,
                                 starsB_pos := T1.starsB_pos, centerLeaves := T1.centerLeaves }
      have hB2_eq : T2.starsB = T.starsB := rfl
      have hA2_eq : T2.branchesA = o0 :: (evA ++ odRest) := by
        dsimp [T2, listMoveToFront, idxO0]
        have hget : T1.branchesA[evA.length]'(by rw [hA1_eq, ho_eq]; simp) = o0 := by
          have h1 := list_getElem_eq_of_eq (show T1.branchesA = evA ++ o0 :: odRest by rw [hA1_eq, ho_eq])
            evA.length (by rw [hA1_eq, ho_eq]; simp) (by simp)
          rw [h1, List.getElem_append_right (Nat.le_refl _)]; simp
        have htk : T1.branchesA.take evA.length = evA := by rw [hA1_eq]; exact List.take_left
        have hdr : T1.branchesA.drop (evA.length + 1) = odRest := by
          rw [hA1_eq, ho_eq]; exact list_drop_append_cons' evA odRest o0
        rw [hget, htk, hdr]
      have hmem2 : ∀ a ∈ T2.branchesA, a ∈ T.branchesA := fun a ha => by
        rw [hA2_eq] at ha; simp only [List.mem_cons, List.mem_append] at ha
        rcases ha with ha | h | h
        · subst ha; exact hmem1 a (by rw [hA1_eq, ho_eq]; simp)
        · exact hmem1 a (by rw [hA1_eq]; exact List.mem_append_left _ h)
        · exact hmem1 a (by rw [hA1_eq, ho_eq]; simp [h])
      have hp2 : ∀ a ∈ T2.branchesA, a.p = 0 := fun a ha => hp a (hmem2 a ha)
      have hs2 : (∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 1 ≤ s ∧ s % 2 = 1) ∨
                 (∀ a ∈ T2.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0) :=
        hs_par.elim (fun h => Or.inl (fun a ha => h a (hmem2 a ha))) (fun h => Or.inr (fun a ha => h a (hmem2 a ha)))
      have hlen2 : T2.branchesA.length = T.branchesA.length := by
        dsimp [T2]; rw [listMoveToFront_length, hlen1]
      exact pureAB_caseB4 T2 q o0 evA odRest hr hp2 hs2 hA2_eq (by rw [hlen2, hB2_eq]; omega)
        (by rw [hB2_eq]; exact hk_pos) hEA2 (by rw [ho_eq] at hOA1; simp at hOA1; omega)
        (hod_p o0 (by rw [ho_eq]; simp)) hev_p (fun a ha => hod_p a (by rw [ho_eq]; simp [ha]))
        (by rw [hB2_eq]; exact hEB_ok.elim Or.inl (fun ⟨h1, hev⟩ => Or.inr ⟨h1, fun a ha => hev a (hmem2 a ha)⟩))

/-- **Theorem 1B (Arbitrary Height-2 Stars with All-Even `s(w) ≥ 2`)**:
    Covers all four cases `(B1)–(B4)` of Section 3 with arbitrary `r ≥ 0` center leaves. -/
theorem theorem1B_B_stars_all_even_s (T : RootedH3Tree)
    (hp : ∀ a ∈ T.branchesA, a.p = 0)
    (hs_ev : ∀ a ∈ T.branchesA, ∀ s ∈ a.stars, 2 ≤ s ∧ s % 2 = 0)
    (hm_pos : 1 ≤ T.branchesA.length) (hk_pos : 1 ≤ T.starsB.length)
    (hD_odd : (T.branchesA.length + T.starsB.length) % 2 = 1)
    (hcase :
      -- (B1): E_A % 4 = 0, O_A even, all (O_B, E_B), provided M_A ≥ 4 when E_B is odd
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 0 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 0 ∧
       ((T.starsB.filter (fun t => t % 2 == 0)).length % 2 = 1 →
         4 ≤ (T.branchesA.map (fun a => a.stars.length)).sum)) ∨
      -- (B2): E_A % 4 = 2, O_A ≥ 2 even, all (O_B, E_B)
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 2 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 0 ∧
       2 ≤ (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length) ∨
      -- (B3): E_A % 4 = 0, O_A odd, E_B % 4 = 0 or (E_B % 4 = 1 and M_A ≥ 3)
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 0 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 1 ∧
       ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0 ∨
        ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1 ∧
         3 ≤ (T.branchesA.map (fun a => a.stars.length)).sum))) ∨
      -- (B4): E_A % 4 = 2, O_A odd, E_B % 4 = 0 or E_B % 4 = 1 (M_A ≥ 5 ≥ 3 automatic)
      ((T.branchesA.filter (fun a => a.stars.length % 2 == 0)).length % 4 = 2 ∧
       (T.branchesA.filter (fun a => !(a.stars.length % 2 == 0))).length % 2 = 1 ∧
       ((T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 0 ∨
        (T.starsB.filter (fun t => t % 2 == 0)).length % 4 = 1))) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply lemma2_free_leaf_peeling T
  apply pureAB_fourCases_core { T with centerLeaves := 0 } rfl hp (Or.inr hs_ev) hm_pos hk_pos hD_odd
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, fun hodd => ⟨hs_ev, h3 hodd⟩⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, fun _ => hs_ev⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3.elim Or.inl (fun ⟨ha, hb⟩ => Or.inr ⟨ha, hs_ev, hb⟩)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3.elim Or.inl (fun ha => Or.inr ⟨ha, hs_ev⟩)⟩))

end GracefulDiam6
