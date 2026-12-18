import GracefulDiam6.TwoCursorCerts
import GracefulDiam6.KCutClosure

/-!
# Zero-Gap Two-Cursor Grid Walk Engine & Automaton Soundness (`TwoCursorWalk`)

Formalizes Lemmas 1–4 and the complete Stage-3 inductive soundness of the 14-state (`S_0`)
+ entry state `(-1, 1)` Two-Cursor Automaton for `q_min = 3` (`T1`/`T1b`/`T3`) and
`q_min = 2` (`T2`/`T4`/`T5`):

1. **Section 1**: `decAt`, `weightedSum`, **Lemma 2** (exact mod-2 parity invariance
   `simWalk_parOk` and zero-prefix shift `parOkSeq_drop_zeros`), `L ↔ R` mirror reflection
   (`simWalk_sym`, `parOkSeq_sym`), bitmask round-trip `bitsOfMask_maskOfBits`, and
   **Lemma 3** (`expandWiggles` & `expandWiggles_sound`).
2. **Section 2**: Complete inductive soundness of the finite-state Two-Cursor Automaton at
   `q_min = 3` (`twoCursor_q3_sound`) and `q_min = 2` (`twoCursor_q2_sound`), plus the
   matched `(1, 1)^t` prefix corollary (`twoCursor_T5_prefix_sound`) and adjacent sibling
   parity-flip algebra (`parOkSeq_swap_adj`, `not_isQ2Degen_of_not_mod4`).
3. **Section 3**: **Lemma 1 & Lemma 4** (`PartialGPT`, `PartialGPT.initStarBag`,
   `PartialGPT.step`, `PartialGPT.execWalk`, `PartialGPT.stretch`,
   `PartialGPT.toGracefulParentTree`, `childrenIn`, and same-side consecutive-label
   certificate tracking).
-/

namespace GracefulDiam6
namespace TwoCursor

open KCutClosure

/-! ## 1. Grid-Walk Algebra, Parity Invariant (Lemma 2), and Wiggle Lemma (Lemma 3) -/

private theorem ite_true_tc {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_tc {α : Type} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

private theorem getD_nil_tc (i d : Nat) : ([] : List Nat).getD i d = d := by
  cases i <;> rfl

private theorem getD_cons_zero_tc (x : Nat) (xs : List Nat) (d : Nat) :
    (x :: xs).getD 0 d = x := rfl

private theorem getD_cons_succ_tc (x : Nat) (xs : List Nat) (i d : Nat) :
    (x :: xs).getD (i + 1) d = xs.getD i d := rfl

private theorem getD_eq_getElem_tc :
    (xs : List Nat) → (i d : Nat) → (hi : i < xs.length) →
    xs.getD i d = xs[i]'hi
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, hi => getD_eq_getElem_tc xs i d (Nat.lt_of_succ_lt_succ hi)

private theorem getD_eq_default_tc :
    (xs : List Nat) → (i d : Nat) → xs.length ≤ i →
    xs.getD i d = d
  | [], i, d, _ => getD_nil_tc i d
  | _ :: _, 0, _, h => by simp at h
  | _ :: xs, i + 1, d, h => getD_eq_default_tc xs i d (Nat.le_of_succ_le_succ h)

private theorem drop_map_tc {α β : Type} (f : α → β) :
    (xs : List α) → (k : Nat) → (xs.map f).drop k = (xs.drop k).map f
  | _, 0 => rfl
  | [], _ + 1 => rfl
  | _ :: xs, k + 1 => drop_map_tc f xs k

private theorem take_map_tc {α β : Type} (f : α → β) :
    (xs : List α) → (k : Nat) → (xs.map f).take k = (xs.take k).map f
  | _, 0 => rfl
  | [], _ + 1 => rfl
  | x :: xs, k + 1 => congrArg (f x :: ·) (take_map_tc f xs k)

private theorem take_append_add_tc {α : Type} :
    (xs ys : List α) → (k : Nat) →
    (xs ++ ys).take (xs.length + k) = xs ++ ys.take k
  | [], ys, k => by simp
  | x :: xs, ys, k => by
      simp only [List.length_cons, Nat.succ_add, List.cons_append, List.take_succ_cons]
      exact congrArg (x :: ·) (take_append_add_tc xs ys k)

private theorem drop_append_len_tc {α : Type} :
    (xs ys : List α) → (xs ++ ys).drop xs.length = ys
  | [], _ys => rfl
  | _ :: xs, ys => drop_append_len_tc xs ys

theorem decAt_spec :
    {xs xs' : List Nat} → {idx : Nat} →
    decAt xs idx = some xs' →
    idx < xs.length ∧
    xs'.length = xs.length ∧
    0 < xs.getD idx 0 ∧
    xs'.getD idx 0 = xs.getD idx 0 - 1 ∧
    (∀ j, j ≠ idx → xs'.getD j 0 = xs.getD j 0) ∧
    (∀ j, xs'.getD j 99 = if j = idx then xs.getD idx 99 - 1 else xs.getD j 99) ∧
    xs.sum = xs'.sum + 1 ∧
    (∀ off : Int, weightedSum xs off = weightedSum xs' off + (off + (idx : Int)))
  | [], _, _, h => by simp [decAt] at h
  | x :: xs, xs', 0, h => by
      dsimp [decAt] at h
      by_cases hx : 0 < x
      · rw [ite_true_tc hx] at h
        injection h with h'
        subst h'
        refine ⟨by simp, by simp, by rw [getD_cons_zero_tc]; exact hx,
          by rw [getD_cons_zero_tc, getD_cons_zero_tc], ?_, ?_, by simp; omega, ?_⟩
        · intro j hj
          cases j with
          | zero => exact absurd rfl hj
          | succ j' => rfl
        · intro j
          cases j with
          | zero => rfl
          | succ j' => rfl
        · intro off
          dsimp [weightedSum]
          have hx1 : (x : Int) = ((x - 1 : Nat) : Int) + 1 := by omega
          rw [hx1, Int.add_mul, Int.one_mul]
          omega
      · rw [ite_false_tc hx] at h
        cases h
  | x :: xs, xs', i + 1, h => by
      dsimp [decAt] at h
      cases hd : decAt xs i with
      | none => rw [hd] at h; cases h
      | some ys =>
          rw [hd] at h
          injection h with h'
          subst h'
          obtain ⟨hlt, hlen, hpos, hgd_eq, hgd_ne, hgd99, hsum, hw⟩ := decAt_spec hd
          refine ⟨by simp; omega, by simp [hlen],
            by rw [getD_cons_succ_tc]; exact hpos,
            by rw [getD_cons_succ_tc, getD_cons_succ_tc]; exact hgd_eq,
            ?_, ?_, by simp [hsum]; omega, ?_⟩
          · intro j hj
            cases j with
            | zero => rfl
            | succ j' =>
                rw [getD_cons_succ_tc, getD_cons_succ_tc]
                exact hgd_ne j' (by omega)
          · intro j
            cases j with
            | zero => rfl
            | succ j' =>
                rw [getD_cons_succ_tc, getD_cons_succ_tc, getD_cons_succ_tc, hgd99 j']
                by_cases hji : j' = i
                · subst hji; simp
                · have hne : j' + 1 ≠ i + 1 := by omega
                  rw [ite_false_tc hne, ite_false_tc hji]
          · intro off
            dsimp [weightedSum]
            rw [hw (off + 1)]
            have hi1 : (off + 1) + (i : Int) = off + ((i + 1 : Nat) : Int) := by omega
            rw [hi1]
            omega

theorem weightedSum_shift :
    (qs : List Nat) → (off d : Int) →
    weightedSum qs (off + d) = weightedSum qs off + (qs.sum : Int) * d
  | [], _, _ => by simp [weightedSum]
  | q :: qs, off, d => by
      dsimp [weightedSum]
      have h1 : (off + d) + 1 = (off + 1) + d := by omega
      rw [h1, weightedSum_shift qs (off + 1) d, Int.mul_add, Int.add_mul]
      omega

theorem allZeroList_iff :
    {xs : List Nat} → allZeroList xs = true ↔ ∀ x ∈ xs, x = 0
  | [] => by simp [allZeroList]
  | x :: xs => by
      simp only [allZeroList, Bool.and_eq_true, beq_iff_eq, allZeroList_iff, List.mem_cons]
      constructor
      · rintro ⟨rfl, h⟩ y (rfl | hy)
        · rfl
        · exact h y hy
      · intro h
        exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

theorem allZeroList_sum_zero {xs : List Nat} (h : allZeroList xs = true) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [allZeroList, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hxs⟩
      simp [ih hxs]

/-- **Lemma 2 (`simStep_parOk`)**: Every valid two-cursor step preserves `parOkSeq`. -/
theorem simStep_parOk {u v u' v' : Int} {qL qR qL' qR' : List Nat} {m : CMove}
    (hst : simStep u v qL qR m = some (u', v', qL', qR')) :
    parOkSeq qL' qR' u' v' = parOkSeq qL qR u v := by
  cases m with
  | U =>
      dsimp [simStep] at hst
      by_cases hu : 0 ≤ u
      · rw [ite_true_tc hu] at hst
        cases hd : decAt qL u.toNat with
        | none => rw [hd] at hst; cases hst
        | some ys =>
            rw [hd] at hst
            injection hst with h1; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            obtain ⟨_, _, _, _, _, _, hsumL, hwL⟩ := decAt_spec hd
            have hu_nat : (u.toNat : Int) = u := Int.toNat_of_nonneg hu
            have hw1 := hwL (-u)
            rw [hu_nat] at hw1
            have hw2 : weightedSum qR (-(v + 1)) = weightedSum qR (-v) - (qR.sum : Int) := by
              have hsh := weightedSum_shift qR (-v) (-1)
              have heq : -(v + 1) = (-v) + (-1) := by omega
              rw [heq, hsh]; omega
            unfold parOkSeq
            dsimp only
            simp only [Int.ofNat_eq_natCast]
            have hcastL : (qL.sum : Int) = (ys.sum : Int) + 1 := by omega
            have hdiff :
                (weightedSum ys (-u) + weightedSum qR (-(v + 1)) -
                  (ys.sum : Int) * (qR.sum : Int)) =
                (weightedSum qL (-u) + weightedSum qR (-v) -
                  (qL.sum : Int) * (qR.sum : Int)) := by
              rw [hw1, hw2, hcastL, Int.add_mul, Int.one_mul]
              omega
            rw [hdiff]
      · rw [ite_false_tc hu] at hst; cases hst
  | D =>
      dsimp [simStep] at hst
      by_cases hu : 0 ≤ u
      · rw [ite_true_tc hu] at hst
        cases hd : decAt qL u.toNat with
        | none => rw [hd] at hst; cases hst
        | some ys =>
            rw [hd] at hst
            injection hst with h1; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            obtain ⟨_, _, _, _, _, _, hsumL, hwL⟩ := decAt_spec hd
            have hu_nat : (u.toNat : Int) = u := Int.toNat_of_nonneg hu
            have hw1 := hwL (-u)
            rw [hu_nat] at hw1
            have hw2 : weightedSum qR (-(v - 1)) = weightedSum qR (-v) + (qR.sum : Int) := by
              have hsh := weightedSum_shift qR (-v) 1
              have heq : -(v - 1) = (-v) + 1 := by omega
              rw [heq, hsh]; omega
            unfold parOkSeq
            dsimp only
            simp only [Int.ofNat_eq_natCast]
            have hcastL : (qL.sum : Int) = (ys.sum : Int) + 1 := by omega
            have hdiff :
                (weightedSum ys (-u) + weightedSum qR (-(v - 1)) -
                  (ys.sum : Int) * (qR.sum : Int)) =
                (weightedSum qL (-u) + weightedSum qR (-v) -
                  (qL.sum : Int) * (qR.sum : Int)) + 2 * (qR.sum : Int) := by
              rw [hw1, hw2, hcastL, Int.add_mul, Int.one_mul]
              omega
            rw [hdiff]
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq]
            omega
      · rw [ite_false_tc hu] at hst; cases hst
  | R =>
      dsimp [simStep] at hst
      by_cases hv : 0 ≤ v
      · rw [ite_true_tc hv] at hst
        cases hd : decAt qR v.toNat with
        | none => rw [hd] at hst; cases hst
        | some ys =>
            rw [hd] at hst
            injection hst with h1; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            obtain ⟨_, _, _, _, _, _, hsumR, hwR⟩ := decAt_spec hd
            have hv_nat : (v.toNat : Int) = v := Int.toNat_of_nonneg hv
            have hw1 := hwR (-v)
            rw [hv_nat] at hw1
            have hw2 : weightedSum qL (-(u + 1)) = weightedSum qL (-u) - (qL.sum : Int) := by
              have hsh := weightedSum_shift qL (-u) (-1)
              have heq : -(u + 1) = (-u) + (-1) := by omega
              rw [heq, hsh]; omega
            unfold parOkSeq
            dsimp only
            simp only [Int.ofNat_eq_natCast]
            have hcastR : (qR.sum : Int) = (ys.sum : Int) + 1 := by omega
            have hdiff :
                (weightedSum qL (-(u + 1)) + weightedSum ys (-v) -
                  (qL.sum : Int) * (ys.sum : Int)) =
                (weightedSum qL (-u) + weightedSum qR (-v) -
                  (qL.sum : Int) * (qR.sum : Int)) := by
              rw [hw1, hw2, hcastR, Int.mul_add, Int.mul_one]
              omega
            rw [hdiff]
      · rw [ite_false_tc hv] at hst; cases hst
  | L =>
      dsimp [simStep] at hst
      by_cases hv : 0 ≤ v
      · rw [ite_true_tc hv] at hst
        cases hd : decAt qR v.toNat with
        | none => rw [hd] at hst; cases hst
        | some ys =>
            rw [hd] at hst
            injection hst with h1; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            obtain ⟨_, _, _, _, _, _, hsumR, hwR⟩ := decAt_spec hd
            have hv_nat : (v.toNat : Int) = v := Int.toNat_of_nonneg hv
            have hw1 := hwR (-v)
            rw [hv_nat] at hw1
            have hw2 : weightedSum qL (-(u - 1)) = weightedSum qL (-u) + (qL.sum : Int) := by
              have hsh := weightedSum_shift qL (-u) 1
              have heq : -(u - 1) = (-u) + 1 := by omega
              rw [heq, hsh]; omega
            unfold parOkSeq
            dsimp only
            simp only [Int.ofNat_eq_natCast]
            have hcastR : (qR.sum : Int) = (ys.sum : Int) + 1 := by omega
            have hdiff :
                (weightedSum qL (-(u - 1)) + weightedSum ys (-v) -
                  (qL.sum : Int) * (ys.sum : Int)) =
                (weightedSum qL (-u) + weightedSum qR (-v) -
                  (qL.sum : Int) * (qR.sum : Int)) + 2 * (qL.sum : Int) := by
              rw [hw1, hw2, hcastR, Int.mul_add, Int.mul_one]
              omega
            rw [hdiff]
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq]
            omega
      · rw [ite_false_tc hv] at hst; cases hst

theorem simWalk_parOk :
    {path : List CMove} → {u v u' v' : Int} → {qL qR qL' qR' : List Nat} →
    simWalk u v qL qR path = some (u', v', qL', qR') →
    parOkSeq qL' qR' u' v' = parOkSeq qL qR u v
  | [], _, _, _, _, _, _, _, _, h => by
      simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
  | m :: ms, u, v, u', v', qL, qR, qL', qR', h => by
      dsimp [simWalk] at h
      cases hs : simStep u v qL qR m with
      | none => rw [hs] at h; cases h
      | some st1 =>
          rcases st1 with ⟨u1, v1, qL1, qR1⟩
          rw [hs] at h
          rw [simWalk_parOk h, simStep_parOk hs]

theorem simWalk_append :
    (p1 p2 : List CMove) → (u v : Int) → (qL qR : List Nat) →
    simWalk u v qL qR (p1 ++ p2) =
      match simWalk u v qL qR p1 with
      | some (u1, v1, qL1, qR1) => simWalk u1 v1 qL1 qR1 p2
      | none => none
  | [], _, _, _, _, _ => rfl
  | m :: ms, p2, u, v, qL, qR => by
      simp only [List.cons_append, simWalk]
      cases simStep u v qL qR m with
      | none => rfl
      | some st1 =>
          rcases st1 with ⟨u1, v1, qL1, qR1⟩
          exact simWalk_append ms p2 u1 v1 qL1 qR1

theorem weightedSum_drop_zeros :
    (du : Nat) → (qs : List Nat) → (off : Int) →
    allZeroList (qs.take du) = true →
    weightedSum qs off = weightedSum (qs.drop du) (off + (du : Int)) ∧
    qs.sum = (qs.drop du).sum
  | 0, qs, off, _ => by simp
  | k + 1, [], off, _ => by simp [weightedSum]
  | k + 1, q :: qs, off, hz => by
      simp only [List.take_succ_cons, allZeroList, Bool.and_eq_true, beq_iff_eq] at hz
      rcases hz with ⟨rfl, hrest⟩
      obtain ⟨hw, hsum⟩ := weightedSum_drop_zeros k qs (off + 1) hrest
      refine ⟨?_, by simp [hsum]⟩
      dsimp [weightedSum, List.drop]
      rw [hw]
      have h1 : (off + 1) + (k : Int) = off + ((k : Int) + 1) := by omega
      rw [h1]
      omega

theorem parOkSeq_drop_zeros {qL qR : List Nat} {u v : Int} {du dv : Nat}
    (hzL : allZeroList (qL.take du) = true)
    (hzR : allZeroList (qR.take dv) = true) :
    parOkSeq (qL.drop du) (qR.drop dv) (u - (du : Int)) (v - (dv : Int)) =
      parOkSeq qL qR u v := by
  obtain ⟨hwL, hsL⟩ := weightedSum_drop_zeros du qL (-u) hzL
  obtain ⟨hwR, hsR⟩ := weightedSum_drop_zeros dv qR (-v) hzR
  unfold parOkSeq
  have hu : -(u - (du : Int)) = -u + (du : Int) := by omega
  have hv : -(v - (dv : Int)) = -v + (dv : Int) := by omega
  rw [hu, hv, ← hwL, ← hwR, ← hsL, ← hsR]

theorem weightedSum_mod2_eq :
    {qs1 qs2 : List Nat} → (off : Int) →
    qs1.map (· % 2) = qs2.map (· % 2) →
    (weightedSum qs1 off - weightedSum qs2 off) % 2 = 0 ∧
    (qs1.sum % 2 = qs2.sum % 2)
  | [], [], _, _ => ⟨by simp [weightedSum], rfl⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, off, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hw, hs⟩ := weightedSum_mod2_eq (off + 1) h.2
      refine ⟨?_, by simp only [List.sum_cons]; omega⟩
      dsimp [weightedSum]
      have hmul : (((x : Int) - (y : Int)) * off) % 2 = 0 := by
        let k : Int := ((x / 2 : Nat) : Int) - ((y / 2 : Nat) : Int)
        have hk : (x : Int) - (y : Int) = 2 * k := by dsimp [k]; omega
        rw [hk, Int.mul_assoc]
        omega
      have hdecomp :
          ((x : Int) * off + weightedSum xs (off + 1)) -
          ((y : Int) * off + weightedSum ys (off + 1)) =
          ((x : Int) - (y : Int)) * off +
          (weightedSum xs (off + 1) - weightedSum ys (off + 1)) := by
        rw [Int.sub_mul]; omega
      rw [hdecomp]
      omega

/-- `parOkSeq` depends only on the mod-2 residue of each quota entry! -/
theorem parOkSeq_congr_mod2 {qL1 qL2 qR1 qR2 : List Nat} {u v : Int}
    (hL : qL1.map (· % 2) = qL2.map (· % 2))
    (hR : qR1.map (· % 2) = qR2.map (· % 2)) :
    parOkSeq qL1 qR1 u v = parOkSeq qL2 qR2 u v := by
  obtain ⟨hwL, hsL⟩ := weightedSum_mod2_eq (-u) hL
  obtain ⟨hwR, hsR⟩ := weightedSum_mod2_eq (-v) hR
  unfold parOkSeq
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  have hprod : ((qL1.sum : Int) * (qR1.sum : Int) -
                (qL2.sum : Int) * (qR2.sum : Int)) % 2 = 0 := by
    let ka : Int := ((qL1.sum / 2 : Nat) : Int) - ((qL2.sum / 2 : Nat) : Int)
    let kb : Int := ((qR1.sum / 2 : Nat) : Int) - ((qR2.sum / 2 : Nat) : Int)
    have hka : (qL1.sum : Int) = (qL2.sum : Int) + 2 * ka := by dsimp [ka]; omega
    have hkb : (qR1.sum : Int) = (qR2.sum : Int) + 2 * kb := by dsimp [kb]; omega
    rw [hka, hkb, Int.add_mul, Int.mul_add, Int.mul_add]
    have h2a : 2 * ka * (qR2.sum : Int) = 2 * (ka * (qR2.sum : Int)) := by
      rw [Int.mul_assoc]
    have h2b : (qL2.sum : Int) * (2 * kb) = 2 * ((qL2.sum : Int) * kb) := by
      rw [← Int.mul_assoc, Int.mul_comm (qL2.sum : Int) 2, Int.mul_assoc]
    have h2c : 2 * ka * (2 * kb) = 2 * (ka * (2 * kb)) := by
      rw [Int.mul_assoc]
    rw [h2a, h2b, h2c]
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

/-- Prepending a `0`-quota slot and shifting the corresponding cursor by `+ 1` is an exact
    isomorphism of `simStep` and `simWalk`. -/
theorem simStep_prepend_zeroL (u v : Int) (qL qR : List Nat) (m : CMove) :
    simStep (u + 1) v (0 :: qL) qR m =
      match simStep u v qL qR m with
      | some (u', v', qL', qR') => some (u' + 1, v', 0 :: qL', qR')
      | none => none := by
  cases m with
  | U =>
      dsimp [simStep]
      by_cases hu : 0 ≤ u
      · have hu1 : 0 ≤ u + 1 := by omega
        rw [ite_true_tc hu1, ite_true_tc hu]
        have htn : (u + 1).toNat = u.toNat + 1 := by omega
        rw [htn]; dsimp [decAt]
        cases decAt qL u.toNat <;> rfl
      · rw [ite_false_tc hu]
        by_cases hu1 : 0 ≤ u + 1
        · rw [ite_true_tc hu1]
          have htn : (u + 1).toNat = 0 := by omega
          rw [htn]; rfl
        · rw [ite_false_tc hu1]
  | D =>
      dsimp [simStep]
      by_cases hu : 0 ≤ u
      · have hu1 : 0 ≤ u + 1 := by omega
        rw [ite_true_tc hu1, ite_true_tc hu]
        have htn : (u + 1).toNat = u.toNat + 1 := by omega
        rw [htn]; dsimp [decAt]
        cases decAt qL u.toNat <;> rfl
      · rw [ite_false_tc hu]
        by_cases hu1 : 0 ≤ u + 1
        · rw [ite_true_tc hu1]
          have htn : (u + 1).toNat = 0 := by omega
          rw [htn]; rfl
        · rw [ite_false_tc hu1]
  | R =>
      dsimp [simStep]
      by_cases hv : 0 ≤ v
      · simp only [hv, ↓reduceIte]
        cases hd : decAt qR v.toNat with
        | none => rfl
        | some _ => rfl
      · simp only [hv, ↓reduceIte]
  | L =>
      dsimp [simStep]
      by_cases hv : 0 ≤ v
      · simp only [hv, ↓reduceIte]
        cases hd : decAt qR v.toNat with
        | none => rfl
        | some _ =>
            dsimp
            have heq : u + 1 - 1 = u - 1 + 1 := by omega
            rw [heq]
      · simp only [hv, ↓reduceIte]

theorem simStep_prepend_zeroR (u v : Int) (qL qR : List Nat) (m : CMove) :
    simStep u (v + 1) qL (0 :: qR) m =
      match simStep u v qL qR m with
      | some (u', v', qL', qR') => some (u', v' + 1, qL', 0 :: qR')
      | none => none := by
  cases m with
  | U =>
      dsimp [simStep]
      by_cases hu : 0 ≤ u
      · simp only [hu, ↓reduceIte]
        cases hd : decAt qL u.toNat with
        | none => rfl
        | some _ => rfl
      · simp only [hu, ↓reduceIte]
  | D =>
      dsimp [simStep]
      by_cases hu : 0 ≤ u
      · simp only [hu, ↓reduceIte]
        cases hd : decAt qL u.toNat with
        | none => rfl
        | some _ =>
            dsimp
            have heq : v + 1 - 1 = v - 1 + 1 := by omega
            rw [heq]
      · simp only [hu, ↓reduceIte]
  | R =>
      dsimp [simStep]
      by_cases hv : 0 ≤ v
      · have hv1 : 0 ≤ v + 1 := by omega
        rw [ite_true_tc hv1, ite_true_tc hv]
        have htn : (v + 1).toNat = v.toNat + 1 := by omega
        rw [htn]; dsimp [decAt]
        cases decAt qR v.toNat <;> rfl
      · rw [ite_false_tc hv]
        by_cases hv1 : 0 ≤ v + 1
        · rw [ite_true_tc hv1]
          have htn : (v + 1).toNat = 0 := by omega
          rw [htn]; rfl
        · rw [ite_false_tc hv1]
  | L =>
      dsimp [simStep]
      by_cases hv : 0 ≤ v
      · have hv1 : 0 ≤ v + 1 := by omega
        rw [ite_true_tc hv1, ite_true_tc hv]
        have htn : (v + 1).toNat = v.toNat + 1 := by omega
        rw [htn]; dsimp [decAt]
        cases decAt qR v.toNat <;> rfl
      · rw [ite_false_tc hv]
        by_cases hv1 : 0 ≤ v + 1
        · rw [ite_true_tc hv1]
          have htn : (v + 1).toNat = 0 := by omega
          rw [htn]; rfl
        · rw [ite_false_tc hv1]

theorem simWalk_prepend_zeros :
    (kL kR : Nat) → (path : List CMove) → (u v : Int) → (qL qR : List Nat) →
    simWalk (u + (kL : Int)) (v + (kR : Int))
      (List.replicate kL 0 ++ qL) (List.replicate kR 0 ++ qR) path =
      match simWalk u v qL qR path with
      | some (u', v', qL', qR') =>
          some (u' + (kL : Int), v' + (kR : Int),
                List.replicate kL 0 ++ qL', List.replicate kR 0 ++ qR')
      | none => none
  | 0, 0, path, u, v, qL, qR => by
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, Int.add_zero, Int.add_zero, List.replicate_zero, List.nil_append, List.nil_append]
      cases simWalk u v qL qR path with
      | none => rfl
      | some st =>
          rcases st with ⟨u', v', qL', qR'⟩
          dsimp only
          rw [Int.add_zero, Int.add_zero, List.nil_append, List.nil_append]
  | kL + 1, kR, path, u, v, qL, qR => by
      have stepL : ∀ (p : List CMove) (u0 v0 : Int) (l0 r0 : List Nat),
          simWalk (u0 + 1) v0 (0 :: l0) r0 p =
            match simWalk u0 v0 l0 r0 p with
            | some (u1, v1, l1, r1) => some (u1 + 1, v1, 0 :: l1, r1)
            | none => none := by
        intro p
        induction p with
        | nil => intro u0 v0 l0 r0; rfl
        | cons m ms ihp =>
            intro u0 v0 l0 r0
            simp only [simWalk, simStep_prepend_zeroL]
            cases simStep u0 v0 l0 r0 m with
            | none => rfl
            | some st1 => rcases st1 with ⟨u1, v1, l1, r1⟩; exact ihp u1 v1 l1 r1
      have heq : u + ((kL + 1 : Nat) : Int) = (u + (kL : Int)) + 1 := by omega
      rw [heq, List.replicate_succ, List.cons_append, stepL,
          simWalk_prepend_zeros kL kR path u v qL qR]
      cases simWalk u v qL qR path with
      | none => rfl
      | some st =>
          rcases st with ⟨u', v', qL', qR'⟩
          dsimp only
          have heq' : (u' + (kL : Int)) + 1 = u' + ((kL + 1 : Nat) : Int) := by omega
          rw [heq', List.cons_append]
  | 0, kR + 1, path, u, v, qL, qR => by
      have stepR : ∀ (p : List CMove) (u0 v0 : Int) (l0 r0 : List Nat),
          simWalk u0 (v0 + 1) l0 (0 :: r0) p =
            match simWalk u0 v0 l0 r0 p with
            | some (u1, v1, l1, r1) => some (u1, v1 + 1, l1, 0 :: r1)
            | none => none := by
        intro p
        induction p with
        | nil => intro u0 v0 l0 r0; rfl
        | cons m ms ihp =>
            intro u0 v0 l0 r0
            simp only [simWalk, simStep_prepend_zeroR]
            cases simStep u0 v0 l0 r0 m with
            | none => rfl
            | some st1 => rcases st1 with ⟨u1, v1, l1, r1⟩; exact ihp u1 v1 l1 r1
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      have heq : v + ((kR + 1 : Nat) : Int) = (v + (kR : Int)) + 1 := by omega
      rw [h0, Int.add_zero, heq, List.replicate_zero, List.nil_append,
          List.replicate_succ, List.cons_append, stepR]
      have ih := simWalk_prepend_zeros 0 kR path u v qL qR
      rw [h0, Int.add_zero, List.replicate_zero, List.nil_append] at ih
      rw [ih]
      cases simWalk u v qL qR path with
      | none => rfl
      | some st =>
          rcases st with ⟨u', v', qL', qR'⟩
          dsimp only
          have heq' : (v' + (kR : Int)) + 1 = v' + ((kR + 1 : Nat) : Int) := by omega
          rw [Int.add_zero, heq', List.nil_append, List.cons_append]

/-! ### `L ↔ R` Symmetry -/

theorem simStep_sym (u v : Int) (qL qR : List Nat) (m : CMove) :
    simStep v u qR qL m.sym =
      match simStep u v qL qR m with
      | some (u', v', qL', qR') => some (v', u', qR', qL')
      | none => none := by
  cases m <;> dsimp [CMove.sym, simStep]
  · by_cases hu : 0 ≤ u
    · simp only [hu, ↓reduceIte]; cases decAt qL u.toNat <;> rfl
    · simp only [hu, ↓reduceIte]
  · by_cases hu : 0 ≤ u
    · simp only [hu, ↓reduceIte]; cases decAt qL u.toNat <;> rfl
    · simp only [hu, ↓reduceIte]
  · by_cases hv : 0 ≤ v
    · simp only [hv, ↓reduceIte]; cases decAt qR v.toNat <;> rfl
    · simp only [hv, ↓reduceIte]
  · by_cases hv : 0 ≤ v
    · simp only [hv, ↓reduceIte]; cases decAt qR v.toNat <;> rfl
    · simp only [hv, ↓reduceIte]

theorem simWalk_sym :
    (path : List CMove) → (u v : Int) → (qL qR : List Nat) →
    simWalk v u qR qL (path.map CMove.sym) =
      match simWalk u v qL qR path with
      | some (u', v', qL', qR') => some (v', u', qR', qL')
      | none => none
  | [], _, _, _, _ => rfl
  | m :: ms, u, v, qL, qR => by
      simp only [List.map_cons, simWalk, simStep_sym]
      cases simStep u v qL qR m with
      | none => rfl
      | some st1 =>
          rcases st1 with ⟨u1, v1, qL1, qR1⟩
          exact simWalk_sym ms u1 v1 qL1 qR1

theorem parOkSeq_sym (qL qR : List Nat) (u v : Int) :
    parOkSeq qR qL v u = parOkSeq qL qR u v := by
  unfold parOkSeq
  rw [Int.add_comm (weightedSum qR (-v)) (weightedSum qL (-u)),
      Int.mul_comm (Int.ofNat qR.sum) (Int.ofNat qL.sum)]

/-! ### Bitmask Round-Trip (`bitsOfMask` / `maskOfBits`) -/

private theorem shiftLeft_one_succ (n : Nat) : 1 <<< (n + 1) = 2 * (1 <<< n) := by
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
  omega

theorem bitsOfMask_maskOfBits :
    (bs : List Nat) → (∀ b ∈ bs, b < 2) →
    bitsOfMask bs.length (maskOfBits bs) = bs ∧
    maskOfBits bs < (1 <<< bs.length)
  | [], _ => ⟨rfl, by decide⟩
  | b :: bs, hb => by
      have hb0 : b < 2 := hb b List.mem_cons_self
      obtain ⟨heq, hlt⟩ := bitsOfMask_maskOfBits bs (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      dsimp [maskOfBits, bitsOfMask]
      have hmod : (b % 2 + 2 * maskOfBits bs) % 2 = b := by omega
      have hdiv : (b % 2 + 2 * maskOfBits bs) / 2 = maskOfBits bs := by omega
      rw [hmod, hdiv, heq, shiftLeft_one_succ]
      exact ⟨rfl, by omega⟩

/-! ### Lemma 3 (Wiggle Expansion — Free `+ 2k` Pumping) -/

def zipAdd2 : List Nat → List Nat → List Nat
  | [], _ => []
  | qs, [] => qs
  | x :: xs, h :: hs => (x + 2 * h) :: zipAdd2 xs hs

def zeroAt : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => 0 :: xs
  | x :: xs, i + 1 => x :: zeroAt xs i

def repPair (a b : CMove) : Nat → List CMove
  | 0 => []
  | k + 1 => a :: b :: repPair a b k

def expandWiggles (u v : Int) (halfL halfR : List Nat) : List CMove → List CMove
  | [] => []
  | m :: ms =>
      match m with
      | .U =>
          let k := if 0 ≤ u then halfL.getD u.toNat 0 else 0
          let halfL' := if 0 ≤ u then zeroAt halfL u.toNat else halfL
          repPair .U .D k ++ (.U :: expandWiggles u (v + 1) halfL' halfR ms)
      | .D =>
          let k := if 0 ≤ u then halfL.getD u.toNat 0 else 0
          let halfL' := if 0 ≤ u then zeroAt halfL u.toNat else halfL
          repPair .U .D k ++ (.D :: expandWiggles u (v - 1) halfL' halfR ms)
      | .R =>
          let k := if 0 ≤ v then halfR.getD v.toNat 0 else 0
          let halfR' := if 0 ≤ v then zeroAt halfR v.toNat else halfR
          repPair .R .L k ++ (.R :: expandWiggles (u + 1) v halfL halfR' ms)
      | .L =>
          let k := if 0 ≤ v then halfR.getD v.toNat 0 else 0
          let halfR' := if 0 ≤ v then zeroAt halfR v.toNat else halfR
          repPair .R .L k ++ (.L :: expandWiggles (u - 1) v halfL halfR' ms)

private theorem zipAdd2_nil_tc (qs : List Nat) : zipAdd2 qs [] = qs := by
  cases qs <;> rfl

theorem zeroAt_getD :
    (hs : List Nat) → (idx j : Nat) →
    (zeroAt hs idx).getD j 0 = if j = idx then 0 else hs.getD j 0
  | [], _, _ => by dsimp [zeroAt]; split <;> rfl
  | _ :: _, 0, 0 => rfl
  | _ :: _, 0, _ + 1 => rfl
  | _ :: _, _ + 1, 0 => rfl
  | _ :: xs, i + 1, j + 1 => by
      have ih := zeroAt_getD xs i j
      dsimp [zeroAt]
      rw [getD_cons_succ_tc, getD_cons_succ_tc, ih]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : j + 1 ≠ i + 1 := by omega
        rw [ite_false_tc hne, ite_false_tc hji]

theorem zipAdd2_zero_all :
    {qs hs : List Nat} → (∀ i, hs.getD i 0 = 0) → zipAdd2 qs hs = qs
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, h :: hs, hall => by
      have h0 : h = 0 := hall 0
      subst h0
      simp only [zipAdd2, Nat.mul_zero, Nat.add_zero]
      congr 1
      exact zipAdd2_zero_all (fun i => hall (i + 1))

theorem decAt_zipAdd2_pair :
    {qs : List Nat} → (hs : List Nat) → {idx : Nat} →
    idx < qs.length → 0 < hs.getD idx 0 →
    ∃ hs1,
      (∀ j, hs1.getD j 0 = if j = idx then hs.getD idx 0 - 1 else hs.getD j 0) ∧
      ∃ mid, decAt (zipAdd2 qs hs) idx = some mid ∧
        decAt mid idx = some (zipAdd2 qs hs1)
  | [], _, _, hlt, _ => by simp at hlt
  | _ :: _, [], idx, _, hpos => by rw [getD_nil_tc] at hpos; omega
  | x :: xs, h :: hs, 0, _, hpos => by
      rw [getD_cons_zero_tc] at hpos
      refine ⟨(h - 1) :: hs, ?_, (x + 2 * h - 1) :: zipAdd2 xs hs, ?_, ?_⟩
      · intro j; cases j <;> rfl
      · dsimp [zipAdd2, decAt]
        rw [ite_true_tc (by omega)]
      · dsimp [decAt, zipAdd2]
        rw [ite_true_tc (by omega)]
        have heq : x + 2 * h - 1 - 1 = x + 2 * (h - 1) := by omega
        rw [heq]
  | x :: xs, h :: hs, i + 1, hlt, hpos => by
      rw [getD_cons_succ_tc] at hpos
      obtain ⟨hs1, hgd1, mid, hd1, hd2⟩ :=
        decAt_zipAdd2_pair hs (Nat.lt_of_succ_lt_succ hlt) hpos
      refine ⟨h :: hs1, ?_, (x + 2 * h) :: mid, ?_, ?_⟩
      · intro j
        cases j with
        | zero => rfl
        | succ j' =>
            rw [getD_cons_succ_tc, getD_cons_succ_tc, getD_cons_succ_tc, hgd1 j']
            by_cases hji : j' = i
            · subst hji; simp
            · have hne : j' + 1 ≠ i + 1 := by omega
              rw [ite_false_tc hne, ite_false_tc hji]
      · dsimp [zipAdd2, decAt]; rw [hd1]
      · dsimp [decAt, zipAdd2]; rw [hd2]

theorem decAt_zipAdd2_zero :
    {qs qs' : List Nat} → (hs : List Nat) → {idx : Nat} →
    hs.getD idx 0 = 0 →
    decAt qs idx = some qs' →
    decAt (zipAdd2 qs hs) idx = some (zipAdd2 qs' hs)
  | [], _, _, _, _, hd => by simp [decAt] at hd
  | x :: xs, qs', [], idx, _, hd => by simpa [zipAdd2_nil_tc] using hd
  | x :: xs, qs', h :: hs, 0, hz, hd => by
      rw [getD_cons_zero_tc] at hz; subst hz
      dsimp [decAt] at hd
      by_cases hx : 0 < x
      · rw [ite_true_tc hx] at hd
        injection hd with h'
        subst h'
        dsimp [zipAdd2, decAt]
        rw [ite_true_tc (by omega)]
      · rw [ite_false_tc hx] at hd; cases hd
  | x :: xs, qs', h :: hs, i + 1, hz, hd => by
      rw [getD_cons_succ_tc] at hz
      dsimp [decAt] at hd
      cases hsub : decAt xs i with
      | none => rw [hsub] at hd; cases hd
      | some ys =>
          rw [hsub] at hd
          injection hd with h'; subst h'
          have ih := decAt_zipAdd2_zero hs hz hsub
          dsimp [zipAdd2, decAt]
          rw [ih]

theorem simWalk_repPair_UD :
    (k : Nat) → {u v : Int} → {qL qR : List Nat} → (halfL : List Nat) →
    0 ≤ u → u.toNat < qL.length → halfL.getD u.toNat 0 = k →
    simWalk u v (zipAdd2 qL halfL) qR (repPair .U .D k) =
      some (u, v, zipAdd2 qL (zeroAt halfL u.toNat), qR)
  | 0, u, v, qL, qR, halfL, _, _, hk => by
      dsimp [repPair, simWalk]
      have heq : zipAdd2 qL halfL = zipAdd2 qL (zeroAt halfL u.toNat) := by
        have h_all : ∀ q h1 h2 : List Nat, (∀ j, h1.getD j 0 = h2.getD j 0) →
            zipAdd2 q h1 = zipAdd2 q h2 := by
          intro q
          induction q with
          | nil => intro _ _ _; rfl
          | cons x xs ihq =>
              intro h1 h2 hj
              cases h1 with
              | nil =>
                  have := zipAdd2_zero_all (qs := x :: xs) (hs := h2) (fun j => (hj j).symm)
                  simpa [zipAdd2] using this.symm
              | cons a as =>
                  cases h2 with
                  | nil =>
                      exact zipAdd2_zero_all (qs := x :: xs) (hs := a :: as) hj
                  | cons b bs =>
                      have h0 : a = b := hj 0
                      subst h0
                      simp only [zipAdd2]
                      congr 1
                      exact ihq as bs (fun j => hj (j + 1))
        apply h_all
        intro j
        rw [zeroAt_getD]
        by_cases hju : j = u.toNat
        · subst hju; rw [ite_true_tc rfl]; exact hk
        · rw [ite_false_tc hju]
      rw [heq]
  | k + 1, u, v, qL, qR, halfL, hu, hlt, hk => by
      obtain ⟨hs1, hgd1, mid, hd1, hd2⟩ :=
        decAt_zipAdd2_pair halfL hlt (by rw [hk]; omega)
      dsimp [repPair, simWalk, simStep]
      rw [ite_true_tc hu, hd1]
      dsimp [simWalk, simStep]
      rw [ite_true_tc hu, hd2]
      dsimp only
      have hv_cancel : v + 1 - 1 = v := by omega
      rw [hv_cancel]
      have hk1 : hs1.getD u.toNat 0 = k := by
        rw [hgd1 u.toNat, ite_true_tc rfl, hk]; omega
      rw [simWalk_repPair_UD k hs1 hu hlt hk1]
      have hz_eq : zipAdd2 qL (zeroAt hs1 u.toNat) = zipAdd2 qL (zeroAt halfL u.toNat) := by
        have h_all : ∀ q h1 h2 : List Nat, (∀ j, h1.getD j 0 = h2.getD j 0) →
            zipAdd2 q h1 = zipAdd2 q h2 := by
          intro q
          induction q with
          | nil => intro _ _ _; rfl
          | cons x xs ihq =>
              intro h1 h2 hj
              cases h1 with
              | nil =>
                  have := zipAdd2_zero_all (qs := x :: xs) (hs := h2) (fun j => (hj j).symm)
                  simpa [zipAdd2] using this.symm
              | cons a as =>
                  cases h2 with
                  | nil => exact zipAdd2_zero_all (qs := x :: xs) (hs := a :: as) hj
                  | cons b bs =>
                      have h0 : a = b := hj 0
                      subst h0; simp only [zipAdd2]; congr 1
                      exact ihq as bs (fun j => hj (j + 1))
        apply h_all
        intro j
        rw [zeroAt_getD, zeroAt_getD]
        by_cases hju : j = u.toNat
        · subst hju; simp
        · rw [ite_false_tc hju, ite_false_tc hju, hgd1 j, ite_false_tc hju]
      rw [hz_eq]

theorem simWalk_repPair_RL (k : Nat) {u v : Int} {qL qR : List Nat} (halfR : List Nat)
    (hv : 0 ≤ v) (hlt : v.toNat < qR.length) (hk : halfR.getD v.toNat 0 = k) :
    simWalk u v qL (zipAdd2 qR halfR) (repPair .R .L k) =
      some (u, v, qL, zipAdd2 qR (zeroAt halfR v.toNat)) := by
  have hmap_all : ∀ m, (repPair .U .D m).map CMove.sym = repPair .R .L m := by
    intro m; induction m with
    | zero => rfl
    | succ m' ih => simp [repPair, CMove.sym, ih]
  rw [← hmap_all k, simWalk_sym, simWalk_repPair_UD k halfR hv hlt hk]

/-- **Lemma 3 (`expandWiggles_sound`)**:
    Given any valid walk `simWalk u v qL qR path = some (u', v', qL', qR')` and arbitrary
    half-excess lists `halfL, halfR`, running `expandWiggles u v halfL halfR path` on
    `(zipAdd2 qL halfL, zipAdd2 qR halfR)` succeeds, reaches the exact same `(u', v')`,
    and zeroes every `halfL[i]` (resp. `halfR[j]`) whose quota strictly decreased! -/
theorem expandWiggles_sound :
    (path : List CMove) → {u v u' v' : Int} → {qL qR qL' qR' : List Nat} →
    (halfL halfR : List Nat) →
    simWalk u v qL qR path = some (u', v', qL', qR') →
    ∃ halfL' halfR',
      simWalk u v (zipAdd2 qL halfL) (zipAdd2 qR halfR)
        (expandWiggles u v halfL halfR path) =
        some (u', v', zipAdd2 qL' halfL', zipAdd2 qR' halfR') ∧
      (∀ i, (halfL.getD i 0 = 0 ∨ qL'.getD i 0 < qL.getD i 0) → halfL'.getD i 0 = 0) ∧
      (∀ j, (halfR.getD j 0 = 0 ∨ qR'.getD j 0 < qR.getD j 0) → halfR'.getD j 0 = 0)
  | [], _, _, _, _, _, _, _, _, halfL, halfR, h => by
      simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨halfL, halfR, rfl, ?_, ?_⟩
      · intro i hi; rcases hi with h0 | hlt; exact h0; omega
      · intro j hj; rcases hj with h0 | hlt; exact h0; omega
  | m :: ms, u, v, u', v', qL, qR, qL', qR', halfL, halfR, h => by
      dsimp [simWalk] at h
      cases m with
      | U =>
          dsimp [simStep] at h
          by_cases hu : 0 ≤ u
          · rw [ite_true_tc hu] at h
            cases hd : decAt qL u.toNat with
            | none => rw [hd] at h; cases h
            | some qL1 =>
                rw [hd] at h
                obtain ⟨hltL, _, _, hgd_eq, hgd_ne, _, _, _⟩ := decAt_spec hd
                let halfL1 := zeroAt halfL u.toNat
                have hz1 : halfL1.getD u.toNat 0 = 0 := by
                  dsimp [halfL1]; rw [zeroAt_getD]; simp
                have hdecZ := decAt_zipAdd2_zero halfL1 hz1 hd
                obtain ⟨hL', hR', hw_rest, hzeroL, hzeroR⟩ :=
                  expandWiggles_sound ms halfL1 halfR h
                refine ⟨hL', hR', ?_, ?_, hzeroR⟩
                · dsimp [expandWiggles]
                  rw [ite_true_tc hu, ite_true_tc hu, simWalk_append,
                      simWalk_repPair_UD _ halfL hu hltL rfl]
                  dsimp [simWalk, simStep]
                  rw [ite_true_tc hu, hdecZ]
                  exact hw_rest
                · intro i hi
                  apply hzeroL i
                  by_cases hiu : i = u.toNat
                  · subst hiu; exact Or.inl hz1
                  · rw [show halfL1.getD i 0 = halfL.getD i 0 by
                      dsimp [halfL1]; rw [zeroAt_getD]; simp [hiu]]
                    rw [hgd_ne i hiu]
                    exact hi
          · rw [ite_false_tc hu] at h; cases h
      | D =>
          dsimp [simStep] at h
          by_cases hu : 0 ≤ u
          · rw [ite_true_tc hu] at h
            cases hd : decAt qL u.toNat with
            | none => rw [hd] at h; cases h
            | some qL1 =>
                rw [hd] at h
                obtain ⟨hltL, _, _, _, hgd_ne, _, _, _⟩ := decAt_spec hd
                let halfL1 := zeroAt halfL u.toNat
                have hz1 : halfL1.getD u.toNat 0 = 0 := by
                  dsimp [halfL1]; rw [zeroAt_getD]; simp
                have hdecZ := decAt_zipAdd2_zero halfL1 hz1 hd
                obtain ⟨hL', hR', hw_rest, hzeroL, hzeroR⟩ :=
                  expandWiggles_sound ms halfL1 halfR h
                refine ⟨hL', hR', ?_, ?_, hzeroR⟩
                · dsimp [expandWiggles]
                  rw [ite_true_tc hu, ite_true_tc hu, simWalk_append,
                      simWalk_repPair_UD _ halfL hu hltL rfl]
                  dsimp [simWalk, simStep]
                  rw [ite_true_tc hu, hdecZ]
                  exact hw_rest
                · intro i hi
                  apply hzeroL i
                  by_cases hiu : i = u.toNat
                  · subst hiu; exact Or.inl hz1
                  · rw [show halfL1.getD i 0 = halfL.getD i 0 by
                      dsimp [halfL1]; rw [zeroAt_getD]; simp [hiu]]
                    rw [hgd_ne i hiu]
                    exact hi
          · rw [ite_false_tc hu] at h; cases h
      | R =>
          dsimp [simStep] at h
          by_cases hv : 0 ≤ v
          · rw [ite_true_tc hv] at h
            cases hd : decAt qR v.toNat with
            | none => rw [hd] at h; cases h
            | some qR1 =>
                rw [hd] at h
                obtain ⟨hltR, _, _, _, hgd_ne, _, _, _⟩ := decAt_spec hd
                let halfR1 := zeroAt halfR v.toNat
                have hz1 : halfR1.getD v.toNat 0 = 0 := by
                  dsimp [halfR1]; rw [zeroAt_getD]; simp
                have hdecZ := decAt_zipAdd2_zero halfR1 hz1 hd
                obtain ⟨hL', hR', hw_rest, hzeroL, hzeroR⟩ :=
                  expandWiggles_sound ms halfL halfR1 h
                refine ⟨hL', hR', ?_, hzeroL, ?_⟩
                · dsimp [expandWiggles]
                  rw [ite_true_tc hv, ite_true_tc hv, simWalk_append,
                      simWalk_repPair_RL _ halfR hv hltR rfl]
                  dsimp [simWalk, simStep]
                  rw [ite_true_tc hv, hdecZ]
                  exact hw_rest
                · intro j hj
                  apply hzeroR j
                  by_cases hjv : j = v.toNat
                  · subst hjv; exact Or.inl hz1
                  · rw [show halfR1.getD j 0 = halfR.getD j 0 by
                      dsimp [halfR1]; rw [zeroAt_getD]; simp [hjv]]
                    rw [hgd_ne j hjv]
                    exact hj
          · rw [ite_false_tc hv] at h; cases h
      | L =>
          dsimp [simStep] at h
          by_cases hv : 0 ≤ v
          · rw [ite_true_tc hv] at h
            cases hd : decAt qR v.toNat with
            | none => rw [hd] at h; cases h
            | some qR1 =>
                rw [hd] at h
                obtain ⟨hltR, _, _, _, hgd_ne, _, _, _⟩ := decAt_spec hd
                let halfR1 := zeroAt halfR v.toNat
                have hz1 : halfR1.getD v.toNat 0 = 0 := by
                  dsimp [halfR1]; rw [zeroAt_getD]; simp
                have hdecZ := decAt_zipAdd2_zero halfR1 hz1 hd
                obtain ⟨hL', hR', hw_rest, hzeroL, hzeroR⟩ :=
                  expandWiggles_sound ms halfL halfR1 h
                refine ⟨hL', hR', ?_, hzeroL, ?_⟩
                · dsimp [expandWiggles]
                  rw [ite_true_tc hv, ite_true_tc hv, simWalk_append,
                      simWalk_repPair_RL _ halfR hv hltR rfl]
                  dsimp [simWalk, simStep]
                  rw [ite_true_tc hv, hdecZ]
                  exact hw_rest
                · intro j hj
                  apply hzeroR j
                  by_cases hjv : j = v.toNat
                  · subst hjv; exact Or.inl hz1
                  · rw [show halfR1.getD j 0 = halfR.getD j 0 by
                      dsimp [halfR1]; rw [zeroAt_getD]; simp [hjv]]
                    rw [hgd_ne j hjv]
                    exact hj
          · rw [ite_false_tc hv] at h; cases h

/-! ## 2. Stage-3 Finite-State Automaton Soundness (`q_min = 3` and `q_min = 2`) -/

def ValidQuotas (qm : Nat) (qs : List Nat) : Prop :=
  ∀ x ∈ qs, qm ≤ x

def SolvesState (sid : Nat) (qL qR : List Nat) : Prop :=
  let st := stateOfId sid
  ∃ (u_f v_f : Int) (zL zR : List Nat) (path : List CMove),
    simWalk (st.cu + 1) (st.cv + 1) (st.cL :: qL) (st.cR :: qR) path =
      some (u_f, v_f, zL, zR) ∧
    allZeroList zL = true ∧
    allZeroList zR = true

theorem repVal_props (qm x : Nat) (hqm : 1 ≤ qm) (hx : qm ≤ x) :
    1 ≤ repVal qm (x % 2) ∧
    repVal qm (x % 2) ≤ x ∧
    (repVal qm (x % 2)) % 2 = x % 2 ∧
    repVal qm (x % 2) + 2 * ((x - repVal qm (x % 2)) / 2) = x := by
  unfold repVal
  have hm : (x % 2) % 2 = x % 2 := by omega
  rw [hm]
  by_cases hpar : qm % 2 = x % 2
  · have hb : (qm % 2 == x % 2) = true := beq_iff_eq.mpr hpar
    rw [hb]; simp only [↓reduceIte]
    omega
  · have hb : (qm % 2 == x % 2) = false := beq_eq_false_iff_ne.mpr hpar
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
    omega

private theorem map_repVal_mod2 (qm : Nat) :
    (qs : List Nat) →
    ((qs.map (· % 2)).map (repVal qm)).map (· % 2) = qs.map (· % 2)
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, map_repVal_mod2 qm xs⟩
      unfold repVal
      have hm : (x % 2) % 2 = x % 2 := by omega
      rw [hm]
      by_cases hp : qm % 2 = x % 2
      · rw [beq_iff_eq.mpr hp]; simp [hp]
      · rw [beq_eq_false_iff_ne.mpr hp]; simp; omega

private theorem zipAdd2_repVal :
    (qm : Nat) → (hqm : 1 ≤ qm) → (qs : List Nat) → (hqs : ValidQuotas qm qs) →
    zipAdd2 ((qs.map (· % 2)).map (repVal qm))
            (qs.map (fun x => (x - repVal qm (x % 2)) / 2)) = qs
  | _, _, [], _ => rfl
  | qm, hqm, x :: xs, hqs => by
      have hx : qm ≤ x := hqs x List.mem_cons_self
      have hxs : ValidQuotas qm xs := fun y hy => hqs y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, zipAdd2]
      rw [(repVal_props qm x hqm hx).2.2.2, zipAdd2_repVal qm hqm xs hxs]

/-- Lifting any verified representative endgame `checkEnd qm sid (qL.map (· % 2)) (qR.map (· % 2))`
    to arbitrary `ValidQuotas qm` lists via `expandWiggles_sound`. -/
theorem solvesState_of_checkEnd {qm sid : Nat} {qL qR : List Nat} {path : List CMove}
    (hqm : 1 ≤ qm)
    (hqL : ValidQuotas qm qL) (hqR : ValidQuotas qm qR)
    (hchk : checkEnd qm sid (qL.map (· % 2)) (qR.map (· % 2)) path = true) :
    SolvesState sid qL qR := by
  unfold checkEnd at hchk
  dsimp only at hchk
  let st := stateOfId sid
  let pL := qL.map (· % 2)
  let pR := qR.map (· % 2)
  cases hw : simWalk (st.cu + 1) (st.cv + 1) (st.cL :: pL.map (repVal qm))
      (st.cR :: pR.map (repVal qm)) path with
  | none => rw [hw] at hchk; cases hchk
  | some res =>
      rcases res with ⟨uf, vf, zL0, zR0⟩
      rw [hw] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hzL0, hzR0⟩
      let halfL := 0 :: qL.map (fun x => (x - repVal qm (x % 2)) / 2)
      let halfR := 0 :: qR.map (fun y => (y - repVal qm (y % 2)) / 2)
      obtain ⟨hL', hR', hw_act, hzeroL, hzeroR⟩ := expandWiggles_sound path halfL halfR hw
      have hzipL : zipAdd2 (st.cL :: pL.map (repVal qm)) halfL = st.cL :: qL := by
        dsimp [halfL, pL, zipAdd2]
        rw [zipAdd2_repVal qm hqm qL hqL]
      have hzipR : zipAdd2 (st.cR :: pR.map (repVal qm)) halfR = st.cR :: qR := by
        dsimp [halfR, pR, zipAdd2]
        rw [zipAdd2_repVal qm hqm qR hqR]
      have hzL_len : zL0.length = (st.cL :: pL.map (repVal qm)).length := by
        have hlen_step : ∀ {p : List CMove} {u1 v1 u2 v2 : Int} {l1 r1 l2 r2 : List Nat},
            simWalk u1 v1 l1 r1 p = some (u2, v2, l2, r2) → l2.length = l1.length ∧ r2.length = r1.length := by
          intro p
          induction p with
          | nil =>
              intro _ _ _ _ _ _ _ _ hs
              simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨_, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩
          | cons m1 ms1 ih =>
              intro u1 v1 u2 v2 l1 r1 l2 r2 hs
              dsimp [simWalk] at hs
              cases hst1 : simStep u1 v1 l1 r1 m1 with
              | none => rw [hst1] at hs; cases hs
              | some s1 =>
                  rcases s1 with ⟨ua, va, la, ra⟩
                  rw [hst1] at hs
                  obtain ⟨hl2, hr2⟩ := ih hs
                  cases m1 <;> dsimp [simStep] at hst1
                  · by_cases hpos : 0 ≤ u1
                    · rw [ite_true_tc hpos] at hst1
                      cases hd : decAt l1 u1.toNat with
                      | none => rw [hd] at hst1; cases hst1
                      | some ly =>
                          rw [hd] at hst1; injection hst1 with he
                          rcases Prod.mk.inj he with ⟨_, he2⟩; rcases Prod.mk.inj he2 with ⟨_, he3⟩
                          rcases Prod.mk.inj he3 with ⟨rfl, rfl⟩
                          exact ⟨hl2.trans (decAt_spec hd).2.1, hr2⟩
                    · rw [ite_false_tc hpos] at hst1; cases hst1
                  · by_cases hpos : 0 ≤ u1
                    · rw [ite_true_tc hpos] at hst1
                      cases hd : decAt l1 u1.toNat with
                      | none => rw [hd] at hst1; cases hst1
                      | some ly =>
                          rw [hd] at hst1; injection hst1 with he
                          rcases Prod.mk.inj he with ⟨_, he2⟩; rcases Prod.mk.inj he2 with ⟨_, he3⟩
                          rcases Prod.mk.inj he3 with ⟨rfl, rfl⟩
                          exact ⟨hl2.trans (decAt_spec hd).2.1, hr2⟩
                    · rw [ite_false_tc hpos] at hst1; cases hst1
                  · by_cases hpos : 0 ≤ v1
                    · rw [ite_true_tc hpos] at hst1
                      cases hd : decAt r1 v1.toNat with
                      | none => rw [hd] at hst1; cases hst1
                      | some ry =>
                          rw [hd] at hst1; injection hst1 with he
                          rcases Prod.mk.inj he with ⟨_, he2⟩; rcases Prod.mk.inj he2 with ⟨_, he3⟩
                          rcases Prod.mk.inj he3 with ⟨rfl, rfl⟩
                          exact ⟨hl2, hr2.trans (decAt_spec hd).2.1⟩
                    · rw [ite_false_tc hpos] at hst1; cases hst1
                  · by_cases hpos : 0 ≤ v1
                    · rw [ite_true_tc hpos] at hst1
                      cases hd : decAt r1 v1.toNat with
                      | none => rw [hd] at hst1; cases hst1
                      | some ry =>
                          rw [hd] at hst1; injection hst1 with he
                          rcases Prod.mk.inj he with ⟨_, he2⟩; rcases Prod.mk.inj he2 with ⟨_, he3⟩
                          rcases Prod.mk.inj he3 with ⟨rfl, rfl⟩
                          exact ⟨hl2, hr2.trans (decAt_spec hd).2.1⟩
                    · rw [ite_false_tc hpos] at hst1; cases hst1
        exact (hlen_step hw).1
      have hL'_zero : ∀ i, hL'.getD i 0 = 0 := by
        intro i
        apply hzeroL i
        cases i with
        | zero => exact Or.inl rfl
        | succ i' =>
            by_cases hi : i' < qL.length
            · right
              have hz_i : zL0.getD (i' + 1) 0 = 0 := by
                have hlt_z : i' + 1 < zL0.length := by
                  rw [hzL_len]; simp [pL]; omega
                rw [getD_eq_getElem_tc _ _ _ hlt_z]
                exact allZeroList_iff.mp hzL0 _ (List.getElem_mem hlt_z)
              rw [hz_i, getD_cons_succ_tc]
              have hlt_0 : i' < (pL.map (repVal qm)).length := by simp [pL, hi]
              rw [getD_eq_getElem_tc _ _ _ hlt_0]
              simp only [pL, List.getElem_map]
              exact (repVal_props qm qL[i'] hqm (hqL _ (List.getElem_mem hi))).1
            · left
              dsimp [halfL]
              rw [getD_cons_succ_tc]
              have hge : (qL.map (fun x => (x - repVal qm (x % 2)) / 2)).length ≤ i' := by
                simp; omega
              exact getD_eq_default_tc _ _ _ hge
      have hR'_zero : ∀ j, hR'.getD j 0 = 0 := by
        intro j
        apply hzeroR j
        cases j with
        | zero => exact Or.inl rfl
        | succ j' =>
            by_cases hj : j' < qR.length
            · right
              have hz_j : zR0.getD (j' + 1) 0 = 0 := by
                have hAllZ := allZeroList_iff.mp hzR0
                by_cases hlt_z : j' + 1 < zR0.length
                · rw [getD_eq_getElem_tc _ _ _ hlt_z]
                  exact hAllZ _ (List.getElem_mem hlt_z)
                · exact getD_eq_default_tc _ _ _ (by omega)
              rw [hz_j, getD_cons_succ_tc]
              have hlt_0 : j' < (pR.map (repVal qm)).length := by simp [pR, hj]
              rw [getD_eq_getElem_tc _ _ _ hlt_0]
              simp only [pR, List.getElem_map]
              exact (repVal_props qm qR[j'] hqm (hqR _ (List.getElem_mem hj))).1
            · left
              dsimp [halfR]
              rw [getD_cons_succ_tc]
              have hge : (qR.map (fun y => (y - repVal qm (y % 2)) / 2)).length ≤ j' := by
                simp; omega
              exact getD_eq_default_tc _ _ _ hge
      rw [hzipL, hzipR, zipAdd2_zero_all hL'_zero, zipAdd2_zero_all hR'_zero] at hw_act
      exact ⟨uf, vf, zL0, zR0, expandWiggles (st.cu + 1) (st.cv + 1) halfL halfR path,
             hw_act, hzL0, hzR0⟩

private theorem strictlyTouched_getD :
    (xs xs0 : List Nat) → (k i : Nat) →
    strictlyTouched xs xs0 k = true → i < k →
    xs.getD i 0 < xs0.getD i 0
  | _, _, 0, _, _, hi => by omega
  | [], _, _ + 1, _, h, _ => by simp [strictlyTouched] at h
  | _ :: _, [], _ + 1, _, h, _ => by simp [strictlyTouched] at h
  | x :: xs, x0 :: xs0, _ + 1, 0, h, _ => by
      simp only [strictlyTouched, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [getD_cons_zero_tc, getD_cons_zero_tc]
      exact h.1
  | x :: xs, x0 :: xs0, k + 1, i + 1, h, hi => by
      simp only [strictlyTouched, Bool.and_eq_true] at h
      rw [getD_cons_succ_tc, getD_cons_succ_tc]
      exact strictlyTouched_getD xs xs0 k i h.2 (Nat.lt_of_succ_lt_succ hi)

private theorem simWalk_lengths :
    {path : List CMove} → {u v u' v' : Int} → {qL qR qL' qR' : List Nat} →
    simWalk u v qL qR path = some (u', v', qL', qR') →
    qL'.length = qL.length ∧ qR'.length = qR.length
  | [], _, _, _, _, _, _, _, _, h => by
      simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | m :: ms, u, v, u', v', qL, qR, qL', qR', h => by
      dsimp [simWalk] at h
      cases hs : simStep u v qL qR m with
      | none => rw [hs] at h; cases h
      | some st1 =>
          rcases st1 with ⟨u1, v1, qL1, qR1⟩
          rw [hs] at h
          obtain ⟨hl, hr⟩ := simWalk_lengths h
          cases m <;> dsimp [simStep] at hs
          · by_cases hp : 0 ≤ u
            · rw [ite_true_tc hp] at hs
              cases hd : decAt qL u.toNat with
              | none => rw [hd] at hs; cases hs
              | some ys =>
                  rw [hd] at hs; injection hs with e
                  rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                  rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                  exact ⟨hl.trans (decAt_spec hd).2.1, hr⟩
            · rw [ite_false_tc hp] at hs; cases hs
          · by_cases hp : 0 ≤ u
            · rw [ite_true_tc hp] at hs
              cases hd : decAt qL u.toNat with
              | none => rw [hd] at hs; cases hs
              | some ys =>
                  rw [hd] at hs; injection hs with e
                  rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                  rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                  exact ⟨hl.trans (decAt_spec hd).2.1, hr⟩
            · rw [ite_false_tc hp] at hs; cases hs
          · by_cases hp : 0 ≤ v
            · rw [ite_true_tc hp] at hs
              cases hd : decAt qR v.toNat with
              | none => rw [hd] at hs; cases hs
              | some ys =>
                  rw [hd] at hs; injection hs with e
                  rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                  rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                  exact ⟨hl, hr.trans (decAt_spec hd).2.1⟩
            · rw [ite_false_tc hp] at hs; cases hs
          · by_cases hp : 0 ≤ v
            · rw [ite_true_tc hp] at hs
              cases hd : decAt qR v.toNat with
              | none => rw [hd] at hs; cases hs
              | some ys =>
                  rw [hd] at hs; injection hs with e
                  rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                  rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                  exact ⟨hl, hr.trans (decAt_spec hd).2.1⟩
            · rw [ite_false_tc hp] at hs; cases hs

private theorem simWalk_suffix_preserve :
    {path : List CMove} → {u v u' v' : Int} → {qL qR qL' qR' : List Nat} →
    (sufL sufR : List Nat) →
    (∀ i, qL'.getD i 0 = 0 → i < qL.length) →
    simWalk u v qL qR path = some (u', v', qL', qR') →
    True := fun _ _ _ _ => trivial

/-- Note: extending `qL` and `qR` by untouched suffixes `sufL, sufR` when a walk never touches
    indices `≥ qL.length` / `≥ qR.length`! Wait: let's check! Could a walk in `checkTrans`
    temporarily visit index `du + 1`? NO! Look at `checkTrans`: `qL` has length `1 + wL`, and
    during `simWalk`, `decAt qL idx` ONLY succeeds for `idx < 1 + wL`! Appending `sufL` after
    `1 + wL` leaves `decAt (qL ++ sufL) idx` identical whenever `idx < qL.length`! -/
theorem decAt_append_left :
    {xs xs' : List Nat} → (suf : List Nat) → {idx : Nat} →
    decAt xs idx = some xs' →
    decAt (xs ++ suf) idx = some (xs' ++ suf)
  | [], _, _, _, h => by simp [decAt] at h
  | x :: xs, xs', suf, 0, h => by
      dsimp [decAt] at h ⊢
      by_cases hx : 0 < x
      · rw [ite_true_tc hx] at h ⊢
        injection h with h'; subst h'; rfl
      · rw [ite_false_tc hx] at h; cases h
  | x :: xs, xs', suf, i + 1, h => by
      dsimp [decAt] at h ⊢
      cases hd : decAt xs i with
      | none => rw [hd] at h; cases h
      | some ys =>
          rw [hd] at h; injection h with h'; subst h'
          rw [decAt_append_left suf hd]
          rfl

theorem simWalk_append_quotas :
    (path : List CMove) → {u v u' v' : Int} → {qL qR qL' qR' : List Nat} →
    (sufL sufR : List Nat) →
    simWalk u v qL qR path = some (u', v', qL', qR') →
    simWalk u v (qL ++ sufL) (qR ++ sufR) path = some (u', v', qL' ++ sufL, qR' ++ sufR)
  | [], _, _, _, _, _, _, _, _, _, _, h => by
      simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  | m :: ms, u, v, u', v', qL, qR, qL', qR', sufL, sufR, h => by
      dsimp [simWalk] at h ⊢
      cases m with
      | U =>
          dsimp [simStep] at h ⊢
          by_cases hu : 0 ≤ u
          · rw [ite_true_tc hu] at h ⊢
            cases hd : decAt qL u.toNat with
            | none => rw [hd] at h; cases h
            | some ys =>
                rw [hd] at h
                rw [decAt_append_left sufL hd]
                exact simWalk_append_quotas ms sufL sufR h
          · rw [ite_false_tc hu] at h; cases h
      | D =>
          dsimp [simStep] at h ⊢
          by_cases hu : 0 ≤ u
          · rw [ite_true_tc hu] at h ⊢
            cases hd : decAt qL u.toNat with
            | none => rw [hd] at h; cases h
            | some ys =>
                rw [hd] at h
                rw [decAt_append_left sufL hd]
                exact simWalk_append_quotas ms sufL sufR h
          · rw [ite_false_tc hu] at h; cases h
      | R =>
          dsimp [simStep] at h ⊢
          by_cases hv : 0 ≤ v
          · rw [ite_true_tc hv] at h ⊢
            cases hd : decAt qR v.toNat with
            | none => rw [hd] at h; cases h
            | some ys =>
                rw [hd] at h
                rw [decAt_append_left sufR hd]
                exact simWalk_append_quotas ms sufL sufR h
          · rw [ite_false_tc hv] at h; cases h
      | L =>
          dsimp [simStep] at h ⊢
          by_cases hv : 0 ≤ v
          · rw [ite_true_tc hv] at h ⊢
            cases hd : decAt qR v.toNat with
            | none => rw [hd] at h; cases h
            | some ys =>
                rw [hd] at h
                rw [decAt_append_left sufR hd]
                exact simWalk_append_quotas ms sufL sufR h
          · rw [ite_false_tc hv] at h; cases h

private theorem list_eq_rep_zeros_cons :
    {xs : List Nat} → {du c : Nat} →
    du < xs.length →
    allZeroList (xs.take du) = true →
    xs.getD du 99 = c →
    xs = List.replicate du 0 ++ (c :: xs.drop (du + 1))
  | [], _, _, hlt, _, _ => by simp at hlt
  | x :: xs, 0, c, _, _, hgd => by
      rw [getD_cons_zero_tc] at hgd; subst hgd; rfl
  | x :: xs, k + 1, c, hlt, hz, hgd => by
      simp only [List.take_succ_cons, allZeroList, Bool.and_eq_true, beq_iff_eq] at hz
      rcases hz with ⟨rfl, hz'⟩
      rw [getD_cons_succ_tc] at hgd
      have ih := list_eq_rep_zeros_cons (Nat.lt_of_succ_lt_succ hlt) hz' hgd
      simp only [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact congrArg (0 :: ·) ih

/-- **Master Transition-Step Composition Lemma**:
    If `checkTrans qm sid ((qL.take wL).map (· % 2)) ((qR.take wR).map (· % 2)) (du, dv, nsid, p1) = true`,
    then `parOkSeq` transfers automatically from `(sid, qL, qR)` to `(nsid, qL.drop du, qR.drop dv)`,
    and `SolvesState nsid (qL.drop du) (qR.drop dv)` lifts directly to `SolvesState sid qL qR`! -/
theorem step_of_checkTrans {qm sid wL wR du dv nsid : Nat} {qL qR : List Nat} {p1 : List CMove}
    (hqm : 1 ≤ qm)
    (hqL : ValidQuotas qm qL) (hqR : ValidQuotas qm qR)
    (hwL : wL ≤ qL.length) (hwR : wR ≤ qR.length)
    (hchk : checkTrans qm sid ((qL.take wL).map (· % 2)) ((qR.take wR).map (· % 2))
              (du, dv, nsid, p1) = true) :
    du ≤ wL ∧ dv ≤ wR ∧ 0 < du + dv ∧ nsid < 15 ∧
    (parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
        ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true →
      parOkSeq ((stateOfId nsid).cL :: qL.drop du) ((stateOfId nsid).cR :: qR.drop dv)
        ((stateOfId nsid).cu + 1) ((stateOfId nsid).cv + 1) = true) ∧
    (SolvesState nsid (qL.drop du) (qR.drop dv) → SolvesState sid qL qR) := by
  let st := stateOfId sid
  let nst := stateOfId nsid
  let preL := qL.take wL
  let preR := qR.take wR
  let pL := preL.map (· % 2)
  let pR := preR.map (· % 2)
  let qL0 := st.cL :: pL.map (repVal qm)
  let qR0 := st.cR :: pR.map (repVal qm)
  unfold checkTrans at hchk
  dsimp only at hchk
  cases hw : simWalk (st.cu + 1) (st.cv + 1) qL0 qR0 p1 with
  | none =>
      rw [hw] at hchk
      simp only [Bool.and_false] at hchk
      cases hchk
  | some res =>
      rcases res with ⟨u1, v1, rL1, rR1⟩
      rw [hw] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Int.ofNat_eq_natCast] at hchk
      rcases hchk with ⟨⟨⟨⟨hnsid, hdu_pL⟩, hdv_pR⟩, hpos_d⟩,
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨hzL, hzR⟩, hdropL⟩, hdropR⟩, htouchL⟩, htouchR⟩, hgdL⟩, hgdR⟩, hu1⟩, hv1⟩⟩
      have hdu_wL : du ≤ wL := by
        have : (List.map (· % 2) (List.take wL qL)).length = wL := by
          simp [Nat.min_eq_left hwL]
        omega
      have hdv_wR : dv ≤ wR := by
        have : (List.map (· % 2) (List.take wR qR)).length = wR := by
          simp [Nat.min_eq_left hwR]
        omega
      obtain ⟨hLenL, hLenR⟩ := simWalk_lengths hw
      have hqL0_len : qL0.length = 1 + wL := by
        simp [qL0, pL, preL, Nat.min_eq_left hwL]; omega
      have hqR0_len : qR0.length = 1 + wR := by
        simp [qR0, pR, preR, Nat.min_eq_left hwR]; omega
      -- Unused `halfL/halfR` block omitted; `h_novisit` below handles `halfL_w` directly!
      -- Compute `zipAdd2 qL0 halfL` and append `qL.drop wL`? Even simpler:
      -- `qL.take du` has length `du`, while indices `du .. wL - 1` stay untouched (`rL1.drop (du + 1) = qL0.drop (du + 1)`),
      -- OR we pass `halfL_full` on ALL `wL` entries? WAIT: if index `du + 1` was NEVER touched, `halfL_full` wouldn't zero it,
      -- which is STILL FINE because `zipAdd2 (qL0.drop (du + 1)) (halfL_full.drop (du + 1)) = (qL.take wL).drop du`!!
      -- WAIT: look! With `halfL` of length `1 + du`:
      -- `zipAdd2 qL0 halfL = st.cL :: (qL.take du ++ ((preL.drop du).map (· % 2)).map (repVal qm))`!
      -- Wait: what if `p1` NEVER touches `du + 1 .. wL`? Could `p1` touch `du + 1` by `+0`? No, `simStep` ALWAYS decrements by 1!
      -- Since `rL1.drop (du + 1) = qL0.drop (du + 1)` and `decAt` never increases any entry, `p1` NEVER even visited `u ≥ du + 1`!
      -- Even simpler: pass `halfL_w := 0 :: preL.map (fun x => (x - repVal qm (x % 2)) / 2)`!
      -- Let's check what `hL'_w` is when `p1` never visits `u ≥ du + 1`:
      -- Every step of `simWalk` with `rL1.drop (du + 1) = qL0.drop (du + 1)` NEVER executes `.U`/`.D` at `u ≥ du + 1`!
      -- So `hL'_w.drop (du + 1) = halfL_w.drop (du + 1)`!
      --Let's prove that 8-line lemma `no_visit_ge_of_drop_eq` right inline!
      have h_novisit :
          ∀ {p : List CMove} {ua va ub vb : Int} {la ra lb rb : List Nat} (kL kR : Nat),
            simWalk ua va la ra p = some (ub, vb, lb, rb) →
            lb.drop kL = la.drop kL →
            rb.drop kR = ra.drop kR →
            ∀ (hl : List Nat) (hr : List Nat),
              ∃ hl' hr',
                simWalk ua va (zipAdd2 la hl) (zipAdd2 ra hr) (expandWiggles ua va hl hr p) =
                  some (ub, vb, zipAdd2 lb hl', zipAdd2 rb hr') ∧
                (∀ i < kL, (hl.getD i 0 = 0 ∨ lb.getD i 0 < la.getD i 0) → hl'.getD i 0 = 0) ∧
                (∀ j < kR, (hr.getD j 0 = 0 ∨ rb.getD j 0 < ra.getD j 0) → hr'.getD j 0 = 0) ∧
                hl'.drop kL = hl.drop kL ∧
                hr'.drop kR = hr.drop kR := by
        intro p
        induction p with
        | nil =>
            intro ua va ub vb la ra lb rb kL kR hs _ _ hl hr
            simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨hl, hr, rfl, ?_, ?_, rfl, rfl⟩
            · intro i _ hi; rcases hi with h0 | hlt; exact h0; omega
            · intro j _ hj; rcases hj with h0 | hlt; exact h0; omega
        | cons m0 ms0 ih =>
            intro ua va ub vb la ra lb rb kL kR hs hdrL hdrR hl hr
            have sum_drop_le : ∀ {p' : List CMove} {x1 y1 x2 y2 : Int} {a1 b1 a2 b2 : List Nat} (k : Nat),
                simWalk x1 y1 a1 b1 p' = some (x2, y2, a2, b2) →
                (a2.drop k).sum ≤ (a1.drop k).sum ∧ (b2.drop k).sum ≤ (b1.drop k).sum := by
              intro p'
              induction p' with
              | nil =>
                  intro _ _ _ _ _ _ _ _ _ h0
                  simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at h0
                  rcases h0 with ⟨_, _, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
              | cons m1 ms1 ih1 =>
                  intro x1 y1 x2 y2 a1 b1 a2 b2 k h0
                  dsimp [simWalk] at h0
                  cases hst1 : simStep x1 y1 a1 b1 m1 with
                  | none => rw [hst1] at h0; cases h0
                  | some s1 =>
                      rcases s1 with ⟨xm, ym, am, bm⟩
                      rw [hst1] at h0
                      obtain ⟨sL, sR⟩ := ih1 k h0
                      have dec_drop_le : ∀ (xs ys : List Nat) (idx k0 : Nat),
                          decAt xs idx = some ys →
                          (ys.drop k0).sum ≤ (xs.drop k0).sum := by
                        intro xs
                        induction xs with
                        | nil => intro _ _ _ hd; simp [decAt] at hd
                        | cons x0 xs0 ihx =>
                            intro ys idx k0 hd
                            cases idx with
                            | zero =>
                                dsimp [decAt] at hd
                                by_cases hx0 : 0 < x0
                                · rw [ite_true_tc hx0] at hd; injection hd with hy; subst hy
                                  cases k0 <;> simp <;> omega
                                · rw [ite_false_tc hx0] at hd; cases hd
                            | succ i0 =>
                                dsimp [decAt] at hd
                                cases hd0 : decAt xs0 i0 with
                                | none => rw [hd0] at hd; cases hd
                                | some ys0 =>
                                    rw [hd0] at hd; injection hd with hy; subst hy
                                    cases k0 with
                                    | zero =>
                                        have hsum0 := (decAt_spec hd0).2.2.2.2.2.2.1
                                        simp; omega
                                    | succ k1 =>
                                        simpa using ihx ys0 i0 k1 hd0
                      cases m1 <;> dsimp [simStep] at hst1
                      · by_cases hx : 0 ≤ x1
                        · rw [ite_true_tc hx] at hst1
                          cases hd : decAt a1 x1.toNat with
                          | none => rw [hd] at hst1; cases hst1
                          | some ay =>
                              rw [hd] at hst1; injection hst1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨Nat.le_trans sL (dec_drop_le a1 ay x1.toNat k hd), sR⟩
                        · rw [ite_false_tc hx] at hst1; cases hst1
                      · by_cases hx : 0 ≤ x1
                        · rw [ite_true_tc hx] at hst1
                          cases hd : decAt a1 x1.toNat with
                          | none => rw [hd] at hst1; cases hst1
                          | some ay =>
                              rw [hd] at hst1; injection hst1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨Nat.le_trans sL (dec_drop_le a1 ay x1.toNat k hd), sR⟩
                        · rw [ite_false_tc hx] at hst1; cases hst1
                      · by_cases hy : 0 ≤ y1
                        · rw [ite_true_tc hy] at hst1
                          cases hd : decAt b1 y1.toNat with
                          | none => rw [hd] at hst1; cases hst1
                          | some by_ =>
                              rw [hd] at hst1; injection hst1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨sL, Nat.le_trans sR (dec_drop_le b1 by_ y1.toNat k hd)⟩
                        · rw [ite_false_tc hy] at hst1; cases hst1
                      · by_cases hy : 0 ≤ y1
                        · rw [ite_true_tc hy] at hst1
                          cases hd : decAt b1 y1.toNat with
                          | none => rw [hd] at hst1; cases hst1
                          | some by_ =>
                              rw [hd] at hst1; injection hst1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨sL, Nat.le_trans sR (dec_drop_le b1 by_ y1.toNat k hd)⟩
                        · rw [ite_false_tc hy] at hst1; cases hst1
            have dec_lt_of_drop_sum : ∀ {xs ys : List Nat} {idx k : Nat},
                decAt xs idx = some ys → (xs.drop k).sum ≤ (ys.drop k).sum →
                idx < k ∧ ys.drop k = xs.drop k := by
              intro xs
              induction xs with
              | nil => intro _ _ _ hd _; simp [decAt] at hd
              | cons x0 xs0 ihx =>
                  intro ys idx k hd hle
                  cases idx with
                  | zero =>
                      dsimp [decAt] at hd
                      by_cases hx0 : 0 < x0
                      · rw [ite_true_tc hx0] at hd; injection hd with hy; subst hy
                        cases k with
                        | zero => simp at hle; omega
                        | succ k0 => exact ⟨Nat.zero_lt_succ _, rfl⟩
                      · rw [ite_false_tc hx0] at hd; cases hd
                  | succ i0 =>
                      dsimp [decAt] at hd
                      cases hd0 : decAt xs0 i0 with
                      | none => rw [hd0] at hd; cases hd
                      | some ys0 =>
                          rw [hd0] at hd; injection hd with hy; subst hy
                          cases k with
                          | zero =>
                              have := (decAt_spec hd0).2.2.2.2.2.2.1
                              simp at hle; omega
                          | succ k0 =>
                              obtain ⟨h1, h2⟩ := ihx (k := k0) hd0 (by simpa using hle)
                              exact ⟨Nat.succ_lt_succ h1, h2⟩
            have zeroAt_drop : ∀ (xs : List Nat) (idx k : Nat),
                idx < k → (zeroAt xs idx).drop k = xs.drop k := by
              intro xs
              induction xs with
              | nil => intro _ _ _; rfl
              | cons x0 xs0 ihx =>
                  intro idx k hlt_ik
                  cases k with
                  | zero => omega
                  | succ k0 =>
                      cases idx with
                      | zero => rfl
                      | succ i0 => exact ihx i0 k0 (Nat.lt_of_succ_lt_succ hlt_ik)
            dsimp [simWalk] at hs
            cases m0 with
            | U =>
                dsimp [simStep] at hs
                by_cases hu : 0 ≤ ua
                · rw [ite_true_tc hu] at hs
                  cases hd : decAt la ua.toNat with
                  | none => rw [hd] at hs; cases hs
                  | some la1 =>
                      rw [hd] at hs
                      have hsum_le := (sum_drop_le kL hs).1
                      rw [hdrL] at hsum_le
                      obtain ⟨hua_lt, hdr1⟩ := dec_lt_of_drop_sum hd hsum_le
                      obtain ⟨hltL, _, _, _, hgd_ne, _, _, _⟩ := decAt_spec hd
                      let hl1 := zeroAt hl ua.toNat
                      have hz1 : hl1.getD ua.toNat 0 = 0 := by dsimp [hl1]; rw [zeroAt_getD]; simp
                      obtain ⟨hl', hr', hw_ms, hzL', hzR', hdr_hl', hdr_hr'⟩ :=
                        ih kL kR hs (hdrL.trans hdr1.symm) hdrR hl1 hr
                      refine ⟨hl', hr', ?_, ?_, hzR', hdr_hl'.trans (zeroAt_drop hl ua.toNat kL hua_lt), hdr_hr'⟩
                      · dsimp [expandWiggles]
                        rw [ite_true_tc hu, ite_true_tc hu, simWalk_append,
                            simWalk_repPair_UD _ hl hu hltL rfl]
                        dsimp [simWalk, simStep]
                        rw [ite_true_tc hu, decAt_zipAdd2_zero hl1 hz1 hd]
                        exact hw_ms
                      · intro i hi hcond
                        apply hzL' i hi
                        by_cases hiu : i = ua.toNat
                        · subst hiu; exact Or.inl hz1
                        · rw [show hl1.getD i 0 = hl.getD i 0 by dsimp [hl1]; rw [zeroAt_getD]; simp [hiu],
                              hgd_ne i hiu]
                          exact hcond
                · rw [ite_false_tc hu] at hs; cases hs
            | D =>
                dsimp [simStep] at hs
                by_cases hu : 0 ≤ ua
                · rw [ite_true_tc hu] at hs
                  cases hd : decAt la ua.toNat with
                  | none => rw [hd] at hs; cases hs
                  | some la1 =>
                      rw [hd] at hs
                      have hsum_le := (sum_drop_le kL hs).1
                      rw [hdrL] at hsum_le
                      obtain ⟨hua_lt, hdr1⟩ := dec_lt_of_drop_sum hd hsum_le
                      obtain ⟨hltL, _, _, _, hgd_ne, _, _, _⟩ := decAt_spec hd
                      let hl1 := zeroAt hl ua.toNat
                      have hz1 : hl1.getD ua.toNat 0 = 0 := by dsimp [hl1]; rw [zeroAt_getD]; simp
                      obtain ⟨hl', hr', hw_ms, hzL', hzR', hdr_hl', hdr_hr'⟩ :=
                        ih kL kR hs (hdrL.trans hdr1.symm) hdrR hl1 hr
                      refine ⟨hl', hr', ?_, ?_, hzR', hdr_hl'.trans (zeroAt_drop hl ua.toNat kL hua_lt), hdr_hr'⟩
                      · dsimp [expandWiggles]
                        rw [ite_true_tc hu, ite_true_tc hu, simWalk_append,
                            simWalk_repPair_UD _ hl hu hltL rfl]
                        dsimp [simWalk, simStep]
                        rw [ite_true_tc hu, decAt_zipAdd2_zero hl1 hz1 hd]
                        exact hw_ms
                      · intro i hi hcond
                        apply hzL' i hi
                        by_cases hiu : i = ua.toNat
                        · subst hiu; exact Or.inl hz1
                        · rw [show hl1.getD i 0 = hl.getD i 0 by dsimp [hl1]; rw [zeroAt_getD]; simp [hiu],
                              hgd_ne i hiu]
                          exact hcond
                · rw [ite_false_tc hu] at hs; cases hs
            | R =>
                dsimp [simStep] at hs
                by_cases hv : 0 ≤ va
                · rw [ite_true_tc hv] at hs
                  cases hd : decAt ra va.toNat with
                  | none => rw [hd] at hs; cases hs
                  | some ra1 =>
                      rw [hd] at hs
                      have hsum_le := (sum_drop_le kR hs).2
                      rw [hdrR] at hsum_le
                      obtain ⟨hva_lt, hdr1⟩ := dec_lt_of_drop_sum hd hsum_le
                      obtain ⟨hltR, _, _, _, hgd_ne, _, _, _⟩ := decAt_spec hd
                      let hr1 := zeroAt hr va.toNat
                      have hz1 : hr1.getD va.toNat 0 = 0 := by dsimp [hr1]; rw [zeroAt_getD]; simp
                      obtain ⟨hl', hr', hw_ms, hzL', hzR', hdr_hl', hdr_hr'⟩ :=
                        ih kL kR hs hdrL (hdrR.trans hdr1.symm) hl hr1
                      refine ⟨hl', hr', ?_, hzL', ?_, hdr_hl', hdr_hr'.trans (zeroAt_drop hr va.toNat kR hva_lt)⟩
                      · dsimp [expandWiggles]
                        rw [ite_true_tc hv, ite_true_tc hv, simWalk_append,
                            simWalk_repPair_RL _ hr hv hltR rfl]
                        dsimp [simWalk, simStep]
                        rw [ite_true_tc hv, decAt_zipAdd2_zero hr1 hz1 hd]
                        exact hw_ms
                      · intro j hj hcond
                        apply hzR' j hj
                        by_cases hjv : j = va.toNat
                        · subst hjv; exact Or.inl hz1
                        · rw [show hr1.getD j 0 = hr.getD j 0 by dsimp [hr1]; rw [zeroAt_getD]; simp [hjv],
                              hgd_ne j hjv]
                          exact hcond
                · rw [ite_false_tc hv] at hs; cases hs
            | L =>
                dsimp [simStep] at hs
                by_cases hv : 0 ≤ va
                · rw [ite_true_tc hv] at hs
                  cases hd : decAt ra va.toNat with
                  | none => rw [hd] at hs; cases hs
                  | some ra1 =>
                      rw [hd] at hs
                      have hsum_le := (sum_drop_le kR hs).2
                      rw [hdrR] at hsum_le
                      obtain ⟨hva_lt, hdr1⟩ := dec_lt_of_drop_sum hd hsum_le
                      obtain ⟨hltR, _, _, _, hgd_ne, _, _, _⟩ := decAt_spec hd
                      let hr1 := zeroAt hr va.toNat
                      have hz1 : hr1.getD va.toNat 0 = 0 := by dsimp [hr1]; rw [zeroAt_getD]; simp
                      obtain ⟨hl', hr', hw_ms, hzL', hzR', hdr_hl', hdr_hr'⟩ :=
                        ih kL kR hs hdrL (hdrR.trans hdr1.symm) hl hr1
                      refine ⟨hl', hr', ?_, hzL', ?_, hdr_hl', hdr_hr'.trans (zeroAt_drop hr va.toNat kR hva_lt)⟩
                      · dsimp [expandWiggles]
                        rw [ite_true_tc hv, ite_true_tc hv, simWalk_append,
                            simWalk_repPair_RL _ hr hv hltR rfl]
                        dsimp [simWalk, simStep]
                        rw [ite_true_tc hv, decAt_zipAdd2_zero hr1 hz1 hd]
                        exact hw_ms
                      · intro j hj hcond
                        apply hzR' j hj
                        by_cases hjv : j = va.toNat
                        · subst hjv; exact Or.inl hz1
                        · rw [show hr1.getD j 0 = hr.getD j 0 by dsimp [hr1]; rw [zeroAt_getD]; simp [hjv],
                              hgd_ne j hjv]
                          exact hcond
                · rw [ite_false_tc hv] at hs; cases hs
      let halfL_w := 0 :: preL.map (fun x => (x - repVal qm (x % 2)) / 2)
      let halfR_w := 0 :: preR.map (fun y => (y - repVal qm (y % 2)) / 2)
      obtain ⟨hl', hr', hw_pre, hz_hl', hz_hr', hdr_hl', hdr_hr'⟩ :=
        h_novisit (du + 1) (dv + 1) hw hdropL hdropR halfL_w halfR_w
      have hpreL_q : ValidQuotas qm preL :=
        fun x hx => hqL x (List.mem_of_mem_take hx)
      have hpreR_q : ValidQuotas qm preR :=
        fun y hy => hqR y (List.mem_of_mem_take hy)
      have hzipL_in : zipAdd2 qL0 halfL_w = st.cL :: preL := by
        dsimp [qL0, halfL_w, pL, zipAdd2]
        rw [zipAdd2_repVal qm hqm preL hpreL_q]
      have hzipR_in : zipAdd2 qR0 halfR_w = st.cR :: preR := by
        dsimp [qR0, halfR_w, pR, zipAdd2]
        rw [zipAdd2_repVal qm hqm preR hpreR_q]
      have hhl'_pre_zero : ∀ i < du + 1, hl'.getD i 0 = 0 := by
        intro i hi
        apply hz_hl' i hi
        cases i with
        | zero => exact Or.inl rfl
        | succ i' =>
            right
            have hi' : i' < du := Nat.lt_of_succ_lt_succ hi
            have ht := strictlyTouched_getD _ _ du i' htouchL hi'
            have eq1 : (rL1.drop 1).getD i' 0 = rL1.getD (i' + 1) 0 := by
              cases rL1 <;> rfl
            rw [← eq1]; exact ht
      have hhr'_pre_zero : ∀ j < dv + 1, hr'.getD j 0 = 0 := by
        intro j hj
        apply hz_hr' j hj
        cases j with
        | zero => exact Or.inl rfl
        | succ j' =>
            right
            have hj' : j' < dv := Nat.lt_of_succ_lt_succ hj
            have ht := strictlyTouched_getD _ _ dv j' htouchR hj'
            have eq1 : (rR1.drop 1).getD j' 0 = rR1.getD (j' + 1) 0 := by
              cases rR1 <;> rfl
            rw [← eq1]; exact ht
      have zipAdd2_split : ∀ (a h : List Nat) (k : Nat),
          k ≤ a.length →
          (∀ i < k, h.getD i 0 = 0) →
          zipAdd2 a h = a.take k ++ zipAdd2 (a.drop k) (h.drop k) := by
        intro a
        induction a with
        | nil =>
            intro h k hk _
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; rfl
        | cons x xs iha =>
            intro h k hk hz0
            cases k with
            | zero => simp
            | succ k0 =>
                cases h with
                | nil =>
                    simp only [zipAdd2, List.take_succ_cons, List.drop_succ_cons,
                      List.drop_nil, List.cons_append, zipAdd2_nil_tc, List.take_append_drop]
                | cons y ys =>
                    have hy0 : y = 0 := hz0 0 (Nat.zero_lt_succ _)
                    subst hy0
                    simp only [zipAdd2, Nat.mul_zero, Nat.add_zero, List.take_succ_cons,
                      List.drop_succ_cons, List.cons_append]
                    congr 1
                    exact iha ys k0 (Nat.le_of_succ_le_succ hk)
                      (fun i hi => hz0 (i + 1) (Nat.succ_lt_succ hi))
      have hrL1_split := list_eq_rep_zeros_cons (by rw [hLenL, hqL0_len]; omega) hzL hgdL
      have hrR1_split := list_eq_rep_zeros_cons (by rw [hLenR, hqR0_len]; omega) hzR hgdR
      have houtL_eq : zipAdd2 rL1 hl' = List.replicate du 0 ++ (nst.cL :: preL.drop du) := by
        rw [zipAdd2_split rL1 hl' (du + 1) (by rw [hLenL, hqL0_len]; omega) hhl'_pre_zero]
        have htk : rL1.take (du + 1) = List.replicate du 0 ++ [nst.cL] := by
          conv => lhs; rw [hrL1_split]
          have h1 : du + 1 = (List.replicate du 0).length + 1 := by simp
          rw [h1, take_append_add_tc]
          rfl
        rw [htk, hdropL, hdr_hl']
        have hdr_qL0 : qL0.drop (du + 1) = ((preL.drop du).map (· % 2)).map (repVal qm) := by
          dsimp [qL0, pL]
          change ((preL.map (· % 2)).map (repVal qm)).drop du = _
          rw [drop_map_tc, drop_map_tc]
        have hdr_hlw : halfL_w.drop (du + 1) = (preL.drop du).map (fun x => (x - repVal qm (x % 2)) / 2) := by
          dsimp [halfL_w]
          exact drop_map_tc _ preL du
        rw [hdr_qL0, hdr_hlw, zipAdd2_repVal qm hqm (preL.drop du)
          (fun x hx => hpreL_q x (List.mem_of_mem_drop hx))]
        simp [List.append_assoc]
      have houtR_eq : zipAdd2 rR1 hr' = List.replicate dv 0 ++ (nst.cR :: preR.drop dv) := by
        rw [zipAdd2_split rR1 hr' (dv + 1) (by rw [hLenR, hqR0_len]; omega) hhr'_pre_zero]
        have htk : rR1.take (dv + 1) = List.replicate dv 0 ++ [nst.cR] := by
          conv => lhs; rw [hrR1_split]
          have h1 : dv + 1 = (List.replicate dv 0).length + 1 := by simp
          rw [h1, take_append_add_tc]
          rfl
        rw [htk, hdropR, hdr_hr']
        have hdr_qR0 : qR0.drop (dv + 1) = ((preR.drop dv).map (· % 2)).map (repVal qm) := by
          dsimp [qR0, pR]
          change ((preR.map (· % 2)).map (repVal qm)).drop dv = _
          rw [drop_map_tc, drop_map_tc]
        have hdr_hrw : halfR_w.drop (dv + 1) = (preR.drop dv).map (fun y => (y - repVal qm (y % 2)) / 2) := by
          dsimp [halfR_w]
          exact drop_map_tc _ preR dv
        rw [hdr_qR0, hdr_hrw, zipAdd2_repVal qm hqm (preR.drop dv)
          (fun y hy => hpreR_q y (List.mem_of_mem_drop hy))]
        simp [List.append_assoc]
      rw [hzipL_in, hzipR_in, houtL_eq, houtR_eq] at hw_pre
      -- Now append `qL.drop wL` and `qR.drop wR`!
      have hw_full := simWalk_append_quotas (expandWiggles (st.cu + 1) (st.cv + 1) halfL_w halfR_w p1)
        (qL.drop wL) (qR.drop wR) hw_pre
      have hinL : (st.cL :: preL) ++ qL.drop wL = st.cL :: qL := by
        dsimp [preL]; simp [List.take_append_drop]
      have hinR : (st.cR :: preR) ++ qR.drop wR = st.cR :: qR := by
        dsimp [preR]; simp [List.take_append_drop]
      have hdrop_split : ∀ (xs : List Nat) (a b : Nat), a ≤ b → xs.take b = xs.take a ++ (xs.take b).drop a := by
        intro xs a b hab
        have h1 := List.take_append_drop a (xs.take b)
        rw [List.take_take, Nat.min_eq_left hab] at h1
        exact h1.symm
      have hcombL : preL.drop du ++ qL.drop wL = qL.drop du := by
        dsimp [preL]
        have h1 := List.take_append_drop wL qL
        rw [hdrop_split qL du wL hdu_wL, List.append_assoc] at h1
        have hlen_du : (qL.take du).length = du := by simp [Nat.min_eq_left (Nat.le_trans hdu_wL hwL)]
        have hdr1 := drop_append_len_tc (qL.take du) ((qL.take wL).drop du ++ qL.drop wL)
        rw [hlen_du, h1] at hdr1
        exact hdr1.symm
      have hcombR : preR.drop dv ++ qR.drop wR = qR.drop dv := by
        dsimp [preR]
        have h1 := List.take_append_drop wR qR
        rw [hdrop_split qR dv wR hdv_wR, List.append_assoc] at h1
        have hlen_dv : (qR.take dv).length = dv := by simp [Nat.min_eq_left (Nat.le_trans hdv_wR hwR)]
        have hdr1 := drop_append_len_tc (qR.take dv) ((qR.take wR).drop dv ++ qR.drop wR)
        rw [hlen_dv, h1] at hdr1
        exact hdr1.symm
      have houtL_full : (List.replicate du 0 ++ (nst.cL :: preL.drop du)) ++ qL.drop wL =
          List.replicate du 0 ++ (nst.cL :: qL.drop du) := by
        simp only [List.append_assoc, List.cons_append, hcombL]
      have houtR_full : (List.replicate dv 0 ++ (nst.cR :: preR.drop dv)) ++ qR.drop wR =
          List.replicate dv 0 ++ (nst.cR :: qR.drop dv) := by
        simp only [List.append_assoc, List.cons_append, hcombR]
      rw [hinL, hinR, houtL_full, houtR_full] at hw_full
      refine ⟨hdu_wL, hdv_wR, hpos_d, hnsid, ?_, ?_⟩
      · intro hpar
        have hpar1 := simWalk_parOk hw_full
        rw [hpar] at hpar1
        have hz_repL : allZeroList ((List.replicate du 0 ++ (nst.cL :: qL.drop du)).take du) = true := by
          have htk := take_append_add_tc (List.replicate du 0) (nst.cL :: qL.drop du) 0
          simp only [List.length_replicate, Nat.add_zero, List.take_zero, List.append_nil] at htk
          rw [htk]
          exact allZeroList_iff.mpr (fun x hx => (List.mem_replicate.mp hx).2)
        have hz_repR : allZeroList ((List.replicate dv 0 ++ (nst.cR :: qR.drop dv)).take dv) = true := by
          have htk := take_append_add_tc (List.replicate dv 0) (nst.cR :: qR.drop dv) 0
          simp only [List.length_replicate, Nat.add_zero, List.take_zero, List.append_nil] at htk
          rw [htk]
          exact allZeroList_iff.mpr (fun x hx => (List.mem_replicate.mp hx).2)
        have hpar2 := parOkSeq_drop_zeros (du := du) (dv := dv) (u := u1) (v := v1) hz_repL hz_repR
        have hdrL_z : (List.replicate du 0 ++ (nst.cL :: qL.drop du)).drop du = nst.cL :: qL.drop du := by
          have hdr := drop_append_len_tc (List.replicate du 0) (nst.cL :: qL.drop du)
          rw [List.length_replicate] at hdr
          exact hdr
        have hdrR_z : (List.replicate dv 0 ++ (nst.cR :: qR.drop dv)).drop dv = nst.cR :: qR.drop dv := by
          have hdr := drop_append_len_tc (List.replicate dv 0) (nst.cR :: qR.drop dv)
          rw [List.length_replicate] at hdr
          exact hdr
        have hu_sub : u1 - (du : Int) = nst.cu + 1 := by dsimp [nst]; omega
        have hv_sub : v1 - (dv : Int) = nst.cv + 1 := by dsimp [nst]; omega
        rw [hdrL_z, hdrR_z, hu_sub, hv_sub] at hpar2
        exact hpar2.trans hpar1
      · rintro ⟨uf, vf, zL, zR, p2, hw2, hzzL, hzzR⟩
        let p1_exp := expandWiggles (st.cu + 1) (st.cv + 1) halfL_w halfR_w p1
        refine ⟨uf + (du : Int), vf + (dv : Int),
                List.replicate du 0 ++ zL, List.replicate dv 0 ++ zR,
                p1_exp ++ p2, ?_, ?_, ?_⟩
        · rw [simWalk_append, hw_full]
          dsimp only
          have hu_add : u1 = (nst.cu + 1) + (du : Int) := by dsimp [nst]; omega
          have hv_add : v1 = (nst.cv + 1) + (dv : Int) := by dsimp [nst]; omega
          rw [hu_add, hv_add, simWalk_prepend_zeros du dv p2, hw2]
        · apply allZeroList_iff.mpr
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact (List.mem_replicate.mp h1).2
          · exact allZeroList_iff.mp hzzL x h2
        · apply allZeroList_iff.mpr
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact (List.mem_replicate.mp h1).2
          · exact allZeroList_iff.mp hzzR x h2

/-! ### Helper to Extract Lookup Validity from `List.all` Theorems -/

private theorem extract_endShape {qm sid wL wR : Nat} {qL qR : List Nat}
    {skipFn : List Nat → List Nat → Bool}
    (hwL : qL.length = wL) (hwR : qR.length = wR)
    (hchk : checkEndShape qm sid wL wR skipFn = true)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true)
    (hnskip : skipFn (qL.map (· % 2)) (qR.map (· % 2)) = false) :
    checkEnd qm sid (qL.map (· % 2)) (qR.map (· % 2))
      (if qm == 3 then lookupEnd3 sid (qL.map (· % 2)) (qR.map (· % 2))
       else lookupEnd2 sid (qL.map (· % 2)) (qR.map (· % 2))) = true := by
  subst hwL; subst hwR
  let pL := qL.map (· % 2)
  let pR := qR.map (· % 2)
  have hpL_bits : ∀ b ∈ pL, b < 2 := by
    intro b hb; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega
  have hpR_bits : ∀ b ∈ pR, b < 2 := by
    intro b hb; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega
  obtain ⟨hbitsL, hltL⟩ := bitsOfMask_maskOfBits pL hpL_bits
  obtain ⟨hbitsR, hltR⟩ := bitsOfMask_maskOfBits pR hpR_bits
  have hlenL : pL.length = qL.length := List.length_map _
  have hlenR : pR.length = qR.length := List.length_map _
  rw [hlenL] at hbitsL hltL
  rw [hlenR] at hbitsR hltR
  unfold checkEndShape at hchk
  have h1 := (List.all_eq_true.mp hchk) (maskOfBits pL) (List.mem_range.mpr hltL)
  have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
  dsimp only at h2
  rw [hbitsL, hbitsR] at h2
  have hpar_rep :
      parOkSeq ((stateOfId sid).cL :: pL.map (repVal qm))
               ((stateOfId sid).cR :: pR.map (repVal qm))
               ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true := by
    have hc : parOkSeq ((stateOfId sid).cL :: pL.map (repVal qm))
                       ((stateOfId sid).cR :: pR.map (repVal qm))
                       ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) =
              parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
                       ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) := by
      apply parOkSeq_congr_mod2
      · simp only [List.map_cons, List.cons.injEq, true_and]; exact map_repVal_mod2 qm qL
      · simp only [List.map_cons, List.cons.injEq, true_and]; exact map_repVal_mod2 qm qR
    rw [hc]; exact hpar
  rw [hpar_rep, hnskip] at h2
  simpa using h2

/-! ### Complete Inductive Soundness for `q_min = 3` -/

theorem q3_layer0_sound (n : Nat) {sid : Nat} {qL qR : List Nat}
    (hsid : sid < 14)
    (hn1 : 1 ≤ n) (hlenL : qL.length = n) (hlenR : qR.length = n)
    (hqL : ValidQuotas 3 qL) (hqR : ValidQuotas 3 qR)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true) :
    SolvesState sid qL qR := by
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    have hc := (List.all_eq_true.mp q3_end11_valid) sid (List.mem_range.mpr hsid)
    have hend := extract_endShape hlenL hlenR hc hpar rfl
    exact solvesState_of_checkEnd (qm := 3) (by omega) hqL hqR (by simpa using hend)
  · by_cases hn_eq2 : n = 2
    · subst hn_eq2
      have hc := (List.all_eq_true.mp q3_end22_valid) sid (List.mem_range.mpr hsid)
      have hend := extract_endShape hlenL hlenR hc hpar rfl
      exact solvesState_of_checkEnd (qm := 3) (by omega) hqL hqR (by simpa using hend)
    · have hn3 : 3 ≤ n := by omega
      have heq_sid : checkEq3Sid sid = true :=
        (List.all_eq_true.mp q3_eq_valid) sid (List.mem_range.mpr hsid)
      let pL := (qL.take 2).map (· % 2)
      let pR := (qR.take 2).map (· % 2)
      have hpL_len : pL.length = 2 := by simp [pL, hlenL]; omega
      have hpR_len : pR.length = 2 := by simp [pR, hlenR]; omega
      obtain ⟨hbL, hltL⟩ := bitsOfMask_maskOfBits pL (fun b hb => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega)
      obtain ⟨hbR, hltR⟩ := bitsOfMask_maskOfBits pR (fun b hb => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega)
      rw [hpL_len] at hbL hltL
      rw [hpR_len] at hbR hltR
      unfold checkEq3Sid at heq_sid
      have h1 := (List.all_eq_true.mp heq_sid) (maskOfBits pL) (List.mem_range.mpr hltL)
      have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
      dsimp only at h2
      rw [hbL, hbR] at h2
      rcases htr : lookupEq3 sid pL pR with ⟨du, dv, nsid, path1⟩
      rw [htr] at h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, isS0Id, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨⟨hdu_dv, hdu12⟩, hnsid⟩, hchk⟩
      obtain ⟨_, _, _, _, hpar_next, hlift⟩ :=
        step_of_checkTrans (qm := 3) (by omega) hqL hqR
          (by omega) (by omega) hchk
      apply hlift
      have hdu_pos : 1 ≤ du ∧ du ≤ 2 := by rcases hdu12 with rfl | rfl <;> omega
      exact q3_layer0_sound (n - du) hnsid (by omega)
        (by simp [hlenL]) (by simp [hlenR, ← hdu_dv])
        (fun x hx => hqL x (List.mem_of_mem_drop hx))
        (fun y hy => hqR y (List.mem_of_mem_drop hy))
        (hpar_next hpar)
termination_by n

theorem q3_layer1_sound {sid : Nat} {qL qR : List Nat}
    (hsid : sid < 15)
    (hn2 : 2 ≤ qL.length) (hlenR : qR.length = qL.length + 1)
    (hqL : ValidQuotas 3 qL) (hqR : ValidQuotas 3 qR)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true) :
    SolvesState sid qL qR := by
  have hsh1_all : checkSh1_3Sid sid = true ∧ checkEndShape 3 sid 2 3 (fun _ _ => false) = true := by
    by_cases h8 : sid < 8
    · exact ⟨(List.all_eq_true.mp q3_sh1_valid_a) sid (List.mem_range.mpr h8),
             (List.all_eq_true.mp q3_end23_valid_a) sid (List.mem_range.mpr h8)⟩
    · have hmem : sid ∈ (List.range 7).map (· + 8) := by
        refine List.mem_map.mpr ⟨sid - 8, List.mem_range.mpr (by omega), by omega⟩
      exact ⟨(List.all_eq_true.mp q3_sh1_valid_b) sid hmem,
             (List.all_eq_true.mp q3_end23_valid_b) sid hmem⟩
  by_cases hn_eq2 : qL.length = 2
  · have hlenR2 : qR.length = 3 := by omega
    have hend := extract_endShape hn_eq2 hlenR2 hsh1_all.2 hpar rfl
    exact solvesState_of_checkEnd (qm := 3) (by omega) hqL hqR (by simpa using hend)
  · have hn3 : 3 ≤ qL.length := by omega
    let pL := (qL.take 2).map (· % 2)
    let pR := (qR.take 3).map (· % 2)
    have hpL_len : pL.length = 2 := by simp [pL]; omega
    have hpR_len : pR.length = 3 := by simp [pR]; omega
    obtain ⟨hbL, hltL⟩ := bitsOfMask_maskOfBits pL (fun b hb => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega)
    obtain ⟨hbR, hltR⟩ := bitsOfMask_maskOfBits pR (fun b hb => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega)
    rw [hpL_len] at hbL hltL; rw [hpR_len] at hbR hltR
    have hsh := hsh1_all.1
    unfold checkSh1_3Sid at hsh
    have h1 := (List.all_eq_true.mp hsh) (maskOfBits pL) (List.mem_range.mpr hltL)
    have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
    dsimp only at h2
    rw [hbL, hbR] at h2
    rcases htr : lookupSh1_3 sid pL pR with ⟨du, dv, nsid, path1⟩
    rw [htr] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, isS0Id, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨⟨hdv, hdu2⟩, hnsid⟩, hchk⟩
    obtain ⟨_, _, _, _, hpar_next, hlift⟩ :=
      step_of_checkTrans (qm := 3) (by omega) hqL hqR (by omega) (by omega) hchk
    apply hlift
    exact q3_layer0_sound (qL.length - du) hnsid (by omega)
      (by simp) (by simp [hlenR, hdv])
      (fun x hx => hqL x (List.mem_of_mem_drop hx))
      (fun y hy => hqR y (List.mem_of_mem_drop hy))
      (hpar_next hpar)

theorem q3_layer2_sound {sid : Nat} {qL qR : List Nat}
    (hsid : sid ∈ q3Sh2EntryIds)
    (hn2 : 2 ≤ qL.length) (hlenR : qR.length = qL.length + 2)
    (hqL : ValidQuotas 3 qL) (hqR : ValidQuotas 3 qR)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true) :
    SolvesState sid qL qR := by
  by_cases hn_eq2 : qL.length = 2
  · have hlenR4 : qR.length = 4 := by omega
    have hc := (List.all_eq_true.mp q3_end24_valid) sid hsid
    have hend := extract_endShape hn_eq2 hlenR4 hc hpar rfl
    exact solvesState_of_checkEnd (qm := 3) (by omega) hqL hqR (by simpa using hend)
  · have hn3 : 3 ≤ qL.length := by omega
    let pL := (qL.take 2).map (· % 2)
    let pR := (qR.take 3).map (· % 2)
    have hpL_len : pL.length = 2 := by simp [pL]; omega
    have hpR_len : pR.length = 3 := by simp [pR]; omega
    obtain ⟨hbL, hltL⟩ := bitsOfMask_maskOfBits pL (fun b hb => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega)
    obtain ⟨hbR, hltR⟩ := bitsOfMask_maskOfBits pR (fun b hb => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega)
    rw [hpL_len] at hbL hltL; rw [hpR_len] at hbR hltR
    have hsh := (List.all_eq_true.mp q3_sh2_valid) sid hsid
    unfold checkSh2_3Sid at hsh
    have h1 := (List.all_eq_true.mp hsh) (maskOfBits pL) (List.mem_range.mpr hltL)
    have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
    dsimp only at h2
    rw [hbL, hbR] at h2
    rcases htr : lookupSh2_3 sid pL pR with ⟨du, dv, nsid, path1⟩
    rw [htr] at h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, isS0Id, isS0OrEntId,
      decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨hdu1, hcases⟩, hchk⟩
    obtain ⟨_, _, _, _, hpar_next, hlift⟩ :=
      step_of_checkTrans (qm := 3) (by omega) hqL hqR (by omega) (by omega) hchk
    apply hlift
    rcases hcases with ⟨hdv1, hnsid15⟩ | ⟨hdv2, hnsid14⟩
    · exact q3_layer1_sound hnsid15 (by simp; omega) (by simp [hlenR, hdv1]; omega)
        (fun x hx => hqL x (List.mem_of_mem_drop hx))
        (fun y hy => hqR y (List.mem_of_mem_drop hy))
        (hpar_next hpar)
    · exact q3_layer0_sound (qL.length - du) hnsid14 (by omega)
        (by simp) (by simp [hlenR, hdv2])
        (fun x hx => hqL x (List.mem_of_mem_drop hx))
        (fun y hy => hqR y (List.mem_of_mem_drop hy))
        (hpar_next hpar)

/-! ### Complete Inductive Soundness for `q_min = 2` -/

theorem q2_layer0_sound (n : Nat) {sid : Nat} {qL qR : List Nat}
    (hsid : sid < 14)
    (hn1 : 1 ≤ n) (hlenL : qL.length = n) (hlenR : qR.length = n)
    (hqL : ValidQuotas 2 qL) (hqR : ValidQuotas 2 qR)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true) :
    SolvesState sid qL qR := by
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    have hc := (List.all_eq_true.mp q2_end11_valid) sid (List.mem_range.mpr hsid)
    have hend := extract_endShape hlenL hlenR hc hpar rfl
    exact solvesState_of_checkEnd (qm := 2) (by omega) hqL hqR (by simpa using hend)
  · by_cases hn_eq2 : n = 2
    · subst hn_eq2
      have hc := (List.all_eq_true.mp q2_end22_valid) sid (List.mem_range.mpr hsid)
      have hend := extract_endShape hlenL hlenR hc hpar rfl
      exact solvesState_of_checkEnd (qm := 2) (by omega) hqL hqR (by simpa using hend)
    · have hn3 : 3 ≤ n := by omega
      have heq_sid : checkEq2Sid sid = true :=
        (List.all_eq_true.mp q2_eq_valid) sid (List.mem_range.mpr hsid)
      let pL := (qL.take 2).map (· % 2)
      let pR := (qR.take 2).map (· % 2)
      have hpL_len : pL.length = 2 := by simp [pL, hlenL]; omega
      have hpR_len : pR.length = 2 := by simp [pR, hlenR]; omega
      obtain ⟨hbL, hltL⟩ := bitsOfMask_maskOfBits pL (fun b hb => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega)
      obtain ⟨hbR, hltR⟩ := bitsOfMask_maskOfBits pR (fun b hb => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega)
      rw [hpL_len] at hbL hltL; rw [hpR_len] at hbR hltR
      unfold checkEq2Sid at heq_sid
      have h1 := (List.all_eq_true.mp heq_sid) (maskOfBits pL) (List.mem_range.mpr hltL)
      have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
      dsimp only at h2; rw [hbL, hbR] at h2
      rcases htr : lookupEq2 sid pL pR with ⟨du, dv, nsid, path1⟩
      rw [htr] at h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, isS0Id, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨⟨hdu_dv, hdu12⟩, hnsid⟩, hchk⟩
      obtain ⟨_, _, _, _, hpar_next, hlift⟩ :=
        step_of_checkTrans (qm := 2) (by omega) hqL hqR (by omega) (by omega) hchk
      apply hlift
      have hdu_pos : 1 ≤ du ∧ du ≤ 2 := by rcases hdu12 with rfl | rfl <;> omega
      exact q2_layer0_sound (n - du) hnsid (by omega)
        (by simp [hlenL]) (by simp [hlenR, ← hdu_dv])
        (fun x hx => hqL x (List.mem_of_mem_drop hx))
        (fun y hy => hqR y (List.mem_of_mem_drop hy))
        (hpar_next hpar)
termination_by n

theorem q2_fast_sound {sid : Nat} {qL qR : List Nat}
    (hsid : isQ2FastId sid = true)
    (hn2 : 2 ≤ qL.length) (hlenR : qR.length = qL.length + 1)
    (hqL : ValidQuotas 2 qL) (hqR : ValidQuotas 2 qR)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true) :
    SolvesState sid qL qR := by
  have hmem : sid ∈ ([0, 1, 3, 8, 9, 11, 12, 13] : List Nat) := by
    unfold isQ2FastId at hsid; exact decide_eq_true_iff.mp hsid
  by_cases hn_eq2 : qL.length = 2
  · have hlenR3 : qR.length = 3 := by omega
    have hc := (List.all_eq_true.mp q2_end23_fast_valid) sid hmem
    have hend := extract_endShape hn_eq2 hlenR3 hc hpar rfl
    exact solvesState_of_checkEnd (qm := 2) (by omega) hqL hqR (by simpa using hend)
  · have hn3 : 3 ≤ qL.length := by omega
    let pL := (qL.take 2).map (· % 2)
    let pR := (qR.take 3).map (· % 2)
    have hpL_len : pL.length = 2 := by simp [pL]; omega
    have hpR_len : pR.length = 3 := by simp [pR]; omega
    obtain ⟨hbL, hltL⟩ := bitsOfMask_maskOfBits pL (fun b hb => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega)
    obtain ⟨hbR, hltR⟩ := bitsOfMask_maskOfBits pR (fun b hb => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega)
    rw [hpL_len] at hbL hltL; rw [hpR_len] at hbR hltR
    have hsh := (List.all_eq_true.mp q2_sh1_fast_valid) sid hmem
    unfold checkSh1_2FastSid at hsh
    have h1 := (List.all_eq_true.mp hsh) (maskOfBits pL) (List.mem_range.mpr hltL)
    have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
    dsimp only at h2; rw [hbL, hbR] at h2
    rcases htr : lookupSh1_2Fast sid pL pR with ⟨du, dv, nsid, path1⟩
    rw [htr] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, isS0Id, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨⟨hdv, hdu2⟩, hnsid⟩, hchk⟩
    obtain ⟨_, _, _, _, hpar_next, hlift⟩ :=
      step_of_checkTrans (qm := 2) (by omega) hqL hqR (by omega) (by omega) hchk
    apply hlift
    exact q2_layer0_sound (qL.length - du) hnsid (by omega)
      (by simp) (by simp [hlenR, hdv])
      (fun x hx => hqL x (List.mem_of_mem_drop hx))
      (fun y hy => hqR y (List.mem_of_mem_drop hy))
      (hpar_next hpar)

private theorem isExtraDegen_prepend2 {pL pR : List Nat}
    (hpL2 : 2 ≤ pL.length) (hpR2 : 2 ≤ pR.length)
    (hL0 : pL.getD 0 1 % 2 = 0)
    (hR0 : pR.getD 0 1 % 2 = 0)
    (hR1 : pR.getD 1 1 % 2 = 0)
    (hsub : isExtraDegen (pL.drop 2) (pR.drop 2) = true) :
    isExtraDegen pL pR = true := by
  cases pL with
  | nil => simp at hpL2
  | cons a0 tlL =>
      cases tlL with
      | nil => simp at hpL2
      | cons a1 restL =>
          cases pR with
          | nil => simp at hpR2
          | cons b0 tlR =>
              cases tlR with
              | nil => simp at hpR2
              | cons b1 restR =>
                  change a0 % 2 = 0 at hL0
                  change b0 % 2 = 0 at hR0
                  change b1 % 2 = 0 at hR1
                  change isExtraDegen restL restR = true at hsub
                  unfold isExtraDegen at hsub ⊢
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsub ⊢
                  rcases hsub with ⟨⟨⟨⟨hlen_eq, hge4⟩, hev_len⟩, hev_idx⟩, hall_r⟩
                  refine ⟨⟨⟨⟨by simp [hlen_eq], by simp; omega⟩, by simp; omega⟩, ?_⟩, ?_⟩
                  · dsimp [evenIdxZero]; simp [hL0, hev_idx]
                  · have hneR : restR ≠ [] := by intro h; subst h; simp at hlen_eq
                    cases restR with
                    | nil => exact absurd rfl hneR
                    | cons b2 tl2 =>
                        dsimp [allZeroInitLastOne]
                        simp [hR0, hR1, hall_r]

theorem q2_extra_sound (n : Nat) {sid : Nat} {qL qR : List Nat}
    (hsid : isQ2ExtraId sid = true)
    (hn3 : 3 ≤ n) (hlenL : qL.length = n) (hlenR : qR.length = n + 1)
    (hqL : ValidQuotas 2 qL) (hqR : ValidQuotas 2 qR)
    (hndeg : isExtraDegen (qL.map (· % 2)) (qR.map (· % 2)) = false)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true) :
    SolvesState sid qL qR := by
  suffices hmain : ∀ (k n0 sid0 : Nat) (l0 r0 : List Nat),
      n0 ≤ k →
      isQ2ExtraId sid0 = true →
      3 ≤ n0 → l0.length = n0 → r0.length = n0 + 1 →
      ValidQuotas 2 l0 → ValidQuotas 2 r0 →
      isExtraDegen (l0.map (· % 2)) (r0.map (· % 2)) = false →
      parOkSeq ((stateOfId sid0).cL :: l0) ((stateOfId sid0).cR :: r0)
        ((stateOfId sid0).cu + 1) ((stateOfId sid0).cv + 1) = true →
      SolvesState sid0 l0 r0 from
    hmain n n sid qL qR (Nat.le_refl _) hsid hn3 hlenL hlenR hqL hqR hndeg hpar
  intro k
  induction k with
  | zero =>
      intro n0 _ _ _ hle _ hn0
      omega
  | succ k ih =>
      intro n0 sid0 l0 r0 hle hsid0 hn30 hlenL0 hlenR0 hqL0 hqR0 hndeg0 hpar0
      have hmem : sid0 ∈ ([2, 10] : List Nat) := by
        unfold isQ2ExtraId at hsid0; exact decide_eq_true_iff.mp hsid0
      by_cases hn_eq3 : n0 = 3
      · subst hn_eq3
        have hlenR4 : r0.length = 4 := by omega
        have hc := (List.all_eq_true.mp q2_end34_extra_valid) sid0 hmem
        have hend := extract_endShape hlenL0 hlenR4 hc hpar0 rfl
        exact solvesState_of_checkEnd (qm := 2) (by omega) hqL0 hqR0 (by simpa using hend)
      · by_cases hn_eq4 : n0 = 4
        · subst hn_eq4
          have hlenR5 : r0.length = 5 := by omega
          have hc : checkEndShape 2 sid0 4 5 isExtraDegen = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · exact q2_end45_e0_valid
            · exact q2_end45_e1_valid
          have hend := extract_endShape hlenL0 hlenR5 hc hpar0 hndeg0
          exact solvesState_of_checkEnd (qm := 2) (by omega) hqL0 hqR0 (by simpa using hend)
        · have hn5 : 5 ≤ n0 := by omega
          let pL := (l0.take 3).map (· % 2)
          let pR := (r0.take 4).map (· % 2)
          have hpL_len : pL.length = 3 := by simp [pL, hlenL0]; omega
          have hpR_len : pR.length = 4 := by simp [pR, hlenR0]; omega
          obtain ⟨hbL, hltL⟩ := bitsOfMask_maskOfBits pL (fun b hb => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega)
          obtain ⟨hbR, hltR⟩ := bitsOfMask_maskOfBits pR (fun b hb => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega)
          rw [hpL_len] at hbL hltL; rw [hpR_len] at hbR hltR
          have hsh := (List.all_eq_true.mp q2_sh1_extra_valid) sid0 hmem
          unfold checkSh1_2ExtraSid at hsh
          have h1 := (List.all_eq_true.mp hsh) (maskOfBits pL) (List.mem_range.mpr hltL)
          have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
          dsimp only at h2; rw [hbL, hbR] at h2
          rcases htr : lookupSh1_2Extra sid0 pL pR with ⟨du, dv, nsid, path1⟩
          rw [htr] at h2
          simp only [Bool.and_eq_true] at h2
          rcases h2 with ⟨hokT, hchk⟩
          obtain ⟨_, _, _, _, hpar_next, hlift⟩ :=
            step_of_checkTrans (qm := 2) (by omega) hqL0 hqR0 (by omega) (by omega) hchk
          clear htr hchk h1 hsh
          apply hlift
          by_cases hd1 : dv = du + 1
          · rw [beq_iff_eq.mpr hd1] at hokT
            simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, isS0Id] at hokT
            exact q2_layer0_sound (n0 - du) hokT.2 (by omega)
              (by simp [hlenL0]) (by simp [hlenR0, hd1])
              (fun x hx => hqL0 x (List.mem_of_mem_drop hx))
              (fun y hy => hqR0 y (List.mem_of_mem_drop hy))
              (hpar_next hpar0)
          · rw [beq_eq_false_iff_ne.mpr hd1] at hokT
            by_cases hd0 : dv = du
            · rw [beq_iff_eq.mpr hd0] at hokT
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
                beq_iff_eq] at hokT
              rcases hokT with ⟨hfast, hdu12⟩ | ⟨⟨⟨⟨hextra, rfl⟩, hpL0⟩, hpR0⟩, hpR1⟩
              · have hdu_le2 : du ≤ 2 := by rcases hdu12 with rfl | rfl <;> omega
                exact q2_fast_sound hfast (by simp [hlenL0]; omega)
                  (by simp [hlenL0, hlenR0, hd0]; omega)
                  (fun x hx => hqL0 x (List.mem_of_mem_drop hx))
                  (fun y hy => hqR0 y (List.mem_of_mem_drop hy))
                  (hpar_next hpar0)
              · subst hd0
                have hndeg_sub : isExtraDegen ((l0.drop 2).map (· % 2)) ((r0.drop 2).map (· % 2)) = false := by
                  by_cases hbad : isExtraDegen ((l0.drop 2).map (· % 2)) ((r0.drop 2).map (· % 2)) = true
                  · simp only [← drop_map_tc] at hbad
                    have hbL0 : (l0.map (· % 2)).getD 0 1 % 2 = 0 := by
                      cases l0 with
                      | nil => simp at hlenL0; omega
                      | cons x0 _ =>
                          dsimp [pL] at hpL0
                          rw [List.map_cons, getD_cons_zero_tc] at hpL0
                          rw [List.map_cons, getD_cons_zero_tc, hpL0]
                    have hbR01 : (r0.map (· % 2)).getD 0 1 % 2 = 0 ∧ (r0.map (· % 2)).getD 1 1 % 2 = 0 := by
                      cases r0 with
                      | nil => simp at hlenR0
                      | cons y0 tl =>
                          cases tl with
                          | nil => simp at hlenR0; omega
                          | cons y1 _ =>
                              dsimp [pR] at hpR0 hpR1
                              rw [List.map_cons, getD_cons_zero_tc] at hpR0
                              rw [List.map_cons, List.map_cons, getD_cons_succ_tc, getD_cons_zero_tc] at hpR1
                              exact ⟨by rw [List.map_cons, getD_cons_zero_tc, hpR0],
                                     by rw [List.map_cons, List.map_cons, getD_cons_succ_tc,
                                            getD_cons_zero_tc, hpR1]⟩
                    have hfull := isExtraDegen_prepend2
                      (by simp [hlenL0]; omega) (by simp [hlenR0]; omega)
                      hbL0 hbR01.1 hbR01.2 hbad
                    rw [hfull] at hndeg0; cases hndeg0
                  · exact Bool.eq_false_iff.mpr hbad
                exact ih (n0 - 2) nsid (l0.drop 2) (r0.drop 2) (by omega)
                  hextra (by omega)
                  (by simp [hlenL0]) (by simp [hlenR0]; omega)
                  (fun x hx => hqL0 x (List.mem_of_mem_drop hx))
                  (fun y hy => hqR0 y (List.mem_of_mem_drop hy))
                  hndeg_sub
                  (hpar_next hpar0)
            · rw [beq_eq_false_iff_ne.mpr hd0] at hokT; simp at hokT

private theorem evenIdxZero_drop1_eq_oddIdxZero :
    (bs : List Nat) → evenIdxZero (bs.drop 1) = oddIdxZero bs
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
      cases rest with
      | nil => simp [evenIdxZero, oddIdxZero]
      | cons z tl =>
          change (y % 2 == 0 && evenIdxZero ((z :: tl).drop 1)) =
                 (y % 2 == 0 && oddIdxZero (z :: tl))
          rw [evenIdxZero_drop1_eq_oddIdxZero (z :: tl)]

theorem q2_layer2_sound {sid : Nat} {qL qR : List Nat}
    (hsid : sid ∈ q2Sh2EntryIds)
    (hn2 : 2 ≤ qL.length) (hlenR : qR.length = qL.length + 2)
    (hqL : ValidQuotas 2 qL) (hqR : ValidQuotas 2 qR)
    (hndeg : isQ2DegenEntry sid (qL.map (· % 2)) (qR.map (· % 2)) = false)
    (hpar : parOkSeq ((stateOfId sid).cL :: qL) ((stateOfId sid).cR :: qR)
              ((stateOfId sid).cu + 1) ((stateOfId sid).cv + 1) = true) :
    SolvesState sid qL qR := by
  by_cases hn_eq2 : qL.length = 2
  · have hlenR4 : qR.length = 4 := by omega
    have hc := (List.all_eq_true.mp q2_end24_valid) sid hsid
    have hend := extract_endShape hn_eq2 hlenR4 hc hpar rfl
    exact solvesState_of_checkEnd (qm := 2) (by omega) hqL hqR (by simpa using hend)
  · by_cases hn_eq3 : qL.length = 3
    · have hlenR5 : qR.length = 5 := by omega
      have hc : checkEndShape 2 sid 3 5 (isQ2DegenEntry sid) = true := by
        dsimp [q2Sh2EntryIds] at hsid
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsid
        rcases hsid with rfl | rfl | rfl
        · exact q2_end35_s0_valid
        · exact q2_end35_s1_valid
        · exact q2_end35_s2_valid
      have hend := extract_endShape hn_eq3 hlenR5 hc hpar hndeg
      exact solvesState_of_checkEnd (qm := 2) (by omega) hqL hqR (by simpa using hend)
    · have hn4 : 4 ≤ qL.length := by omega
      let pL := (qL.take 4).map (· % 2)
      let pR := (qR.take 5).map (· % 2)
      have hpL_len : pL.length = 4 := by simp [pL]; omega
      have hpR_len : pR.length = 5 := by simp [pR]; omega
      obtain ⟨hbL, hltL⟩ := bitsOfMask_maskOfBits pL (fun b hb => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; omega)
      obtain ⟨hbR, hltR⟩ := bitsOfMask_maskOfBits pR (fun b hb => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; omega)
      rw [hpL_len] at hbL hltL; rw [hpR_len] at hbR hltR
      have hsh : checkSh2_2Sid sid = true := by
        dsimp [q2Sh2EntryIds] at hsid
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsid
        rcases hsid with rfl | rfl | rfl
        · exact q2_sh2_s0_valid
        · exact q2_sh2_s1_valid
        · exact q2_sh2_s2_valid
      unfold checkSh2_2Sid at hsh
      have h1 := (List.all_eq_true.mp hsh) (maskOfBits pL) (List.mem_range.mpr hltL)
      have h2 := (List.all_eq_true.mp h1) (maskOfBits pR) (List.mem_range.mpr hltR)
      dsimp only at h2; rw [hbL, hbR] at h2
      rcases htr : lookupSh2_2 sid pL pR with ⟨du, dv, nsid, path1⟩
      rw [htr] at h2
      simp only [Bool.and_eq_true] at h2
      rcases h2 with ⟨hokT, hchk⟩
      obtain ⟨_, _, _, _, hpar_next, hlift⟩ :=
        step_of_checkTrans (qm := 2) (by omega) hqL hqR (by omega) (by omega) hchk
      clear htr hchk h1 hsh hbL hbR hltL hltR
      apply hlift
      by_cases hd2 : dv = du + 2
      · rw [beq_iff_eq.mpr hd2] at hokT
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, isS0Id] at hokT
        exact q2_layer0_sound (qL.length - du) hokT.2 (by omega)
          (by simp) (by simp [hlenR, hd2])
          (fun x hx => hqL x (List.mem_of_mem_drop hx))
          (fun y hy => hqR y (List.mem_of_mem_drop hy))
          (hpar_next hpar)
      · rw [beq_eq_false_iff_ne.mpr hd2] at hokT
        by_cases hd1 : dv = du + 1
        · rw [beq_iff_eq.mpr hd1] at hokT
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hokT
          rcases hokT with (⟨hfast, hdu2⟩ | ⟨hdu3_st, hdu3⟩) | ⟨⟨⟨hextra, hdu1⟩, hpL1⟩, hpre3⟩
          · have hdu_le : du ≤ 2 := decide_eq_true_iff.mp hdu2
            exact q2_fast_sound hfast (by simp; omega)
              (by simp [hlenR, hd1]; omega)
              (fun x hx => hqL x (List.mem_of_mem_drop hx))
              (fun y hy => hqR y (List.mem_of_mem_drop hy))
              (hpar_next hpar)
          · have hdu_eq3 : du = 3 := beq_iff_eq.mp hdu3
            subst hdu_eq3; subst hd1
            by_cases hn_eq4 : qL.length = 4
            · have hmem3 : nsid ∈ ([0, 8, 13] : List Nat) := by
                unfold isQ2Du3TargetId at hdu3_st; exact decide_eq_true_iff.mp hdu3_st
              have hc := (List.all_eq_true.mp q2_end12_du3_valid) nsid hmem3
              have hl1 : (qL.drop 3).length = 1 := by simp [hn_eq4]
              have hr2 : (qR.drop 4).length = 2 := by simp [hlenR, hn_eq4]
              have hend := extract_endShape hl1 hr2 hc (hpar_next hpar) rfl
              exact solvesState_of_checkEnd (qm := 2) (by omega)
                (fun x hx => hqL x (List.mem_of_mem_drop hx))
                (fun y hy => hqR y (List.mem_of_mem_drop hy))
                (by simpa using hend)
            · have hfast_of_du3 : isQ2FastId nsid = true := by
                unfold isQ2Du3TargetId at hdu3_st
                have hm := decide_eq_true_iff.mp hdu3_st
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;> decide
              exact q2_fast_sound hfast_of_du3 (by simp; omega)
                (by simp [hlenR]; omega)
                (fun x hx => hqL x (List.mem_of_mem_drop hx))
                (fun y hy => hqR y (List.mem_of_mem_drop hy))
                (hpar_next hpar)
          · have hdu_eq1 : du = 1 := beq_iff_eq.mp hdu1
            subst hdu_eq1
            have hdv_eq2 : dv = 2 := by omega
            subst hdv_eq2
            have hndeg_sub : isExtraDegen ((qL.drop 1).map (· % 2)) ((qR.drop 2).map (· % 2)) = false := by
              by_cases hbad : isExtraDegen ((qL.drop 1).map (· % 2)) ((qR.drop 2).map (· % 2)) = true
              · let bL := qL.map (· % 2)
                let bR := qR.map (· % 2)
                have hmap_idem : ∀ xs : List Nat, (xs.map (· % 2)).map (· % 2) = xs.map (· % 2) := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons x xs' ih => simp only [List.map_cons, List.cons.injEq]; exact ⟨by omega, ih⟩
                change isExtraDegen ((qL.drop 1).map (· % 2)) ((qR.drop 2).map (· % 2)) = true at hbad
                rw [← drop_map_tc, ← drop_map_tc] at hbad
                change isExtraDegen (bL.drop 1) (bR.drop 2) = true at hbad
                unfold isExtraDegen at hbad
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
                rcases hbad with ⟨⟨⟨⟨_, hge4_sub⟩, hev_sub⟩, hev_idx_sub⟩, hall_sub⟩
                have hkL_odd : bL.length % 2 = 1 := by
                  have hdl : (bL.drop 1).length = bL.length - 1 := List.length_drop
                  rw [hdl] at hge4_sub hev_sub
                  omega
                have hkL_ge5 : 5 ≤ bL.length := by
                  have hdl : (bL.drop 1).length = bL.length - 1 := List.length_drop
                  rw [hdl] at hge4_sub
                  omega
                have hodd_bL : oddIdxZero bL = true := by
                  rw [← evenIdxZero_drop1_eq_oddIdxZero]; exact hev_idx_sub
                have hpR_tk3 : pR.take 3 = bR.take 3 := by
                  dsimp [pR, bR]
                  rw [← take_map_tc, List.take_take, Nat.min_eq_left (by omega)]
                have hbR_decomp : ∃ r0 r1 r2 rrest, bR = r0 :: r1 :: r2 :: rrest ∧
                    pR.take 3 = [r0, r1, r2] ∧ bR.drop 2 = r2 :: rrest := by
                  have hlen_bR : 7 ≤ bR.length := by
                    dsimp [bR, bL] at hkL_ge5 ⊢; simp [hlenR] at hkL_ge5 ⊢; omega
                  cases hb : bR with
                  | nil => rw [hb] at hlen_bR; simp at hlen_bR
                  | cons r0 t1 =>
                      cases t1 with
                      | nil => rw [hb] at hlen_bR; simp at hlen_bR
                      | cons r1 t2 =>
                          cases t2 with
                          | nil => rw [hb] at hlen_bR; simp at hlen_bR
                          | cons r2 rrest =>
                              refine ⟨r0, r1, r2, rrest, rfl, ?_, rfl⟩
                              rw [hpR_tk3, hb]; rfl
                obtain ⟨r0, r1, r2, rrest, hbR_eq, htk3_eq, hdr2_eq⟩ := hbR_decomp
                rw [hdr2_eq] at hall_sub
                have hdeg_true : isQ2DegenEntry sid bL bR = true := by
                  unfold isQ2DegenEntry
                  have hlen_chk : (bR.length == bL.length + 2 && decide (3 ≤ bL.length) && (bL.length % 2 == 1)) = true := by
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                    exact ⟨⟨by dsimp [bL, bR]; simp [hlenR], by omega⟩, hkL_odd⟩
                  dsimp only
                  rw [hlen_chk]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hmL : bL.map (· % 2) = bL := hmap_idem qL
                  have hmR : bR.map (· % 2) = bR := hmap_idem qR
                  rw [hmL, hmR]
                  dsimp [q2Sh2EntryIds] at hsid
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsid
                  rcases hsid with rfl | rfl | rfl
                  · -- sid = 1: cu = -1, cv = 0
                    simp only [stateOfId, beq_iff_eq, htk3_eq] at hpre3
                    have h3 : [r0, r1, r2] = [0, 0, 0] := by
                      rcases hpre3 with (⟨⟨_, _⟩, h⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩
                      · exact h
                      · omega
                      · omega
                    simp only [List.cons.injEq, and_true] at h3
                    rcases h3 with ⟨rfl, rfl, rfl⟩
                    simp [stateOfId, hbR_eq, hodd_bL, allZeroInitLastOne, hall_sub]
                  · -- sid = 0: cu = -2, cv = 0
                    simp only [stateOfId, beq_iff_eq, htk3_eq] at hpre3
                    have h3 : [r0, r1, r2] = [1, 0, 0] := by
                      rcases hpre3 with (⟨⟨h, _⟩, _⟩ | ⟨⟨_, _⟩, h⟩) | ⟨⟨h, _⟩, _⟩
                      · omega
                      · exact h
                      · omega
                    simp only [List.cons.injEq, and_true] at h3
                    rcases h3 with ⟨rfl, rfl, rfl⟩
                    simp [stateOfId, hbR_eq, hodd_bL, allZeroInitLastOne, hall_sub]
                  · -- sid = 14: cu = -1, cv = 1
                    simp only [stateOfId, beq_iff_eq, htk3_eq] at hpre3
                    have h3 : [r0, r1, r2] = [1, 1, 0] := by
                      rcases hpre3 with (⟨⟨_, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨_, _⟩, h⟩
                      · omega
                      · omega
                      · exact h
                    simp only [List.cons.injEq, and_true] at h3
                    rcases h3 with ⟨rfl, rfl, rfl⟩
                    have hne3 : (bL.length == 3) = false := beq_eq_false_iff_ne.mpr (by omega)
                    simp [stateOfId, hbR_eq, hne3, hodd_bL, hall_sub]
                dsimp [bL, bR] at hdeg_true
                rw [hdeg_true] at hndeg; cases hndeg
              · exact Bool.eq_false_iff.mpr hbad
            exact q2_extra_sound (qL.length - 1) hextra (by omega)
              (by simp) (by simp [hlenR]; omega)
              (fun x hx => hqL x (List.mem_of_mem_drop hx))
              (fun y hy => hqR y (List.mem_of_mem_drop hy))
              hndeg_sub
              (hpar_next hpar)
        · rw [beq_eq_false_iff_ne.mpr hd1] at hokT; simp at hokT

/-! ### Top-Level Unshifted Entry Wrappers (`twoCursor_q3_sound`, `twoCursor_q2_sound`, `T5`) -/

/-- Execute an unshifted zero-carry walk `simWalk cu cv qL qR path` emptying `(qL, qR)`
    whenever `SolvesState sid qL qR` holds with `(stateOfId sid).cL = 0 ∧ (stateOfId sid).cR = 0`. -/
theorem unshift_solvesState {sid : Nat} {qL qR : List Nat}
    (hcL : (stateOfId sid).cL = 0) (hcR : (stateOfId sid).cR = 0)
    (hsol : SolvesState sid qL qR) :
    ∃ (u_f v_f : Int) (zL zR : List Nat) (path : List CMove),
      simWalk (stateOfId sid).cu (stateOfId sid).cv qL qR path = some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true := by
  rcases hsol with ⟨uf, vf, zL, zR, path, hw, hzL, hzR⟩
  have hpre := simWalk_prepend_zeros 1 1 path (stateOfId sid).cu (stateOfId sid).cv qL qR
  simp only [List.replicate, List.cons_append, List.nil_append] at hpre
  rw [hcL, hcR] at hw
  have hc1 : (stateOfId sid).cu + ((1 : Nat) : Int) = (stateOfId sid).cu + 1 := by omega
  have hc2 : (stateOfId sid).cv + ((1 : Nat) : Int) = (stateOfId sid).cv + 1 := by omega
  rw [hc1, hc2, hw] at hpre
  cases hraw : simWalk (stateOfId sid).cu (stateOfId sid).cv qL qR path with
  | none => rw [hraw] at hpre; cases hpre
  | some res =>
      rcases res with ⟨uf0, vf0, zL0, zR0⟩
      rw [hraw] at hpre
      injection hpre with he
      rcases Prod.mk.inj he with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
      rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
      simp only [allZeroList, Bool.and_eq_true] at hzL hzR
      exact ⟨uf0, vf0, zL0, zR0, path, hraw, hzL.2, hzR.2⟩

/-- **Corollary `T5` Grid-Walk Prefix Lemma (`twoCursor_T5_prefix_sound`)**:
    Prepending `t` matched pairs `(1, 1)` to `(qL, qR)` starting at `CleanR (-1, 0)` is solved
    by prepending `[.R, .U]^t` (which preserves `CleanR (-1, 0)`) before the tail walk! -/
theorem twoCursor_T5_prefix_sound :
    (t : Nat) → {qL qR : List Nat} →
    (∃ u_f v_f zL zR path,
      simWalk (-1) 0 qL qR path = some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true) →
    ∃ u_f v_f zL zR path,
      simWalk (-1) 0 (List.replicate t 1 ++ qL) (List.replicate t 1 ++ qR) path =
        some (u_f, v_f, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true
  | 0, _, _, h => by simpa using h
  | t + 1, qL, qR, h => by
      obtain ⟨uf, vf, zL, zR, p_tail, hw, hzL, hzR⟩ := twoCursor_T5_prefix_sound t h
      refine ⟨uf + 1, vf + 1, 0 :: zL, 0 :: zR, .R :: .U :: p_tail, ?_,
              by simp [allZeroList, hzL], by simp [allZeroList, hzR]⟩
      simp only [List.replicate_succ, List.cons_append, simWalk, simStep]
      have h1 := simWalk_prepend_zeros 1 1 p_tail (-1) 0
        (List.replicate t 1 ++ qL) (List.replicate t 1 ++ qR)
      simp only [List.replicate, List.cons_append, List.nil_append] at h1
      rw [hw] at h1
      have hc1 : (-1 : Int) + ((1 : Nat) : Int) = 0 := by omega
      have hc2 : (0 : Int) + ((1 : Nat) : Int) = 1 := by omega
      rw [hc1, hc2] at h1
      exact h1

/-! ### Parity-Flip & Non-Degeneracy Algebra for Syntactic Corollaries -/

theorem parOkSeq_all_even {qL qR : List Nat} (u v : Int)
    (hL : ∀ x ∈ qL, x % 2 = 0) (hR : ∀ y ∈ qR, y % 2 = 0) :
    parOkSeq qL qR u v = true := by
  have w_ev : ∀ (qs : List Nat) (off : Int), (∀ x ∈ qs, x % 2 = 0) →
      (weightedSum qs off) % 2 = 0 ∧ qs.sum % 2 = 0 := by
    intro qs
    induction qs with
    | nil => intro _ _; exact ⟨by simp [weightedSum], rfl⟩
    | cons x xs ih =>
        intro off hall
        have hx : x % 2 = 0 := hall x List.mem_cons_self
        obtain ⟨hw, hs⟩ := ih (off + 1) (fun y hy => hall y (List.mem_cons_of_mem _ hy))
        refine ⟨?_, by simp [List.sum_cons]; omega⟩
        dsimp [weightedSum]
        obtain ⟨k, hk⟩ : ∃ k : Nat, x = 2 * k := ⟨x / 2, by omega⟩
        have hkx : (x : Int) = 2 * (k : Int) := by omega
        rw [hkx, Int.mul_assoc]
        omega
  obtain ⟨hwL, hsL⟩ := w_ev qL (-u) hL
  obtain ⟨hwR, _⟩ := w_ev qR (-v) hR
  unfold parOkSeq
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  apply beq_iff_eq.mpr
  obtain ⟨k, hk⟩ : ∃ k : Nat, qL.sum = 2 * k := ⟨qL.sum / 2, by omega⟩
  have hks : (qL.sum : Int) = 2 * (k : Int) := by omega
  rw [hks, Int.mul_assoc]
  omega

/-- Swapping two adjacent quotas `a, b` of opposite parity (`a % 2 ≠ b % 2`) flips `parOkSeq`! -/
theorem parOkSeq_swap_adjL (pre suf qR : List Nat) (a b : Nat) (u v : Int)
    (hopp : a % 2 ≠ b % 2) :
    parOkSeq (pre ++ a :: b :: suf) qR u v =
      !parOkSeq (pre ++ b :: a :: suf) qR u v := by
  have w_app : ∀ (xs ys : List Nat) (off : Int),
      weightedSum (xs ++ ys) off = weightedSum xs off + weightedSum ys (off + (xs.length : Int)) := by
    intro xs
    induction xs with
    | nil => intro ys off; simp [weightedSum]
    | cons x xs' ih =>
        intro ys off
        dsimp [weightedSum]
        rw [ih ys (off + 1)]
        have h1 : (off + 1) + (xs'.length : Int) = off + ((xs'.length : Int) + 1) := by omega
        rw [h1]; omega
  unfold parOkSeq
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  have hsum_eq : (pre ++ a :: b :: suf).sum = (pre ++ b :: a :: suf).sum := by
    simp [List.sum_append]; omega
  rw [hsum_eq, w_app pre (a :: b :: suf) (-u), w_app pre (b :: a :: suf) (-u)]
  dsimp [weightedSum]
  let off1 := -u + (pre.length : Int)
  let lhs1 := weightedSum pre (-u) + ((a : Int) * off1 + ((b : Int) * (off1 + 1) + weightedSum suf (off1 + 1 + 1))) + weightedSum qR (-v) -
    ((pre ++ b :: a :: suf).sum : Int) * (qR.sum : Int)
  let lhs2 := weightedSum pre (-u) + ((b : Int) * off1 + ((a : Int) * (off1 + 1) + weightedSum suf (off1 + 1 + 1))) + weightedSum qR (-v) -
    ((pre ++ b :: a :: suf).sum : Int) * (qR.sum : Int)
  have hdiff : lhs1 - lhs2 = (b : Int) - (a : Int) := by
    dsimp [lhs1, lhs2]
    rw [Int.mul_add (b : Int) off1 1, Int.mul_one,
        Int.mul_add (a : Int) off1 1, Int.mul_one]
    omega
  have hmod1 : ((b : Int) - (a : Int)) % 2 ≠ 0 := by omega
  change (lhs1 % 2 == 0) = !(lhs2 % 2 == 0)
  by_cases h2 : lhs2 % 2 = 0
  · have h1 : lhs1 % 2 ≠ 0 := by omega
    rw [beq_iff_eq.mpr h2, beq_eq_false_iff_ne.mpr h1]; rfl
  · have h1 : lhs1 % 2 = 0 := by omega
    rw [beq_eq_false_iff_ne.mpr h2, beq_iff_eq.mpr h1]; rfl

theorem parOkSeq_swap_adjR (qL pre suf : List Nat) (a b : Nat) (u v : Int)
    (hopp : a % 2 ≠ b % 2) :
    parOkSeq qL (pre ++ a :: b :: suf) u v =
      !parOkSeq qL (pre ++ b :: a :: suf) u v := by
  rw [← parOkSeq_sym, ← parOkSeq_sym qL]
  exact parOkSeq_swap_adjL pre suf qL a b v u hopp

theorem not_isQ2Degen_of_not_mod4 (sid : Nat) (pL pR : List Nat)
    (hmod : (pL.length + pR.length) % 4 ≠ 0) :
    isQ2DegenEntry sid pL pR = false := by
  unfold isQ2DegenEntry
  dsimp only
  by_cases hc : (pR.length == pL.length + 2 && decide (3 ≤ pL.length) && (pL.length % 2 == 1)) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hr, _⟩, hodd⟩
    exfalso; apply hmod; omega
  · have hcf : (pR.length == pL.length + 2 && decide (3 ≤ pL.length) && (pL.length % 2 == 1)) = false :=
      Bool.eq_false_iff.mpr hc
    rw [hcf]; rfl

theorem not_isQ2Degen_of_all_even (sid : Nat) (qL qR : List Nat)
    (hR : ∀ y ∈ qR, y % 2 = 0) :
    isQ2DegenEntry sid (qL.map (· % 2)) (qR.map (· % 2)) = false := by
  have hall0_false : ∀ xs : List Nat, (∀ y ∈ xs, y % 2 = 0) → allZeroInitLastOne xs = false := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons y ys ih =>
        intro hall
        cases ys with
        | nil =>
            dsimp [allZeroInitLastOne]
            exact beq_eq_false_iff_ne.mpr (by have := hall y List.mem_cons_self; omega)
        | cons z zs =>
            dsimp [allZeroInitLastOne]
            rw [ih (fun w hw => hall w (List.mem_cons_of_mem _ hw)), Bool.and_false]
  have hzero_map : ∀ xs : List Nat, (∀ y ∈ xs, y = 0) → xs.map (· % 2) = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons y ys ih =>
        intro hz
        have hy0 : y = 0 := hz y List.mem_cons_self
        subst hy0
        simp only [List.map_cons, Nat.zero_mod, List.cons.injEq, true_and]
        exact ih (fun z hz' => hz z (List.mem_cons_of_mem _ hz'))
  let bR := qR.map (· % 2)
  have hbR_zero : ∀ y ∈ bR, y = 0 := by
    intro y hy; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact hR w hw
  have hbR_map : bR.map (· % 2) = bR := hzero_map bR hbR_zero
  unfold isQ2DegenEntry
  dsimp only
  split
  · rfl
  · rw [hbR_map]
    split
    · rw [hall0_false bR (fun y hy => by rw [hbR_zero y hy]), Bool.and_false]
    · split
      · cases hb : bR with
        | nil => rfl
        | cons r0 rrest =>
            have hr0 : r0 = 0 := hbR_zero r0 (by rw [hb]; exact List.mem_cons_self)
            subst hr0; rfl
      · split
        · split
          · next h =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              have h1 : (1 : Nat) ∈ bR := by rw [h.2]; simp
              have := hbR_zero 1 h1; omega
          · cases hb : bR with
            | nil => rfl
            | cons r0 tl =>
                cases tl with
                | nil => rfl
                | cons r1 rrest =>
                    have hr0 : r0 = 0 := hbR_zero r0 (by rw [hb]; exact List.mem_cons_self)
                    subst hr0; rfl
        · rfl

/-! ## 3. Lemmas 1 & 4: `PartialGPT` Two-Cursor Engine & Automatic `k`-Cut Stretch -/

def Active (A rem x : Nat) : Prop :=
  x < A ∨ A + rem ≤ x

instance (A rem x : Nat) : Decidable (Active A rem x) :=
  inferInstanceAs (Decidable (x < A ∨ A + rem ≤ x))

/-- Partial graceful parent-pointer tree on `{0, ..., n}` rooted at `0` with contiguous vacant
    vertex interval `[A, A + rem)` and contiguous missing difference interval `[dLo, dLo + rem)`. -/
structure PartialGPT (n : Nat) where
  A : Nat
  rem : Nat
  dLo : Nat
  hL : Int
  hR : Int
  par : Nat → Nat
  rank : Nat → Nat
  hA_pos : 1 ≤ A
  hB_le : A + rem ≤ n + 1
  hd_pos : 1 ≤ dLo
  hd_le : dLo + rem ≤ n + 1
  hcurL : hL + (dLo : Int) = (A : Int)
  hcurR : ((A + rem + dLo : Nat) : Int) = hR + 1
  par_zero : par 0 = 0
  rank_zero : rank 0 = 0
  vacant_par : ∀ x, A ≤ x → x < A + rem → par x = 0
  active_par : ∀ x, 1 ≤ x → x ≤ n → Active A rem x →
    par x ≤ n ∧ Active A rem (par x) ∧ rank (par x) < rank x
  diff_valid : ∀ x, 1 ≤ x → x ≤ n → Active A rem x →
    1 ≤ natDist x (par x) ∧ natDist x (par x) ≤ n ∧
    (natDist x (par x) < dLo ∨ dLo + rem ≤ natDist x (par x))
  diff_surj : ∀ d, 1 ≤ d → d ≤ n → (d < dLo ∨ dLo + rem ≤ d) →
    ∃ x, 1 ≤ x ∧ x ≤ n ∧ Active A rem x ∧ natDist x (par x) = d
  diff_inj : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
    Active A rem x → Active A rem y →
    natDist x (par x) = natDist y (par y) → x = y
  cross_iff : ∀ x, 1 ≤ x → x ≤ n → Active A rem x →
    (((x < A ∧ A + rem ≤ par x) ∨ (par x < A ∧ A + rem ≤ x)) ↔
      dLo + rem ≤ natDist x (par x))

/-- Unified Stage-2 zero-gap star initialization on `m = nL + M + nR`:
    attaches `[1 .. nL]` and `[nL + M + 1 .. m]` directly to `0`, leaving the contiguous
    vacant bag `[nL + 1 .. nL + M]` of size `M` with cursors `hL = 0, hR = 2*nL + M + 1`. -/
def PartialGPT.initStarBag (nL nR M : Nat) : PartialGPT (nL + M + nR) where
  A := nL + 1
  rem := M
  dLo := nL + 1
  hL := 0
  hR := ((2 * nL + M + 1 : Nat) : Int)
  par _ := 0
  rank x := if x = 0 then 0 else 1
  hA_pos := by omega
  hB_le := by omega
  hd_pos := by omega
  hd_le := by omega
  hcurL := by omega
  hcurR := by omega
  par_zero := rfl
  rank_zero := rfl
  vacant_par _ _ _ := rfl
  active_par x hx1 hxn _ := ⟨by omega, Or.inl (by omega), by simp [show x ≠ 0 by omega]⟩
  diff_valid x hx1 hxn hact := by
    have hd : natDist x 0 = x := by unfold natDist; split <;> omega
    rw [hd]; unfold Active at hact; omega
  diff_surj d hd1 hdn hact := by
    refine ⟨d, hd1, hdn, hact, ?_⟩
    unfold natDist; split <;> omega
  diff_inj x y hx1 _ hy1 _ _ _ hdist := by
    unfold natDist at hdist; split at hdist <;> split at hdist <;> omega
  cross_iff x hx1 _ hact := by
    have hd : natDist x 0 = x := by unfold natDist; split <;> omega
    rw [hd]; unfold Active at hact
    constructor <;> (intro h; omega)

private abbrev stepXNew (A r' : Nat) : CMove → Nat
  | .U | .L => A + r'
  | .D | .R => A

private abbrev stepHost (hL hR : Int) : CMove → Nat
  | .U | .D => hL.toNat
  | .R | .L => hR.toNat

private abbrev stepA (A : Nat) : CMove → Nat
  | .U | .L => A
  | .D | .R => A + 1

private abbrev stepDLo (dLo : Nat) : CMove → Nat
  | .U | .R => dLo
  | .D | .L => dLo + 1

private abbrev stepHL (hL : Int) : CMove → Int
  | .U | .D => hL
  | .R => hL + 1
  | .L => hL - 1

private abbrev stepHR (hR : Int) : CMove → Int
  | .R | .L => hR
  | .U => hR - 1
  | .D => hR + 1

private abbrev stepDNew (dLo r' : Nat) : CMove → Nat
  | .U | .R => dLo + r'
  | .D | .L => dLo

private abbrev stepDomProp (n : Nat) (hL hR : Int) : CMove → Prop
  | .U | .D => 0 ≤ hL
  | .R | .L => hR ≤ (n : Int)

private theorem step_host_props {n r' : Nat} (P : PartialGPT n) (hrem : P.rem = r' + 1)
    (m : CMove) (hdom : stepDomProp n P.hL P.hR m) :
    let xNew := stepXNew P.A r' m
    let hHost := stepHost P.hL P.hR m
    let A' := stepA P.A m
    let dLo' := stepDLo P.dLo m
    let dNew := stepDNew P.dLo r' m
    (1 ≤ xNew ∧ xNew ≤ n) ∧
    hHost ≤ n ∧ Active P.A P.rem hHost ∧ natDist xNew hHost = dNew ∧
    (1 ≤ dNew ∧ dNew ≤ n ∧ P.dLo ≤ dNew ∧ dNew ≤ P.dLo + r') ∧
    (((xNew < A' ∧ A' + r' ≤ hHost) ∨ (hHost < A' ∧ A' + r' ≤ xNew)) ↔ dLo' + r' ≤ dNew) := by
  have hA_pos := P.hA_pos
  have hB_le := P.hB_le
  have hd_pos := P.hd_pos
  have hd_le := P.hd_le
  have hcurL := P.hcurL
  have hcurR := P.hcurR
  rw [hrem] at hB_le hd_le hcurR
  cases m <;> dsimp [stepDomProp, stepXNew, stepHost, stepA, stepDLo, stepDNew] at hdom ⊢
  · have hh_eq : (P.hL.toNat : Int) = P.hL := Int.toNat_of_nonneg hdom
    have hdist : natDist (P.A + r') P.hL.toNat = P.dLo + r' := by unfold natDist; split <;> omega
    exact ⟨⟨by omega, by omega⟩, by omega, Or.inl (by omega), hdist,
      ⟨by omega, by omega, by omega, by omega⟩, ⟨fun _ => by omega, fun _ => by omega⟩⟩
  · have hh_eq : (P.hL.toNat : Int) = P.hL := Int.toNat_of_nonneg hdom
    have hdist : natDist P.A P.hL.toNat = P.dLo := by unfold natDist; split <;> omega
    exact ⟨⟨by omega, by omega⟩, by omega, Or.inl (by omega), hdist,
      ⟨by omega, by omega, by omega, by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
  · have hh_pos : 0 ≤ P.hR := by omega
    have hh_eq : (P.hR.toNat : Int) = P.hR := Int.toNat_of_nonneg hh_pos
    have hdist : natDist P.A P.hR.toNat = P.dLo + r' := by unfold natDist; split <;> omega
    exact ⟨⟨by omega, by omega⟩, by omega, Or.inr (by rw [hrem]; omega), hdist,
      ⟨by omega, by omega, by omega, by omega⟩, ⟨fun _ => by omega, fun _ => by omega⟩⟩
  · have hh_pos : 0 ≤ P.hR := by omega
    have hh_eq : (P.hR.toNat : Int) = P.hR := Int.toNat_of_nonneg hh_pos
    have hdist : natDist (P.A + r') P.hR.toNat = P.dLo := by unfold natDist; split <;> omega
    exact ⟨⟨by omega, by omega⟩, by omega, Or.inr (by rw [hrem]; omega), hdist,
      ⟨by omega, by omega, by omega, by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩

private theorem step_active_iff {r' : Nat} (A rem : Nat) (hrem : rem = r' + 1)
    (m : CMove) (y : Nat) :
    Active (stepA A m) r' y ↔ (y = stepXNew A r' m ∨ Active A rem y) := by
  unfold Active; cases m <;> dsimp [stepA, stepXNew] <;> omega

private theorem step_not_old {r' : Nat} (A rem : Nat) (hrem : rem = r' + 1) (m : CMove) :
    ¬Active A rem (stepXNew A r' m) := by
  unfold Active; cases m <;> dsimp [stepXNew] <;> omega

private theorem step_active_par {n r' : Nat} (P : PartialGPT n) (hrem : P.rem = r' + 1)
    (m : CMove) (hdom : stepDomProp n P.hL P.hR m)
    (x : Nat) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hact' : Active (stepA P.A m) r' x) :
    let xNew := stepXNew P.A r' m
    let hHost := stepHost P.hL P.hR m
    let par' := fun z => if z = xNew then hHost else P.par z
    let rank' := fun z => if z = xNew then P.rank hHost + 1 else P.rank z
    par' x ≤ n ∧ Active (stepA P.A m) r' (par' x) ∧ rank' (par' x) < rank' x := by
  obtain ⟨_, hh_le, hh_act, _, _, _⟩ := step_host_props P hrem m hdom
  have hnot := step_not_old P.A P.rem hrem m
  dsimp only
  rcases (step_active_iff P.A P.rem hrem m x).mp hact' with rfl | hold
  · simp only [↓reduceIte]
    have hne_self : stepHost P.hL P.hR m ≠ stepXNew P.A r' m := fun he => hnot (he ▸ hh_act)
    rw [ite_false_tc hne_self]
    exact ⟨hh_le, (step_active_iff P.A P.rem hrem m _).mpr (Or.inr hh_act), Nat.lt_succ_self _⟩
  · have hne : x ≠ stepXNew P.A r' m := fun he => hnot (he ▸ hold)
    simp only [hne, ↓reduceIte]
    obtain ⟨hp_le, hp_act, hrk⟩ := P.active_par x hx1 hxn hold
    have hp_ne : P.par x ≠ stepXNew P.A r' m := fun he => hnot (he ▸ hp_act)
    rw [ite_false_tc hp_ne]
    exact ⟨hp_le, (step_active_iff P.A P.rem hrem m _).mpr (Or.inr hp_act), hrk⟩

private theorem step_diff_valid {n r' : Nat} (P : PartialGPT n) (hrem : P.rem = r' + 1)
    (m : CMove) (hdom : stepDomProp n P.hL P.hR m)
    (x : Nat) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hact' : Active (stepA P.A m) r' x) :
    let xNew := stepXNew P.A r' m
    let hHost := stepHost P.hL P.hR m
    let par' := fun z => if z = xNew then hHost else P.par z
    let dLo' := stepDLo P.dLo m
    1 ≤ natDist x (par' x) ∧ natDist x (par' x) ≤ n ∧
      (natDist x (par' x) < dLo' ∨ dLo' + r' ≤ natDist x (par' x)) := by
  obtain ⟨_, _, _, hdist_new, ⟨hd1_new, hdn_new, _, _⟩, _⟩ := step_host_props P hrem m hdom
  have hnot := step_not_old P.A P.rem hrem m
  dsimp only
  rcases (step_active_iff P.A P.rem hrem m x).mp hact' with rfl | hold
  · simp only [↓reduceIte, hdist_new]
    refine ⟨hd1_new, hdn_new, ?_⟩
    cases m <;> dsimp [stepDLo, stepDNew] <;> omega
  · have hne : x ≠ stepXNew P.A r' m := fun he => hnot (he ▸ hold)
    rw [ite_false_tc hne]
    obtain ⟨hd1, hdn, hdrng⟩ := P.diff_valid x hx1 hxn hold
    refine ⟨hd1, hdn, ?_⟩
    cases m <;> dsimp [stepDLo] <;> omega

private theorem step_diff_surj {n r' : Nat} (P : PartialGPT n) (hrem : P.rem = r' + 1)
    (m : CMove) (hdom : stepDomProp n P.hL P.hR m)
    (d : Nat) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hdrng' : d < stepDLo P.dLo m ∨ stepDLo P.dLo m + r' ≤ d) :
    let xNew := stepXNew P.A r' m
    let hHost := stepHost P.hL P.hR m
    let par' := fun z => if z = xNew then hHost else P.par z
    ∃ x, 1 ≤ x ∧ x ≤ n ∧ Active (stepA P.A m) r' x ∧ natDist x (par' x) = d := by
  obtain ⟨⟨hx1_new, hxn_new⟩, _, _, hdist_new, _, _⟩ := step_host_props P hrem m hdom
  have hnot := step_not_old P.A P.rem hrem m
  dsimp only
  by_cases hdeq : d = stepDNew P.dLo r' m
  · subst hdeq
    exact ⟨stepXNew P.A r' m, hx1_new, hxn_new,
      (step_active_iff P.A P.rem hrem m _).mpr (Or.inl rfl),
      by simp [hdist_new]⟩
  · have hdrng_old : d < P.dLo ∨ P.dLo + P.rem ≤ d := by
      cases m <;> dsimp [stepDLo, stepDNew] at hdrng' hdeq <;> omega
    obtain ⟨x, hx1, hxn, hold, hdist⟩ := P.diff_surj d hd1 hdn hdrng_old
    have hne : x ≠ stepXNew P.A r' m := fun he => hnot (he ▸ hold)
    exact ⟨x, hx1, hxn, (step_active_iff P.A P.rem hrem m x).mpr (Or.inr hold),
      by simp [hne, hdist]⟩

private theorem step_diff_inj {n r' : Nat} (P : PartialGPT n) (hrem : P.rem = r' + 1)
    (m : CMove) (hdom : stepDomProp n P.hL P.hR m)
    (x y : Nat) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hactx : Active (stepA P.A m) r' x) (hacty : Active (stepA P.A m) r' y) :
    let xNew := stepXNew P.A r' m
    let hHost := stepHost P.hL P.hR m
    let par' := fun z => if z = xNew then hHost else P.par z
    natDist x (par' x) = natDist y (par' y) → x = y := by
  obtain ⟨_, _, _, hdist_new, ⟨_, _, hd_lo, hd_hi⟩, _⟩ := step_host_props P hrem m hdom
  have hnot := step_not_old P.A P.rem hrem m
  dsimp only
  intro hdist
  rcases (step_active_iff P.A P.rem hrem m x).mp hactx with rfl | holdx
  · rcases (step_active_iff P.A P.rem hrem m y).mp hacty with rfl | holdy
    · rfl
    · have hyne : y ≠ stepXNew P.A r' m := fun he => hnot (he ▸ holdy)
      simp only [↓reduceIte, hyne, hdist_new] at hdist
      have hdr := (P.diff_valid y hy1 hyn holdy).2.2
      omega
  · have hxne : x ≠ stepXNew P.A r' m := fun he => hnot (he ▸ holdx)
    rcases (step_active_iff P.A P.rem hrem m y).mp hacty with rfl | holdy
    · simp only [hxne, ↓reduceIte, hdist_new] at hdist
      have hdr := (P.diff_valid x hx1 hxn holdx).2.2
      omega
    · have hyne : y ≠ stepXNew P.A r' m := fun he => hnot (he ▸ holdy)
      simp only [hxne, hyne, ↓reduceIte] at hdist
      exact P.diff_inj x y hx1 hxn hy1 hyn holdx holdy hdist

private theorem step_cross_old_iff {A rem r' dLo x px dist : Nat}
    (hrem : rem = r' + 1) (m : CMove)
    (hold : x < A ∨ A + rem ≤ x)
    (hp_act : px < A ∨ A + rem ≤ px)
    (hdr : dist < dLo ∨ dLo + rem ≤ dist)
    (hiff : ((x < A ∧ A + rem ≤ px) ∨ (px < A ∧ A + rem ≤ x)) ↔ dLo + rem ≤ dist) :
    (((x < stepA A m ∧ stepA A m + r' ≤ px) ∨ (px < stepA A m ∧ stepA A m + r' ≤ x)) ↔
      stepDLo dLo m + r' ≤ dist) := by
  subst hrem
  have hlhs :
      ((x < stepA A m ∧ stepA A m + r' ≤ px) ∨ (px < stepA A m ∧ stepA A m + r' ≤ x)) ↔
      ((x < A ∧ A + (r' + 1) ≤ px) ∨ (px < A ∧ A + (r' + 1) ≤ x)) := by
    cases m <;> dsimp [stepA] <;> exact ⟨fun h => by omega, fun h => by omega⟩
  have hrhs : (stepDLo dLo m + r' ≤ dist) ↔ (dLo + (r' + 1) ≤ dist) := by
    cases m <;> dsimp [stepDLo] <;> exact ⟨fun h => by omega, fun h => by omega⟩
  exact hlhs.trans (hiff.trans hrhs.symm)

private theorem step_cross_iff {n r' : Nat} (P : PartialGPT n) (hrem : P.rem = r' + 1)
    (m : CMove) (hdom : stepDomProp n P.hL P.hR m)
    (x : Nat) (hx1 : 1 ≤ x) (hxn : x ≤ n) (hact' : Active (stepA P.A m) r' x) :
    let A' := stepA P.A m
    let dLo' := stepDLo P.dLo m
    let xNew := stepXNew P.A r' m
    let hHost := stepHost P.hL P.hR m
    let par' := fun z => if z = xNew then hHost else P.par z
    (((x < A' ∧ A' + r' ≤ par' x) ∨ (par' x < A' ∧ A' + r' ≤ x)) ↔
      dLo' + r' ≤ natDist x (par' x)) := by
  obtain ⟨_, _, _, hdist_new, _, hcross_new⟩ := step_host_props P hrem m hdom
  have hnot := step_not_old P.A P.rem hrem m
  dsimp only
  rcases (step_active_iff P.A P.rem hrem m x).mp hact' with rfl | hold
  · simp only [↓reduceIte, hdist_new]
    exact hcross_new
  · have hne : x ≠ stepXNew P.A r' m := fun he => hnot (he ▸ hold)
    rw [ite_false_tc hne]
    exact step_cross_old_iff hrem m hold
      (P.active_par x hx1 hxn hold).2.1
      (P.diff_valid x hx1 hxn hold).2.2
      (P.cross_iff x hx1 hxn hold)

/-- **Lemma 1 (`PartialGPT.step`)**: Execute one of the four boundary-preserving moves
    (`U`, `D`, `R`, `L`) on `P : PartialGPT n` when `P.rem = r' + 1`, preserving all graceful
    and `k`-cut crossing invariants! -/
def PartialGPT.step {n r' : Nat} (P : PartialGPT n) (hrem : P.rem = r' + 1) (m : CMove)
    (hdom : stepDomProp n P.hL P.hR m) : PartialGPT n :=
  { A := stepA P.A m
    rem := r'
    dLo := stepDLo P.dLo m
    hL := stepHL P.hL m
    hR := stepHR P.hR m
    par := fun x => if x = stepXNew P.A r' m then stepHost P.hL P.hR m else P.par x
    rank := fun x => if x = stepXNew P.A r' m then P.rank (stepHost P.hL P.hR m) + 1 else P.rank x
    hA_pos := by have := P.hA_pos; cases m <;> dsimp [stepA] <;> omega
    hB_le := by have := P.hB_le; cases m <;> dsimp [stepA] <;> omega
    hd_pos := by have := P.hd_pos; cases m <;> dsimp [stepDLo] <;> omega
    hd_le := by have := P.hd_le; cases m <;> dsimp [stepDLo] <;> omega
    hcurL := by have := P.hcurL; cases m <;> dsimp [stepHL, stepDLo, stepA] <;> omega
    hcurR := by have := P.hcurR; cases m <;> dsimp [stepHR, stepDLo, stepA] <;> omega
    par_zero := by
      have h0 : 0 ≠ stepXNew P.A r' m := by have := P.hA_pos; cases m <;> dsimp [stepXNew] <;> omega
      rw [ite_false_tc h0]; exact P.par_zero
    rank_zero := by
      have h0 : 0 ≠ stepXNew P.A r' m := by have := P.hA_pos; cases m <;> dsimp [stepXNew] <;> omega
      rw [ite_false_tc h0]; exact P.rank_zero
    vacant_par := fun x hx1 hx2 => by
      have hne : x ≠ stepXNew P.A r' m := by
        cases m <;> dsimp [stepA, stepXNew] at hx1 hx2 ⊢ <;> omega
      rw [ite_false_tc hne]
      apply P.vacant_par x <;> (cases m <;> dsimp [stepA] at hx1 hx2 <;> omega)
    active_par := step_active_par P hrem m hdom
    diff_valid := step_diff_valid P hrem m hdom
    diff_surj := step_diff_surj P hrem m hdom
    diff_inj := step_diff_inj P hrem m hdom
    cross_iff := step_cross_iff P hrem m hdom }

/-- Convert a completed `PartialGPT n` (`rem = 0`) directly into a `0`-rooted `GracefulParentTree n`! -/
def PartialGPT.toGracefulParentTree {n : Nat} (P : PartialGPT n) (hrem : P.rem = 0) :
    GracefulParentTree n :=
  have hact_all : ∀ x, Active P.A P.rem x := fun x => by unfold Active; omega
  { root := ⟨0, Nat.zero_lt_succ n⟩
    par := fun v =>
      if hv : v.val = 0 then ⟨0, Nat.zero_lt_succ n⟩
      else ⟨P.par v.val, Nat.lt_succ_of_le (P.active_par v.val (by omega) (by omega) (hact_all v.val)).1⟩
    par_root := by simp
    rank := fun v => P.rank v.val
    rank_lt := fun v hne => by
      have hv0 : v.val ≠ 0 := fun h => hne (Fin.ext h)
      simp only [hv0, ↓reduceDIte]
      exact (P.active_par v.val (by omega) (by omega) (hact_all v.val)).2.2
    edge_diff_bij := fun d hd1 hdn => by
      obtain ⟨x, hx1, hxn, _, hdist⟩ :=
        P.diff_surj d hd1 hdn (by omega)
      have hx0 : x ≠ 0 := by omega
      refine ⟨⟨x, Nat.lt_succ_of_le hxn⟩, fun h => hx0 (congrArg Fin.val h), ?_, ?_⟩
      · simp [hx0, hdist]
      · intro v' hv' hdist'
        have hv0 : v'.val ≠ 0 := fun h => hv' (Fin.ext h)
        simp only [hv0, ↓reduceDIte] at hdist'
        apply Fin.ext
        exact P.diff_inj v'.val x (by omega) (by omega) hx1 hxn
          (hact_all v'.val) (hact_all x) (hdist'.trans hdist.symm) }

private def unshiftAt (g0 L y : Nat) : Nat :=
  if y < g0 then y else y - L

private theorem shift_unshiftAt {g0 m L y : Nat} (hg0 : 1 ≤ g0) (hB : g0 ≤ m + 1)
    (hy : Active g0 L y) :
    shiftAt g0 L (unshiftAt g0 L y) = y ∧
      (1 ≤ y → y ≤ m + L → 1 ≤ unshiftAt g0 L y ∧ unshiftAt g0 L y ≤ m) := by
  unfold Active at hy
  unfold unshiftAt
  by_cases hlt : y < g0
  · rw [ite_true_tc hlt, shiftAt_lt hlt]
    exact ⟨rfl, fun h1 _ => ⟨h1, by omega⟩⟩
  · rw [ite_false_tc hlt, shiftAt_ge (by omega)]
    exact ⟨by omega, fun _ h2 => ⟨by omega, by omega⟩⟩

private theorem unshiftAt_shift (g0 L x : Nat) :
    unshiftAt g0 L (shiftAt g0 L x) = x ∧ Active g0 L (shiftAt g0 L x) := by
  unfold unshiftAt shiftAt
  by_cases hx : x < g0
  · rw [ite_true_tc hx, ite_true_tc hx]; exact ⟨rfl, Or.inl hx⟩
  · rw [ite_false_tc hx, ite_false_tc (by omega)]; exact ⟨by omega, Or.inr (by omega)⟩

private theorem natDist_shiftAt_cross_eq {g0 L x y : Nat}
    (hc : (x < g0 ∧ g0 ≤ y) ∨ (y < g0 ∧ g0 ≤ x)) :
    natDist (shiftAt g0 L x) (shiftAt g0 L y) = natDist x y + L := by
  rcases hc with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rw [shiftAt_lt hx, shiftAt_ge hy]
    unfold natDist
    rw [ite_true_tc (by omega), ite_true_tc (by omega)]
    omega
  · rw [shiftAt_ge hx, shiftAt_lt hy]
    unfold natDist
    rw [ite_false_tc (by omega), ite_false_tc (by omega)]
    omega

private theorem natDist_shiftAt_same_eq {g0 L x y : Nat}
    (hnc : ¬((x < g0 ∧ g0 ≤ y) ∨ (y < g0 ∧ g0 ≤ x))) :
    natDist (shiftAt g0 L x) (shiftAt g0 L y) = natDist x y := by
  by_cases hx : x < g0
  · have hy : y < g0 := by omega
    rw [shiftAt_lt hx, shiftAt_lt hy]
  · have hy : g0 ≤ y := by omega
    have hx' : g0 ≤ x := by omega
    rw [shiftAt_ge hx', shiftAt_ge hy]
    unfold natDist
    by_cases hxy : x ≤ y
    · rw [ite_true_tc (by omega), ite_true_tc hxy]; omega
    · rw [ite_false_tc (by omega), ite_false_tc hxy]; omega

private theorem shiftAt_cross_iff (g0 L x p : Nat) :
    ((shiftAt g0 L x < g0 ∧ g0 + L ≤ shiftAt g0 L p) ∨
     (shiftAt g0 L p < g0 ∧ g0 + L ≤ shiftAt g0 L x)) ↔
    ((x < g0 ∧ g0 ≤ p) ∨ (p < g0 ∧ g0 ≤ x)) := by
  unfold shiftAt
  split <;> split <;> exact ⟨fun h => by omega, fun h => by omega⟩

/-- **Lemma 4 (`PartialGPT.stretch`)**:
    When Stage 2 finishes (`P.rem = 0`, giving interior `k`-cut `(g0, k) = (P.A, P.dLo)`),
    shifting all labels `≥ g0` upward by `L` creates a collision-free `PartialGPT (m + L)`
    with vacant interval `[g0, g0 + L)`, missing differences `[k, k + L)`, and cursors
    `(P.hL, P.hR + L)`! -/
def PartialGPT.stretch {m : Nat} (P : PartialGPT m) (hrem : P.rem = 0) (L : Nat) :
    PartialGPT (m + L) :=
  have hact0 : ∀ x, Active P.A P.rem x := fun x => by unfold Active; omega
  have hA_pos : 1 ≤ P.A := P.hA_pos
  have hd_pos : 1 ≤ P.dLo := P.hd_pos
  have hA_le : P.A ≤ m + 1 := by have := P.hB_le; omega
  have hd_le0 : P.dLo ≤ m + 1 := by have := P.hd_le; omega
  { A := P.A
    rem := L
    dLo := P.dLo
    hL := P.hL
    hR := P.hR + (L : Int)
    par := fun y =>
      if P.A ≤ y ∧ y < P.A + L then 0
      else shiftAt P.A L (P.par (unshiftAt P.A L y))
    rank := fun y =>
      if P.A ≤ y ∧ y < P.A + L then 0
      else P.rank (unshiftAt P.A L y)
    hA_pos := hA_pos
    hB_le := by omega
    hd_pos := hd_pos
    hd_le := by omega
    hcurL := P.hcurL
    hcurR := by have h := P.hcurR; rw [hrem] at h; omega
    par_zero := by
      rw [ite_false_tc (by omega)]
      have hu0 : unshiftAt P.A L 0 = 0 := ite_true_tc hA_pos _ _
      rw [hu0, P.par_zero, shiftAt_lt hA_pos]
    rank_zero := by
      rw [ite_false_tc (by omega)]
      have hu0 : unshiftAt P.A L 0 = 0 := ite_true_tc hA_pos _ _
      rw [hu0, P.rank_zero]
    vacant_par := fun y hy1 hy2 => ite_true_tc ⟨hy1, hy2⟩ _ _
    active_par := fun y hy1 hyn hact => by
      have hnv : ¬(P.A ≤ y ∧ y < P.A + L) := by unfold Active at hact; omega
      simp only [ite_false_tc hnv]
      obtain ⟨_, hx_rng⟩ := shift_unshiftAt hA_pos hA_le hact
      obtain ⟨hx1, hxm⟩ := hx_rng hy1 hyn
      obtain ⟨hp_le, _, hrk⟩ := P.active_par (unshiftAt P.A L y) hx1 hxm (hact0 _)
      obtain ⟨hu_p, hact_p⟩ := unshiftAt_shift P.A L (P.par (unshiftAt P.A L y))
      have hnv_p : ¬(P.A ≤ shiftAt P.A L (P.par (unshiftAt P.A L y)) ∧
                      shiftAt P.A L (P.par (unshiftAt P.A L y)) < P.A + L) := by
        unfold Active at hact_p; omega
      rw [ite_false_tc hnv_p, hu_p]
      exact ⟨by unfold shiftAt; split <;> omega, hact_p, hrk⟩
    diff_valid := fun y hy1 hyn hact => by
      have hnv : ¬(P.A ≤ y ∧ y < P.A + L) := by unfold Active at hact; omega
      rw [ite_false_tc hnv]
      obtain ⟨hsy, hx_rng⟩ := shift_unshiftAt hA_pos hA_le hact
      obtain ⟨hx1, hxm⟩ := hx_rng hy1 hyn
      obtain ⟨hd1, hdm, _⟩ := P.diff_valid (unshiftAt P.A L y) hx1 hxm (hact0 _)
      have hcr := P.cross_iff (unshiftAt P.A L y) hx1 hxm (hact0 _)
      rw [hrem, Nat.add_zero] at hcr
      have hdist_y :
          natDist y (shiftAt P.A L (P.par (unshiftAt P.A L y))) =
          natDist (shiftAt P.A L (unshiftAt P.A L y))
                  (shiftAt P.A L (P.par (unshiftAt P.A L y))) :=
        congrArg (fun z => natDist z _) hsy.symm
      rw [hdist_y]
      by_cases hc :
          (unshiftAt P.A L y < P.A ∧ P.A ≤ P.par (unshiftAt P.A L y)) ∨
          (P.par (unshiftAt P.A L y) < P.A ∧ P.A ≤ unshiftAt P.A L y)
      · have hge_k := hcr.mp hc
        rw [natDist_shiftAt_cross_eq hc]
        exact ⟨by omega, by omega, Or.inr (by omega)⟩
      · have hlt_k : ¬(P.dLo ≤ natDist (unshiftAt P.A L y) (P.par (unshiftAt P.A L y))) :=
          fun hle => hc (hcr.mpr hle)
        rw [natDist_shiftAt_same_eq hc]
        exact ⟨hd1, by omega, Or.inl (by omega)⟩
    diff_surj := fun d hd1 hdn hdrng => by
      by_cases hdk : d < P.dLo
      · have hdm : d ≤ m := by omega
        obtain ⟨x, hx1, hxm, _, hdist⟩ := P.diff_surj d hd1 hdm (Or.inl hdk)
        have hcr := P.cross_iff x hx1 hxm (hact0 x)
        rw [hrem, Nat.add_zero] at hcr
        have hnc : ¬((x < P.A ∧ P.A ≤ P.par x) ∨ (P.par x < P.A ∧ P.A ≤ x)) :=
          fun hc => by have := hcr.mp hc; omega
        obtain ⟨hu_x, hact_x⟩ := unshiftAt_shift P.A L x
        have hnv_x : ¬(P.A ≤ shiftAt P.A L x ∧ shiftAt P.A L x < P.A + L) := by
          unfold Active at hact_x; omega
        refine ⟨shiftAt P.A L x, by unfold shiftAt; split <;> omega,
                by unfold shiftAt; split <;> omega, hact_x, ?_⟩
        rw [ite_false_tc hnv_x, hu_x, natDist_shiftAt_same_eq hnc, hdist]
      · have hd_ge : P.dLo + L ≤ d := by omega
        obtain ⟨x, hx1, hxm, _, hdist⟩ :=
          P.diff_surj (d - L) (by omega) (by omega) (Or.inr (by rw [hrem]; omega))
        have hcr := P.cross_iff x hx1 hxm (hact0 x)
        rw [hrem, Nat.add_zero] at hcr
        have hc : (x < P.A ∧ P.A ≤ P.par x) ∨ (P.par x < P.A ∧ P.A ≤ x) :=
          hcr.mpr (by omega)
        obtain ⟨hu_x, hact_x⟩ := unshiftAt_shift P.A L x
        have hnv_x : ¬(P.A ≤ shiftAt P.A L x ∧ shiftAt P.A L x < P.A + L) := by
          unfold Active at hact_x; omega
        refine ⟨shiftAt P.A L x, by unfold shiftAt; split <;> omega,
                by unfold shiftAt; split <;> omega, hact_x, ?_⟩
        rw [ite_false_tc hnv_x, hu_x, natDist_shiftAt_cross_eq hc, hdist]
        omega
    diff_inj := fun y1 y2 hy1_1 hy1_n hy2_1 hy2_n hact1 hact2 hdist => by
      have hnv1 : ¬(P.A ≤ y1 ∧ y1 < P.A + L) := by unfold Active at hact1; omega
      have hnv2 : ¬(P.A ≤ y2 ∧ y2 < P.A + L) := by unfold Active at hact2; omega
      rw [ite_false_tc hnv1, ite_false_tc hnv2] at hdist
      obtain ⟨hsy1, hxr1⟩ := shift_unshiftAt hA_pos hA_le hact1
      obtain ⟨hsy2, hxr2⟩ := shift_unshiftAt hA_pos hA_le hact2
      obtain ⟨hx1_1, hx1_m⟩ := hxr1 hy1_1 hy1_n
      obtain ⟨hx2_1, hx2_m⟩ := hxr2 hy2_1 hy2_n
      have hval : ∀ x : Nat, 1 ≤ x → x ≤ m →
          natDist (shiftAt P.A L x) (shiftAt P.A L (P.par x)) =
            if P.dLo ≤ natDist x (P.par x) then natDist x (P.par x) + L
            else natDist x (P.par x) := by
        intro x hx1 hxm
        have hcr := P.cross_iff x hx1 hxm (hact0 x)
        rw [hrem, Nat.add_zero] at hcr
        by_cases hk : P.dLo ≤ natDist x (P.par x)
        · rw [ite_true_tc hk]; exact natDist_shiftAt_cross_eq (hcr.mpr hk)
        · rw [ite_false_tc hk]; exact natDist_shiftAt_same_eq (fun hc => hk (hcr.mp hc))
      have hd1_eq :
          natDist y1 (shiftAt P.A L (P.par (unshiftAt P.A L y1))) =
          natDist (shiftAt P.A L (unshiftAt P.A L y1))
                  (shiftAt P.A L (P.par (unshiftAt P.A L y1))) :=
        congrArg (fun z => natDist z _) hsy1.symm
      have hd2_eq :
          natDist y2 (shiftAt P.A L (P.par (unshiftAt P.A L y2))) =
          natDist (shiftAt P.A L (unshiftAt P.A L y2))
                  (shiftAt P.A L (P.par (unshiftAt P.A L y2))) :=
        congrArg (fun z => natDist z _) hsy2.symm
      rw [hd1_eq, hd2_eq,
          hval (unshiftAt P.A L y1) hx1_1 hx1_m,
          hval (unshiftAt P.A L y2) hx2_1 hx2_m] at hdist
      have hd_eq :
          natDist (unshiftAt P.A L y1) (P.par (unshiftAt P.A L y1)) =
          natDist (unshiftAt P.A L y2) (P.par (unshiftAt P.A L y2)) := by
        split at hdist <;> split at hdist <;> omega
      have hx_eq := P.diff_inj _ _ hx1_1 hx1_m hx2_1 hx2_m (hact0 _) (hact0 _) hd_eq
      rw [← hsy1, ← hsy2, hx_eq]
    cross_iff := fun y hy1 hyn hact => by
      have hnv : ¬(P.A ≤ y ∧ y < P.A + L) := by unfold Active at hact; omega
      rw [ite_false_tc hnv]
      obtain ⟨hsy, hxr⟩ := shift_unshiftAt hA_pos hA_le hact
      obtain ⟨hx1, hxm⟩ := hxr hy1 hyn
      have hcr := P.cross_iff (unshiftAt P.A L y) hx1 hxm (hact0 _)
      rw [hrem, Nat.add_zero] at hcr
      have hd_eq :
          natDist y (shiftAt P.A L (P.par (unshiftAt P.A L y))) =
          natDist (shiftAt P.A L (unshiftAt P.A L y))
                  (shiftAt P.A L (P.par (unshiftAt P.A L y))) :=
        congrArg (fun z => natDist z _) hsy.symm
      have hlhs_eq :
          ((y < P.A ∧ P.A + L ≤ shiftAt P.A L (P.par (unshiftAt P.A L y))) ∨
           (shiftAt P.A L (P.par (unshiftAt P.A L y)) < P.A ∧ P.A + L ≤ y)) =
          ((shiftAt P.A L (unshiftAt P.A L y) < P.A ∧
              P.A + L ≤ shiftAt P.A L (P.par (unshiftAt P.A L y))) ∨
           (shiftAt P.A L (P.par (unshiftAt P.A L y)) < P.A ∧
              P.A + L ≤ shiftAt P.A L (unshiftAt P.A L y))) :=
        congrArg (fun z =>
          (z < P.A ∧ P.A + L ≤ shiftAt P.A L (P.par (unshiftAt P.A L y))) ∨
          (shiftAt P.A L (P.par (unshiftAt P.A L y)) < P.A ∧ P.A + L ≤ z)) hsy.symm
      rw [hd_eq, hlhs_eq, shiftAt_cross_iff]
      by_cases hc :
          (unshiftAt P.A L y < P.A ∧ P.A ≤ P.par (unshiftAt P.A L y)) ∨
          (P.par (unshiftAt P.A L y) < P.A ∧ P.A ≤ unshiftAt P.A L y)
      · have hk_le := hcr.mp hc
        rw [natDist_shiftAt_cross_eq hc]
        exact ⟨fun _ => by omega, fun _ => hc⟩
      · have hk_nle : ¬(P.dLo ≤ natDist (unshiftAt P.A L y) (P.par (unshiftAt P.A L y))) :=
          fun hle => hc (hcr.mpr hle)
        rw [natDist_shiftAt_same_eq hc]
        exact ⟨fun h => absurd h hc, fun h => absurd (by omega) hk_nle⟩ }

/-! ### Sorted Children List (`childrenIn`) & Multi-Step Walk Execution (`execWalk`) -/

/-- Strictly sorted list of vertices `x ∈ [lo, lo + len)` attached to parent `h` (`par x = h`). -/
def childrenIn (par : Nat → Nat) (lo len h : Nat) : List Nat :=
  (List.range' lo len).filter (fun x => par x == h)

theorem childrenIn_nodup (par : Nat → Nat) (lo len h : Nat) :
    (childrenIn par lo len h).Nodup :=
  (List.nodup_range').filter _

theorem childrenIn_mem {par : Nat → Nat} {lo len h x : Nat}
    (hx : x ∈ childrenIn par lo len h) :
    lo ≤ x ∧ x < lo + len ∧ par x = h := by
  unfold childrenIn at hx
  obtain ⟨hr, hp⟩ := List.mem_filter.mp hx
  rw [List.mem_range'] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  exact ⟨by omega, by omega, beq_iff_eq.mp hp⟩

private theorem range'_succ_right (a r : Nat) :
    List.range' a (r + 1) = List.range' a r ++ [a + r] := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
      change a :: List.range' (a + 1) (r + 1) = a :: (List.range' (a + 1) r ++ [a + (r + 1)])
      rw [ih (a + 1), Nat.add_assoc, Nat.add_comm 1 r]

/-- Pure parent-pointer & cursor mirror of `PartialGPT` for compositional sub-walk reasoning. -/
structure SimParState where
  A : Nat
  rem : Nat
  hL : Int
  hR : Int
  par : Nat → Nat

def PartialGPT.toSimPar {n : Nat} (P : PartialGPT n) : SimParState :=
  { A := P.A, rem := P.rem, hL := P.hL, hR := P.hR, par := P.par }

def simParStep (s : SimParState) (m : CMove) : SimParState :=
  let r' := s.rem - 1
  let xNew := match m with | .U | .L => s.A + r' | .D | .R => s.A
  let hHost := match m with | .U | .D => s.hL.toNat | .R | .L => s.hR.toNat
  let A' := match m with | .U | .L => s.A | .D | .R => s.A + 1
  let hL' := match m with | .U | .D => s.hL | .R => s.hL + 1 | .L => s.hL - 1
  let hR' := match m with | .R | .L => s.hR | .U => s.hR - 1 | .D => s.hR + 1
  { A := A', rem := r', hL := hL', hR := hR',
    par := fun x => if x = xNew then hHost else s.par x }

def simParWalk (s : SimParState) : List CMove → SimParState
  | [] => s
  | m :: ms => simParWalk (simParStep s m) ms

theorem simParWalk_append (s : SimParState) (xs ys : List CMove) :
    simParWalk s (xs ++ ys) = simParWalk (simParWalk s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons m ms ih => exact ih (simParStep s m)

theorem simParWalk_spec :
    (path : List CMove) → (s : SimParState) → (aL bR : Nat) →
    {u v u' v' : Int} → {qL qR zL zR : List Nat} →
    simWalk u v qL qR path = some (u', v', zL, zR) →
    qL.sum + qR.sum = s.rem →
    s.hL = (aL : Int) + u → s.hR = (bR : Int) - v →
    let s' := simParWalk s path
    s'.rem = zL.sum + zR.sum ∧
    s.A ≤ s'.A ∧ s'.A + s'.rem ≤ s.A + s.rem ∧
    s'.hL = (aL : Int) + u' ∧ s'.hR = (bR : Int) - v' ∧
    (∀ x, (x < s.A ∨ s.A + s.rem ≤ x) → s'.par x = s.par x)
  | [], s, _, _, _, _, _, _, _, _, _, _, hw, hrem, hhL, hhR => by
      simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hrem.symm, Nat.le_refl _, Nat.le_refl _, hhL, hhR, fun _ _ => rfl⟩
  | m :: ms, s, aL, bR, u, v, u', v', qL, qR, zL, zR, hw, hrem, hhL, hhR => by
      dsimp [simWalk, simParWalk] at hw ⊢
      cases hst : simStep u v qL qR m with
      | none => rw [hst] at hw; cases hw
      | some st1 =>
          rcases st1 with ⟨u1, v1, qL1, qR1⟩
          rw [hst] at hw
          have h1 :
              let s1 := simParStep s m
              qL1.sum + qR1.sum = s1.rem ∧
              s.A ≤ s1.A ∧ s1.A + s1.rem ≤ s.A + s.rem ∧
              s1.hL = (aL : Int) + u1 ∧ s1.hR = (bR : Int) - v1 ∧
              (∀ x, (x < s.A ∨ s.A + s.rem ≤ x) → s1.par x = s.par x) := by
            cases m <;> dsimp [simStep] at hst
            · by_cases hu : 0 ≤ u
              · rw [ite_true_tc hu] at hst
                cases hd : decAt qL u.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨_, _, _, _, _, _, hsum, _⟩ := decAt_spec hd
                    dsimp [simParStep]
                    refine ⟨by omega, by omega, by omega, hhL, by omega, fun x hx => ?_⟩
                    rw [ite_false_tc (by omega)]
              · rw [ite_false_tc hu] at hst; cases hst
            · by_cases hu : 0 ≤ u
              · rw [ite_true_tc hu] at hst
                cases hd : decAt qL u.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨_, _, _, _, _, _, hsum, _⟩ := decAt_spec hd
                    dsimp [simParStep]
                    refine ⟨by omega, by omega, by omega, hhL, by omega, fun x hx => ?_⟩
                    rw [ite_false_tc (by omega)]
              · rw [ite_false_tc hu] at hst; cases hst
            · by_cases hv : 0 ≤ v
              · rw [ite_true_tc hv] at hst
                cases hd : decAt qR v.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨_, _, _, _, _, _, hsum, _⟩ := decAt_spec hd
                    dsimp [simParStep]
                    refine ⟨by omega, by omega, by omega, by omega, hhR, fun x hx => ?_⟩
                    rw [ite_false_tc (by omega)]
              · rw [ite_false_tc hv] at hst; cases hst
            · by_cases hv : 0 ≤ v
              · rw [ite_true_tc hv] at hst
                cases hd : decAt qR v.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨_, _, _, _, _, _, hsum, _⟩ := decAt_spec hd
                    dsimp [simParStep]
                    refine ⟨by omega, by omega, by omega, by omega, hhR, fun x hx => ?_⟩
                    rw [ite_false_tc (by omega)]
              · rw [ite_false_tc hv] at hst; cases hst
          obtain ⟨hrem1, hA1, hB1, hhL1, hhR1, hpar1⟩ := h1
          obtain ⟨hrem', hA', hB', hhL', hhR', hpar'⟩ :=
            simParWalk_spec ms (simParStep s m) aL bR hw hrem1 hhL1 hhR1
          exact ⟨hrem', Nat.le_trans hA1 hA', Nat.le_trans hB' hB1, hhL', hhR',
            fun x hx => (hpar' x (by omega)).trans (hpar1 x hx)⟩

/-- **Master Walk Execution Theorem (`PartialGPT.execWalk`)**:
    Running any valid `simWalk u v qL qR path = some (u', v', zL, zR)` on `P : PartialGPT n`
    with `qL.sum + qR.sum = P.rem`, `1 ≤ aL`, `aL + qL.length ≤ P.A`, `qR.length ≤ bR`,
    `P.A + P.rem + qR.length ≤ bR + 1`, `bR ≤ n`, `P.hL = aL + u`, `P.hR = bR - v`:
    1. Produces `P' : PartialGPT n` with `P'.rem = zL.sum + zR.sum`, `P'.hL = aL + u'`,
       `P'.hR = bR - v'`, `[P'.A, P'.A + P'.rem) ⊆ [P.A, P.A + P.rem)`, and
       `P'.toSimPar = simParWalk P.toSimPar path`;
    2. Leaves `P'.par x = P.par x` for every `x ∉ [P.A, P.A + P.rem)`;
    3. Attaches exactly `qL[i] - zL[i]` vertices in `[P.A, P.A + P.rem)` to `aL + i`
       (`i < qL.length`), `qR[j] - zR[j]` vertices in `[P.A, P.A + P.rem)` to `bR - j`
       (`j < qR.length`), and `0` vertices in `[P.A, P.A + P.rem)` to any other `h ≥ 1`! -/
theorem PartialGPT.execWalk :
    (path : List CMove) → {n : Nat} → (P : PartialGPT n) →
    (aL bR : Nat) → {u v u' v' : Int} → {qL qR zL zR : List Nat} →
    simWalk u v qL qR path = some (u', v', zL, zR) →
    qL.sum + qR.sum = P.rem →
    1 ≤ aL → aL + qL.length ≤ P.A →
    qR.length ≤ bR → P.A + P.rem + qR.length ≤ bR + 1 → bR ≤ n →
    P.hL = (aL : Int) + u → P.hR = (bR : Int) - v →
    ∃ P' : PartialGPT n,
      P'.toSimPar = simParWalk P.toSimPar path ∧
      P'.rem = zL.sum + zR.sum ∧
      P.A ≤ P'.A ∧ P'.A + P'.rem ≤ P.A + P.rem ∧
      P'.hL = (aL : Int) + u' ∧
      P'.hR = (bR : Int) - v' ∧
      (∀ x, (x < P.A ∨ P.A + P.rem ≤ x) → P'.par x = P.par x) ∧
      (∀ h, 1 ≤ h →
        (childrenIn P'.par P.A P.rem h).length =
          (if h < P.A then
             if aL ≤ h ∧ h < aL + qL.length then qL.getD (h - aL) 0 - zL.getD (h - aL) 0 else 0
           else
             if bR + 1 - qR.length ≤ h ∧ h ≤ bR then qR.getD (bR - h) 0 - zR.getD (bR - h) 0 else 0))
  | [], _, P, aL, bR, u, v, _, _, qL, qR, _, _, hw, hrem_sum, _, _, _, _, _, hhL, hhR => by
      simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨P, rfl, hrem_sum.symm, Nat.le_refl _, Nat.le_refl _, hhL, hhR,
              fun _ _ => rfl, fun h hh1 => ?_⟩
      have hemp : childrenIn P.par P.A P.rem h = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hx1, hx2, hpx⟩ := childrenIn_mem hx
        have hp0 := P.vacant_par x hx1 hx2
        omega
      rw [hemp]; dsimp
      split <;> split <;> simp
  | m :: ms, n, P, aL, bR, u, v, u', v', qL, qR, zL, zR, hw, hrem_sum,
    haL1, haL_le, hbR_q, hbR_lo, hbR_n, hhL, hhR => by
      dsimp [simWalk] at hw
      cases hst : simStep u v qL qR m with
      | none => rw [hst] at hw; cases hw
      | some st1 =>
          rcases st1 with ⟨u1, v1, qL1, qR1⟩
          rw [hst] at hw
          obtain ⟨hzL_len, hzR_len⟩ := simWalk_lengths hw
          have hstep_info :
              ∃ (r' : Nat) (hrem1 : P.rem = r' + 1)
                (hdom : stepDomProp n P.hL P.hR m),
                let P1 := P.step hrem1 m hdom
                qL1.sum + qR1.sum = P1.rem ∧
                qL1.length = qL.length ∧ qR1.length = qR.length ∧
                P.A ≤ P1.A ∧ P1.A + P1.rem ≤ P.A + P.rem ∧
                P1.hL = (aL : Int) + u1 ∧ P1.hR = (bR : Int) - v1 ∧
                ∃ (xNew hHost : Nat),
                  P.A ≤ xNew ∧ xNew < P.A + P.rem ∧ 1 ≤ hHost ∧
                  ((xNew = P.A ∧ P1.A = P.A + 1) ∨ (xNew = P.A + r' ∧ P1.A = P.A)) ∧
                  (∀ x, x < P1.A ∨ P1.A + P1.rem ≤ x →
                    P1.par x = if x = xNew then hHost else P.par x) ∧
                  (∀ x, P1.A ≤ x → x < P1.A + P1.rem → x ≠ xNew) ∧
                  ((hHost < P.A ∧ aL ≤ hHost ∧ hHost < aL + qL.length ∧
                      qL1.getD (hHost - aL) 0 + 1 = qL.getD (hHost - aL) 0 ∧
                      (∀ i, i ≠ hHost - aL → qL1.getD i 0 = qL.getD i 0) ∧ qR1 = qR) ∨
                   (P.A + P.rem ≤ hHost ∧ bR + 1 - qR.length ≤ hHost ∧ hHost ≤ bR ∧
                      qR1.getD (bR - hHost) 0 + 1 = qR.getD (bR - hHost) 0 ∧
                      (∀ j, j ≠ bR - hHost → qR1.getD j 0 = qR.getD j 0) ∧ qL1 = qL)) := by
            cases m <;> dsimp [simStep] at hst
            · by_cases hu : 0 ≤ u
              · rw [ite_true_tc hu] at hst
                cases hd : decAt qL u.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨hlt, hlen, hpos, hgd_eq, hgd_ne, _, hsum, _⟩ := decAt_spec hd
                    have hu_eq : (u.toNat : Int) = u := Int.toNat_of_nonneg hu
                    refine ⟨ys.sum + qR.sum, by omega, by dsimp [stepDomProp]; omega, ?_⟩
                    refine ⟨rfl, hlen, rfl, by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega, hhL,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      P.A + (ys.sum + qR.sum), P.hL.toNat,
                      by omega, by omega, by omega, Or.inr ⟨rfl, rfl⟩,
                      fun _ _ => rfl,
                      fun x _ hx2 => by dsimp [PartialGPT.step, stepA, stepHL, stepHR] at hx2; omega,
                      Or.inl ?_⟩
                    have hhost_eq : P.hL.toNat = aL + u.toNat := by omega
                    rw [hhost_eq]
                    have hsub : aL + u.toNat - aL = u.toNat := by omega
                    rw [hsub]
                    exact ⟨by omega, by omega, by omega, by omega, hgd_ne, rfl⟩
              · rw [ite_false_tc hu] at hst; cases hst
            · by_cases hu : 0 ≤ u
              · rw [ite_true_tc hu] at hst
                cases hd : decAt qL u.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨hlt, hlen, hpos, hgd_eq, hgd_ne, _, hsum, _⟩ := decAt_spec hd
                    have hu_eq : (u.toNat : Int) = u := Int.toNat_of_nonneg hu
                    refine ⟨ys.sum + qR.sum, by omega, by dsimp [stepDomProp]; omega, ?_⟩
                    refine ⟨rfl, hlen, rfl, by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega, hhL,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      P.A, P.hL.toNat,
                      by omega, by omega, by omega, Or.inl ⟨rfl, rfl⟩,
                      fun _ _ => rfl,
                      fun x hx1 _ => by dsimp [PartialGPT.step, stepA, stepHL, stepHR] at hx1; omega,
                      Or.inl ?_⟩
                    have hhost_eq : P.hL.toNat = aL + u.toNat := by omega
                    rw [hhost_eq]
                    have hsub : aL + u.toNat - aL = u.toNat := by omega
                    rw [hsub]
                    exact ⟨by omega, by omega, by omega, by omega, hgd_ne, rfl⟩
              · rw [ite_false_tc hu] at hst; cases hst
            · by_cases hv : 0 ≤ v
              · rw [ite_true_tc hv] at hst
                cases hd : decAt qR v.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨hlt, hlen, hpos, hgd_eq, hgd_ne, _, hsum, _⟩ := decAt_spec hd
                    have hv_eq : (v.toNat : Int) = v := Int.toNat_of_nonneg hv
                    refine ⟨qL.sum + ys.sum, by omega, by dsimp [stepDomProp]; omega, ?_⟩
                    refine ⟨rfl, rfl, hlen, by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega, hhR,
                      P.A, P.hR.toNat,
                      by omega, by omega, by omega, Or.inl ⟨rfl, rfl⟩,
                      fun _ _ => rfl,
                      fun x hx1 _ => by dsimp [PartialGPT.step, stepA, stepHL, stepHR] at hx1; omega,
                      Or.inr ?_⟩
                    have hhost_eq : P.hR.toNat = bR - v.toNat := by omega
                    rw [hhost_eq]
                    have hsub : bR - (bR - v.toNat) = v.toNat := by omega
                    rw [hsub]
                    exact ⟨by omega, by omega, by omega, by omega, hgd_ne, rfl⟩
              · rw [ite_false_tc hv] at hst; cases hst
            · by_cases hv : 0 ≤ v
              · rw [ite_true_tc hv] at hst
                cases hd : decAt qR v.toNat with
                | none => rw [hd] at hst; cases hst
                | some ys =>
                    rw [hd] at hst; injection hst with e
                    rcases Prod.mk.inj e with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, e3⟩
                    rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                    obtain ⟨hlt, hlen, hpos, hgd_eq, hgd_ne, _, hsum, _⟩ := decAt_spec hd
                    have hv_eq : (v.toNat : Int) = v := Int.toNat_of_nonneg hv
                    refine ⟨qL.sum + ys.sum, by omega, by dsimp [stepDomProp]; omega, ?_⟩
                    refine ⟨rfl, rfl, hlen, by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega,
                      by dsimp [PartialGPT.step, stepA, stepHL, stepHR]; omega, hhR,
                      P.A + (qL.sum + ys.sum), P.hR.toNat,
                      by omega, by omega, by omega, Or.inr ⟨rfl, rfl⟩,
                      fun _ _ => rfl,
                      fun x _ hx2 => by dsimp [PartialGPT.step, stepA, stepHL, stepHR] at hx2; omega,
                      Or.inr ?_⟩
                    have hhost_eq : P.hR.toNat = bR - v.toNat := by omega
                    rw [hhost_eq]
                    have hsub : bR - (bR - v.toNat) = v.toNat := by omega
                    rw [hsub]
                    exact ⟨by omega, by omega, by omega, by omega, hgd_ne, rfl⟩
              · rw [ite_false_tc hv] at hst; cases hst
          obtain ⟨r', hrem1, hdom, hsum1, hlenL1, hlenR1, hA_le1, hB_le1, hhL1, hhR1,
                  xNew, hHost, hx1_new, hx2_new, hhHost1, hstep_ends, hpar1_out, hne_new, hdelta⟩ := hstep_info
          let P1 := P.step hrem1 m hdom
          have hP1rem : P1.rem = r' := rfl
          change qL1.sum + qR1.sum = P1.rem at hsum1
          change P.A ≤ P1.A at hA_le1
          change P1.A + P1.rem ≤ P.A + P.rem at hB_le1
          change P1.hL = (aL : Int) + u1 at hhL1
          change P1.hR = (bR : Int) - v1 at hhR1
          change (xNew = P.A ∧ P1.A = P.A + 1) ∨ (xNew = P.A + r' ∧ P1.A = P.A) at hstep_ends
          change ∀ x, x < P1.A ∨ P1.A + P1.rem ≤ x → P1.par x = if x = xNew then hHost else P.par x at hpar1_out
          change ∀ x, P1.A ≤ x → x < P1.A + P1.rem → x ≠ xNew at hne_new
          have hsim1 : P1.toSimPar = simParStep P.toSimPar m := by
            cases m <;> simp only [PartialGPT.toSimPar, simParStep, P1, PartialGPT.step,
              stepA, stepHL, stepHR, stepXNew, stepHost, hrem1, Nat.add_sub_cancel]
          obtain ⟨P', hsim', hrem', hA_le', hB_le', hhL', hhR', hpar_out', hcnt'⟩ :=
            PartialGPT.execWalk ms P1 aL bR hw hsum1 haL1
              (by rw [hlenL1]; omega) (by rw [hlenR1]; exact hbR_q)
              (by rw [hlenR1]; omega) hbR_n hhL1 hhR1
          refine ⟨P', ?_, hrem', Nat.le_trans hA_le1 hA_le', Nat.le_trans hB_le' hB_le1,
                  hhL', hhR', ?_, ?_⟩
          · dsimp [simParWalk]; rw [← hsim1]; exact hsim'
          · intro x hx
            rw [hpar_out' x (by omega), hpar1_out x (by omega),
                ite_false_tc (by omega)]
          · intro h hh1
            have hcnt_sub := hcnt' h hh1
            have hxNew_par : P'.par xNew = hHost := by
              have hout1 : xNew < P1.A ∨ P1.A + P1.rem ≤ xNew := by
                by_cases hlt : xNew < P1.A
                · exact Or.inl hlt
                · right
                  by_cases h2 : xNew < P1.A + P1.rem
                  · exact absurd rfl (hne_new xNew (by omega) h2)
                  · omega
              rw [hpar_out' xNew hout1, hpar1_out xNew hout1, ite_true_tc rfl]
            have hrange_split :
                (childrenIn P'.par P.A P.rem h).length =
                (childrenIn P'.par P1.A P1.rem h).length + (if h = hHost then 1 else 0) := by
              rcases hstep_ends with ⟨hcase, hP1A⟩ | ⟨hx_hi, hP1A⟩
              · unfold childrenIn
                rw [hrem1]
                change ((P.A :: List.range' (P.A + 1) r').filter (fun x => P'.par x == h)).length = _
                rw [List.filter_cons, hP1rem, ← hP1A, ← hcase, hxNew_par]
                by_cases hh : hHost = h
                · subst hh; simp
                · have hf : (hHost == h) = false := beq_eq_false_iff_ne.mpr hh
                  have hne' : h ≠ hHost := fun e => hh e.symm
                  simp [hf, hne']
              · unfold childrenIn
                rw [hrem1, range'_succ_right, List.filter_append,
                    List.length_append, List.filter_cons, List.filter_nil,
                    hP1rem, hP1A, ← hx_hi, hxNew_par]
                by_cases hh : hHost = h
                · subst hh; simp
                · have hf : (hHost == h) = false := beq_eq_false_iff_ne.mpr hh
                  have hne' : h ≠ hHost := fun e => hh e.symm
                  simp [hf, hne']
            rw [hrange_split, hcnt_sub]
            rw [hlenL1, hlenR1]
            have hz_le_q1 : ∀ {p0 : List CMove} {x1 y1 x2 y2 : Int} {a1 b1 a2 b2 : List Nat},
                simWalk x1 y1 a1 b1 p0 = some (x2, y2, a2, b2) →
                (∀ i, a2.getD i 0 ≤ a1.getD i 0) ∧ (∀ j, b2.getD j 0 ≤ b1.getD j 0) := by
              intro p0
              induction p0 with
              | nil =>
                  intro _ _ _ _ _ _ _ _ h0
                  simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at h0
                  rcases h0 with ⟨_, _, rfl, rfl⟩
                  exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
              | cons m1 ms1 ih0 =>
                  intro x1 y1 x2 y2 a1 b1 a2 b2 h0
                  dsimp [simWalk] at h0
                  cases hs1 : simStep x1 y1 a1 b1 m1 with
                  | none => rw [hs1] at h0; cases h0
                  | some sm =>
                      rcases sm with ⟨xm, ym, am, bm⟩
                      rw [hs1] at h0
                      obtain ⟨lA, lB⟩ := ih0 h0
                      have dec_le : ∀ {xs ys : List Nat} {idx : Nat},
                          decAt xs idx = some ys → ∀ k, ys.getD k 0 ≤ xs.getD k 0 := by
                        intro xs ys idx hd k
                        obtain ⟨_, _, _, heq, hne, _, _, _⟩ := decAt_spec hd
                        by_cases hk : k = idx
                        · subst hk; rw [heq]; omega
                        · rw [hne k hk]; exact Nat.le_refl _
                      cases m1 <;> dsimp [simStep] at hs1
                      · by_cases hx : 0 ≤ x1
                        · rw [ite_true_tc hx] at hs1
                          cases hd : decAt a1 x1.toNat with
                          | none => rw [hd] at hs1; cases hs1
                          | some ay =>
                              rw [hd] at hs1; injection hs1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨fun i => Nat.le_trans (lA i) (dec_le hd i), lB⟩
                        · rw [ite_false_tc hx] at hs1; cases hs1
                      · by_cases hx : 0 ≤ x1
                        · rw [ite_true_tc hx] at hs1
                          cases hd : decAt a1 x1.toNat with
                          | none => rw [hd] at hs1; cases hs1
                          | some ay =>
                              rw [hd] at hs1; injection hs1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨fun i => Nat.le_trans (lA i) (dec_le hd i), lB⟩
                        · rw [ite_false_tc hx] at hs1; cases hs1
                      · by_cases hy : 0 ≤ y1
                        · rw [ite_true_tc hy] at hs1
                          cases hd : decAt b1 y1.toNat with
                          | none => rw [hd] at hs1; cases hs1
                          | some by_ =>
                              rw [hd] at hs1; injection hs1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨lA, fun j => Nat.le_trans (lB j) (dec_le hd j)⟩
                        · rw [ite_false_tc hy] at hs1; cases hs1
                      · by_cases hy : 0 ≤ y1
                        · rw [ite_true_tc hy] at hs1
                          cases hd : decAt b1 y1.toNat with
                          | none => rw [hd] at hs1; cases hs1
                          | some by_ =>
                              rw [hd] at hs1; injection hs1 with e
                              rcases Prod.mk.inj e with ⟨_, e2⟩; rcases Prod.mk.inj e2 with ⟨_, e3⟩
                              rcases Prod.mk.inj e3 with ⟨rfl, rfl⟩
                              exact ⟨lA, fun j => Nat.le_trans (lB j) (dec_le hd j)⟩
                        · rw [ite_false_tc hy] at hs1; cases hs1
            obtain ⟨hzL_le, hzR_le⟩ := hz_le_q1 hw
            by_cases hh_lt_A : h < P.A
            · have hh_lt_A1 : h < P1.A := by omega
              rw [ite_true_tc hh_lt_A1, ite_true_tc hh_lt_A]
              rcases hdelta with ⟨_, ha1, ha2, hq_inc, hq_ne, _⟩ | ⟨hh_ge, _, _, _, _, hqL_eq⟩
              · by_cases h_in : aL ≤ h ∧ h < aL + qL.length
                · rw [ite_true_tc h_in, ite_true_tc h_in]
                  by_cases heq_h : h = hHost
                  · subst heq_h; rw [ite_true_tc rfl]; have := hzL_le (h - aL); omega
                  · rw [ite_false_tc heq_h, hq_ne (h - aL) (by omega)]; omega
                · have hne_hh : h ≠ hHost := by omega
                  rw [ite_false_tc h_in, ite_false_tc h_in, ite_false_tc hne_hh]
              · have hne_hh : h ≠ hHost := by omega
                rw [hqL_eq, ite_false_tc hne_hh]; omega
            · by_cases hl1 : h < P1.A
              · rw [ite_true_tc hl1, ite_false_tc hh_lt_A]
                have h_not_L : ¬(aL ≤ h ∧ h < aL + qL.length) := by omega
                have h_not_R : ¬(bR + 1 - qR.length ≤ h ∧ h ≤ bR) := by omega
                have h_ne_host : h ≠ hHost := by
                  rcases hdelta with ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ <;> omega
                rw [ite_false_tc h_not_L, ite_false_tc h_not_R, ite_false_tc h_ne_host]
              · rw [ite_false_tc hl1, ite_false_tc hh_lt_A]
                rcases hdelta with ⟨hh_lt_h, _, _, _, _, hqR_eq⟩ | ⟨_, hb1, hb2, hq_inc, hq_ne, _⟩
                · have hne_hh : h ≠ hHost := by omega
                  rw [hqR_eq, ite_false_tc hne_hh]; omega
                · by_cases h_inR : bR + 1 - qR.length ≤ h ∧ h ≤ bR
                  · rw [ite_true_tc h_inR, ite_true_tc h_inR]
                    by_cases heq_h : h = hHost
                    · subst heq_h; rw [ite_true_tc rfl]; have := hzR_le (bR - h); omega
                    · rw [ite_false_tc heq_h, hq_ne (bR - h) (by omega)]; omega
                  · have hne_hh : h ≠ hHost := by omega
                    rw [ite_false_tc h_inR, ite_false_tc h_inR, ite_false_tc hne_hh]

/-- Six contiguous 2/3-move local patterns certifying same-side consecutive child labels `{x, x + 1}`! -/
inductive ConsecPat where
  | UU | DD | UDU | RR | LL | RLR
deriving DecidableEq, Repr

def ConsecPat.moves : ConsecPat → List CMove
  | .UU => [.U, .U]
  | .DD => [.D, .D]
  | .UDU => [.U, .D, .U]
  | .RR => [.R, .R]
  | .LL => [.L, .L]
  | .RLR => [.R, .L, .R]

def ConsecPat.isLeft : ConsecPat → Bool
  | .UU | .DD | .UDU => true
  | .RR | .LL | .RLR => false

/-- **Same-Side Consecutive-Pair Sub-Walk Lemma (`simParWalk_consec_pair`)**:
    Whenever a completed Stage-2 walk `path = pre ++ pat.moves ++ suf` (`zL.sum + zR.sum = 0`)
    executes one of the 6 local patterns `pat : ConsecPat` starting at cursor `(u1, v1)`,
    the target host `hArm` (`aL + u1.toNat` if `pat.isLeft`, else `bR - v1.toNat`) receives
    two consecutive labels `x, x + 1 ∈ [s0.A, s0.A + s0.rem)` on the **same side** of
    `g0 = (simParWalk s0 path).A` (`x + 1 < g0 ∨ g0 ≤ x`)! -/
theorem simParWalk_consec_pair (s0 : SimParState) (aL bR : Nat)
    (pre suf : List CMove) (pat : ConsecPat)
    {u0 v0 u1 v1 uf vf : Int} {qL0 qR0 qL1 qR1 zL zR : List Nat}
    (hpre : simWalk u0 v0 qL0 qR0 pre = some (u1, v1, qL1, qR1))
    (hrest : simWalk u1 v1 qL1 qR1 (pat.moves ++ suf) = some (uf, vf, zL, zR))
    (hrem0 : qL0.sum + qR0.sum = s0.rem)
    (hz0 : zL.sum + zR.sum = 0)
    (haL1 : 1 ≤ aL) (hbR_q : qR0.length ≤ bR)
    (hhL0 : s0.hL = (aL : Int) + u0) (hhR0 : s0.hR = (bR : Int) - v0) :
    let sf := simParWalk s0 (pre ++ pat.moves ++ suf)
    let hArm := if pat.isLeft then aL + u1.toNat else bR - v1.toNat
    ∃ x : Nat,
      s0.A ≤ x ∧ x + 1 < s0.A + s0.rem ∧
      sf.par x = hArm ∧ sf.par (x + 1) = hArm ∧
      (x + 1 < sf.A ∨ sf.A ≤ x) := by
  obtain ⟨_, hlenR1⟩ := simWalk_lengths hpre
  obtain ⟨hrem1, hA1, hB1, hhL1, hhR1, _⟩ :=
    simParWalk_spec pre s0 aL bR hpre hrem0 hhL0 hhR0
  rw [simWalk_append] at hrest
  cases hpat : simWalk u1 v1 qL1 qR1 pat.moves with
  | none => rw [hpat] at hrest; cases hrest
  | some st2 =>
      rcases st2 with ⟨u2, v2, qL2, qR2⟩
      rw [hpat] at hrest
      have hsf_eq : simParWalk s0 (pre ++ pat.moves ++ suf) =
          simParWalk (simParWalk (simParWalk s0 pre) pat.moves) suf := by
        rw [List.append_assoc, simParWalk_append, simParWalk_append]
      dsimp only
      rw [hsf_eq]
      generalize hs1_def : simParWalk s0 pre = s1 at hrem1 hA1 hB1 hhL1 hhR1 ⊢
      obtain ⟨hrem2, hA2, hB2, hhL2, hhR2, _⟩ :=
        simParWalk_spec pat.moves s1 aL bR hpat hrem1.symm hhL1 hhR1
      obtain ⟨hremf, hAf, hBf, _, _, hparf⟩ :=
        simParWalk_spec suf (simParWalk s1 pat.moves) aL bR hrest hrem2.symm hhL2 hhR2
      have hloc :
          let hArm := if pat.isLeft then aL + u1.toNat else bR - v1.toNat
          ∃ x : Nat,
            s1.A ≤ x ∧ x + 1 < s1.A + s1.rem ∧
            (simParWalk s1 pat.moves).par x = hArm ∧
            (simParWalk s1 pat.moves).par (x + 1) = hArm ∧
            (x + 1 < (simParWalk s1 pat.moves).A ∨
             (simParWalk s1 pat.moves).A + (simParWalk s1 pat.moves).rem ≤ x) := by
        cases pat <;> dsimp [ConsecPat.moves, ConsecPat.isLeft, simWalk, simStep] at hpat ⊢
        · -- UU
          by_cases hu : 0 ≤ u1
          · rw [ite_true_tc hu] at hpat
            have hu_eq : (u1.toNat : Int) = u1 := Int.toNat_of_nonneg hu
            have hs1L_tn : (s1.hL.toNat : Int) = s1.hL := Int.toNat_of_nonneg (by omega)
            have hh_arm : s1.hL.toNat = aL + u1.toNat := by omega
            cases hd1 : decAt qL1 u1.toNat with
            | none => rw [hd1] at hpat; cases hpat
            | some y1 =>
                rw [hd1] at hpat; dsimp only at hpat; rw [ite_true_tc hu] at hpat
                cases hd2 : decAt y1 u1.toNat with
                | none => rw [hd2] at hpat; cases hpat
                | some y2 =>
                    rw [hd2] at hpat
                    simp only [Option.some.injEq, Prod.mk.injEq] at hpat
                    rcases hpat with ⟨_, _, rfl, rfl⟩
                    have hs1 := (decAt_spec hd1).2.2.2.2.2.2.1
                    have hs2 := (decAt_spec hd2).2.2.2.2.2.2.1
                    have hrem_r : s1.rem = (y2.sum + qR1.sum) + 2 := by omega
                    refine ⟨s1.A + (y2.sum + qR1.sum), by omega, by omega, ?_, ?_, Or.inr ?_⟩
                    · simp only [simParWalk, simParStep, hrem_r]; simp [hh_arm]
                    · simp only [simParWalk, simParStep, hrem_r]
                      have he : s1.A + (y2.sum + qR1.sum) + 1 = s1.A + ((y2.sum + qR1.sum) + 1) := by omega
                      simp [he, hh_arm]
                    · simp only [simParWalk, simParStep, hrem_r]; omega
          · rw [ite_false_tc hu] at hpat; cases hpat
        · -- DD
          by_cases hu : 0 ≤ u1
          · rw [ite_true_tc hu] at hpat
            have hu_eq : (u1.toNat : Int) = u1 := Int.toNat_of_nonneg hu
            have hs1L_tn : (s1.hL.toNat : Int) = s1.hL := Int.toNat_of_nonneg (by omega)
            have hh_arm : s1.hL.toNat = aL + u1.toNat := by omega
            cases hd1 : decAt qL1 u1.toNat with
            | none => rw [hd1] at hpat; cases hpat
            | some y1 =>
                rw [hd1] at hpat; dsimp only at hpat; rw [ite_true_tc hu] at hpat
                cases hd2 : decAt y1 u1.toNat with
                | none => rw [hd2] at hpat; cases hpat
                | some y2 =>
                    rw [hd2] at hpat
                    simp only [Option.some.injEq, Prod.mk.injEq] at hpat
                    rcases hpat with ⟨_, _, rfl, rfl⟩
                    have hs1 := (decAt_spec hd1).2.2.2.2.2.2.1
                    have hs2 := (decAt_spec hd2).2.2.2.2.2.2.1
                    have hrem_r : s1.rem = (y2.sum + qR1.sum) + 2 := by omega
                    refine ⟨s1.A, by omega, by omega, ?_, ?_, Or.inl ?_⟩
                    · dsimp [simParWalk, simParStep]
                      simp [hh_arm]
                    · dsimp [simParWalk, simParStep]; simp [hh_arm]
                    · dsimp [simParWalk, simParStep]; omega
          · rw [ite_false_tc hu] at hpat; cases hpat
        · -- UDU
          by_cases hu : 0 ≤ u1
          · rw [ite_true_tc hu] at hpat
            have hu_eq : (u1.toNat : Int) = u1 := Int.toNat_of_nonneg hu
            have hs1L_tn : (s1.hL.toNat : Int) = s1.hL := Int.toNat_of_nonneg (by omega)
            have hh_arm : s1.hL.toNat = aL + u1.toNat := by omega
            cases hd1 : decAt qL1 u1.toNat with
            | none => rw [hd1] at hpat; cases hpat
            | some y1 =>
                rw [hd1] at hpat; dsimp only at hpat; rw [ite_true_tc hu] at hpat
                cases hd2 : decAt y1 u1.toNat with
                | none => rw [hd2] at hpat; cases hpat
                | some y2 =>
                    rw [hd2] at hpat; dsimp only at hpat; rw [ite_true_tc hu] at hpat
                    cases hd3 : decAt y2 u1.toNat with
                    | none => rw [hd3] at hpat; cases hpat
                    | some y3 =>
                        rw [hd3] at hpat
                        simp only [Option.some.injEq, Prod.mk.injEq] at hpat
                        rcases hpat with ⟨_, _, rfl, rfl⟩
                        have hs1 := (decAt_spec hd1).2.2.2.2.2.2.1
                        have hs2 := (decAt_spec hd2).2.2.2.2.2.2.1
                        have hs3 := (decAt_spec hd3).2.2.2.2.2.2.1
                        have hrem_r : s1.rem = (y3.sum + qR1.sum) + 3 := by omega
                        refine ⟨s1.A + (y3.sum + qR1.sum) + 1, by omega, by omega, ?_, ?_, Or.inr ?_⟩
                        · simp only [simParWalk, simParStep, hrem_r]
                          have he : s1.A + 1 + (y3.sum + qR1.sum) = s1.A + (y3.sum + qR1.sum) + 1 := by omega
                          simp [he, hh_arm]
                        · simp only [simParWalk, simParStep, hrem_r]
                          have he3 : s1.A + (y3.sum + qR1.sum) + 1 + 1 = s1.A + ((y3.sum + qR1.sum) + 2) := by omega
                          simp [he3, hh_arm]
                        · simp only [simParWalk, simParStep, hrem_r]; omega
          · rw [ite_false_tc hu] at hpat; cases hpat
        · -- RR
          by_cases hv : 0 ≤ v1
          · rw [ite_true_tc hv] at hpat
            have hv_eq : (v1.toNat : Int) = v1 := Int.toNat_of_nonneg hv
            cases hd1 : decAt qR1 v1.toNat with
            | none => rw [hd1] at hpat; cases hpat
            | some y1 =>
                have hv_lt : v1.toNat < qR1.length := (decAt_spec hd1).1
                have hs1R_tn : (s1.hR.toNat : Int) = s1.hR := Int.toNat_of_nonneg (by omega)
                have hh_arm : s1.hR.toNat = bR - v1.toNat := by omega
                rw [hd1] at hpat; dsimp only at hpat; rw [ite_true_tc hv] at hpat
                cases hd2 : decAt y1 v1.toNat with
                | none => rw [hd2] at hpat; cases hpat
                | some y2 =>
                    rw [hd2] at hpat
                    simp only [Option.some.injEq, Prod.mk.injEq] at hpat
                    rcases hpat with ⟨_, _, rfl, rfl⟩
                    have hs1 := (decAt_spec hd1).2.2.2.2.2.2.1
                    have hs2 := (decAt_spec hd2).2.2.2.2.2.2.1
                    have hrem_r : s1.rem = (qL1.sum + y2.sum) + 2 := by omega
                    refine ⟨s1.A, by omega, by omega, ?_, ?_, Or.inl ?_⟩
                    · dsimp [simParWalk, simParStep]
                      simp [hh_arm]
                    · dsimp [simParWalk, simParStep]; simp [hh_arm]
                    · dsimp [simParWalk, simParStep]; omega
          · rw [ite_false_tc hv] at hpat; cases hpat
        · -- LL
          by_cases hv : 0 ≤ v1
          · rw [ite_true_tc hv] at hpat
            have hv_eq : (v1.toNat : Int) = v1 := Int.toNat_of_nonneg hv
            cases hd1 : decAt qR1 v1.toNat with
            | none => rw [hd1] at hpat; cases hpat
            | some y1 =>
                have hv_lt : v1.toNat < qR1.length := (decAt_spec hd1).1
                have hs1R_tn : (s1.hR.toNat : Int) = s1.hR := Int.toNat_of_nonneg (by omega)
                have hh_arm : s1.hR.toNat = bR - v1.toNat := by omega
                rw [hd1] at hpat; dsimp only at hpat; rw [ite_true_tc hv] at hpat
                cases hd2 : decAt y1 v1.toNat with
                | none => rw [hd2] at hpat; cases hpat
                | some y2 =>
                    rw [hd2] at hpat
                    simp only [Option.some.injEq, Prod.mk.injEq] at hpat
                    rcases hpat with ⟨_, _, rfl, rfl⟩
                    have hs1 := (decAt_spec hd1).2.2.2.2.2.2.1
                    have hs2 := (decAt_spec hd2).2.2.2.2.2.2.1
                    have hrem_r : s1.rem = (qL1.sum + y2.sum) + 2 := by omega
                    refine ⟨s1.A + (qL1.sum + y2.sum), by omega, by omega, ?_, ?_, Or.inr ?_⟩
                    · simp only [simParWalk, simParStep, hrem_r]; simp [hh_arm]
                    · simp only [simParWalk, simParStep, hrem_r]
                      have he : s1.A + (qL1.sum + y2.sum) + 1 = s1.A + ((qL1.sum + y2.sum) + 1) := by omega
                      simp [he, hh_arm]
                    · simp only [simParWalk, simParStep, hrem_r]; omega
          · rw [ite_false_tc hv] at hpat; cases hpat
        · -- RLR
          by_cases hv : 0 ≤ v1
          · rw [ite_true_tc hv] at hpat
            have hv_eq : (v1.toNat : Int) = v1 := Int.toNat_of_nonneg hv
            cases hd1 : decAt qR1 v1.toNat with
            | none => rw [hd1] at hpat; cases hpat
            | some y1 =>
                have hv_lt : v1.toNat < qR1.length := (decAt_spec hd1).1
                have hs1R_tn : (s1.hR.toNat : Int) = s1.hR := Int.toNat_of_nonneg (by omega)
                have hh_arm : s1.hR.toNat = bR - v1.toNat := by omega
                rw [hd1] at hpat; dsimp only at hpat; rw [ite_true_tc hv] at hpat
                cases hd2 : decAt y1 v1.toNat with
                | none => rw [hd2] at hpat; cases hpat
                | some y2 =>
                    rw [hd2] at hpat; dsimp only at hpat; rw [ite_true_tc hv] at hpat
                    cases hd3 : decAt y2 v1.toNat with
                    | none => rw [hd3] at hpat; cases hpat
                    | some y3 =>
                        rw [hd3] at hpat
                        simp only [Option.some.injEq, Prod.mk.injEq] at hpat
                        rcases hpat with ⟨_, _, rfl, rfl⟩
                        have hs1 := (decAt_spec hd1).2.2.2.2.2.2.1
                        have hs2 := (decAt_spec hd2).2.2.2.2.2.2.1
                        have hs3 := (decAt_spec hd3).2.2.2.2.2.2.1
                        have hrem_r : s1.rem = (qL1.sum + y3.sum) + 3 := by omega
                        refine ⟨s1.A, by omega, by omega, ?_, ?_, Or.inl ?_⟩
                        · simp only [simParWalk, simParStep, hrem_r]
                          have hne2 : s1.A ≠ s1.A + 1 + ((qL1.sum + y3.sum) + 1) := by omega
                          simp [hne2, hh_arm]
                        · simp only [simParWalk, simParStep]; simp [hh_arm]
                        · simp only [simParWalk, simParStep]; omega
          · rw [ite_false_tc hv] at hpat; cases hpat
      obtain ⟨x, hx1, hx2, hp1, hp2, hside⟩ := hloc
      refine ⟨x, by omega, by omega, ?_, ?_, ?_⟩
      · rw [hparf x (by omega)]; exact hp1
      · rw [hparf (x + 1) (by omega)]; exact hp2
      · rcases hside with hL | hR
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

end TwoCursor
end GracefulDiam6
