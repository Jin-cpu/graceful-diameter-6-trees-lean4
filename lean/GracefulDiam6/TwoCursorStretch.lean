import GracefulDiam6.TwoCursorStretchCerts
import GracefulDiam6.TwoCursorWalk
import GracefulDiam6.TwoCursor

/-!
# Extended 4-Symbol Zero-Gap Two-Cursor Automaton (`TwoCursorStretch`: `T6`, `T6b`, `T7`, `T8`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formalization of:
  1. **Section 1 (`T7`)**: 4-symbol `{0, 1, 2_e, 3_o}` Wiggle-lifted soundness for all
     2,438 kernel-checked canonical rules (`twocursor_stretch_trans_cert_sound`,
     `twocursor_stretch_end_cert_sound`), `L ↔ R` mirror reflection (`solvesState16_sym`),
     closed-form Zero-Run Jump macros (`zeroJumpL_sound`, `zeroJumpR_sound`,
     `zeroJumpCarry1L_sound`, `zeroJumpCarry1R_sound`, `zeroJumpBridgeL_sound`,
     `zeroJumpBridgeR_sound`), trailing-zero trimming, and leading-zero skip.
  2. **Section 2 (`twocursor_stretch_L2_bridge`)**: Unified `PartialGPT` + Stage-3 walk
     to `RootedH3Tree` 0-centered graceful bridge supporting arbitrary `L_2`-leaves
     (`BranchA.p ≥ 0` realized as `0`-quota slots), `2 * s_pairs` shallow stars,
     and arbitrary static center leaves (reused across `T7`, `T8`, and `T6b`).
  3. **Section 3 (`T8`)**: Three new zero-gap `c = 0` Stage-2 `k`-cut skeletons:
     `G9_D4_2223` (`g9Stage2`, `g9_D4_2223_graceful`), `G10_D4_2222` (`g10Stage2`,
     `g10_D4_2222_graceful`), and `G8_all_odd_r1` (`g8_stage2_sound`, `g8_all_odd_r1_graceful`).
  4. **Section 4 (`T6`)**: Closed strict-alternating `{1, ≥ 2}` automaton (`t6_eq_sound`
     on the 34/56 live-state set for `|qL| = |qR| ≥ 2`, plus `t6_diff1_cleanR_sound`
     for `|qR| = |qL| + 1`, `|qL| ≥ 6` across all 4/4 `CleanR` starting phases).
  *(Section 5 / Theorem `T6b` — `evenPair_R_parity`, `evenPair_L_parity`, and
     `twocursor_stretch_Wm_graceful` — is split into the leaf module
     `GracefulDiam6.TwoCursorStretchWm` for bounded per-module compile RAM.)*
-/

namespace GracefulDiam6
namespace TwoCursor

open KCutClosure

/-! ## 0. Small List & Walk Helpers -/

private theorem ite_true_ts {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_ts {α : Type} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

private theorem getD_nil_ts (i d : Nat) : ([] : List Nat).getD i d = d := by
  cases i <;> rfl

private theorem getD_eq_getElem_ts {α : Type} :
    (xs : List α) → (i : Nat) → (d : α) → (hi : i < xs.length) →
    xs.getD i d = xs[i]'hi
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, hi => getD_eq_getElem_ts xs i d (Nat.lt_of_succ_lt_succ hi)

private theorem getD_eq_default_ts {α : Type} :
    (xs : List α) → (i : Nat) → (d : α) → xs.length ≤ i →
    xs.getD i d = d
  | [], i, d, _ => by cases i <;> rfl
  | _ :: _, 0, _, h => by simp at h
  | _ :: xs, i + 1, d, h => getD_eq_default_ts xs i d (Nat.le_of_succ_le_succ h)

private theorem allZeroList_replicate_ts (n : Nat) : allZeroList (List.replicate n 0) = true := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, allZeroList, ih]

private theorem eq_replicate_zero_of_allZero_ts :
    {xs : List Nat} → allZeroList xs = true → xs = List.replicate xs.length 0
  | [], _ => rfl
  | x :: xs, h => by
      simp only [allZeroList, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hxs⟩
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (0 :: ·) (eq_replicate_zero_of_allZero_ts hxs)

private theorem allZeroList_append_ts {xs ys : List Nat}
    (hx : allZeroList xs = true) (hy : allZeroList ys = true) :
    allZeroList (xs ++ ys) = true := by
  rw [allZeroList_iff] at hx hy ⊢
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hx z h
  · exact hy z h

private theorem simStep_lengths_ts {u v u' v' : Int} {qL qR qL' qR' : List Nat} {m : CMove}
    (h : simStep u v qL qR m = some (u', v', qL', qR')) :
    qL'.length = qL.length ∧ qR'.length = qR.length := by
  cases m <;> dsimp [simStep] at h
  · by_cases hp : 0 ≤ u
    · rw [ite_true_ts hp] at h; cases hd : decAt qL u.toNat with
      | none => rw [hd] at h; cases h
      | some ys => rw [hd] at h; injection h with h; rcases Prod.mk.inj h with ⟨_, _, rfl, rfl⟩; exact ⟨(decAt_spec hd).2.1, rfl⟩
    · rw [ite_false_ts hp] at h; cases h
  · by_cases hp : 0 ≤ u
    · rw [ite_true_ts hp] at h; cases hd : decAt qL u.toNat with
      | none => rw [hd] at h; cases h
      | some ys => rw [hd] at h; injection h with h; rcases Prod.mk.inj h with ⟨_, _, rfl, rfl⟩; exact ⟨(decAt_spec hd).2.1, rfl⟩
    · rw [ite_false_ts hp] at h; cases h
  · by_cases hp : 0 ≤ v
    · rw [ite_true_ts hp] at h; cases hd : decAt qR v.toNat with
      | none => rw [hd] at h; cases h
      | some ys => rw [hd] at h; injection h with h; rcases Prod.mk.inj h with ⟨_, _, rfl, rfl⟩; exact ⟨rfl, (decAt_spec hd).2.1⟩
    · rw [ite_false_ts hp] at h; cases h
  · by_cases hp : 0 ≤ v
    · rw [ite_true_ts hp] at h; cases hd : decAt qR v.toNat with
      | none => rw [hd] at h; cases h
      | some ys => rw [hd] at h; injection h with h; rcases Prod.mk.inj h with ⟨_, _, rfl, rfl⟩; exact ⟨rfl, (decAt_spec hd).2.1⟩
    · rw [ite_false_ts hp] at h; cases h

private theorem simWalk_lengths_ts :
    {p : List CMove} → {u v u' v' : Int} → {qL qR qL' qR' : List Nat} →
    simWalk u v qL qR p = some (u', v', qL', qR') →
    qL'.length = qL.length ∧ qR'.length = qR.length
  | [], _, _, _, _, _, _, _, _, h => by
      simp only [simWalk, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | _ :: _, _, _, _, _, _, _, _, _, h => by
      dsimp [simWalk] at h
      cases hs : simStep _ _ _ _ _ with
      | none => rw [hs] at h; cases h
      | some st =>
          rw [hs] at h
          have h1 := simStep_lengths_ts hs
          have h2 := simWalk_lengths_ts h
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem strictlyTouchedGe2_getD :
    (xs xs0 : List Nat) → (k i : Nat) →
    strictlyTouchedGe2 xs xs0 k = true → i < k →
    xs0.getD i 0 < 2 ∨ xs.getD i 0 < xs0.getD i 0
  | _, _, 0, _, _, hi => by omega
  | [], _, _ + 1, _, h, _ => by simp [strictlyTouchedGe2] at h
  | _ :: _, [], _ + 1, _, h, _ => by simp [strictlyTouchedGe2] at h
  | x :: xs, x0 :: xs0, k + 1, 0, h, _ => by
      simp only [strictlyTouchedGe2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.1
  | _ :: xs, _ :: xs0, k + 1, i + 1, h, hi => by
      simp only [strictlyTouchedGe2, Bool.and_eq_true] at h
      exact strictlyTouchedGe2_getD xs xs0 k i h.2 (by omega)

private theorem symStateId16_lt {sid : Nat} (hs : sid < 16) : symStateId16 sid < 16 := by
  have h := List.all_eq_true.mp symStateId16_valid sid (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

private theorem stateOfId16_sym {sid : Nat} (hs : sid < 16) :
    stateOfId16 (symStateId16 sid) = (stateOfId16 sid).sym := by
  have h := List.all_eq_true.mp symStateId16_valid sid (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem simWalk_rep_R :
    (k : Nat) → (u : Int) → (cR q : Nat) → (qL restR : List Nat) →
    simWalk u 1 qL (cR :: (q + k) :: restR) (List.replicate k .R) =
      some (u + (k : Int), 1, qL, cR :: q :: restR)
  | 0, u, cR, q, qL, restR => by simp [simWalk]
  | k + 1, u, cR, q, qL, restR => by
      have hd : decAt (cR :: (q + (k + 1)) :: restR) 1 = some (cR :: (q + k) :: restR) := by
        dsimp [decAt]; rw [ite_true_ts (by omega)]
      simp only [List.replicate_succ, simWalk, simStep, ite_true_ts (by omega : (0 : Int) ≤ 1),
        show Int.toNat 1 = 1 from rfl, hd, simWalk_rep_R k (u + 1) cR q qL restR,
        show u + 1 + (k : Int) = u + ((k + 1 : Nat) : Int) by omega]

private theorem simWalk_rep_RL_1 (r : Nat) (u : Int) (cR q : Nat) (qL restR : List Nat) :
    simWalk u 1 qL (cR :: (q + 2 * r) :: restR) (repPair .R .L r) =
      some (u, 1, qL, cR :: q :: restR) := by
  induction r generalizing q with
  | zero => simp [repPair, simWalk]
  | succ r ih =>
      have hd1 : decAt (cR :: (q + 2 * (r + 1)) :: restR) 1 = some (cR :: (q + 2 * r + 1) :: restR) := by
        dsimp [decAt]; rw [ite_true_ts (by omega)]; dsimp only; rw [show q + 2 * (r + 1) - 1 = q + 2 * r + 1 by omega]
      have hd2 : decAt (cR :: (q + 2 * r + 1) :: restR) 1 = some (cR :: (q + 2 * r) :: restR) := by
        dsimp [decAt]
      simp only [repPair, simWalk, simStep, ite_true_ts (by omega : (0 : Int) ≤ 1),
        show Int.toNat 1 = 1 from rfl, hd1, hd2, show u + 1 - 1 = u by omega]
      exact ih q

private theorem decAt_replicate_zero_cons (k a : Nat) (rest : List Nat) (ha : 0 < a) :
    decAt (List.replicate k 0 ++ a :: rest) k = some (List.replicate k 0 ++ (a - 1) :: rest) := by
  induction k with
  | zero => simp [decAt, ha]
  | succ k ih => simp [List.replicate_succ, decAt, ih]

private theorem simWalk_rep_UD_at (r z : Nat) (v : Int) (a : Nat) (restL qR : List Nat) :
    simWalk (z : Int) v (List.replicate z 0 ++ (a + 2 * r) :: restL) qR (repPair .U .D r) =
      some ((z : Int), v, List.replicate z 0 ++ a :: restL, qR) := by
  induction r generalizing a with
  | zero => simp [repPair, simWalk]
  | succ r ih =>
      have hz0 : (0 : Int) ≤ (z : Int) := by omega
      have hzt : ((z : Int)).toNat = z := by omega
      have hd1 := decAt_replicate_zero_cons z (a + 2 * (r + 1)) restL (by omega)
      have hd2 := decAt_replicate_zero_cons z (a + 2 * r + 1) restL (by omega)
      simp only [repPair, simWalk, simStep, ite_true_ts hz0, hzt, hd1,
        show a + 2 * (r + 1) - 1 = a + 2 * r + 1 by omega, hd2,
        show a + 2 * r + 1 - 1 = a + 2 * r by omega, show v + 1 - 1 = v by omega]
      exact ih a

private theorem simWalk_repPair_UD_at (k idx : Nat) (v : Int) (qR : List Nat)
    (pre : List Nat) (a : Nat) (suf : List Nat) (hlen : pre.length = idx) :
    simWalk (idx : Int) v (pre ++ (a + 2 * k) :: suf) qR (repPair .U .D k) =
      some ((idx : Int), v, pre ++ a :: suf, qR) := by
  have dec_at : ∀ (x : Nat), 0 < x → decAt (pre ++ x :: suf) idx = some (pre ++ (x - 1) :: suf) := by
    induction pre generalizing idx with
    | nil => subst hlen; intro x hx; simp [decAt, hx]
    | cons y ys ih =>
        cases idx with
        | zero => simp at hlen
        | succ i => intro x hx; simp [decAt, ih i (by simp at hlen; omega) x hx]
  induction k generalizing a with
  | zero => simp [repPair, simWalk]
  | succ k ih =>
      have hz0 : (0 : Int) ≤ (idx : Int) := by omega
      have hzt : ((idx : Int)).toNat = idx := by omega
      have hd1 := dec_at (a + 2 * (k + 1)) (by omega)
      have hd2 := dec_at (a + 2 * k + 1) (by omega)
      simp only [repPair, simWalk, simStep, ite_true_ts hz0, hzt, hd1,
        show a + 2 * (k + 1) - 1 = a + 2 * k + 1 by omega, hd2,
        show a + 2 * k + 1 - 1 = a + 2 * k by omega, show v + 1 - 1 = v by omega]
      exact ih a

private theorem simWalk_repPair_RL_at (k idx : Nat) (u : Int) (qL : List Nat)
    (pre : List Nat) (a : Nat) (suf : List Nat) (hlen : pre.length = idx) :
    simWalk u (idx : Int) qL (pre ++ (a + 2 * k) :: suf) (repPair .R .L k) =
      some (u, (idx : Int), qL, pre ++ a :: suf) := by
  have h := simWalk_repPair_UD_at k idx u qL pre a suf hlen
  have hs := simWalk_sym (repPair .U .D k) (idx : Int) u (pre ++ (a + 2 * k) :: suf) qL
  rw [h] at hs
  have hmap : ∀ r, (repPair .U .D r).map CMove.sym = repPair .R .L r := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => simp [repPair, CMove.sym, ih]
  rw [hmap k] at hs
  exact hs

/-! ## 1. Theorem `T7` — 4-Symbol Soundness & Zero-Run Jump Macros -/

/-- Exact stage-3 solvability from extended state `sid ∈ {0..15}` on `(qL, qR)`. -/
def SolvesState16 (sid : Nat) (qL qR : List Nat) : Prop :=
  let st := stateOfId16 sid
  ∃ (u_f v_f : Int) (zL zR : List Nat) (path : List CMove),
    simWalk (st.cu + 1) (st.cv + 1) (st.cL :: qL) (st.cR :: qR) path =
      some (u_f, v_f, zL, zR) ∧
    allZeroList zL = true ∧
    allZeroList zR = true

private def half4 (x : Nat) : Nat := (x - sym4 x) / 2

private theorem sym4_props (x : Nat) :
    sym4 x ≤ x ∧
    (x ≤ 1 → half4 x = 0) ∧
    (sym4 x < 2 → half4 x = 0) ∧
    sym4 x + 2 * half4 x = x ∧
    sym4 x % 2 = x % 2 := by
  by_cases h1 : x ≤ 1
  · have hs : sym4 x = x := by unfold sym4; exact ite_true_ts h1 _ _
    simp only [half4, hs]
    exact ⟨by omega, fun _ => by omega, fun _ => by omega, by omega, trivial⟩
  · by_cases h2 : x % 2 = 0
    · have hs : sym4 x = 2 := by unfold sym4; rw [ite_false_ts h1, ite_true_ts (beq_iff_eq.mpr h2)]
      simp only [half4, hs]
      exact ⟨by omega, fun _ => by omega, fun _ => by omega, by omega, by omega⟩
    · have hs : sym4 x = 3 := by unfold sym4; rw [ite_false_ts h1, ite_false_ts (fun h => h2 (beq_iff_eq.mp h))]
      simp only [half4, hs]
      exact ⟨by omega, fun _ => by omega, fun _ => by omega, by omega, by omega⟩

private theorem zipAdd2_sym4 :
    (qs : List Nat) → zipAdd2 (qs.map sym4) (qs.map half4) = qs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, zipAdd2]
      rw [(sym4_props x).2.2.2.1, zipAdd2_sym4 xs]

/-- `L ↔ R` mirror reflection on `SolvesState16`. -/
theorem solvesState16_sym {sid : Nat} {qL qR : List Nat} (hs : sid < 16)
    (h : SolvesState16 sid qL qR) : SolvesState16 (symStateId16 sid) qR qL := by
  obtain ⟨uf, vf, zL, zR, path, hw, hzL, hzR⟩ := h
  refine ⟨vf, uf, zR, zL, path.map CMove.sym, ?_, hzR, hzL⟩
  rw [stateOfId16_sym hs]
  have hs' := simWalk_sym path ((stateOfId16 sid).cu + 1) ((stateOfId16 sid).cv + 1)
    ((stateOfId16 sid).cL :: qL) ((stateOfId16 sid).cR :: qR)
  rw [hw] at hs'
  exact hs'

/-- Unshift a leading carry `0` when starting directly from `(stateOfId16 sid)` with `cL = cR = 0`. -/
theorem unshift_solvesState16 {sid : Nat} {qL qR : List Nat}
    (hcL : (stateOfId16 sid).cL = 0) (hcR : (stateOfId16 sid).cR = 0)
    (h : SolvesState16 sid qL qR) :
    ∃ (uf vf : Int) (zL zR : List Nat) (path : List CMove),
      simWalk (stateOfId16 sid).cu (stateOfId16 sid).cv qL qR path = some (uf, vf, zL, zR) ∧
      allZeroList zL = true ∧ allZeroList zR = true := by
  obtain ⟨uf, vf, zL, zR, path, hw, hzL, hzR⟩ := h
  rw [hcL, hcR] at hw
  have h1 := simWalk_prepend_zeros 1 1 path (stateOfId16 sid).cu (stateOfId16 sid).cv qL qR
  simp only [List.replicate_one, List.singleton_append, Int.ofNat_one] at h1
  rw [hw] at h1
  cases hs : simWalk (stateOfId16 sid).cu (stateOfId16 sid).cv qL qR path with
  | none => rw [hs] at h1; cases h1
  | some res =>
      rcases res with ⟨u0, v0, l0, r0⟩
      rw [hs] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨_, _, hl, hr⟩
      subst hl; subst hr
      simp only [allZeroList, Bool.and_eq_true] at hzL hzR
      exact ⟨u0, v0, l0, r0, path, hs, hzL.2, hzR.2⟩

/-- Lift any kernel-verified 4-symbol endgame to arbitrary `qL, qR : List Nat`. -/
theorem solvesState16_of_checkStretchEnd {sid : Nat} {qL qR : List Nat} {path : List CMove}
    (hchk : checkStretchEndCore sid (qL.map sym4) (qR.map sym4) path = true) :
    SolvesState16 sid qL qR := by
  unfold checkStretchEndCore at hchk
  dsimp only at hchk
  let st := stateOfId16 sid
  cases hw : simWalk (st.cu + 1) (st.cv + 1) (st.cL :: qL.map sym4) (st.cR :: qR.map sym4) path with
  | none => rw [hw] at hchk; simp at hchk
  | some res =>
      rcases res with ⟨uf, vf, zL0, zR0⟩
      rw [hw] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨_, hzL0, hzR0⟩
      let halfL := 0 :: qL.map half4
      let halfR := 0 :: qR.map half4
      obtain ⟨hL', hR', hw_act, hzeroL, hzeroR⟩ := expandWiggles_sound path halfL halfR hw
      have hzipL : zipAdd2 (st.cL :: qL.map sym4) halfL = st.cL :: qL := by
        dsimp [halfL, zipAdd2]; rw [zipAdd2_sym4]
      have hzipR : zipAdd2 (st.cR :: qR.map sym4) halfR = st.cR :: qR := by
        dsimp [halfR, zipAdd2]; rw [zipAdd2_sym4]
      obtain ⟨hlenL, hlenR⟩ := simWalk_lengths_ts hw
      have hz_all : ∀ (c : Nat) (qs z0 h' : List Nat),
          z0.length = (c :: qs.map sym4).length →
          allZeroList z0 = true →
          (∀ i, ((0 :: qs.map half4).getD i 0 = 0 ∨ z0.getD i 0 < (c :: qs.map sym4).getD i 0) →
            h'.getD i 0 = 0) →
          allZeroList (zipAdd2 z0 h') = true := by
        intro c qs z0 h' hlen hz0 hzh
        rw [zipAdd2_zero_all]
        · exact hz0
        · intro i
          apply hzh i
          cases i with
          | zero => exact Or.inl rfl
          | succ i' =>
              by_cases hi : i' < qs.length
              · by_cases hlt2 : qs[i'] ≤ 1
                · left
                  change (qs.map half4).getD i' 0 = 0
                  rw [getD_eq_getElem_ts _ _ _ (by simp [hi]), List.getElem_map]
                  exact (sym4_props qs[i']).2.1 hlt2
                · right
                  have hzi : z0.getD (i' + 1) 0 = 0 := by
                    rw [getD_eq_getElem_ts _ _ _ (by simp at hlen; omega)]
                    exact allZeroList_iff.mp hz0 _ (List.getElem_mem _)
                  have hqi : 2 ≤ (c :: qs.map sym4).getD (i' + 1) 0 := by
                    change 2 ≤ (qs.map sym4).getD i' 0
                    rw [getD_eq_getElem_ts _ _ _ (by simp [hi]), List.getElem_map]
                    unfold sym4; rw [ite_false_ts hlt2]; split <;> omega
                  omega
              · left
                rw [getD_eq_default_ts _ _ _ (by simp; omega)]
      rw [hzipL, hzipR] at hw_act
      exact ⟨uf, vf, zipAdd2 zL0 hL', zipAdd2 zR0 hR', expandWiggles _ _ halfL halfR path,
        hw_act, hz_all st.cL qL zL0 hL' hlenL hzL0 hzeroL, hz_all st.cR qR zR0 hR' hlenR hzR0 hzeroR⟩

/-- **Master 4-Symbol Transition-Step Composition Lemma**:
    Lifts any verified minimal-width 4-symbol transition rule to arbitrary `qL, qR : List Nat`,
    preserving `parOkSeq` and lifting `SolvesState16 nsid (qL.drop du) (qR.drop dv)`. -/
theorem step_of_checkStretchTrans {sid du dv nsid : Nat} {qL qR : List Nat} {p1 : List CMove}
    (hdu : du ≤ qL.length) (hdv : dv ≤ qR.length)
    (hchk : checkStretchTransCore sid ((qL.take du).map sym4) ((qR.take dv).map sym4) nsid p1 = true) :
    0 < du + dv ∧ nsid < 14 ∧
    (parOkSeq ((stateOfId16 sid).cL :: qL) ((stateOfId16 sid).cR :: qR)
        ((stateOfId16 sid).cu + 1) ((stateOfId16 sid).cv + 1) = true →
      parOkSeq ((stateOfId16 nsid).cL :: qL.drop du) ((stateOfId16 nsid).cR :: qR.drop dv)
        ((stateOfId16 nsid).cu + 1) ((stateOfId16 nsid).cv + 1) = true) ∧
    (SolvesState16 nsid (qL.drop du) (qR.drop dv) → SolvesState16 sid qL qR) := by
  let st := stateOfId16 sid
  let nst := stateOfId16 nsid
  let preL := qL.take du
  let preR := qR.take dv
  have hpreL_len : preL.length = du := by simp [preL, Nat.min_eq_left hdu]
  have hpreR_len : preR.length = dv := by simp [preR, Nat.min_eq_left hdv]
  unfold checkStretchTransCore at hchk
  dsimp only at hchk
  cases hw : simWalk (st.cu + 1) (st.cv + 1) (st.cL :: preL.map sym4) (st.cR :: preR.map sym4) p1 with
  | none => rw [hw] at hchk; simp at hchk
  | some res =>
      rcases res with ⟨u1, v1, rL1, rR1⟩
      rw [hw] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Int.ofNat_eq_natCast,
        List.length_map, and_assoc] at hchk
      obtain ⟨_, hnsid, hpos, hzL, hzR, htL, htR, hgdL, hgdR, hu1, hv1⟩ := hchk
      have htkL_len : (qL.take du).length = du := hpreL_len
      have htkR_len : (qR.take dv).length = dv := hpreR_len
      rw [htkL_len] at hpos hzL htL hgdL hu1
      rw [htkR_len] at hpos hzR htR hgdR hv1
      obtain ⟨hLenL, hLenR⟩ := simWalk_lengths_ts hw
      have hrL1_len : rL1.length = du + 1 := by simp [hpreL_len] at hLenL; exact hLenL
      have hrR1_len : rR1.length = dv + 1 := by simp [hpreR_len] at hLenR; exact hLenR
      let halfL := 0 :: preL.map half4
      let halfR := 0 :: preR.map half4
      obtain ⟨hL', hR', hw_act, hzeroL, hzeroR⟩ := expandWiggles_sound p1 halfL halfR hw
      have hzipL : zipAdd2 (st.cL :: preL.map sym4) halfL = st.cL :: preL := by
        dsimp [halfL, zipAdd2]; rw [zipAdd2_sym4]
      have hzipR : zipAdd2 (st.cR :: preR.map sym4) halfR = st.cR :: preR := by
        dsimp [halfR, zipAdd2]; rw [zipAdd2_sym4]
      have hL'_zero : ∀ i, hL'.getD i 0 = 0 := by
        intro i; apply hzeroL i
        cases i with
        | zero => exact Or.inl rfl
        | succ i' =>
            by_cases hi : i' < du
            · have ht := strictlyTouchedGe2_getD (rL1.drop 1) (preL.map sym4) du i' htL hi
              rcases ht with hlt2 | hdec
              · left
                change (preL.map half4).getD i' 0 = 0
                rw [getD_eq_getElem_ts _ _ _ (by simp [hpreL_len, hi]), List.getElem_map]
                rw [getD_eq_getElem_ts _ _ _ (by simp [hpreL_len, hi]), List.getElem_map] at hlt2
                exact (sym4_props (preL[i']'(by omega))).2.2.1 hlt2
              · right
                have h1 : (rL1.drop 1).getD i' 0 = rL1.getD (i' + 1) 0 := by
                  rw [getD_eq_getElem_ts _ _ _ (by simp [hrL1_len]; omega),
                      getD_eq_getElem_ts _ _ _ (by omega), List.getElem_drop]
                  congr 1; omega
                rw [h1] at hdec; exact hdec
            · left; rw [getD_eq_default_ts _ _ _ (by dsimp [halfL]; simp [hpreL_len]; omega)]
      have hR'_zero : ∀ j, hR'.getD j 0 = 0 := by
        intro j; apply hzeroR j
        cases j with
        | zero => exact Or.inl rfl
        | succ j' =>
            by_cases hj : j' < dv
            · have ht := strictlyTouchedGe2_getD (rR1.drop 1) (preR.map sym4) dv j' htR hj
              rcases ht with hlt2 | hdec
              · left
                change (preR.map half4).getD j' 0 = 0
                rw [getD_eq_getElem_ts _ _ _ (by simp [hpreR_len, hj]), List.getElem_map]
                rw [getD_eq_getElem_ts _ _ _ (by simp [hpreR_len, hj]), List.getElem_map] at hlt2
                exact (sym4_props (preR[j']'(by omega))).2.2.1 hlt2
              · right
                have h1 : (rR1.drop 1).getD j' 0 = rR1.getD (j' + 1) 0 := by
                  rw [getD_eq_getElem_ts _ _ _ (by simp [hrR1_len]; omega),
                      getD_eq_getElem_ts _ _ _ (by omega), List.getElem_drop]
                  congr 1; omega
                rw [h1] at hdec; exact hdec
            · left; rw [getD_eq_default_ts _ _ _ (by dsimp [halfR]; simp [hpreR_len]; omega)]
      rw [hzipL, hzipR, zipAdd2_zero_all hL'_zero, zipAdd2_zero_all hR'_zero] at hw_act
      have hrL1_eq : rL1 = List.replicate du 0 ++ [nst.cL] := by
        apply List.ext_getElem (by simp [hrL1_len])
        intro i hi1 _
        by_cases hi : i < du
        · have hzi : rL1[i]'hi1 = (rL1.take du)[i]'(by simp [hrL1_len]; omega) := by simp
          rw [hzi, allZeroList_iff.mp hzL _ (List.getElem_mem _),
              List.getElem_append_left (by simp [hi]), List.getElem_replicate]
        · have hieq : i = du := by omega
          subst hieq
          rw [← getD_eq_getElem_ts rL1 i 99 hi1, hgdL, List.getElem_append_right (by simp)]
          simp [nst]
      have hrR1_eq : rR1 = List.replicate dv 0 ++ [nst.cR] := by
        apply List.ext_getElem (by simp [hrR1_len])
        intro j hj1 _
        by_cases hj : j < dv
        · have hzj : rR1[j]'hj1 = (rR1.take dv)[j]'(by simp [hrR1_len]; omega) := by simp
          rw [hzj, allZeroList_iff.mp hzR _ (List.getElem_mem _),
              List.getElem_append_left (by simp [hj]), List.getElem_replicate]
        · have hjeq : j = dv := by omega
          subst hjeq
          rw [← getD_eq_getElem_ts rR1 j 99 hj1, hgdR, List.getElem_append_right (by simp)]
          simp [nst]
      rw [hrL1_eq, hrR1_eq] at hw_act
      have hw_ext := simWalk_append_quotas _ (qL.drop du) (qR.drop dv) hw_act
      simp only [List.cons_append, List.append_assoc] at hw_ext
      have hcatL : preL ++ qL.drop du = qL := List.take_append_drop du qL
      have hcatR : preR ++ qR.drop dv = qR := List.take_append_drop dv qR
      rw [hcatL, hcatR] at hw_ext
      refine ⟨hpos, hnsid, ?_, ?_⟩
      · intro hpar
        have hp1 := simWalk_parOk hw_ext
        rw [hpar] at hp1
        have hp2 := parOkSeq_drop_zeros
          (qL := List.replicate du 0 ++ nst.cL :: qL.drop du)
          (qR := List.replicate dv 0 ++ nst.cR :: qR.drop dv)
          (u := u1) (v := v1) (du := du) (dv := dv)
          (by rw [List.take_left' (List.length_replicate ..)]; exact allZeroList_replicate_ts du)
          (by rw [List.take_left' (List.length_replicate ..)]; exact allZeroList_replicate_ts dv)
        rw [List.drop_left' (List.length_replicate ..), List.drop_left' (List.length_replicate ..)] at hp2
        have hlu : u1 - (du : Int) = (stateOfId16 nsid).cu + 1 := by omega
        have hlv : v1 - (dv : Int) = (stateOfId16 nsid).cv + 1 := by omega
        rw [hlu, hlv] at hp2
        exact hp2 ▸ hp1
      · rintro ⟨uf, vf, zL2, zR2, p2, hw2, hzL2, hzR2⟩
        have hw2p := simWalk_prepend_zeros du dv p2 ((stateOfId16 nsid).cu + 1) ((stateOfId16 nsid).cv + 1)
          ((stateOfId16 nsid).cL :: qL.drop du) ((stateOfId16 nsid).cR :: qR.drop dv)
        rw [hw2] at hw2p
        have hlu : (stateOfId16 nsid).cu + 1 + (du : Int) = u1 := by omega
        have hlv : (stateOfId16 nsid).cv + 1 + (dv : Int) = v1 := by omega
        rw [hlu, hlv] at hw2p
        refine ⟨uf + du, vf + dv, List.replicate du 0 ++ zL2, List.replicate dv 0 ++ zR2,
          expandWiggles (st.cu + 1) (st.cv + 1) halfL halfR p1 ++ p2, ?_,
          allZeroList_append_ts (allZeroList_replicate_ts du) hzL2,
          allZeroList_append_ts (allZeroList_replicate_ts dv) hzR2⟩
        rw [simWalk_append, hw_ext]
        simpa [nst] using hw2p

/-- **Theorem `T7a`**: Every transition rule in `stretchTransAll` (2,235 rules) is sound. -/
theorem twocursor_stretch_trans_cert_sound (r : StretchTRule) (hr : r ∈ stretchTransAll)
    {qL qR : List Nat}
    (hL : (qL.take r.2.1.length).map sym4 = r.2.1)
    (hR : (qR.take r.2.2.1.length).map sym4 = r.2.2.1)
    (hdu : r.2.1.length ≤ qL.length) (hdv : r.2.2.1.length ≤ qR.length) :
    0 < r.2.1.length + r.2.2.1.length ∧ r.2.2.2.1 < 14 ∧
    (parOkSeq ((stateOfId16 r.1).cL :: qL) ((stateOfId16 r.1).cR :: qR)
        ((stateOfId16 r.1).cu + 1) ((stateOfId16 r.1).cv + 1) = true →
      parOkSeq ((stateOfId16 r.2.2.2.1).cL :: qL.drop r.2.1.length)
        ((stateOfId16 r.2.2.2.1).cR :: qR.drop r.2.2.1.length)
        ((stateOfId16 r.2.2.2.1).cu + 1) ((stateOfId16 r.2.2.2.1).cv + 1) = true) ∧
    (SolvesState16 r.2.2.2.1 (qL.drop r.2.1.length) (qR.drop r.2.2.1.length) →
      SolvesState16 r.1 qL qR) := by
  have hc := List.all_eq_true.mp stretchTransAll_valid r hr
  unfold checkStretchTrans at hc
  rw [← hL, ← hR] at hc
  exact step_of_checkStretchTrans hdu hdv hc

/-- **Theorem `T7b`**: Every endgame rule in `stretchEndsAll` (203 rules) is sound. -/
theorem twocursor_stretch_end_cert_sound (r : StretchERule) (hr : r ∈ stretchEndsAll)
    {qL qR : List Nat} (hL : qL.map sym4 = r.2.1) (hR : qR.map sym4 = r.2.2.1) :
    SolvesState16 r.1 qL qR := by
  have hc := List.all_eq_true.mp stretchEndsAll_valid r hr
  unfold checkStretchEnd at hc
  rw [← hL, ← hR] at hc
  exact solvesState16_of_checkStretchEnd hc

/-- **Zero-Run Jump (Left)**: skips `z ≥ 1` zeros on `L` using `q ≥ z - cu` on `R`. -/
theorem zeroJumpL_sound {sid z q : Nat} {restL restR : List Nat}
    (hs : sid = 0 ∨ sid = 1) (_hz : 1 ≤ z)
    (hq : z + (-(stateOfId16 sid).cu).toNat ≤ q)
    (hrest : SolvesState16 (if (q - (z + (-(stateOfId16 sid).cu).toNat)) % 2 == 0 then 3 else 7)
      restL restR) :
    SolvesState16 sid (List.replicate z 0 ++ restL) (q :: restR) := by
  let need := z + (-(stateOfId16 sid).cu).toNat
  let ex := q - need
  let nsid := if ex % 2 == 0 then 3 else 7
  have hst_eq : (stateOfId16 sid).cL = 0 ∧ (stateOfId16 sid).cR = 0 ∧
      (stateOfId16 sid).cv = 0 ∧ (stateOfId16 sid).cu ≤ 0 := by
    rcases hs with rfl | rfl <;> decide
  obtain ⟨hcL, hcR, hcv, hcu⟩ := hst_eq
  obtain ⟨uf, vf, zL2, zR2, p2, hw2, hzL2, hzR2⟩ := hrest
  have hnst : stateOfId16 nsid = { cL := 0, cR := ex % 2, cu := 0, cv := -1 } := by
    dsimp [nsid]; by_cases hp : ex % 2 = 0 <;> simp [hp, stateOfId16, stateOfId] <;> omega
  have hq_split : q = (ex % 2 + need) + 2 * (ex / 2) := by omega
  have hw_rl := simWalk_rep_RL_1 (ex / 2) ((stateOfId16 sid).cu + 1) 0 (ex % 2 + need)
    (0 :: (List.replicate z 0 ++ restL)) restR
  have hw_r := simWalk_rep_R need ((stateOfId16 sid).cu + 1) 0 (ex % 2)
    (0 :: (List.replicate z 0 ++ restL)) restR
  have hu_eq : (stateOfId16 sid).cu + 1 + (need : Int) = 0 + 1 + (z : Int) := by dsimp [need]; omega
  have hw2p := simWalk_prepend_zeros z 1 p2 1 0 (0 :: restL) (ex % 2 :: restR)
  rw [hnst] at hw2
  rw [show (0 : Int) + 1 = 1 by omega, show (-1 : Int) + 1 = 0 by omega] at hw2
  rw [hw2] at hw2p
  refine ⟨uf + z, vf + 1, List.replicate z 0 ++ zL2, 0 :: zR2,
    repPair .R .L (ex / 2) ++ List.replicate need .R ++ p2, ?_,
    allZeroList_append_ts (allZeroList_replicate_ts z) hzL2,
    by simp [allZeroList, hzR2]⟩
  rw [hcL, hcR, hcv, show (0 : Int) + 1 = 1 by omega, hq_split,
      simWalk_append, simWalk_append]
  rw [hw_rl]; dsimp only; rw [hw_r]; dsimp only; rw [hu_eq]
  have hrl : 0 :: (List.replicate z 0 ++ restL) = List.replicate z 0 ++ 0 :: restL := by
    rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc,
        List.singleton_append]
  have hrr : (0 :: ex % 2 :: restR) = List.replicate 1 0 ++ ex % 2 :: restR := rfl
  rw [hrl, hrr, show (0 : Int) + 1 + (z : Int) = 1 + (z : Int) by omega,
      show (1 : Int) = 0 + (1 : Nat) by omega]
  exact hw2p

/-- **Zero-Run Jump (Right)**: mirror of `zeroJumpL_sound`. -/
theorem zeroJumpR_sound {sid z q : Nat} {restL restR : List Nat}
    (hs : sid = 2 ∨ sid = 3) (hz : 1 ≤ z)
    (hq : z + (-(stateOfId16 sid).cv).toNat ≤ q)
    (hrest : SolvesState16 (if (q - (z + (-(stateOfId16 sid).cv).toNat)) % 2 == 0 then 1 else 9)
      restL restR) :
    SolvesState16 sid (q :: restL) (List.replicate z 0 ++ restR) := by
  have hm : symStateId16 sid = 0 ∨ symStateId16 sid = 1 := by
    rcases hs with rfl | rfl <;> decide
  have hcv : (stateOfId16 (symStateId16 sid)).cu = (stateOfId16 sid).cv := by
    rcases hs with rfl | rfl <;> decide
  have hback : symStateId16 (symStateId16 sid) = sid := by
    rcases hs with rfl | rfl <;> decide
  have hlt : symStateId16 sid < 16 := by rcases hs with rfl | rfl <;> decide
  rw [← hback]
  apply solvesState16_sym hlt
  apply zeroJumpL_sound hm hz (by rw [hcv]; exact hq)
  rw [hcv]
  have hns : (if (q - (z + (-(stateOfId16 sid).cv).toNat)) % 2 == 0 then 3 else 7) =
      symStateId16 (if (q - (z + (-(stateOfId16 sid).cv).toNat)) % 2 == 0 then 1 else 9) := by
    split <;> decide
  rw [hns]
  exact solvesState16_sym (by split <;> omega) hrest

/-- **Carry-1 Single-Zero Jump (Left)**: `(0, 1, 0, -1)` skips a single `0` on `L` via `R`. -/
theorem zeroJumpCarry1L_sound {restL qR : List Nat}
    (h : SolvesState16 3 restL qR) : SolvesState16 7 (0 :: restL) qR := by
  obtain ⟨uf, vf, zL, zR, p, hw, hzL, hzR⟩ := h
  have hwp := simWalk_prepend_zeros 1 0 p 1 0 (0 :: restL) (0 :: qR)
  have h3 : stateOfId16 3 = { cL := 0, cR := 0, cu := 0, cv := -1 } := by decide
  have h7 : stateOfId16 7 = { cL := 0, cR := 1, cu := 0, cv := -1 } := by decide
  rw [h3] at hw; dsimp only at hw
  rw [show (0 : Int) + 1 = 1 by omega, show (-1 : Int) + 1 = 0 by omega] at hw
  rw [hw] at hwp
  refine ⟨uf + 1, vf, 0 :: zL, zR, .R :: p, ?_, by simp [allZeroList, hzL], hzR⟩
  rw [h7]
  simp only [simWalk, simStep, show (-1 : Int) + 1 = 0 by omega,
    ite_true_ts (by omega : (0 : Int) ≤ 0), show Int.toNat 0 = 0 from rfl, decAt,
    ite_true_ts (by omega : 0 < 1), show (1 : Nat) - 1 = 0 from rfl]
  simpa using hwp

/-- **Carry-1 Single-Zero Jump (Right)**: mirror of `zeroJumpCarry1L_sound`. -/
theorem zeroJumpCarry1R_sound {qL restR : List Nat}
    (h : SolvesState16 1 qL restR) : SolvesState16 9 qL (0 :: restR) :=
  solvesState16_sym (sid := 7) (by omega) (zeroJumpCarry1L_sound (solvesState16_sym (sid := 1) (by omega) h))

/-- **Carry-1 Zero-Run Bridge (Left)**: skips `z` zeros + enters `a ≥ 1` on `L` via `RL* R* UD* DR`. -/
theorem zeroJumpBridgeL_sound {sid z a q : Nat} {restL restR : List Nat}
    (hs : sid = 4 ∨ sid = 5) (ha : 1 ≤ a)
    (hq : z + (-(stateOfId16 sid).cu).toNat ≤ q)
    (heven : (q - (z + (-(stateOfId16 sid).cu).toNat)) % 2 = 0)
    (hrest : SolvesState16 (if (a - 1) % 2 == 0 then 2 else 10) restL restR) :
    SolvesState16 sid (List.replicate z 0 ++ a :: restL) (q :: restR) := by
  let need := z + (-(stateOfId16 sid).cu).toNat
  let ex1 := (q - need) / 2
  let ex2 := a - 1
  let nsid := if ex2 % 2 == 0 then 2 else 10
  have hst_eq : (stateOfId16 sid).cL = 0 ∧ (stateOfId16 sid).cR = 1 ∧
      (stateOfId16 sid).cv = 0 ∧ (stateOfId16 sid).cu ≤ 0 := by
    rcases hs with rfl | rfl <;> decide
  obtain ⟨hcL, hcR, hcv, hcu⟩ := hst_eq
  have hnst : stateOfId16 nsid = { cL := ex2 % 2, cR := 0, cu := 0, cv := -2 } := by
    dsimp [nsid]; by_cases hp : ex2 % 2 = 0 <;> simp [hp, stateOfId16, stateOfId] <;> omega
  obtain ⟨uf, vf, zL2, zR2, p2, hw2, hzL2, hzR2⟩ := hrest
  rw [hnst] at hw2; dsimp only at hw2
  rw [show (0 : Int) + 1 = 1 by omega, show (-2 : Int) + 1 = -1 by omega] at hw2
  have hw2p := simWalk_prepend_zeros (z + 1) 1 p2 1 (-1) (ex2 % 2 :: restL) (0 :: restR)
  rw [hw2] at hw2p
  have hq_sp : q = (0 + need) + 2 * ex1 := by omega
  have ha_sp : a = (ex2 % 2 + 1) + 2 * (ex2 / 2) := by omega
  have hcat0 : 0 :: (List.replicate z 0 ++ a :: restL) =
      List.replicate (z + 1) 0 ++ a :: restL := rfl
  have h1 := simWalk_rep_RL_1 ex1 ((stateOfId16 sid).cu + 1) 1 (0 + need)
    (List.replicate (z + 1) 0 ++ a :: restL) restR
  have h2 := simWalk_rep_R need ((stateOfId16 sid).cu + 1) 1 0
    (List.replicate (z + 1) 0 ++ a :: restL) restR
  have h3 := simWalk_rep_UD_at (ex2 / 2) (z + 1) 1 (ex2 % 2 + 1) restL (1 :: 0 :: restR)
  have hu1 : (stateOfId16 sid).cu + 1 + (need : Int) = ((z + 1 : Nat) : Int) := by dsimp [need]; omega
  refine ⟨uf + (z + 1 : Nat), vf + 1, List.replicate (z + 1) 0 ++ zL2, 0 :: zR2,
    repPair .R .L ex1 ++ List.replicate need .R ++ repPair .U .D (ex2 / 2) ++ [.D, .R] ++ p2, ?_,
    allZeroList_append_ts (allZeroList_replicate_ts (z + 1)) hzL2,
    by simp [allZeroList, hzR2]⟩
  rw [hcL, hcR, hcv, show (0 : Int) + 1 = 1 by omega, hcat0, hq_sp,
      simWalk_append, simWalk_append, simWalk_append, simWalk_append]
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  rw [hu1, ha_sp, h3]; dsimp only
  simp only [simWalk, simStep]
  rw [ite_true_ts (by omega : (0 : Int) ≤ ((z + 1 : Nat) : Int)),
      show (((z + 1 : Nat) : Int)).toNat = z + 1 by omega,
      decAt_replicate_zero_cons (z + 1) (ex2 % 2 + 1) restL (by omega)]
  dsimp [simStep, decAt]
  have hrr : (0 :: 0 :: restR) = List.replicate 1 0 ++ 0 :: restR := rfl
  rw [show (↑z + 1 : Int) + 1 = 1 + ((z + 1 : Nat) : Int) by omega,
      show (0 : Int) = -1 + ((1 : Nat) : Int) by omega, hrr]
  exact hw2p

/-- **Carry-1 Zero-Run Bridge (Right)**: mirror of `zeroJumpBridgeL_sound`. -/
theorem zeroJumpBridgeR_sound {sid z a q : Nat} {restL restR : List Nat}
    (hs : sid = 10 ∨ sid = 11) (ha : 1 ≤ a)
    (hq : z + (-(stateOfId16 sid).cv).toNat ≤ q)
    (heven : (q - (z + (-(stateOfId16 sid).cv).toNat)) % 2 = 0)
    (hrest : SolvesState16 (if (a - 1) % 2 == 0 then 0 else 4) restL restR) :
    SolvesState16 sid (q :: restL) (List.replicate z 0 ++ a :: restR) := by
  have hm : symStateId16 sid = 4 ∨ symStateId16 sid = 5 := by rcases hs with rfl | rfl <;> decide
  have hcv : (stateOfId16 (symStateId16 sid)).cu = (stateOfId16 sid).cv := by rcases hs with rfl | rfl <;> decide
  have hback : symStateId16 (symStateId16 sid) = sid := by rcases hs with rfl | rfl <;> decide
  have hlt : symStateId16 sid < 16 := by rcases hs with rfl | rfl <;> decide
  rw [← hback]
  apply solvesState16_sym hlt
  apply zeroJumpBridgeL_sound hm ha (by rw [hcv]; exact hq) (by rw [hcv]; exact heven)
  have hns : (if (a - 1) % 2 == 0 then 2 else 10) =
      symStateId16 (if (a - 1) % 2 == 0 then 0 else 4) := by split <;> decide
  rw [hns]
  exact solvesState16_sym (by split <;> omega) hrest

/-- Trailing zeros on either tape never affect solvability. -/
theorem trimTrailingZeros_sound {sid kL kR : Nat} {qL qR : List Nat}
    (h : SolvesState16 sid qL qR) :
    SolvesState16 sid (qL ++ List.replicate kL 0) (qR ++ List.replicate kR 0) := by
  obtain ⟨uf, vf, zL, zR, p, hw, hzL, hzR⟩ := h
  refine ⟨uf, vf, zL ++ List.replicate kL 0, zR ++ List.replicate kR 0, p, ?_,
    allZeroList_append_ts hzL (allZeroList_replicate_ts kL),
    allZeroList_append_ts hzR (allZeroList_replicate_ts kR)⟩
  simpa [List.cons_append] using simWalk_append_quotas p (List.replicate kL 0) (List.replicate kR 0) hw

/-- Leading zero skipped at `(-1, 1)` reduces to `CleanR` `(-1, 0)`. -/
theorem skipLeadingZeroR_sound {qL qR : List Nat}
    (h : SolvesState16 1 qL qR) : SolvesState16 14 qL (0 :: qR) := by
  obtain ⟨uf, vf, zL, zR, p, hw, hzL, hzR⟩ := h
  have hwp := simWalk_prepend_zeros 0 1 p 0 1 (0 :: qL) (0 :: qR)
  have h1 : stateOfId16 1 = { cL := 0, cR := 0, cu := -1, cv := 0 } := by decide
  have h14 : stateOfId16 14 = { cL := 0, cR := 0, cu := -1, cv := 1 } := by decide
  rw [h1] at hw; dsimp only at hw
  rw [show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega] at hw
  rw [hw] at hwp
  refine ⟨uf, vf + 1, zL, 0 :: zR, p, ?_, hzL, by simp [allZeroList, hzR]⟩
  rw [h14]; simpa using hwp

/-- Leading zero skipped at `(1, -1)` reduces to `CleanL` `(0, -1)`. -/
theorem skipLeadingZeroL_sound {qL qR : List Nat}
    (h : SolvesState16 3 qL qR) : SolvesState16 15 (0 :: qL) qR :=
  solvesState16_sym (sid := 14) (by omega) (skipLeadingZeroR_sound (solvesState16_sym (sid := 3) (by omega) h))

/-! ## 2. Unified `PartialGPT` -> `RootedH3Tree` Bridge (`T7` `L_2`-Leaves, `T8`, `T6b`) -/

private def revRangeTS (hi : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => hi :: revRangeTS (hi - 1) r

private theorem revRangeTS_len (hi : Nat) : (k : Nat) → (revRangeTS hi k).length = k
  | 0 => rfl
  | r + 1 => by simp [revRangeTS, revRangeTS_len]

private theorem revRangeTS_getD :
    (k hi idx d : Nat) → idx < k → (revRangeTS hi k).getD idx d = hi - idx
  | 0, _, _, _, h => by omega
  | _ + 1, _, 0, _, _ => by simp [revRangeTS]
  | r + 1, hi, idx + 1, d, h => by
      change (revRangeTS (hi - 1) r).getD idx d = hi - (idx + 1)
      rw [revRangeTS_getD r (hi - 1) idx d (by omega)]; omega

/-- **Unified `PartialGPT` Bridge (`twocursor_stretch_L2_bridge`)**:
    Given any completed Stage-2 `P_s2 : PartialGPT m` with contiguous Stage-3 host interval
    `[a2, b2]` (`1 ≤ a2 ≤ P_s2.A ≤ b2 + 1`, `b2 ≤ m`), a quota map `qbx : Nat → Nat` whose
    zero values correspond to `L_2`-leaves (`BranchA.p`) and positive values to `L_2`-stars,
    and a valid Stage-3 walk draining `qL, qR`, every matching `RootedH3Tree` (with arbitrary
    extra `centerLeaves` added afterwards by `lemma2_free_leaf_peeling`) is 0-centered graceful. -/
theorem twocursor_stretch_L2_bridge
    (m a2 b2 : Nat) (P_s2 : PartialGPT m) (hrem : P_s2.rem = 0)
    (qbx : Nat → Nat) (cu cv u3 v3 : Int) (qL qR zL3 zR3 : List Nat) (path_s3 : List CMove)
    (ha2_pos : 1 ≤ a2) (ha2_g0 : a2 ≤ P_s2.A) (hg0_b2 : P_s2.A ≤ b2 + 1) (hb2_m : b2 ≤ m)
    (hhL : P_s2.hL = (a2 : Int) + cu) (hhR : P_s2.hR = (b2 : Int) - cv)
    (hqL_len : qL.length = P_s2.A - a2) (hqR_len : qR.length = b2 + 1 - P_s2.A)
    (hqL_get : ∀ z, a2 ≤ z → z < P_s2.A → qL.getD (z - a2) 0 = qbx z)
    (hqR_get : ∀ z, P_s2.A ≤ z → z ≤ b2 → qR.getD (b2 - z) 0 = qbx z)
    (hw_s3 : simWalk cu cv qL qR path_s3 = some (u3, v3, zL3, zR3))
    (hzL3 : allZeroList zL3 = true) (hzR3 : allZeroList zR3 = true)
    (T : RootedH3Tree) (hnum : T.numEdges = m + (qL.sum + qR.sum))
    (aLbl : Fin T.branchesA.length → Nat)
    (bLbl : Fin T.starsB.length → Nat)
    (cLbl : Fin T.centerLeaves → Nat)
    (ha_rng : ∀ i, 1 ≤ aLbl i ∧ aLbl i ≤ m ∧ P_s2.par (aLbl i) = 0)
    (hb_rng : ∀ j, a2 ≤ bLbl j ∧ bLbl j ≤ b2 ∧ P_s2.par (bLbl j) = 0 ∧ qbx (bLbl j) = T.starsB[j])
    (hc_rng : ∀ k, 1 ≤ cLbl k ∧ cLbl k ≤ m ∧ P_s2.par (cLbl k) = 0)
    (ha_inj : Function.Injective aLbl)
    (hb_inj : Function.Injective bLbl)
    (hc_inj : Function.Injective cLbl)
    (hab_disj : ∀ i j, aLbl i ≠ bLbl j)
    (hac_disj : ∀ i k, aLbl i ≠ cLbl k)
    (hbc_disj : ∀ j k, bLbl j ≠ cLbl k)
    (aLeaves : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).p → Nat)
    (aStars : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).stars.length → Nat)
    (hl_spec : ∀ i k, a2 ≤ aLeaves i k ∧ aLeaves i k ≤ b2 ∧ P_s2.par (aLeaves i k) = aLbl i)
    (hs_spec : ∀ i j, a2 ≤ aStars i j ∧ aStars i j ≤ b2 ∧ P_s2.par (aStars i j) = aLbl i ∧
      qbx (aStars i j) = (T.branchesA[i]).stars[j])
    (hl_inj : ∀ i, Function.Injective (aLeaves i))
    (hs_inj : ∀ i, Function.Injective (aStars i))
    (hls_disj : ∀ i k j, aLeaves i k ≠ aStars i j) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let g0 := P_s2.A
  let L0 := qL.sum + qR.sum
  let P_st := P_s2.stretch hrem L0
  obtain ⟨P_fin, _, hrem_fin_raw, _, _, _, _, hpar_out, hcnt_fin⟩ :=
    PartialGPT.execWalk path_s3 P_st a2 (b2 + L0) hw_s3 rfl
      ha2_pos (by dsimp [P_st, PartialGPT.stretch]; rw [hqL_len]; omega)
      (by rw [hqR_len]; omega)
      (by dsimp [P_st, PartialGPT.stretch]; rw [hqR_len]; omega)
      (by omega)
      hhL (by dsimp [P_st, PartialGPT.stretch]; rw [hhR]; omega)
  have hrem_fin : P_fin.rem = 0 := by
    rw [hrem_fin_raw, allZeroList_sum_zero hzL3, allZeroList_sum_zero hzR3]
  let G0 := P_fin.toGracefulParentTree hrem_fin
  have hsh_inj : ∀ x y, shiftAt g0 L0 x = shiftAt g0 L0 y → x = y := by
    intro x y h; unfold shiftAt at h; split at h <;> split at h <;> omega
  have hsh_pos : ∀ x, 1 ≤ x → 1 ≤ shiftAt g0 L0 x := by
    intro x hx; unfold shiftAt; split <;> omega
  have hsh_le : ∀ x, x ≤ m → shiftAt g0 L0 x ≤ m + L0 := by
    intro x hx; unfold shiftAt; split <;> omega
  have hsh_par : ∀ x, 1 ≤ x → x ≤ m →
      P_fin.par (shiftAt g0 L0 x) = shiftAt g0 L0 (P_s2.par x) := by
    intro x hx1 hxm
    have hout : shiftAt g0 L0 x < P_st.A ∨ P_st.A + P_st.rem ≤ shiftAt g0 L0 x := by
      dsimp [P_st, PartialGPT.stretch, g0]; unfold shiftAt; split <;> omega
    rw [hpar_out _ hout]
    dsimp [P_st, PartialGPT.stretch, g0]
    have hnot : ¬(P_s2.A ≤ shiftAt P_s2.A L0 x ∧ shiftAt P_s2.A L0 x < P_s2.A + L0) := by
      unfold shiftAt; split <;> omega
    rw [ite_false_ts hnot]
    by_cases hlt : x < P_s2.A
    · rw [shiftAt_lt hlt]
      have hu : (if x < P_s2.A then x else x - L0) = x := ite_true_ts hlt _ _
      change shiftAt P_s2.A L0 (P_s2.par (if x < P_s2.A then x else x - L0)) = _
      rw [hu]
    · have hge : P_s2.A ≤ x := by omega
      rw [shiftAt_ge hge]
      have hu : (if x + L0 < P_s2.A then x + L0 else x + L0 - L0) = x := by
        rw [ite_false_ts (by omega)]; omega
      change shiftAt P_s2.A L0 (P_s2.par (if x + L0 < P_s2.A then x + L0 else x + L0 - L0)) = _
      rw [hu]
  have hcnt : ∀ z, a2 ≤ z → z ≤ b2 →
      (childrenIn P_fin.par g0 L0 (shiftAt g0 L0 z)).length = qbx z := by
    intro z hz1 hz2
    have hc := hcnt_fin (shiftAt g0 L0 z) (hsh_pos z (by omega))
    have hPstA : P_st.A = g0 := rfl
    have hPstR : P_st.rem = L0 := rfl
    rw [hPstA, hPstR] at hc
    by_cases hlt : z < g0
    · rw [shiftAt_lt hlt] at hc ⊢
      rw [ite_true_ts hlt, ite_true_ts (by rw [hqL_len]; omega)] at hc
      have hz0 : zL3.getD (z - a2) 0 = 0 := by
        by_cases hi : z - a2 < zL3.length
        · rw [getD_eq_getElem_ts _ _ _ hi]; exact allZeroList_iff.mp hzL3 _ (List.getElem_mem _)
        · exact getD_eq_default_ts _ _ _ (by omega)
      rw [hz0, hqL_get z hz1 hlt] at hc; omega
    · rw [shiftAt_ge (by omega)] at hc ⊢
      rw [ite_false_ts (by omega), ite_true_ts (by rw [hqR_len]; omega),
          show b2 + L0 - (z + L0) = b2 - z by omega] at hc
      have hz0 : zR3.getD (b2 - z) 0 = 0 := by
        by_cases hj : b2 - z < zR3.length
        · rw [getD_eq_getElem_ts _ _ _ hj]; exact allZeroList_iff.mp hzR3 _ (List.getElem_mem _)
        · exact getD_eq_default_ts _ _ _ (by omega)
      rw [hz0, hqR_get z (by omega) hz2] at hc; omega
  let childOf (z k : Nat) : Nat := (childrenIn P_fin.par g0 L0 (shiftAt g0 L0 z)).getD k 0
  have child_spec : ∀ z k, a2 ≤ z → z ≤ b2 → k < qbx z →
      g0 ≤ childOf z k ∧ childOf z k < g0 + L0 ∧ P_fin.par (childOf z k) = shiftAt g0 L0 z := by
    intro z k hz1 hz2 hk
    have hlt : k < (childrenIn P_fin.par g0 L0 (shiftAt g0 L0 z)).length := by rw [hcnt z hz1 hz2]; exact hk
    have hmem : childOf z k ∈ childrenIn P_fin.par g0 L0 (shiftAt g0 L0 z) := by
      dsimp [childOf]; rw [getD_eq_getElem_ts _ _ _ hlt]; exact List.getElem_mem _
    have hm := childrenIn_mem hmem
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  have child_inj : ∀ z k1 k2, a2 ≤ z → z ≤ b2 → k1 < qbx z → k2 < qbx z →
      childOf z k1 = childOf z k2 → k1 = k2 := by
    intro z k1 k2 hz1 hz2 h1 h2 heq
    have hl1 : k1 < (childrenIn P_fin.par g0 L0 (shiftAt g0 L0 z)).length := by rw [hcnt z hz1 hz2]; exact h1
    have hl2 : k2 < (childrenIn P_fin.par g0 L0 (shiftAt g0 L0 z)).length := by rw [hcnt z hz1 hz2]; exact h2
    dsimp [childOf] at heq
    rw [getD_eq_getElem_ts _ _ _ hl1, getD_eq_getElem_ts _ _ _ hl2] at heq
    exact list_nodup_getElem_inj (childrenIn_nodup _ _ _ _) hl1 hl2 heq
  let φVal : H3Vertex T → Nat
    | .center => 0
    | .l1Leaf k => shiftAt g0 L0 (cLbl k)
    | .bRoot j => shiftAt g0 L0 (bLbl j)
    | .bLeaf j k => childOf (bLbl j) k.val
    | .aRoot i => shiftAt g0 L0 (aLbl i)
    | .aL2Leaf i k => shiftAt g0 L0 (aLeaves i k)
    | .aL2Star i j => shiftAt g0 L0 (aStars i j)
    | .aL3Leaf i j k => childOf (aStars i j) k.val
  have hφ_le : ∀ v, φVal v ≤ m + L0 := by
    intro v; cases v with
    | center => exact Nat.zero_le _
    | l1Leaf k => exact hsh_le _ (hc_rng k).2.1
    | bRoot j => exact hsh_le _ (by have := hb_rng j; omega)
    | bLeaf j k =>
        have hb := hb_rng j
        have hcs := child_spec (bLbl j) k.val hb.1 hb.2.1 (by rw [hb.2.2.2]; exact k.isLt)
        have hB := P_s2.hB_le; rw [hrem] at hB
        change childOf (bLbl j) k.val ≤ m + L0
        have := hcs.2.1; dsimp [g0] at this; omega
    | aRoot i => exact hsh_le _ (ha_rng i).2.1
    | aL2Leaf i k => exact hsh_le _ (by have := hl_spec i k; omega)
    | aL2Star i j => exact hsh_le _ (by have := hs_spec i j; omega)
    | aL3Leaf i j k =>
        have hs := hs_spec i j
        have hcs := child_spec (aStars i j) k.val hs.1 hs.2.1 (by rw [hs.2.2.2]; exact k.isLt)
        have hB := P_s2.hB_le; rw [hrem] at hB
        change childOf (aStars i j) k.val ≤ m + L0
        have := hcs.2.1; dsimp [g0] at this; omega
  have hφ_pos : ∀ v, v ≠ .center → 0 < φVal v := by
    intro v hv; cases v with
    | center => exact absurd rfl hv
    | l1Leaf k => exact hsh_pos _ (hc_rng k).1
    | bRoot j => exact hsh_pos _ (by have := hb_rng j; omega)
    | bLeaf j k =>
        have hb := hb_rng j
        have hcs := child_spec (bLbl j) k.val hb.1 hb.2.1 (by rw [hb.2.2.2]; exact k.isLt)
        exact Nat.lt_of_lt_of_le P_s2.hA_pos hcs.1
    | aRoot i => exact hsh_pos _ (ha_rng i).1
    | aL2Leaf i k => exact hsh_pos _ (by have := hl_spec i k; omega)
    | aL2Star i j => exact hsh_pos _ (by have := hs_spec i j; omega)
    | aL3Leaf i j k =>
        have hs := hs_spec i j
        have hcs := child_spec (aStars i j) k.val hs.1 hs.2.1 (by rw [hs.2.2.2]; exact k.isLt)
        exact Nat.lt_of_lt_of_le P_s2.hA_pos hcs.1
  have hφ_par : ∀ v, v ≠ .center → P_fin.par (φVal v) = φVal v.parent := by
    intro v hv; cases v with
    | center => exact absurd rfl hv
    | l1Leaf k =>
        have hc := hc_rng k
        rw [show φVal (.l1Leaf k) = shiftAt g0 L0 (cLbl k) from rfl, hsh_par _ hc.1 hc.2.1,
            hc.2.2, shiftAt_lt P_s2.hA_pos]; rfl
    | bRoot j =>
        have hb := hb_rng j
        rw [show φVal (.bRoot j) = shiftAt g0 L0 (bLbl j) from rfl,
            hsh_par _ (by omega) (by omega), hb.2.2.1, shiftAt_lt P_s2.hA_pos]; rfl
    | bLeaf j k =>
        have hb := hb_rng j
        exact (child_spec (bLbl j) k.val hb.1 hb.2.1 (by rw [hb.2.2.2]; exact k.isLt)).2.2
    | aRoot i =>
        have ha := ha_rng i
        rw [show φVal (.aRoot i) = shiftAt g0 L0 (aLbl i) from rfl, hsh_par _ ha.1 ha.2.1,
            ha.2.2, shiftAt_lt P_s2.hA_pos]; rfl
    | aL2Leaf i k =>
        have hl := hl_spec i k
        rw [show φVal (.aL2Leaf i k) = shiftAt g0 L0 (aLeaves i k) from rfl,
            hsh_par _ (by omega) (by omega), hl.2.2]; rfl
    | aL2Star i j =>
        have hs := hs_spec i j
        rw [show φVal (.aL2Star i j) = shiftAt g0 L0 (aStars i j) from rfl,
            hsh_par _ (by omega) (by omega), hs.2.2.1]; rfl
    | aL3Leaf i j k =>
        have hs := hs_spec i j
        exact (child_spec (aStars i j) k.val hs.1 hs.2.1 (by rw [hs.2.2.2]; exact k.isLt)).2.2
  let hcast : ∀ (nT : Nat) (hE : nT = m + L0),
      ∃ GN : GracefulParentTree nT,
        GN.root.val = 0 ∧ (∀ v : Fin (nT + 1), v.val ≠ 0 → (GN.par v).val = P_fin.par v.val) := by
    intro nT hE; subst hE
    exact ⟨G0, rfl, fun v hv => by dsimp [G0, PartialGPT.toGracefulParentTree]; simp only [hv, dite_false]⟩
  obtain ⟨GN, hGN_r, hGN_p⟩ := hcast T.numEdges hnum
  refine T.zeroCentered_of_parentTree GN
    (fun v => ⟨φVal v, by rw [hnum]; exact Nat.lt_succ_of_le (hφ_le v)⟩)
    (Or.inl hGN_r)
    (Fin.ext (by simp [φVal, hGN_r]))
    (fun v hv heq => by
      have hv0 := congrArg Fin.val heq
      dsimp at hv0; rw [hGN_r] at hv0
      exact absurd hv0 (Nat.ne_of_gt (hφ_pos v hv)))
    (fun v hv => Fin.ext (by
      dsimp
      rw [hGN_p _ (Nat.ne_of_gt (hφ_pos v hv)), hφ_par v hv]))
    (fun u v hu hv hpeq heq => by
      have hveq : φVal u = φVal v := congrArg Fin.val heq
      cases u with
      | center => exact absurd rfl hu
      | l1Leaf k1 =>
          cases v with
          | center => exact absurd rfl hv
          | l1Leaf k2 => exact congrArg _ (hc_inj (hsh_inj _ _ hveq))
          | bRoot j2 => exact absurd (hsh_inj _ _ hveq).symm (hbc_disj j2 k1)
          | aRoot i2 => exact absurd (hsh_inj _ _ hveq).symm (hac_disj i2 k1)
          | _ => cases hpeq
      | bRoot j1 =>
          cases v with
          | center => exact absurd rfl hv
          | l1Leaf k2 => exact absurd (hsh_inj _ _ hveq) (hbc_disj j1 k2)
          | bRoot j2 => exact congrArg _ (hb_inj (hsh_inj _ _ hveq))
          | aRoot i2 => exact absurd (hsh_inj _ _ hveq).symm (hab_disj i2 j1)
          | _ => cases hpeq
      | bLeaf j1 k1 =>
          cases v with
          | bLeaf j2 k2 =>
              injection hpeq with hj; subst hj
              have hb := hb_rng j1
              exact congrArg _ (Fin.ext (child_inj _ k1.val k2.val hb.1 hb.2.1 (by rw [hb.2.2.2]; exact k1.isLt) (by rw [hb.2.2.2]; exact k2.isLt) hveq))
          | _ => cases hpeq
      | aRoot i1 =>
          cases v with
          | center => exact absurd rfl hv
          | l1Leaf k2 => exact absurd (hsh_inj _ _ hveq) (hac_disj i1 k2)
          | bRoot j2 => exact absurd (hsh_inj _ _ hveq) (hab_disj i1 j2)
          | aRoot i2 => exact congrArg _ (ha_inj (hsh_inj _ _ hveq))
          | _ => cases hpeq
      | aL2Leaf i1 k1 =>
          cases v with
          | aL2Leaf i2 k2 =>
              injection hpeq with hi; subst hi
              exact congrArg _ (hl_inj i1 (hsh_inj _ _ hveq))
          | aL2Star i2 j2 =>
              injection hpeq with hi; subst hi
              exact absurd (hsh_inj _ _ hveq) (hls_disj i1 k1 j2)
          | _ => cases hpeq
      | aL2Star i1 j1 =>
          cases v with
          | aL2Leaf i2 k2 =>
              injection hpeq with hi; subst hi
              exact absurd (hsh_inj _ _ hveq).symm (hls_disj i1 k2 j1)
          | aL2Star i2 j2 =>
              injection hpeq with hi; subst hi
              exact congrArg _ (hs_inj i1 (hsh_inj _ _ hveq))
          | _ => cases hpeq
      | aL3Leaf i1 j1 k1 =>
          cases v with
          | aL3Leaf i2 j2 k2 =>
              injection hpeq with hi hj; subst hi; subst hj
              have hs := hs_spec i1 j1
              exact congrArg _ (Fin.ext (child_inj _ k1.val k2.val hs.1 hs.2.1 (by rw [hs.2.2.2]; exact k1.isLt) (by rw [hs.2.2.2]; exact k2.isLt) hveq))
          | _ => cases hpeq)

/-! ## 3. Theorem `T8` — Static `G9`/`G10` Skeletons & `G8_all_odd_r1` -/

/-- Decidable validator for a completed (`rem = 0`) static `PartialGPT m`. -/
def checkStaticGPT (m A dLo : Nat) (hL hR : Int) (par rk : Nat → Nat) : Bool :=
  (1 ≤ A) && (A ≤ m + 1) && (1 ≤ dLo) && (dLo ≤ m + 1) &&
  (hL + (dLo : Int) == (A : Int)) && (((A + dLo : Nat) : Int) == hR + 1) &&
  (par 0 == 0) && (rk 0 == 0) &&
  (List.range' 1 m).all (fun x =>
    let p := par x
    let d := natDist x p
    let cross := (x < A && A ≤ p) || (p < A && A ≤ x)
    (p ≤ m) && (rk p < rk x) && (1 ≤ d) && (d ≤ m) && (cross == (dLo ≤ d))) &&
  (List.range' 1 m).all (fun d =>
    (List.range' 1 m).any (fun x => natDist x (par x) == d))

/-- Construct a completed `PartialGPT m` from `checkStaticGPT = true`. -/
def mkStaticPartialGPT (m A dLo : Nat) (hL hR : Int) (par rk : Nat → Nat)
    (hc : checkStaticGPT m A dLo hL hR par rk = true) : PartialGPT m :=
  have hall :
      1 ≤ A ∧ A ≤ m + 1 ∧ 1 ≤ dLo ∧ dLo ≤ m + 1 ∧
      hL + (dLo : Int) = (A : Int) ∧ ((A + dLo : Nat) : Int) = hR + 1 ∧
      par 0 = 0 ∧ rk 0 = 0 ∧
      (∀ x, 1 ≤ x → x ≤ m →
        par x ≤ m ∧ rk (par x) < rk x ∧ 1 ≤ natDist x (par x) ∧ natDist x (par x) ≤ m ∧
        (((x < A ∧ A ≤ par x) ∨ (par x < A ∧ A ≤ x)) ↔ dLo ≤ natDist x (par x))) ∧
      (∀ d, 1 ≤ d → d ≤ m → ∃ x, 1 ≤ x ∧ x ≤ m ∧ natDist x (par x) = d) := by
    unfold checkStaticGPT at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, List.mem_range', Nat.one_mul] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hx⟩, hd⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
    · intro x hx1 hxm
      obtain ⟨⟨⟨⟨hp, hr⟩, hd1⟩, hdm⟩, hcr⟩ := hx x ⟨x - 1, by omega, by omega⟩
      refine ⟨hp, hr, hd1, hdm, ?_⟩
      constructor
      · intro hc1
        have ht : ((x < A && A ≤ par x) || (par x < A && A ≤ x)) = true := by
          rcases hc1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
        rw [ht] at hcr; exact decide_eq_true_iff.mp hcr.symm
      · intro hd2
        have ht : decide (dLo ≤ natDist x (par x)) = true := decide_eq_true hd2
        change ((x < A && A ≤ par x) || (par x < A && A ≤ x)) = decide (dLo ≤ natDist x (par x)) at hcr
        rw [ht] at hcr
        simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hcr
    · intro d hd1 hdm
      obtain ⟨x, ⟨i, hi, rfl⟩, heq⟩ := hd d ⟨d - 1, by omega, by omega⟩
      exact ⟨1 + i, by omega, by omega, heq⟩
  have hinj : ∀ x y, 1 ≤ x → x ≤ m → 1 ≤ y → y ≤ m →
      natDist x (par x) = natDist y (par y) → x = y := by
    let f : Fin m → Fin m := fun i =>
      ⟨natDist (i.val + 1) (par (i.val + 1)) - 1,
        by have := hall.2.2.2.2.2.2.2.2.1 (i.val + 1) (by omega) (by omega); omega⟩
    have hsurj : Function.Surjective f := by
      intro d
      obtain ⟨x, hx1, hxm, hdx⟩ := hall.2.2.2.2.2.2.2.2.2 (d.val + 1) (by omega) (by omega)
      refine ⟨⟨x - 1, by omega⟩, Fin.ext ?_⟩
      dsimp [f]; rw [show x - 1 + 1 = x by omega, hdx]; omega
    let g : Fin m → Fin m := fun d => Classical.choose (hsurj d)
    have hginj : Function.Injective g := fun d1 d2 h => by
      have := congrArg f h
      simpa [g, Classical.choose_spec (hsurj d1), Classical.choose_spec (hsurj d2)] using this
    have hgsurj := fin_surjective_of_injective g hginj
    intro x y hx1 hxm hy1 hym hdeq
    obtain ⟨dx, hdx⟩ := hgsurj ⟨x - 1, by omega⟩
    obtain ⟨dy, hdy⟩ := hgsurj ⟨y - 1, by omega⟩
    have hfx : dx = f ⟨x - 1, by omega⟩ := by
      rw [← hdx]; exact (Classical.choose_spec (hsurj dx)).symm
    have hfy : dy = f ⟨y - 1, by omega⟩ := by
      rw [← hdy]; exact (Classical.choose_spec (hsurj dy)).symm
    have hde : f ⟨x - 1, by omega⟩ = f ⟨y - 1, by omega⟩ := by
      apply Fin.ext; dsimp [f]
      rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega, hdeq]
    have hxy : (⟨x - 1, by omega⟩ : Fin m) = ⟨y - 1, by omega⟩ := by
      rw [← hdx, ← hdy, hfx, hfy, hde]
    have hv_eq := congrArg Fin.val hxy; dsimp at hv_eq; omega
  { A := A, rem := 0, dLo := dLo, hL := hL, hR := hR, par := par, rank := rk
    hA_pos := hall.1, hB_le := by have := hall.2.1; omega
    hd_pos := hall.2.2.1, hd_le := by have := hall.2.2.2.1; omega
    hcurL := hall.2.2.2.2.1, hcurR := hall.2.2.2.2.2.1
    par_zero := hall.2.2.2.2.2.2.1, rank_zero := hall.2.2.2.2.2.2.2.1
    vacant_par := fun _ h1 h2 => by omega
    active_par := fun x hx1 hxm _ => by
      have := hall.2.2.2.2.2.2.2.2.1 x hx1 hxm
      exact ⟨this.1, by unfold Active; omega, this.2.1⟩
    diff_valid := fun x hx1 hxm _ => by
      have := hall.2.2.2.2.2.2.2.2.1 x hx1 hxm
      exact ⟨this.2.2.1, this.2.2.2.1, by omega⟩
    diff_surj := fun d hd1 hdm _ => by
      obtain ⟨x, hx1, hxm, heq⟩ := hall.2.2.2.2.2.2.2.2.2 d hd1 hdm
      exact ⟨x, hx1, hxm, by unfold Active; omega, heq⟩
    diff_inj := fun x y hx1 hxm hy1 hym _ _ h => hinj x y hx1 hxm hy1 hym h
    cross_iff := fun x hx1 hxm _ => by
      simpa using (hall.2.2.2.2.2.2.2.2.1 x hx1 hxm).2.2.2.2 }

/-- Static `G9_D4_2223` parent function (`m = 13`, `L1 = {1, 11, 12, 13}`, `d = (2, 2, 3, 2)`). -/
def g9Par : Nat → Nat
  | 2 | 4 => 11
  | 3 | 5 => 13
  | 6 | 7 => 1
  | 8 | 9 | 10 => 12
  | _ => 0

def g9Rank : Nat → Nat
  | 0 => 0
  | 1 | 11 | 12 | 13 => 1
  | _ => 2

theorem g9_valid : checkStaticGPT 13 6 5 1 10 g9Par g9Rank = true := by decide
def g9Stage2 : PartialGPT 13 := mkStaticPartialGPT 13 6 5 1 10 g9Par g9Rank g9_valid

/-- Static `G10_D4_2222` parent function (`m = 12`, `L1 = {1, 10, 11, 12}`, `d = (2, 2, 2, 2)`). -/
def g10Par : Nat → Nat
  | 2 | 5 => 10
  | 3 | 6 => 12
  | 4 | 8 => 1
  | 7 | 9 => 11
  | _ => 0

def g10Rank : Nat → Nat
  | 0 => 0
  | 1 | 10 | 11 | 12 => 1
  | _ => 2

theorem g10_valid : checkStaticGPT 12 7 5 2 11 g10Par g10Rank = true := by decide
def g10Stage2 : PartialGPT 12 := mkStaticPartialGPT 12 7 5 2 11 g10Par g10Rank g10_valid

/-- Helper turning a `PartialGPT m` (`rem = 0`) + branch-slot mapping into `HasZeroCenteredGraceful`. -/
theorem g9_D4_2223_graceful (T : Diam6Tree) (hB : T.starsB = []) (hA_len : T.branchesA.length = 4)
    (qbx : Nat → Nat) (u3 v3 : Int) (qL qR zL3 zR3 : List Nat) (path_s3 : List CMove)
    (hqL_len : qL.length = 4) (hqR_len : qR.length = 5)
    (hqL_get : ∀ z, 2 ≤ z → z < 6 → qL.getD (z - 2) 0 = qbx z)
    (hqR_get : ∀ z, 6 ≤ z → z ≤ 10 → qR.getD (10 - z) 0 = qbx z)
    (hw_s3 : simWalk (-1) 0 qL qR path_s3 = some (u3, v3, zL3, zR3))
    (hzL3 : allZeroList zL3 = true) (hzR3 : allZeroList zR3 = true)
    (aLbl : Fin T.branchesA.length → Nat)
    (ha_set : ∀ i, aLbl i = 1 ∨ aLbl i = 11 ∨ aLbl i = 12 ∨ aLbl i = 13)
    (ha_inj : Function.Injective aLbl)
    (aLeaves : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).p → Nat)
    (aStars : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).stars.length → Nat)
    (hl_spec : ∀ i k, 2 ≤ aLeaves i k ∧ aLeaves i k ≤ 10 ∧ g9Par (aLeaves i k) = aLbl i)
    (hs_spec : ∀ i j, 2 ≤ aStars i j ∧ aStars i j ≤ 10 ∧ g9Par (aStars i j) = aLbl i ∧
      qbx (aStars i j) = (T.branchesA[i]).stars[j])
    (hl_inj : ∀ i, Function.Injective (aLeaves i))
    (hs_inj : ∀ i, Function.Injective (aStars i))
    (hls_disj : ∀ i k j, aLeaves i k ≠ aStars i j)
    (hnum0 : T.stripCenterLeaves.numEdges = 13 + (qL.sum + qR.sum)) :
    HasDiameter6 T.toGraph ∧ HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  refine ⟨T.hasDiameter6, lemma2_free_leaf_peeling T.toRootedH3Tree ?_⟩
  let _ := hA_len
  have hj0 : Fin T.stripCenterLeaves.starsB.length → False := fun ⟨jv, hjv⟩ => by
    change jv < T.starsB.length at hjv; rw [hB] at hjv; simp at hjv
  exact twocursor_stretch_L2_bridge 13 2 10 g9Stage2 rfl qbx (-1) 0 u3 v3 qL qR zL3 zR3 path_s3
    (by omega) (by decide) (by decide) (by omega)
    (by decide) (by decide) hqL_len hqR_len hqL_get hqR_get hw_s3 hzL3 hzR3
    T.stripCenterLeaves hnum0 aLbl (fun j => (hj0 j).elim) (fun k => k.elim0)
    (fun i => by rcases ha_set i with h | h | h | h <;> simp [h, g9Stage2, mkStaticPartialGPT, g9Par])
    (fun j => (hj0 j).elim) (fun k => k.elim0)
    ha_inj (fun j => (hj0 j).elim) (fun k => k.elim0)
    (fun _ j => (hj0 j).elim) (fun _ k => k.elim0) (fun j _ => (hj0 j).elim)
    aLeaves aStars hl_spec hs_spec hl_inj hs_inj hls_disj

/-- **Theorem `T8` (`G10_D4_2222`)**: exact `c = 0` `k`-cut Stage-2 skeleton for `D = 4, d = [2,2,2,2]`. -/
theorem g10_D4_2222_graceful (T : Diam6Tree) (hB : T.starsB = []) (hA_len : T.branchesA.length = 4)
    (qbx : Nat → Nat) (u3 v3 : Int) (qL qR zL3 zR3 : List Nat) (path_s3 : List CMove)
    (hqL_len : qL.length = 5) (hqR_len : qR.length = 3)
    (hqL_get : ∀ z, 2 ≤ z → z < 7 → qL.getD (z - 2) 0 = qbx z)
    (hqR_get : ∀ z, 7 ≤ z → z ≤ 9 → qR.getD (9 - z) 0 = qbx z)
    (hw_s3 : simWalk 0 (-2) qL qR path_s3 = some (u3, v3, zL3, zR3))
    (hzL3 : allZeroList zL3 = true) (hzR3 : allZeroList zR3 = true)
    (aLbl : Fin T.branchesA.length → Nat)
    (ha_set : ∀ i, aLbl i = 1 ∨ aLbl i = 10 ∨ aLbl i = 11 ∨ aLbl i = 12)
    (ha_inj : Function.Injective aLbl)
    (aLeaves : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).p → Nat)
    (aStars : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).stars.length → Nat)
    (hl_spec : ∀ i k, 2 ≤ aLeaves i k ∧ aLeaves i k ≤ 9 ∧ g10Par (aLeaves i k) = aLbl i)
    (hs_spec : ∀ i j, 2 ≤ aStars i j ∧ aStars i j ≤ 9 ∧ g10Par (aStars i j) = aLbl i ∧
      qbx (aStars i j) = (T.branchesA[i]).stars[j])
    (hl_inj : ∀ i, Function.Injective (aLeaves i))
    (hs_inj : ∀ i, Function.Injective (aStars i))
    (hls_disj : ∀ i k j, aLeaves i k ≠ aStars i j)
    (hnum0 : T.stripCenterLeaves.numEdges = 12 + (qL.sum + qR.sum)) :
    HasDiameter6 T.toGraph ∧ HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  refine ⟨T.hasDiameter6, lemma2_free_leaf_peeling T.toRootedH3Tree ?_⟩
  let _ := hA_len
  have hj0 : Fin T.stripCenterLeaves.starsB.length → False := fun ⟨jv, hjv⟩ => by
    change jv < T.starsB.length at hjv; rw [hB] at hjv; simp at hjv
  exact twocursor_stretch_L2_bridge 12 2 9 g10Stage2 rfl qbx 0 (-2) u3 v3 qL qR zL3 zR3 path_s3
    (by omega) (by decide) (by decide) (by omega)
    (by decide) (by decide) hqL_len hqR_len hqL_get hqR_get hw_s3 hzL3 hzR3
    T.stripCenterLeaves hnum0 aLbl (fun j => (hj0 j).elim) (fun k => k.elim0)
    (fun i => by rcases ha_set i with h | h | h | h <;> simp [h, g10Stage2, mkStaticPartialGPT, g10Par])
    (fun j => (hj0 j).elim) (fun k => k.elim0)
    ha_inj (fun j => (hj0 j).elim) (fun k => k.elim0)
    (fun _ j => (hj0 j).elim) (fun _ k => k.elim0) (fun j _ => (hj0 j).elim)
    aLeaves aStars hl_spec hs_spec hl_inj hs_inj hls_disj

/-- **Theorem `T8` (`G8_all_odd_r1` Stage-2 walk)**: even `D = 2p ≥ 4`, all `d_i` odd,
    final four arms `o1, o2, o3, o4 ≥ 3` (`RUDRLURRLUUU` wiggle-expanded), `s_pairs ≥ 0`,
    and 1 reserved center leaf at `m - p` (leaving exact Stage-3 entry `(-1, 1)`). -/
def g8TermPath : List CMove := decodeMoves 12 238482

theorem g8_term_base_valid :
    simWalk (-1) 0 [3, 3] [3, 3] g8TermPath = some (1, 4, [0, 0], [0, 0]) := by decide

private theorem simWalk_oddPairs :
    (k : Nat) → (rL rR : List Nat) →
    rL.length = k → rR.length = k →
    (∀ x ∈ rL, x % 2 = 1) → (∀ y ∈ rR, y % 2 = 1) →
    (tL tR : List Nat) →
    ∃ path : List CMove,
      simWalk (-1) 0 (rL ++ tL) (rR ++ tR) path =
        some ((k : Int) - 1, (k : Int), List.replicate k 0 ++ tL, List.replicate k 0 ++ tR)
  | 0, [], [], _, _, _, _, tL, tR => ⟨[], by simp [simWalk]⟩
  | 0, _ :: _, _, h, _, _, _, _, _ => by simp at h
  | 0, _, _ :: _, _, h, _, _, _, _ => by simp at h
  | k + 1, [], _, h, _, _, _, _, _ => by simp at h
  | k + 1, _, [], _, h, _, _, _, _ => by simp at h
  | k + 1, a :: as, b :: bs, hL, hR, hoL, hoR, tL, tR => by
      have ha : a = 1 + 2 * (a / 2) := by have := hoL a List.mem_cons_self; omega
      have hb : b = 1 + 2 * (b / 2) := by have := hoR b List.mem_cons_self; omega
      have h1 := simWalk_repPair_RL_at (b / 2) 0 (-1) (a :: (as ++ tL)) [] 1 (bs ++ tR) rfl
      have h2 := simWalk_repPair_UD_at (a / 2) 0 0 (0 :: (bs ++ tR)) [] 1 (as ++ tL) rfl
      obtain ⟨p_rest, hrest⟩ := simWalk_oddPairs k as bs (by simp at hL; omega) (by simp at hR; omega)
        (fun x hx => hoL x (List.mem_cons_of_mem _ hx))
        (fun y hy => hoR y (List.mem_cons_of_mem _ hy)) tL tR
      have hshift := simWalk_prepend_zeros 1 1 p_rest (-1) 0 (as ++ tL) (bs ++ tR)
      rw [hrest] at hshift
      refine ⟨repPair .R .L (b / 2) ++ [.R] ++ repPair .U .D (a / 2) ++ [.U] ++ p_rest, ?_⟩
      simp only [List.cons_append, simWalk_append]
      simp only [List.nil_append, Int.ofNat_zero] at h1 h2
      have hb' : b :: (bs ++ tR) = (1 + 2 * (b / 2)) :: (bs ++ tR) := congrArg (· :: (bs ++ tR)) hb
      rw [hb', h1]
      dsimp only
      simp only [simWalk, simStep, ite_true_ts (by omega : (0 : Int) ≤ 0), show Int.toNat 0 = 0 from rfl, decAt,
        ite_true_ts (by omega : 0 < 1), show (1 : Nat) - 1 = 0 from rfl]
      have ha' : a :: (as ++ tL) = (1 + 2 * (a / 2)) :: (as ++ tL) := congrArg (· :: (as ++ tL)) ha
      rw [ha', show (-1 : Int) + 1 = 0 by omega, h2]
      dsimp only
      simp only [ite_true_ts (by omega : (0 : Int) ≤ 0), show Int.toNat 0 = 0 from rfl, decAt,
        ite_true_ts (by omega : 0 < 1), show (1 : Nat) - 1 = 0 from rfl, show (0 : Int) + 1 = 1 by omega]
      have hsh' : simWalk 0 1 (0 :: (as ++ tL)) (0 :: (bs ++ tR)) p_rest =
          some ((k : Int) - 1 + 1, (k : Int) + 1, 0 :: (List.replicate k 0 ++ tL),
                0 :: (List.replicate k 0 ++ tR)) := by simpa using hshift
      rw [hsh', show (k : Int) - 1 + 1 = ((k + 1 : Nat) : Int) - 1 by omega,
          show (k : Int) + 1 = ((k + 1 : Nat) : Int) by omega]
      simp only [List.replicate_succ, List.cons_append]

theorem g8_stage2_sound (rL rR : List Nat) (o1 o2 o3 o4 s_pairs : Nat)
    (hlen : rL.length = rR.length)
    (hoL : ∀ x ∈ rL, x % 2 = 1) (hoR : ∀ y ∈ rR, y % 2 = 1)
    (h1 : 3 ≤ o1 ∧ o1 % 2 = 1) (h2 : 3 ≤ o2 ∧ o2 % 2 = 1)
    (h3 : 3 ≤ o3 ∧ o3 % 2 = 1) (h4 : 3 ≤ o4 ∧ o4 % 2 = 1) :
    let dL := rL ++ [o1, o2]
    let dR := rR ++ [o3, o4]
    let p := rL.length + 2
    let M := dL.sum + dR.sum
    let m := (p + s_pairs) + M + (p + 1 + s_pairs)
    ∃ P : PartialGPT m,
      P.rem = 0 ∧ p + s_pairs + 1 ≤ P.A ∧ P.A ≤ m - p - s_pairs ∧
      P.hL = ((p + 1 : Nat) : Int) + (-1) ∧
      P.hR = ((m - p - 1 : Nat) : Int) - 1 ∧
      P.par (m - p) = 0 ∧
      (∀ z, p + 1 ≤ z → z < p + 1 + s_pairs → P.par z = 0) ∧
      (∀ z, m - p - s_pairs ≤ z → z ≤ m - p - 1 → P.par z = 0) ∧
      (∀ i < p, P.par (1 + i) = 0 ∧ (childrenIn P.par (p + s_pairs + 1) M (1 + i)).length = dL.getD i 0) ∧
      (∀ j < p, P.par (m - j) = 0 ∧ (childrenIn P.par (p + s_pairs + 1) M (m - j)).length = dR.getD j 0) := by
  intro dL dR p M m
  let k := rL.length
  let dL' := dL; let dR' := dR
  obtain ⟨p_pre, hw_pre⟩ := simWalk_oddPairs k rL rR rfl hlen.symm hoL hoR [o1, o2] [o3, o4]
  let hl := [(o1 - 3) / 2, (o2 - 3) / 2]
  let hr := [(o3 - 3) / 2, (o4 - 3) / 2]
  obtain ⟨hL', hR', hw_term, hzL', hzR'⟩ := expandWiggles_sound g8TermPath hl hr g8_term_base_valid
  have htermL : zipAdd2 [3, 3] hl = [o1, o2] := by
    simp only [hl, zipAdd2, List.cons.injEq, and_true]; constructor <;> omega
  have htermR : zipAdd2 [3, 3] hr = [o3, o4] := by
    simp only [hr, zipAdd2, List.cons.injEq, and_true]; constructor <;> omega
  have hL0 : ∀ i, hL'.getD i 0 = 0 := fun i => hzL' i (by cases i with | zero => right; decide | succ i => cases i with | zero => right; decide | succ _ => left; rfl)
  have hR0 : ∀ j, hR'.getD j 0 = 0 := fun j => hzR' j (by cases j with | zero => right; decide | succ j => cases j with | zero => right; decide | succ _ => left; rfl)
  rw [htermL, htermR, zipAdd2_zero_all hL0, zipAdd2_zero_all hR0] at hw_term
  have hw_tsh := simWalk_prepend_zeros k k (expandWiggles (-1) 0 hl hr g8TermPath) (-1) 0 [o1, o2] [o3, o4]
  rw [hw_term] at hw_tsh
  have hw_full : simWalk (-1) 0 dL dR (p_pre ++ expandWiggles (-1) 0 hl hr g8TermPath) =
      some ((k + 1 : Int), (k + 4 : Int), List.replicate p 0, List.replicate p 0) := by
    rw [simWalk_append, hw_pre]
    dsimp only
    have hw_tsh' : simWalk ((k : Int) - 1) (k : Int) (List.replicate k 0 ++ [o1, o2])
        (List.replicate k 0 ++ [o3, o4]) (expandWiggles (-1) 0 hl hr g8TermPath) =
        some ((1 : Int) + k, (4 : Int) + k, List.replicate k 0 ++ [0, 0], List.replicate k 0 ++ [0, 0]) := by
      simpa [show (-1 : Int) + (k : Int) = (k : Int) - 1 by omega, show (0 : Int) + (k : Int) = (k : Int) by omega] using hw_tsh
    rw [hw_tsh']
    have hrep2 : List.replicate k 0 ++ [0, 0] = List.replicate p 0 := by
      apply List.ext_getElem (by simp [p, k])
      intro i hi1 _
      by_cases hi : i < k
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate, List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp only [List.length_replicate]
        have : i - k = 0 ∨ i - k = 1 := by simp at hi1; omega
        rcases this with h | h <;> simp [h]
    rw [hrep2, show (1 : Int) + (k : Nat) = (k + 1 : Int) by omega,
        show (4 : Int) + (k : Nat) = (k + 4 : Int) by omega]
  let P0 := PartialGPT.initStarBag (p + s_pairs) (p + 1 + s_pairs) M
  obtain ⟨P, _, hrem, hA1, hA2, hhL, hhR, hout, hcnt⟩ :=
    PartialGPT.execWalk (p_pre ++ expandWiggles (-1) 0 hl hr g8TermPath) P0 1 m hw_full rfl
      (by omega)
      (by dsimp [P0, PartialGPT.initStarBag, dL, p, k]; simp; omega)
      (by dsimp [dR, p, k, m, M, dL]; simp [hlen]; omega)
      (by dsimp [P0, PartialGPT.initStarBag, dR, p, k, m]; simp [hlen]; omega)
      (by omega)
      (by dsimp [P0, PartialGPT.initStarBag])
      (by dsimp [P0, PartialGPT.initStarBag, m]; omega)
  have hrem0 : P.rem = 0 := by
    rw [hrem, allZeroList_sum_zero (allZeroList_replicate_ts p)]
  refine ⟨P, hrem0, hA1, by dsimp [P0, PartialGPT.initStarBag] at hA2; omega,
    by rw [hhL]; dsimp [p, k]; omega,
    by rw [hhR]; dsimp [p, k, m, M, dL, dR]; omega,
    hout (m - p) (by dsimp [P0, PartialGPT.initStarBag, m]; omega),
    fun z hz1 hz2 => hout z (by dsimp [P0, PartialGPT.initStarBag]; omega),
    fun z hz1 hz2 => hout z (by dsimp [P0, PartialGPT.initStarBag, m]; omega),
    fun i hi => ⟨hout (1 + i) (by dsimp [P0, PartialGPT.initStarBag]; omega), ?_⟩,
    fun j hj => ⟨hout (m - j) (by dsimp [P0, PartialGPT.initStarBag, m]; omega), ?_⟩⟩
  · have hc := hcnt (1 + i) (by omega)
    have hlt1 : 1 + i < P0.A := by dsimp [P0, PartialGPT.initStarBag]; omega
    have hdL_len : dL.length = p := by simp [dL, p]
    rw [ite_true_ts hlt1, ite_true_ts (by omega), show 1 + i - 1 = i by omega,
        show (List.replicate p 0).getD i 0 = 0 by
          rw [getD_eq_getElem_ts _ _ _ (by rw [List.length_replicate]; exact hi), List.getElem_replicate]] at hc
    dsimp [P0, PartialGPT.initStarBag] at hc; omega
  · have hc := hcnt (m - j) (by dsimp [m]; omega)
    have hge1 : ¬(m - j < P0.A) := by dsimp [P0, PartialGPT.initStarBag, m]; omega
    have hdR_len : dR.length = p := by simp [dR, p, hlen]
    rw [ite_false_ts hge1, ite_true_ts (by dsimp [m]; omega), show m - (m - j) = j by dsimp [m]; omega,
        show (List.replicate p 0).getD j 0 = 0 by
          rw [getD_eq_getElem_ts _ _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]] at hc
    dsimp [P0, PartialGPT.initStarBag] at hc; omega

/-- **Theorem `T8` (`G8_all_odd_r1` graceful)**: lifts `g8_stage2_sound` + a Stage-3 walk
    to `HasDiameter6 ∧ HasZeroCenteredGraceful` for arbitrary `r ≥ 1` center leaves. -/
theorem g8_all_odd_r1_graceful (T : Diam6Tree) (rL rR : List Nat) (o1 o2 o3 o4 : Nat)
    (hr1 : 1 ≤ T.centerLeaves)
    (P : PartialGPT ((rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + (rL.length + 3 + T.starsB.length / 2)))
    (hrem : P.rem = 0)
    (hA1 : rL.length + 3 ≤ P.A)
    (hA2 : P.A ≤ (rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 + 1)
    (hhL : P.hL = ((rL.length + 3 : Nat) : Int) + (-1))
    (hhR : P.hR = (((rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 : Nat) : Int) - 1)
    (hpar_cl : P.par ((rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 + 1) = 0)
    (qbx : Nat → Nat) (u3 v3 : Int) (qL qR zL3 zR3 : List Nat) (path_s3 : List CMove)
    (hqL_len : qL.length = P.A - (rL.length + 3))
    (hqR_len : qR.length = ((rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2) + 1 - P.A)
    (hqL_get : ∀ z, rL.length + 3 ≤ z → z < P.A → qL.getD (z - (rL.length + 3)) 0 = qbx z)
    (hqR_get : ∀ z, P.A ≤ z → z ≤ (rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 →
      qR.getD (((rL.length + 2 + T.starsB.length / 2) +
        ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2) - z) 0 = qbx z)
    (hw_s3 : simWalk (-1) 1 qL qR path_s3 = some (u3, v3, zL3, zR3))
    (hzL3 : allZeroList zL3 = true) (hzR3 : allZeroList zR3 = true)
    (aLbl : Fin T.branchesA.length → Nat)
    (bLbl : Fin T.starsB.length → Nat)
    (ha_rng : ∀ i, 1 ≤ aLbl i ∧ aLbl i ≤ (rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + (rL.length + 3 + T.starsB.length / 2) ∧
      P.par (aLbl i) = 0 ∧
      aLbl i ≠ (rL.length + 2 + T.starsB.length / 2) +
        ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 + 1)
    (hb_rng : ∀ j, rL.length + 3 ≤ bLbl j ∧ bLbl j ≤ (rL.length + 2 + T.starsB.length / 2) +
      ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 ∧
      P.par (bLbl j) = 0 ∧ qbx (bLbl j) = T.starsB[j])
    (ha_inj : Function.Injective aLbl) (hb_inj : Function.Injective bLbl)
    (hab_disj : ∀ i j, aLbl i ≠ bLbl j)
    (aLeaves : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).p → Nat)
    (aStars : (i : Fin T.branchesA.length) → Fin (T.branchesA[i]).stars.length → Nat)
    (hl_spec : ∀ i k, rL.length + 3 ≤ aLeaves i k ∧
      aLeaves i k ≤ (rL.length + 2 + T.starsB.length / 2) +
        ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 ∧
      P.par (aLeaves i k) = aLbl i)
    (hs_spec : ∀ i j, rL.length + 3 ≤ aStars i j ∧
      aStars i j ≤ (rL.length + 2 + T.starsB.length / 2) +
        ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + T.starsB.length / 2 ∧
      P.par (aStars i j) = aLbl i ∧ qbx (aStars i j) = (T.branchesA[i]).stars[j])
    (hl_inj : ∀ i, Function.Injective (aLeaves i))
    (hs_inj : ∀ i, Function.Injective (aStars i))
    (hls_disj : ∀ i k j, aLeaves i k ≠ aStars i j)
    (hnum1 : T.stripCenterLeaves.numEdges + 1 =
      (rL.length + 2 + T.starsB.length / 2) +
        ((rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum) + (rL.length + 3 + T.starsB.length / 2) +
        (qL.sum + qR.sum)) :
    HasDiameter6 T.toGraph ∧ HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  let T1 : RootedH3Tree :=
    { branchesA := T.branchesA, starsB := T.starsB, starsB_pos := T.starsB_pos, centerLeaves := 1 }
  let sp := T.starsB.length / 2
  let M := (rL ++ [o1, o2]).sum + (rR ++ [o3, o4]).sum
  let m := (rL.length + 2 + sp) + M + (rL.length + 3 + sp)
  let a2 := rL.length + 3
  let b2 := (rL.length + 2 + sp) + M + sp
  have hT1 : HasZeroCenteredGraceful T1.numEdges T1.toGraph .center :=
    twocursor_stretch_L2_bridge m a2 b2 P hrem qbx (-1) 1 u3 v3 qL qR zL3 zR3 path_s3
      (by omega) hA1 hA2 (by omega) hhL hhR hqL_len hqR_len hqL_get hqR_get hw_s3 hzL3 hzR3
      T1 (by dsimp [T1, RootedH3Tree.numEdges] at *; dsimp [RootedH3Tree.stripCenterLeaves, RootedH3Tree.numEdges] at hnum1; omega)
      aLbl bLbl (fun _ => b2 + 1)
      (fun i => ⟨(ha_rng i).1, (ha_rng i).2.1, (ha_rng i).2.2.1⟩)
      hb_rng
      (fun _ => ⟨by omega, by omega, hpar_cl⟩)
      ha_inj hb_inj (fun x y _ => Subsingleton.elim x y)
      hab_disj (fun i _ => (ha_rng i).2.2.2) (fun j _ => by have := hb_rng j; omega)
      aLeaves aStars hl_spec hs_spec hl_inj hs_inj hls_disj
  have hadd : ∀ (t : Nat), HasZeroCenteredGraceful
      (addCenterLeaves T1 t).numEdges (addCenterLeaves T1 t).toGraph .center := by
    intro t
    obtain ⟨f0, hf0, hfc⟩ := hT1
    have hcut : IsKCut T1 f0 (T1.numEdges + 1) (T1.numEdges + 1) :=
      ⟨Nat.le_refl _, by omega, Nat.le_refl _, fun u v _ _ => by
        have hu := (f0 u).isLt; have hv := (f0 v).isLt
        exact ⟨fun h => by omega, fun h => by omega⟩⟩
    obtain ⟨f1, hf1, hemb, _⟩ :=
      (extAtCenter T1 t).kCut_graceful hf0 hcut (Or.inl (by omega))
    refine ⟨f1, hf1, ?_⟩
    have hc := hemb .center
    dsimp [extAtCenter] at hc
    rw [hc, hfc, shiftAt_lt (by omega)]
  have hres := hadd (T.centerLeaves - 1)
  have hr_eq : 1 + (T.centerLeaves - 1) = T.centerLeaves := by omega
  cases T with
  | mk tr _ =>
      cases tr with
      | mk bA sB hsB cL =>
          dsimp [T1, addCenterLeaves] at hres hr_eq ⊢
          exact hr_eq ▸ hres

/-! ## 4. Theorem `T6` — Closed Strict-Alternating `{1, ≥ 2}` Automaton -/

/-- Strict alternation between `1` (`b % 2 = 0`) and `≥ 2` (`b % 2 = 1`). -/
def IsAlt : Nat → List Nat → Prop
  | _, [] => True
  | b, x :: xs =>
      (if b % 2 = 0 then x = 1 else 2 ≤ x) ∧ IsAlt ((b + 1) % 2) xs

private theorem isAlt_take {b : Nat} : (qs : List Nat) → (k : Nat) → IsAlt b qs → IsAlt b (qs.take k)
  | _, 0, _ => trivial
  | [], _ + 1, _ => trivial
  | _ :: xs, k + 1, ⟨hx, hxs⟩ => ⟨hx, isAlt_take xs k hxs⟩

private theorem isAlt_drop {b : Nat} : (qs : List Nat) → (k : Nat) → IsAlt b qs → IsAlt ((b + k) % 2) (qs.drop k)
  | qs, 0, h => by
      cases qs with
      | nil => trivial
      | cons x xs =>
          simp only [List.drop_zero, IsAlt] at h ⊢
          refine ⟨by simpa [Nat.mod_mod] using h.1, ?_⟩
          simpa [Nat.add_mod] using h.2
  | [], _ + 1, _ => trivial
  | _ :: xs, k + 1, ⟨_, hxs⟩ => by
      have hd := isAlt_drop xs k hxs
      simpa [show ((b + 1) % 2 + k) % 2 = (b + (k + 1)) % 2 by omega] using hd

private theorem altOfMask_maskOfAlt :
    (b : Nat) → b < 2 → (qs : List Nat) → IsAlt b qs →
    altOfMask b qs.length (maskOfAlt b qs) = qs.map sym4 ∧
    maskOfAlt b qs < 1 <<< t6HighCount b qs.length
  | 0, _, [], _ => ⟨rfl, by decide⟩
  | 1, _, [], _ => ⟨rfl, by decide⟩
  | b + 2, hb, _, _ => by omega
  | 0, _, x :: xs, ⟨hx, hxs⟩ => by
      dsimp at hx hxs
      obtain ⟨heq, hlt⟩ := altOfMask_maskOfAlt 1 (by omega) xs hxs
      simp only [List.length_cons, altOfMask, maskOfAlt, t6HighCount, List.map_cons, heq, hx, sym4]
      exact ⟨rfl, hlt⟩
  | 1, _, x :: xs, ⟨hx, hxs⟩ => by
      dsimp at hx hxs
      obtain ⟨heq, hlt⟩ := altOfMask_maskOfAlt 0 (by omega) xs hxs
      have hsh : 1 <<< (1 + t6HighCount 0 xs.length) = 2 * (1 <<< t6HighCount 0 xs.length) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm 2]
      by_cases hp : x % 2 = 0
      · have hsym : sym4 x = 2 := by unfold sym4; rw [ite_false_ts (by omega), ite_true_ts (beq_iff_eq.mpr hp)]
        have hbt : (x % 2 == 0) = true := beq_iff_eq.mpr hp
        simp only [List.length_cons, altOfMask, maskOfAlt, t6HighCount, List.map_cons,
          hbt, ite_true, Nat.zero_add, hsym, hsh, Nat.mul_mod_right, beq_self_eq_true]
        rw [Nat.mul_div_right _ (by omega), heq]
        exact ⟨rfl, by omega⟩
      · have hsym : sym4 x = 3 := by unfold sym4; rw [ite_false_ts (by omega), ite_false_ts (fun h => hp (beq_iff_eq.mp h))]
        have hbf : (x % 2 == 0) = false := beq_false_of_ne hp
        have hm1 : (1 + 2 * maskOfAlt 0 xs) % 2 = 1 := by omega
        have hd1 : (1 + 2 * maskOfAlt 0 xs) / 2 = maskOfAlt 0 xs := by omega
        simp only [List.length_cons, altOfMask, maskOfAlt, t6HighCount, List.map_cons,
          hbf, Bool.false_eq_true, ite_false, hsym, hsh, hm1, hd1, heq]
        exact ⟨rfl, by omega⟩

private theorem t6_eq_aux :
    (n : Nat) → ∀ (sid bL bR : Nat) (qL qR : List Nat),
    qL.length ≤ n → qL.length = qR.length → 2 ≤ qL.length →
    t6AliveIds.contains (sid, bL, bR) = true →
    IsAlt bL qL → IsAlt bR qR →
    parOkSeq ((stateOfId16 sid).cL :: qL) ((stateOfId16 sid).cR :: qR)
      ((stateOfId16 sid).cu + 1) ((stateOfId16 sid).cv + 1) = true →
    SolvesState16 sid qL qR
  | 0, _, _, _, qL, _, hle, _, hge, _, _, _, _ => by omega
  | n + 1, sid, bL, bR, qL, qR, hle, hlen, hge, hal, haL, haR, hpar => by
      have hmem : (sid, bL, bR) ∈ t6AliveIds := by
        exact List.mem_of_elem_eq_true (by unfold List.contains at hal; exact hal)
      have hst_ok : sid < 14 ∧ bL < 2 ∧ bR < 2 := by
        have h := List.all_eq_true.mp t6_step_valid (sid, bL, bR) hmem
        unfold checkT6StepEntry at h
        have h1 := (Bool.and_eq_true _ _).mp h |>.1
        have h11 := (Bool.and_eq_true _ _).mp h1 |>.1
        have h12 := (Bool.and_eq_true _ _).mp h1 |>.2
        exact ⟨decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp h11).1,
               decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp h11).2,
               decide_eq_true_iff.mp h12⟩
      obtain ⟨hsid, hbL, hbR⟩ := hst_ok
      obtain ⟨heqL, hltL⟩ := altOfMask_maskOfAlt bL hbL qL haL
      obtain ⟨heqR, hltR⟩ := altOfMask_maskOfAlt bR hbR qR haR
      have hpar_sym : parOkSeq ((stateOfId16 sid).cL :: qL.map sym4)
          ((stateOfId16 sid).cR :: qR.map sym4)
          ((stateOfId16 sid).cu + 1) ((stateOfId16 sid).cv + 1) = true := by
        rw [← hpar]
        apply parOkSeq_congr_mod2
        · simp [List.map_map, Function.comp_def, (sym4_props _).2.2.2.2]
        · simp [List.map_map, Function.comp_def, (sym4_props _).2.2.2.2]
      by_cases h2 : qL.length = 2
      · have hR2 : qR.length = 2 := by omega
        have he := List.all_eq_true.mp t6_end22_valid (sid, bL, bR) hmem
        have h1 := List.all_eq_true.mp he (maskOfAlt bL qL) (List.mem_range.mpr (h2 ▸ hltL))
        have h3 := List.all_eq_true.mp h1 (maskOfAlt bR qR) (List.mem_range.mpr (hR2 ▸ hltR))
        dsimp only at h3
        rw [h2] at heqL; rw [hR2] at heqR
        rw [heqL, heqR, hpar_sym] at h3
        exact solvesState16_of_checkStretchEnd (by simpa using h3)
      · by_cases h3 : qL.length = 3
        · have hR3 : qR.length = 3 := by omega
          have he := List.all_eq_true.mp t6_end33_valid (sid, bL, bR) hmem
          have h1 := List.all_eq_true.mp he (maskOfAlt bL qL) (List.mem_range.mpr (h3 ▸ hltL))
          have h4 := List.all_eq_true.mp h1 (maskOfAlt bR qR) (List.mem_range.mpr (hR3 ▸ hltR))
          dsimp only at h4
          rw [h3] at heqL; rw [hR3] at heqR
          rw [heqL, heqR, hpar_sym] at h4
          exact solvesState16_of_checkStretchEnd (by simpa using h4)
        · have hge4 : 4 ≤ qL.length := by omega
          have htL_len : (qL.take 2).length = 2 := by simp [Nat.min_eq_left (by omega : 2 ≤ qL.length)]
          have htR_len : (qR.take 2).length = 2 := by simp [Nat.min_eq_left (by omega : 2 ≤ qR.length)]
          obtain ⟨hL2, hml2⟩ := altOfMask_maskOfAlt bL hbL (qL.take 2) (isAlt_take qL 2 haL)
          obtain ⟨hR2, hmr2⟩ := altOfMask_maskOfAlt bR hbR (qR.take 2) (isAlt_take qR 2 haR)
          rw [htL_len] at hL2 hml2; rw [htR_len] at hR2 hmr2
          have hhcL : 1 <<< t6HighCount bL 2 = 2 := by
            have : bL = 0 ∨ bL = 1 := by omega
            rcases this with rfl | rfl <;> decide
          have hhcR : 1 <<< t6HighCount bR 2 = 2 := by
            have : bR = 0 ∨ bR = 1 := by omega
            rcases this with rfl | rfl <;> decide
          have hml_mem : maskOfAlt bL (qL.take 2) ∈ [0, 1] := by rw [hhcL] at hml2; simp; omega
          have hmr_mem : maskOfAlt bR (qR.take 2) ∈ [0, 1] := by rw [hhcR] at hmr2; simp; omega
          have hstep := List.all_eq_true.mp t6_step_valid (sid, bL, bR) hmem
          unfold checkT6StepEntry at hstep
          have hs1 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hstep).2 _ hml_mem
          have hs2 := List.all_eq_true.mp hs1 _ hmr_mem
          rw [hL2, hR2] at hs2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs2
          generalize hts : t6Step sid bL bR (maskOfAlt bL (qL.take 2)) (maskOfAlt bR (qR.take 2)) = tr at hs2
          rcases tr with ⟨d, nsid, path⟩
          rcases hs2 with ⟨⟨hd12, hnal⟩, hchk⟩
          have hd_le2 : d ≤ 2 := by rcases hd12 with rfl | rfl <;> omega
          have htkL : ((qL.take 2).map sym4).take d = (qL.take d).map sym4 := by
            rw [← List.map_take, List.take_take, Nat.min_eq_left hd_le2]
          have htkR : ((qR.take 2).map sym4).take d = (qR.take d).map sym4 := by
            rw [← List.map_take, List.take_take, Nat.min_eq_left hd_le2]
          rw [htkL, htkR] at hchk
          obtain ⟨hpos, _, hpar_nxt, hlift⟩ := step_of_checkStretchTrans (by omega) (by omega) hchk
          apply hlift
          exact t6_eq_aux n nsid ((bL + d) % 2) ((bR + d) % 2) (qL.drop d) (qR.drop d)
            (by simp; omega) (by simp [hlen]) (by simp; omega) hnal
            (isAlt_drop qL d haL) (isAlt_drop qR d haR) (hpar_nxt hpar)

/-- **Theorem `T6` (Equal-Length `L_alt` Closure)**:
    Every parity-valid equal-length `(qL, qR) ∈ L_alt²` of length `≥ 2` starting from
    any of the 34/56 closed states in `t6AliveIds` is gracefully solvable. -/
theorem t6_eq_sound {sid bL bR : Nat} {qL qR : List Nat}
    (hlen : qL.length = qR.length) (hge : 2 ≤ qL.length)
    (hal : t6AliveIds.contains (sid, bL, bR) = true)
    (haL : IsAlt bL qL) (haR : IsAlt bR qR)
    (hpar : parOkSeq ((stateOfId16 sid).cL :: qL) ((stateOfId16 sid).cR :: qR)
      ((stateOfId16 sid).cu + 1) ((stateOfId16 sid).cv + 1) = true) :
    SolvesState16 sid qL qR :=
  t6_eq_aux qL.length sid bL bR qL qR (Nat.le_refl _) hlen hge hal haL haR hpar

/-- **Theorem `T6` (`Δ = 1` `CleanR` Entry)**:
    For all 4/4 starting phases `(bL, bR) ∈ {0, 1}²`, every parity-valid `(qL, qR) ∈ L_alt²`
    with `|qL| ≥ 6` and `|qR| = |qL| + 1` starting from `CleanR` (`sid = 1`) is solvable. -/
theorem t6_diff1_cleanR_sound {bL bR : Nat} {qL qR : List Nat}
    (hbL : bL < 2) (hbR : bR < 2)
    (hge : 6 ≤ qL.length) (hlen : qR.length = qL.length + 1)
    (haL : IsAlt bL qL) (haR : IsAlt bR qR)
    (hpar : parOkSeq (0 :: qL) (0 :: qR) 0 1 = true) :
    SolvesState16 1 qL qR := by
  have htL_len : (qL.take 4).length = 4 := by simp [Nat.min_eq_left (by omega : 4 ≤ qL.length)]
  have htR_len : (qR.take 5).length = 5 := by simp [Nat.min_eq_left (by omega : 5 ≤ qR.length)]
  obtain ⟨hL4, hml4⟩ := altOfMask_maskOfAlt bL hbL (qL.take 4) (isAlt_take qL 4 haL)
  obtain ⟨hR5, hmr5⟩ := altOfMask_maskOfAlt bR hbR (qR.take 5) (isAlt_take qR 5 haR)
  rw [htL_len] at hL4 hml4; rw [htR_len] at hR5 hmr5
  have h1 := List.all_eq_true.mp t6_diff1_cleanR_valid bL (by simp; omega)
  have h2 := List.all_eq_true.mp h1 bR (by simp; omega)
  have h3 := List.all_eq_true.mp h2 _ (List.mem_range.mpr hml4)
  have h4 := List.all_eq_true.mp h3 _ (List.mem_range.mpr hmr5)
  rw [hL4, hR5] at h4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  generalize htr : t6Diff1CleanR bL bR (maskOfAlt bL (qL.take 4)) (maskOfAlt bR (qR.take 5)) = tr at h4
  rcases tr with ⟨du, nsid, path⟩
  rcases h4 with ⟨⟨hdu4, hnal⟩, hchk⟩
  have htkL : ((qL.take 4).map sym4).take du = (qL.take du).map sym4 := by
    rw [← List.map_take, List.take_take, Nat.min_eq_left hdu4]
  have htkR : ((qR.take 5).map sym4).take (du + 1) = (qR.take (du + 1)).map sym4 := by
    rw [← List.map_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [htkL, htkR] at hchk
  obtain ⟨_, _, hpar_nxt, hlift⟩ := step_of_checkStretchTrans (by omega) (by omega) hchk
  have h1_st : stateOfId16 1 = { cL := 0, cR := 0, cu := -1, cv := 0 } := by decide
  rw [h1_st] at hpar_nxt
  simp only at hpar_nxt
  apply hlift
  exact t6_eq_sound (by simp [hlen]) (by simp; omega)
    (by simpa [Nat.add_assoc] using hnal)
    (isAlt_drop qL du haL) (isAlt_drop qR (du + 1) haR) (hpar_nxt hpar)

end TwoCursor
end GracefulDiam6
