import GracefulDiam6.OddBranchCalculus

namespace GracefulDiam6

/-!
# Stage-0 + Stage-1 Transfer Bridge & Master Zero-Centered Theorem (`Stage1Bridge.lean`)

Connects Stage 0 (`BagState.initStar`), modular Stage-1 `L_1 → L_2` block runners
(both single/list odd-length branches and arbitrary 4-parent Stage-1 gadgets with
simultaneous `(oo, eeee)` pumping), and Stage 2 (`Attainable`) directly to
`HasZeroCenteredGraceful` on `treeOfBranches B hB` via `RootedH3Tree.zeroCentered_of_parentTree`.
-/

/-! ## 1. `l1Tape` and `leftUsed` / `rightUsed` Arithmetic -/

private theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_eq {α : Type} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

theorem l1Tape_zero (n : Nat) : l1Tape n 0 = 0 := rfl

theorem l1Tape_one (n : Nat) : l1Tape n 1 = n := rfl

theorem l1Tape_2m1 (m n : Nat) : l1Tape n (2 * m + 1) = n - m := by
  unfold l1Tape
  have ho : ¬((2 * m + 1) % 2 = 0) := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  rw [ite_false_eq ho, hd]

theorem l1Tape_2m2 (m n : Nat) : l1Tape n (2 * m + 2) = m + 1 := by
  unfold l1Tape
  have he : (2 * m + 2) % 2 = 0 := by omega
  have hd : (2 * m + 2) / 2 = m + 1 := by omega
  rw [ite_true_eq he, hd]

theorem l1Tape_pos (m n i : Nat) (hn : 2 * m + 3 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * m + 2) :
    0 < l1Tape n i := by
  unfold l1Tape
  split <;> omega

theorem l1Tape_lt_succ (m n i : Nat) (hn : 2 * m + 3 ≤ n) (hi2 : i ≤ 2 * m + 2) :
    l1Tape n i < n + 1 := by
  unfold l1Tape
  split <;> omega

theorem l1Tape_in_rootPool (m n i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * m + 1) :
    (1 ≤ l1Tape n i ∧ l1Tape n i ≤ m) ∨ (n - m ≤ l1Tape n i ∧ l1Tape n i ≤ n) := by
  unfold l1Tape
  by_cases he : i % 2 = 0
  · left; rw [ite_true_eq he]; omega
  · right; rw [ite_false_eq he]; omega

theorem l1Tape_out_of_s1Bag (m n i : Nat) (hn : 2 * m + 3 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * m + 1) :
    l1Tape n i < m + 1 ∨ n - m - 1 < l1Tape n i := by
  rcases l1Tape_in_rootPool m n i hi1 hi2 with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem l1Tape_inj (m n i j : Nat) (hn : 2 * m + 3 ≤ n)
    (hi : 1 ≤ i ∧ i ≤ 2 * m + 1) (hj : 1 ≤ j ∧ j ≤ 2 * m + 1)
    (heq : l1Tape n i = l1Tape n j) : i = j := by
  unfold l1Tape at heq
  by_cases hei : i % 2 = 0
  · rw [ite_true_eq hei] at heq
    by_cases hej : j % 2 = 0
    · rw [ite_true_eq hej] at heq; omega
    · rw [ite_false_eq hej] at heq; omega
  · rw [ite_false_eq hei] at heq
    by_cases hej : j % 2 = 0
    · rw [ite_true_eq hej] at heq; omega
    · rw [ite_false_eq hej] at heq; omega

def leftUsed (k : Nat) : Nat := (k + 1) / 2

def rightUsed (k : Nat) : Nat := k / 2

theorem leftUsed_add_rightUsed (k : Nat) : leftUsed k + rightUsed k = k := by
  unfold leftUsed rightUsed; omega

theorem leftUsed_mono {a b : Nat} (h : a ≤ b) : leftUsed a ≤ leftUsed b := by
  unfold leftUsed; omega

theorem rightUsed_mono {a b : Nat} (h : a ≤ b) : rightUsed a ≤ rightUsed b := by
  unfold rightUsed; omega

theorem s2_boundary_sum (m n Q i_off s2_off : Nat)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hi : i_off ≤ 2 * m + 1) (hs : s2_off ≤ 2 * Q + 1)
    (hpar : i_off % 2 = s2_off % 2) :
    (m + 1 + leftUsed s2_off) + (n - m - 1 - rightUsed s2_off) =
      l1Tape n i_off + l1Tape n (i_off + 1) := by
  rw [l1Tape_adj_sum n i_off (by omega)]
  unfold leftUsed rightUsed
  omega

theorem s2Tape_out_before (m n Q s2_off k : Nat)
    (hn : 2 * m + 2 * Q + 3 ≤ n) (hs : s2_off ≤ 2 * Q + 1)
    (_hk1 : 1 ≤ k) (hk2 : k ≤ s2_off) :
    s2Tape m n k < m + 1 + leftUsed s2_off ∨
    n - m - 1 - rightUsed s2_off < s2Tape m n k := by
  unfold s2Tape leftUsed rightUsed
  by_cases ho : k % 2 = 1
  · left; rw [ite_true_eq ho]; omega
  · right; rw [ite_false_eq ho]; omega

theorem s2Tape_in_block (m n Q s2_off len j : Nat)
    (hn : 2 * m + 2 * Q + 3 ≤ n) (hs : s2_off + len ≤ 2 * Q + 1)
    (hj : j < len) :
    (m + 1 + leftUsed s2_off ≤ s2Tape m n (s2_off + 1 + j) ∧
      s2Tape m n (s2_off + 1 + j) < m + 1 + leftUsed (s2_off + len)) ∨
    (n - m - 1 - rightUsed (s2_off + len) < s2Tape m n (s2_off + 1 + j) ∧
      s2Tape m n (s2_off + 1 + j) ≤ n - m - 1 - rightUsed s2_off) := by
  unfold s2Tape leftUsed rightUsed
  by_cases ho : (s2_off + 1 + j) % 2 = 1
  · left; rw [ite_true_eq ho]; omega
  · right; rw [ite_false_eq ho]; omega

private theorem list_getElem_of_eq' {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (k : Nat)
    (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) : l₁[k]'hk₁ = l₂[k]'hk₂ := by
  subst h; rfl

/-! ## 2. Compositional Stage-1 State (`Stage1State`) -/

/-- Compositional invariant after processing prefix `B_done` of `L_1`-branches and
    depositing `ds_done` of `L_2`-stars onto `s2Tape m n (1 .. ds_done.length)`. -/
structure Stage1State (m n Q : Nat) (B_done : List (List Nat)) (ds_done : List Nat)
    (st : BagState n) : Prop where
  hn : 2 * m + 2 * Q + 3 ≤ n
  hroot : st.tree.root.val = 0
  hpar_eq : B_done.length % 2 = ds_done.length % 2
  hi_le : B_done.length ≤ 2 * m + 1
  hs_le : ds_done.length ≤ 2 * Q + 1
  hL : st.L = m + 1 + leftUsed ds_done.length
  hR : st.R = n - m - 1 - rightUsed ds_done.length
  hcur : st.cur.val = l1Tape n (B_done.length + 1)
  hl1_par : ∀ (i : Nat), 1 ≤ i → i ≤ 2 * m + 1 →
    ∀ (hlt : l1Tape n i < n + 1), st.tree.par ⟨l1Tape n i, hlt⟩ = st.tree.root
  hds_pos : ∀ x ∈ ds_done, 1 ≤ x
  hds_len_eq : ds_done.length = (B_done.map List.length).sum
  hds_sum : ds_done.sum = (B_done.map List.sum).sum
  hslots : ∀ (i : Nat) (hi : i < B_done.length),
    ∃ slots : List Nat,
      slots.length = (B_done[i]'hi).length ∧
      slots.Nodup ∧
      ∀ (j : Nat) (hj : j < slots.length),
        1 ≤ slots[j]'hj ∧ slots[j]'hj ≤ ds_done.length ∧
        ∀ (hidx : slots[j]'hj - 1 < ds_done.length)
          (hj_b : j < (B_done[i]'hi).length)
          (hlt : s2Tape m n (slots[j]'hj) < n + 1),
          ds_done[slots[j]'hj - 1]'hidx = (B_done[i]'hi)[j]'hj_b ∧
          (st.tree.par ⟨s2Tape m n (slots[j]'hj), hlt⟩).val = l1Tape n (i + 1)

/-- **Stage 0 Initialization** -/
theorem stage1_init (m n Q : Nat) (hn : 2 * m + 2 * Q + 3 ≤ n) :
    ∃ st : BagState n, Stage1State m n Q [] [] st := by
  let v1 : Fin (n + 1) := ⟨n, by omega⟩
  have hsum : (1 + m) + (n - (m + 1)) = v1.val := by dsimp [v1]; omega
  have hLR : 1 + m ≤ n - (m + 1) := by omega
  have hv_out : v1.val < 1 + m ∨ n - (m + 1) < v1.val := Or.inr (by dsimp [v1]; omega)
  let st := BagState.initStar n v1 m (m + 1) hsum hLR hv_out
  rcases BagState.initStar_props n v1 m (m + 1) hsum hLR hv_out with
    ⟨hrt, hcur0, hL0, hR0, _, hpL, hpR⟩
  refine ⟨st, hn, hrt, rfl, by simp, by simp,
    by rw [hL0]; dsimp [leftUsed]; omega,
    by rw [hR0]; dsimp [rightUsed]; omega,
    by rw [hcur0]; rfl,
    ?_, fun _ h => False.elim (List.not_mem_nil h), rfl, rfl,
    fun _ h => by simp at h⟩
  intro i hi1 hi2 hlt
  rcases l1Tape_in_rootPool m n i hi1 hi2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hpL ⟨l1Tape n i, hlt⟩ h1 h2
  · exact hpR ⟨l1Tape n i, hlt⟩ (by dsimp; omega) h2

/-! ## 3. Stage-1 Runner for Single & Multiple Odd-Length Branches -/

private theorem nodup_range_shift (off len : Nat) :
    ((List.range len).map (fun j => off + j)).Nodup := by
  apply list_nodup_map_of_inj
  · intro a b hab; dsimp at hab; omega
  · exact List.nodup_range

/-- Advance `Stage1State` across one odd-length branch `s`. -/
theorem Stage1State.stepOdd {m n Q : Nat} {B_done : List (List Nat)} {ds_done : List Nat}
    {st : BagState n} (S : Stage1State m n Q B_done ds_done st)
    (s : List Nat) (hs_valid : s ≠ [] ∧ ∀ x ∈ s, 1 ≤ x)
    (hs_odd : s.length % 2 = 1)
    (hi_next : B_done.length + 1 ≤ 2 * m + 1)
    (hs_next : ds_done.length + s.length ≤ 2 * Q + 1) :
    ∃ st' : BagState n, Stage1State m n Q (B_done ++ [s]) (ds_done ++ s) st' := by
  have hn := S.hn
  let i_end := B_done.length + 1
  let s2_end := ds_done.length + s.length
  have hpar_end : i_end % 2 = s2_end % 2 := by
    have := S.hpar_eq; dsimp [i_end, s2_end]; omega
  let vNext : Fin (n + 1) := ⟨l1Tape n (i_end + 1), l1Tape_lt_succ m n (i_end + 1) (by omega) (by omega)⟩
  let L' := m + 1 + leftUsed s2_end
  let R' := n - m - 1 - rightUsed s2_end
  have hLL' : st.L ≤ L' := by
    rw [S.hL]; dsimp [L']
    have := leftUsed_mono (a := ds_done.length) (b := s2_end) (by dsimp [s2_end]; omega)
    omega
  have hR'R : R' ≤ st.R := by
    rw [S.hR]; dsimp [R']
    have := rightUsed_mono (a := ds_done.length) (b := s2_end) (by dsimp [s2_end]; omega)
    omega
  have hL'R' : L' ≤ R' := by
    dsimp [L', R']
    have hl : leftUsed s2_end ≤ Q + 1 := by unfold leftUsed; omega
    have hr : rightUsed s2_end ≤ Q := by unfold rightUsed; omega
    omega
  have hsum' : L' + R' = st.cur.val + vNext.val := by
    dsimp [L', R', vNext]
    rw [S.hcur]
    exact s2_boundary_sum m n Q i_end s2_end hn hi_next hs_next hpar_end
  have hv_out : vNext.val < L' ∨ R' < vNext.val := by
    by_cases hlast : i_end = 2 * m + 1
    · left
      have hv_eq : vNext.val = m + 1 := by dsimp [vNext]; rw [hlast]; exact l1Tape_2m2 m n
      have hpos_len : 1 ≤ s2_end := by
        have := List.length_pos_iff.mpr hs_valid.1; dsimp [s2_end]; omega
      have hlu : 1 ≤ leftUsed s2_end := by unfold leftUsed; omega
      dsimp [L']; omega
    · rcases l1Tape_out_of_s1Bag m n (i_end + 1) (by omega) (by omega) (by omega) with h1 | h2
      · exact Or.inl (by dsimp [vNext, L']; omega)
      · exact Or.inr (by dsimp [vNext, R']; omega)
  let st' := st.stepRaw vNext L' R' hLL' hL'R' hR'R hsum' hv_out
  have hout_par : ∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → st'.tree.par x = st.tree.par x :=
    fun x hx => st.stepRaw_par_outside vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
      (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  refine ⟨st', hn, S.hroot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.length_append]; omega
  · rw [List.length_append, List.length_singleton]; exact hi_next
  · rw [List.length_append]; exact hs_next
  · dsimp [st', BagState.stepRaw, L', s2_end]; simp [List.length_append]
  · dsimp [st', BagState.stepRaw, R', s2_end]; simp [List.length_append]
  · dsimp [st', BagState.stepRaw, vNext, i_end]; simp [List.length_append]
  · intro i hi1 hi2 hlt
    let x : Fin (n + 1) := ⟨l1Tape n i, hlt⟩
    have hx_out : x.val < st.L ∨ st.R < x.val := by
      rcases l1Tape_out_of_s1Bag m n i (by omega) hi1 hi2 with h1 | h2
      · left; dsimp [x]; rw [S.hL]; omega
      · right; dsimp [x]; rw [S.hR]; omega
    exact (hout_par x hx_out).trans (S.hl1_par i hi1 hi2 hlt)
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact S.hds_pos x h1
    · exact hs_valid.2 x h2
  · simp [List.length_append, List.sum_append, S.hds_len_eq]
  · simp [List.sum_append, S.hds_sum]
  · intro i hi
    have hi_len : i < B_done.length + 1 := by simpa [List.length_append] using hi
    by_cases hi_old : i < B_done.length
    · obtain ⟨slots, hslen, hsnd, hsk⟩ := S.hslots i hi_old
      have hbi : (B_done ++ [s])[i]'hi = B_done[i]'hi_old :=
        List.getElem_append_left hi_old
      refine ⟨slots, by rw [hbi]; exact hslen, hsnd, fun j hj => ?_⟩
      obtain ⟨hpos, hub, hrest⟩ := hsk j hj
      refine ⟨hpos, by rw [List.length_append]; omega, fun hidx hj_b hlt => ?_⟩
      have hidx_old : slots[j]'hj - 1 < ds_done.length := by omega
      have hjb_old : j < (B_done[i]'hi_old).length := by rw [← hbi]; exact hj_b
      obtain ⟨hds_eq, hpar_j⟩ := hrest hidx_old hjb_old hlt
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_left hidx_old, hds_eq]
        exact list_getElem_of_eq' hbi.symm j hjb_old hj_b
      · let x : Fin (n + 1) := ⟨s2Tape m n (slots[j]'hj), hlt⟩
        have hx_out : x.val < st.L ∨ st.R < x.val := by
          rcases s2Tape_out_before m n Q ds_done.length (slots[j]'hj) hn S.hs_le hpos hub with h1 | h2
          · left; dsimp [x]; rw [S.hL]; exact h1
          · right; dsimp [x]; rw [S.hR]; exact h2
        rw [hout_par x hx_out]; exact hpar_j
    · have hi_eq : i = B_done.length := by omega
      subst hi_eq
      have hbi : (B_done ++ [s])[B_done.length]'hi = s := by
        simp [List.getElem_append_right (Nat.le_refl B_done.length)]
      let slots := (List.range s.length).map (fun j => ds_done.length + 1 + j)
      have hslen : slots.length = s.length := by simp [slots]
      refine ⟨slots, by rw [hbi]; exact hslen,
        by simpa [slots, Nat.add_assoc] using nodup_range_shift (ds_done.length + 1) s.length,
        fun j hj => ?_⟩
      have hj_lt : j < s.length := by rw [hslen] at hj; exact hj
      have hslot_val : slots[j]'hj = ds_done.length + 1 + j := by simp [slots]
      refine ⟨by rw [hslot_val]; omega,
        by rw [hslot_val, List.length_append]; omega,
        fun hidx hj_b hlt => ⟨?_, ?_⟩⟩
      · have hidx_eq : slots[j]'hj - 1 = ds_done.length + j := by rw [hslot_val]; omega
        have hr := List.getElem_append_right (by omega : ds_done.length ≤ slots[j]'hj - 1) (h₂ := hidx)
        rw [hr]
        have hs_get : s[slots[j]'hj - 1 - ds_done.length]'(by omega) = s[j]'hj_lt := by
          congr 1; omega
        rw [hs_get]
        exact list_getElem_of_eq' hbi.symm j hj_lt hj_b
      · let x : Fin (n + 1) := ⟨s2Tape m n (slots[j]'hj), hlt⟩
        have hxv : x.val = s2Tape m n (ds_done.length + 1 + j) := by dsimp [x]; rw [hslot_val]
        rcases s2Tape_in_block m n Q ds_done.length s.length j hn hs_next hj_lt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hk := st.stepRaw_par_kept_left vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
            (by rw [S.hL, hxv]; exact h1) (by dsimp [L', s2_end]; rw [hxv]; exact h2)
          change (st'.tree.par x).val = l1Tape n (B_done.length + 1)
          rw [hk]; exact S.hcur
        · have hk := st.stepRaw_par_kept_right vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
            (by dsimp [R', s2_end]; rw [hxv]; exact h1) (by rw [S.hR, hxv]; exact h2)
          change (st'.tree.par x).val = l1Tape n (B_done.length + 1)
          rw [hk]; exact S.hcur

/-- Advance `Stage1State` across any list `B_odd` of odd-length branches. -/
theorem Stage1State.appendOdds {m n Q : Nat} :
    (B_odd : List (List Nat)) →
    ∀ {B_done : List (List Nat)} {ds_done : List Nat} {st : BagState n},
      Stage1State m n Q B_done ds_done st →
      ValidBranches B_odd →
      (∀ s ∈ B_odd, s.length % 2 = 1) →
      B_done.length + B_odd.length ≤ 2 * m + 1 →
      ds_done.length + B_odd.flatten.length ≤ 2 * Q + 1 →
      ∃ st' : BagState n, Stage1State m n Q (B_done ++ B_odd) (ds_done ++ B_odd.flatten) st'
  | [], _, _, st, S, _, _, _, _ => ⟨st, by simpa using S⟩
  | s :: rest, B_done, ds_done, st, S, hv, hodd, hi_le, hs_le => by
      have hs_v : s ≠ [] ∧ ∀ x ∈ s, 1 ≤ x := hv s List.mem_cons_self
      have hs_o : s.length % 2 = 1 := hodd s List.mem_cons_self
      have hflat_len : (s :: rest).flatten.length = s.length + rest.flatten.length := by
        simp [List.flatten]
      obtain ⟨st1, S1⟩ := S.stepOdd s hs_v hs_o
        (by simp at hi_le; omega) (by rw [hflat_len] at hs_le; omega)
      obtain ⟨st2, S2⟩ := Stage1State.appendOdds rest S1
        (fun t ht => hv t (List.mem_cons_of_mem _ ht))
        (fun t ht => hodd t (List.mem_cons_of_mem _ ht))
        (by simp [List.length_append] at hi_le ⊢; omega)
        (by rw [List.length_append]; rw [hflat_len] at hs_le; omega)
      refine ⟨st2, ?_⟩
      simpa [List.append_assoc, List.flatten] using S2

/-! ## 4. 4-Parent Stage-1 Gadget Engine -/

def gHigher (a v : Nat) : Bool :=
  if a % 2 = 1 then decide (a ≤ v) else decide (v ≤ a)

def stepPl (a v extra : Nat) : Nat :=
  if gHigher a v then natDist a v / 2 + extra else extra

def stepQr (a v extra : Nat) : Nat :=
  if gHigher a v then extra else natDist a v / 2 + extra

def stepDep (a v extra : Nat) : Nat :=
  natDist a v / 2 + 2 * extra

theorem stepPl_add_stepQr (a v extra : Nat) :
    stepPl a v extra + stepQr a v extra = stepDep a v extra := by
  unfold stepPl stepQr stepDep
  split <;> omega

def evenIdx (a u : Nat) : Nat := if a % 2 = 0 then a / 2 else u / 2
def oddIdx (a u : Nat) : Nat := if a % 2 = 1 then a / 2 else u / 2

theorem pl_qr_step_balance (a u v extra pl_acc qr_acc : Nat)
    (hau : a % 2 ≠ u % 2) (hvu : v % 2 ≠ u % 2)
    (hbal : pl_acc + evenIdx a u = qr_acc + oddIdx a u) :
    (pl_acc + stepPl a v extra) + evenIdx u v =
      (qr_acc + stepQr a v extra) + oddIdx u v := by
  unfold evenIdx oddIdx stepPl stepQr gHigher natDist at *
  by_cases ha0 : a % 2 = 0
  · have ha1 : ¬(a % 2 = 1) := by omega
    have hu1 : u % 2 = 1 := by omega
    have hu0 : ¬(u % 2 = 0) := by omega
    have hv0 : v % 2 = 0 := by omega
    have hv1 : ¬(v % 2 = 1) := by omega
    rw [ite_true_eq ha0, ite_false_eq ha1] at hbal
    rw [ite_false_eq ha1, ite_false_eq hu0, ite_true_eq hu1]
    by_cases hva : v ≤ a
    · have hav : ¬(a ≤ v) ∨ a = v := by omega
      rcases hav with hnot | rfl
      · simp [hva, hnot]; omega
      · simp; omega
    · have hav : a ≤ v := by omega
      simp [hva, hav]; omega
  · have ha1 : a % 2 = 1 := by omega
    have hu0 : u % 2 = 0 := by omega
    have hu1 : ¬(u % 2 = 1) := by omega
    have hv1 : v % 2 = 1 := by omega
    have hv0 : ¬(v % 2 = 0) := by omega
    rw [ite_false_eq ha0, ite_true_eq ha1] at hbal
    rw [ite_true_eq ha1, ite_true_eq hu0, ite_false_eq hu1]
    by_cases hav : a ≤ v
    · simp [hav]; omega
    · simp [hav]; omega

/-- Structural 2-list interleaving (`[x0, y0, x1, y1, ...]`). -/
def interleave {α : Type} : List α → List α → List α
  | x :: xs, y :: ys => x :: y :: interleave xs ys
  | xs, [] => xs
  | [], ys => ys

theorem interleave_length {α : Type} : (xs ys : List α) →
    xs.length = ys.length → (interleave xs ys).length = 2 * xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      have ih := interleave_length xs ys (Nat.succ.inj h)
      simp only [interleave, List.length_cons, ih]; omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem interleave_getElem_even {α : Type} : (xs ys : List α) → (hlen : xs.length = ys.length) →
    (k : Nat) → (hk : k < xs.length) →
    (interleave xs ys)[2 * k]'(by rw [interleave_length xs ys hlen]; omega) = xs[k]'hk
  | _ :: _, _ :: _, _, 0, _ => rfl
  | x :: xs, y :: ys, hlen, k + 1, hk => by
      have heq : xs.length = ys.length := Nat.succ.inj hlen
      have ih := interleave_getElem_even xs ys heq k (Nat.lt_of_succ_lt_succ hk)
      have hidx : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      have h1 : (interleave (x :: xs) (y :: ys))[2 * (k + 1)]'(by
          rw [interleave_length _ _ hlen]; omega) =
          (interleave xs ys)[2 * k]'(by rw [interleave_length xs ys heq]; simp at hk; omega) := by
        simp only [interleave, hidx, List.getElem_cons_succ]
      rw [h1, ih]; rfl
  | [], _, _, _, hk => by simp at hk
  | _ :: _, [], hlen, _, _ => by simp at hlen

theorem interleave_getElem_odd {α : Type} : (xs ys : List α) → (hlen : xs.length = ys.length) →
    (k : Nat) → (hk : k < ys.length) →
    (interleave xs ys)[2 * k + 1]'(by rw [interleave_length xs ys hlen]; omega) = ys[k]'hk
  | _ :: _, _ :: _, _, 0, _ => rfl
  | x :: xs, y :: ys, hlen, k + 1, hk => by
      have heq : xs.length = ys.length := Nat.succ.inj hlen
      have ih := interleave_getElem_odd xs ys heq k (Nat.lt_of_succ_lt_succ hk)
      have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      have h1 : (interleave (x :: xs) (y :: ys))[2 * (k + 1) + 1]'(by
          rw [interleave_length _ _ hlen]; simp at hk; omega) =
          (interleave xs ys)[2 * k + 1]'(by rw [interleave_length xs ys heq]; simp at hk; omega) := by
        simp only [interleave, hidx, List.getElem_cons_succ]
      rw [h1, ih]; rfl
  | [], _, hlen, _, hk => by rw [← hlen] at hk; simp at hk
  | _ :: _, [], _, _, hk => by simp at hk

theorem interleave_append_eq {α : Type} : (xs₁ ys₁ xs₂ ys₂ : List α) →
    xs₁.length = ys₁.length →
    interleave (xs₁ ++ xs₂) (ys₁ ++ ys₂) = interleave xs₁ ys₁ ++ interleave xs₂ ys₂
  | [], [], xs₂, ys₂, _ => by simp [interleave]
  | x :: xs₁, y :: ys₁, xs₂, ys₂, h => by
      have ih := interleave_append_eq xs₁ ys₁ xs₂ ys₂ (Nat.succ.inj h)
      simp only [List.cons_append, interleave, ih]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem interleave_replicate_same {α : Type} (c : Nat) (u : α) :
    interleave (List.replicate c u) (List.replicate c u) = List.replicate (2 * c) u := by
  induction c with
  | zero => rfl
  | succ k ih =>
      have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [h2]
      simp only [List.replicate_succ, interleave, ih]

theorem interleave_cons_swap {α : Type} : (x : α) → (xs ys : List α) →
    ys.length = xs.length + 1 →
    interleave (x :: xs) ys = x :: interleave ys xs
  | _, [], [_], _ => rfl
  | _, [], [], h => by simp at h
  | _, [], _ :: _ :: _, h => by simp at h
  | x, x' :: xs, y :: ys, h => by
      have ih := interleave_cons_swap x' xs ys (by simp at h ⊢; omega)
      simp only [interleave, ih]
  | _, _ :: _, [], h => by simp at h

theorem mem_interleave {α : Type} : {p : α} → {xs ys : List α} →
    p ∈ interleave xs ys → p ∈ xs ∨ p ∈ ys
  | _, x :: xs, y :: ys, h => by
      simp only [interleave, List.mem_cons] at h
      rcases h with rfl | rfl | hr
      · exact Or.inl List.mem_cons_self
      · exact Or.inr List.mem_cons_self
      · exact (mem_interleave hr).elim
          (fun hx => Or.inl (List.mem_cons_of_mem _ hx))
          (fun hy => Or.inr (List.mem_cons_of_mem _ hy))
  | _, _ :: _, [], h => Or.inl h
  | _, [], [], h => Or.inl h
  | _, [], _ :: _, h => Or.inr h

def qrOwners : Nat → Nat → List (Nat × Nat) → List Nat
  | _, _, [] => []
  | a, u, (v, extra) :: rest => List.replicate (stepQr a v extra) u ++ qrOwners u v rest

def plOwners : Nat → Nat → List (Nat × Nat) → List Nat
  | _, _, [] => []
  | a, u, (v, extra) :: rest => List.replicate (stepPl a v extra) u ++ plOwners u v rest

def gadgetWord (steps : List (Nat × Nat)) : List Nat :=
  interleave (qrOwners 0 1 steps) (plOwners 0 1 steps)

def validGStepsAux : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => false
  | a, u, [(v, extra)] =>
      decide (1 ≤ u ∧ u ≤ 4 ∧ a % 2 ≠ u % 2 ∧ u = 4 ∧ v = 5 ∧ 1 ≤ stepDep a v extra)
  | a, u, (v, extra) :: next :: rest =>
      decide (1 ≤ u ∧ u ≤ 4 ∧ 1 ≤ v ∧ v ≤ 4 ∧ a % 2 ≠ u % 2 ∧ v % 2 ≠ u % 2 ∧
        1 ≤ stepDep a v extra) && validGStepsAux u v (next :: rest)

def validGSteps (steps : List (Nat × Nat)) : Bool :=
  validGStepsAux 0 1 steps

theorem qr_pl_lengths_of_valid :
    (a u : Nat) → (steps : List (Nat × Nat)) → (pl_acc qr_acc : Nat) →
    pl_acc + evenIdx a u = qr_acc + oddIdx a u →
    validGStepsAux a u steps = true →
    pl_acc + (plOwners a u steps).length = qr_acc + (qrOwners a u steps).length ∧
    (∀ p ∈ qrOwners a u steps, p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) ∧
    (∀ p ∈ plOwners a u steps, p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4)
  | _, _, [], _, _, _, h => by simp [validGStepsAux] at h
  | a, u, [(v, extra)], pl_acc, qr_acc, hbal, h => by
      simp only [validGStepsAux, decide_eq_true_eq] at h
      rcases h with ⟨_, _, hau, rfl, rfl, _⟩
      have hbal' := pl_qr_step_balance a 4 5 extra pl_acc qr_acc hau (by decide) hbal
      have hev : evenIdx 4 5 = 2 := rfl
      have hod : oddIdx 4 5 = 2 := rfl
      rw [hev, hod] at hbal'
      refine ⟨by simp [plOwners, qrOwners]; omega, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rw [List.mem_replicate.mp h1 |>.2]; omega
        · simp [qrOwners] at h2
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rw [List.mem_replicate.mp h1 |>.2]; omega
        · simp [plOwners] at h2
  | a, u, (v, extra) :: next :: rest, pl_acc, qr_acc, hbal, h => by
      simp only [validGStepsAux, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hu1, hu4, _, _, hau, hvu, _⟩, hrest⟩
      have hbal' := pl_qr_step_balance a u v extra pl_acc qr_acc hau hvu hbal
      obtain ⟨hlen, hqr_m, hpl_m⟩ := qr_pl_lengths_of_valid u v (next :: rest)
        (pl_acc + stepPl a v extra) (qr_acc + stepQr a v extra) hbal' hrest
      refine ⟨by simp [plOwners, qrOwners] at hlen ⊢; omega, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rw [List.mem_replicate.mp h1 |>.2]; omega
        · exact hqr_m p h2
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rw [List.mem_replicate.mp h1 |>.2]; omega
        · exact hpl_m p h2

theorem gadgetWord_props {steps : List (Nat × Nat)} (hv : validGSteps steps = true) :
    (plOwners 0 1 steps).length = (qrOwners 0 1 steps).length ∧
    (gadgetWord steps).length = 2 * (qrOwners 0 1 steps).length ∧
    (∀ p ∈ gadgetWord steps, p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) := by
  obtain ⟨hlen, hqr, hpl⟩ := qr_pl_lengths_of_valid 0 1 steps 0 0 rfl hv
  have heq : (qrOwners 0 1 steps).length = (plOwners 0 1 steps).length := by omega
  exact ⟨heq.symm, interleave_length _ _ heq, fun p hp => (mem_interleave hp).elim (hqr p) (hpl p)⟩

/-! ### `demandOf`, `weave4`, and `slotsOf` for 4-Parent Star Matching -/

def demandOf (p : Nat) : List Nat → List StarParity → List StarParity
  | g :: gs, c :: cs => if g = p then c :: demandOf p gs cs else demandOf p gs cs
  | _, _ => []

theorem demandOf_append (p : Nat) : (g₁ g₂ : List Nat) → (c₁ c₂ : List StarParity) →
    g₁.length = c₁.length →
    demandOf p (g₁ ++ g₂) (c₁ ++ c₂) = demandOf p g₁ c₁ ++ demandOf p g₂ c₂
  | [], _, [], _, _ => rfl
  | g :: gs, g₂, c :: cs, c₂, h => by
      have ih := demandOf_append p gs g₂ cs c₂ (Nat.succ.inj h)
      simp only [List.cons_append, demandOf]
      split <;> simp [ih]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem demandOf_replicate (p u k : Nat) (par : StarParity) :
    demandOf p (List.replicate k u) (List.replicate k par) =
      if u = p then List.replicate k par else [] := by
  induction k with
  | zero => simp [demandOf]
  | succ k ih =>
      simp only [List.replicate_succ, demandOf]
      by_cases h : u = p
      · subst h; simp [ih]
      · simp [h, ih]

def weave4 : List Nat → List Nat → List Nat → List Nat → List Nat → List Nat
  | [], _, _, _, _ => []
  | 1 :: gs, x :: s1, s2, s3, s4 => x :: weave4 gs s1 s2 s3 s4
  | 2 :: gs, s1, x :: s2, s3, s4 => x :: weave4 gs s1 s2 s3 s4
  | 3 :: gs, s1, s2, x :: s3, s4 => x :: weave4 gs s1 s2 s3 s4
  | 4 :: gs, s1, s2, s3, x :: s4 => x :: weave4 gs s1 s2 s3 s4
  | _ :: gs, s1, s2, s3, s4 => 1 :: weave4 gs s1 s2 s3 s4

def slotsOf (p base : Nat) : List Nat → List Nat
  | [] => []
  | g :: gs => if g = p then base :: slotsOf p (base + 1) gs else slotsOf p (base + 1) gs

theorem slotsOf_lb (p : Nat) : (base : Nat) → (gw : List Nat) →
    ∀ x ∈ slotsOf p base gw, base ≤ x
  | _, [], _, h => by simp [slotsOf] at h
  | base, _ :: gs, x, h => by
      dsimp [slotsOf] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | hm
        · exact Nat.le_refl _
        · have := slotsOf_lb p (base + 1) gs x hm; omega
      · have := slotsOf_lb p (base + 1) gs x h; omega

theorem slotsOf_nodup (p : Nat) : (base : Nat) → (gw : List Nat) → (slotsOf p base gw).Nodup
  | _, [] => List.Pairwise.nil
  | base, _ :: gs => by
      dsimp [slotsOf]
      split
      · refine List.nodup_cons.mpr ⟨?_, slotsOf_nodup p (base + 1) gs⟩
        intro hm
        have := slotsOf_lb p (base + 1) gs base hm; omega
      · exact slotsOf_nodup p (base + 1) gs

def branchAt4 (s1 s2 s3 s4 : List Nat) : Nat → List Nat
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | _ => s4

/-- Helper closing one cons-step of `slotsOf p base (g :: gs)` uniformly for both `g = p` and `g ≠ p`. -/
private theorem slotsOf_step_spec {p g base : Nat} {gs ds_tail sp_full sp_tail : List Nat}
    {headVal : Nat}
    (hsp : if g = p then sp_full = headVal :: sp_tail else sp_full = sp_tail)
    (hl_sub : (slotsOf p (base + 1) gs).length = sp_tail.length)
    (hk_sub : ∀ (j : Nat) (hj : j < (slotsOf p (base + 1) gs).length),
      base + 1 ≤ (slotsOf p (base + 1) gs)[j]'hj ∧
      (slotsOf p (base + 1) gs)[j]'hj < (base + 1) + ds_tail.length ∧
      ∀ (hk_gw : (slotsOf p (base + 1) gs)[j]'hj - (base + 1) < gs.length)
        (hk_ds : (slotsOf p (base + 1) gs)[j]'hj - (base + 1) < ds_tail.length)
        (hj_sp : j < sp_tail.length),
        gs[(slotsOf p (base + 1) gs)[j]'hj - (base + 1)]'hk_gw = p ∧
        ds_tail[(slotsOf p (base + 1) gs)[j]'hj - (base + 1)]'hk_ds = sp_tail[j]'hj_sp) :
    (slotsOf p base (g :: gs)).length = sp_full.length ∧
    ∀ (j : Nat) (hj : j < (slotsOf p base (g :: gs)).length),
      base ≤ (slotsOf p base (g :: gs))[j]'hj ∧
      (slotsOf p base (g :: gs))[j]'hj < base + (headVal :: ds_tail).length ∧
      ∀ (hk_gw : (slotsOf p base (g :: gs))[j]'hj - base < (g :: gs).length)
        (hk_ds : (slotsOf p base (g :: gs))[j]'hj - base < (headVal :: ds_tail).length)
        (hj_sp : j < sp_full.length),
        (g :: gs)[(slotsOf p base (g :: gs))[j]'hj - base]'hk_gw = p ∧
        (headVal :: ds_tail)[(slotsOf p base (g :: gs))[j]'hj - base]'hk_ds = sp_full[j]'hj_sp := by
  by_cases hgp : g = p
  · subst hgp
    simp only [↓reduceIte] at hsp
    subst hsp
    refine ⟨by simp [slotsOf, hl_sub], fun j hj => ?_⟩
    cases j with
    | zero =>
        refine ⟨by simp [slotsOf], by simp [slotsOf], fun _ _ _ => ?_⟩
        simp [slotsOf]
    | succ j' =>
        have hj' : j' < (slotsOf g (base + 1) gs).length :=
          Nat.lt_of_succ_lt_succ (by simpa [slotsOf] using hj)
        obtain ⟨hb1, hb2, hsub⟩ := hk_sub j' hj'
        have hval : (slotsOf g base (g :: gs))[j' + 1]'hj =
            (slotsOf g (base + 1) gs)[j']'hj' := by simp [slotsOf]
        refine ⟨by rw [hval]; omega, by rw [hval]; simp; omega, fun hk_gw hk_ds hj_sp => ?_⟩
        have hidx : (slotsOf g base (g :: gs))[j' + 1]'hj - base =
            ((slotsOf g (base + 1) gs)[j']'hj' - (base + 1)) + 1 := by rw [hval]; omega
        have hk_gw' : (slotsOf g (base + 1) gs)[j']'hj' - (base + 1) < gs.length :=
          Nat.lt_of_succ_lt_succ (by simpa [hidx] using hk_gw)
        have hk_ds' : (slotsOf g (base + 1) gs)[j']'hj' - (base + 1) < ds_tail.length :=
          Nat.lt_of_succ_lt_succ (by simpa [hidx] using hk_ds)
        obtain ⟨h1, h2⟩ := hsub hk_gw' hk_ds' (Nat.lt_of_succ_lt_succ hj_sp)
        refine ⟨?_, ?_⟩
        · simp only [hidx, List.getElem_cons_succ]; exact h1
        · simp only [hidx, List.getElem_cons_succ]; exact h2
  · simp only [hgp, ↓reduceIte] at hsp
    subst hsp
    refine ⟨by simp [slotsOf, hgp, hl_sub], fun j hj => ?_⟩
    have hj' : j < (slotsOf p (base + 1) gs).length := by simpa [slotsOf, hgp] using hj
    obtain ⟨hb1, hb2, hsub⟩ := hk_sub j hj'
    have hval : (slotsOf p base (g :: gs))[j]'hj =
        (slotsOf p (base + 1) gs)[j]'hj' := by simp [slotsOf, hgp]
    refine ⟨by rw [hval]; omega, by rw [hval]; simp; omega, fun hk_gw hk_ds hj_sp => ?_⟩
    have hidx : (slotsOf p base (g :: gs))[j]'hj - base =
        ((slotsOf p (base + 1) gs)[j]'hj' - (base + 1)) + 1 := by rw [hval]; omega
    have hk_gw' : (slotsOf p (base + 1) gs)[j]'hj' - (base + 1) < gs.length :=
      Nat.lt_of_succ_lt_succ (by simpa [hidx] using hk_gw)
    have hk_ds' : (slotsOf p (base + 1) gs)[j]'hj' - (base + 1) < ds_tail.length :=
      Nat.lt_of_succ_lt_succ (by simpa [hidx] using hk_ds)
    obtain ⟨h1, h2⟩ := hsub hk_gw' hk_ds' hj_sp
    refine ⟨?_, ?_⟩
    · simp only [hidx, List.getElem_cons_succ]; exact h1
    · simp only [hidx, List.getElem_cons_succ]; exact h2

theorem weave4_spec :
    (gw : List Nat) → (cw : List StarParity) → (s1 s2 s3 s4 : List Nat) →
    gw.length = cw.length →
    (∀ g ∈ gw, g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4) →
    (∀ x ∈ s1, 1 ≤ x) → (∀ x ∈ s2, 1 ≤ x) → (∀ x ∈ s3, 1 ≤ x) → (∀ x ∈ s4, 1 ≤ x) →
    s1.map parityOf = demandOf 1 gw cw →
    s2.map parityOf = demandOf 2 gw cw →
    s3.map parityOf = demandOf 3 gw cw →
    s4.map parityOf = demandOf 4 gw cw →
    let ds := weave4 gw s1 s2 s3 s4
    MatchesParities ds cw ∧
    ds.length = s1.length + s2.length + s3.length + s4.length ∧
    ds.sum = s1.sum + s2.sum + s3.sum + s4.sum ∧
    ∀ (p : Nat), (p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) → ∀ (base : Nat),
      let sp := branchAt4 s1 s2 s3 s4 p
      let sl := slotsOf p base gw
      sl.length = sp.length ∧
      ∀ (j : Nat) (hj : j < sl.length),
        base ≤ sl[j]'hj ∧ sl[j]'hj < base + ds.length ∧
        ∀ (hk_gw : sl[j]'hj - base < gw.length)
          (hk_ds : sl[j]'hj - base < ds.length)
          (hj_sp : j < sp.length),
          gw[sl[j]'hj - base]'hk_gw = p ∧
          ds[sl[j]'hj - base]'hk_ds = sp[j]'hj_sp
  | [], [], s1, s2, s3, s4, _, _, _, _, _, _, h1, h2, h3, h4 => by
      have hs1 : s1 = [] := List.map_eq_nil_iff.mp h1
      have hs2 : s2 = [] := List.map_eq_nil_iff.mp h2
      have hs3 : s3 = [] := List.map_eq_nil_iff.mp h3
      have hs4 : s4 = [] := List.map_eq_nil_iff.mp h4
      subst hs1; subst hs2; subst hs3; subst hs4
      refine ⟨MatchesParities.nil, rfl, rfl, fun p hp base => ?_⟩
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun _ hj => by simp [slotsOf] at hj⟩
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | g :: gs, c :: cs, s1, s2, s3, s4, hlen, hgw, hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4 => by
      have hlen' := Nat.succ.inj hlen
      have hg4 := hgw g List.mem_cons_self
      have hgs : ∀ z ∈ gs, z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 :=
        fun z hz => hgw z (List.mem_cons_of_mem _ hz)
      rcases hg4 with rfl | rfl | rfl | rfl
      · cases s1 with
        | nil => simp [demandOf] at hm1
        | cons w s1' =>
            simp only [List.map_cons, demandOf, ↓reduceIte, List.cons.injEq] at hm1
            simp only [demandOf, Nat.reduceEqDiff, ↓reduceIte] at hm2 hm3 hm4
            obtain ⟨hmp, hdl, hsum, hsl⟩ := weave4_spec gs cs s1' s2 s3 s4 hlen' hgs
              (fun y hy => hp1 y (List.mem_cons_of_mem _ hy)) hp2 hp3 hp4 hm1.2 hm2 hm3 hm4
            refine ⟨⟨by simp [weave4, hmp.1], fun y hy => ?_, by simp [weave4, hm1.1, hmp.2.2]⟩,
              by simp [weave4, hdl]; omega, by simp [weave4, hsum]; omega, fun p hp base => ?_⟩
            · rcases List.mem_cons.mp hy with rfl | hr
              · exact hp1 y List.mem_cons_self
              · exact hmp.2.1 y hr
            · obtain ⟨hl_s, hk_s⟩ := hsl p hp (base + 1)
              rcases hp with rfl | rfl | rfl | rfl <;>
                exact slotsOf_step_spec (by simp [branchAt4]) hl_s hk_s
      · cases s2 with
        | nil => simp [demandOf] at hm2
        | cons w s2' =>
            simp only [List.map_cons, demandOf, ↓reduceIte, List.cons.injEq] at hm2
            simp only [demandOf, Nat.reduceEqDiff, ↓reduceIte] at hm1 hm3 hm4
            obtain ⟨hmp, hdl, hsum, hsl⟩ := weave4_spec gs cs s1 s2' s3 s4 hlen' hgs
              hp1 (fun y hy => hp2 y (List.mem_cons_of_mem _ hy)) hp3 hp4 hm1 hm2.2 hm3 hm4
            refine ⟨⟨by simp [weave4, hmp.1], fun y hy => ?_, by simp [weave4, hm2.1, hmp.2.2]⟩,
              by simp [weave4, hdl]; omega, by simp [weave4, hsum]; omega, fun p hp base => ?_⟩
            · rcases List.mem_cons.mp hy with rfl | hr
              · exact hp2 y List.mem_cons_self
              · exact hmp.2.1 y hr
            · obtain ⟨hl_s, hk_s⟩ := hsl p hp (base + 1)
              rcases hp with rfl | rfl | rfl | rfl <;>
                exact slotsOf_step_spec (by simp [branchAt4]) hl_s hk_s
      · cases s3 with
        | nil => simp [demandOf] at hm3
        | cons w s3' =>
            simp only [List.map_cons, demandOf, ↓reduceIte, List.cons.injEq] at hm3
            simp only [demandOf, Nat.reduceEqDiff, ↓reduceIte] at hm1 hm2 hm4
            obtain ⟨hmp, hdl, hsum, hsl⟩ := weave4_spec gs cs s1 s2 s3' s4 hlen' hgs
              hp1 hp2 (fun y hy => hp3 y (List.mem_cons_of_mem _ hy)) hp4 hm1 hm2 hm3.2 hm4
            refine ⟨⟨by simp [weave4, hmp.1], fun y hy => ?_, by simp [weave4, hm3.1, hmp.2.2]⟩,
              by simp [weave4, hdl]; omega, by simp [weave4, hsum]; omega, fun p hp base => ?_⟩
            · rcases List.mem_cons.mp hy with rfl | hr
              · exact hp3 y List.mem_cons_self
              · exact hmp.2.1 y hr
            · obtain ⟨hl_s, hk_s⟩ := hsl p hp (base + 1)
              rcases hp with rfl | rfl | rfl | rfl <;>
                exact slotsOf_step_spec (by simp [branchAt4]) hl_s hk_s
      · cases s4 with
        | nil => simp [demandOf] at hm4
        | cons w s4' =>
            simp only [List.map_cons, demandOf, ↓reduceIte, List.cons.injEq] at hm4
            simp only [demandOf, Nat.reduceEqDiff, ↓reduceIte] at hm1 hm2 hm3
            obtain ⟨hmp, hdl, hsum, hsl⟩ := weave4_spec gs cs s1 s2 s3 s4' hlen' hgs
              hp1 hp2 hp3 (fun y hy => hp4 y (List.mem_cons_of_mem _ hy)) hm1 hm2 hm3 hm4.2
            refine ⟨⟨by simp [weave4, hmp.1], fun y hy => ?_, by simp [weave4, hm4.1, hmp.2.2]⟩,
              by simp [weave4, hdl]; omega, by simp [weave4, hsum]; omega, fun p hp base => ?_⟩
            · rcases List.mem_cons.mp hy with rfl | hr
              · exact hp4 y List.mem_cons_self
              · exact hmp.2.1 y hr
            · obtain ⟨hl_s, hk_s⟩ := hsl p hp (base + 1)
              rcases hp with rfl | rfl | rfl | rfl <;>
                exact slotsOf_step_spec (by simp [branchAt4]) hl_s hk_s

/-! ### Executing `validGSteps` on `BagState n` -/

private def gBagL (m s2_off qr_acc pl_acc : Nat) : Nat :=
  m + 1 + leftUsed s2_off + (if s2_off % 2 = 0 then qr_acc else pl_acc)

private def gBagR (m n s2_off qr_acc pl_acc : Nat) : Nat :=
  n - m - 1 - rightUsed s2_off - (if s2_off % 2 = 0 then pl_acc else qr_acc)

private theorem gBag_sum_eq (m n Q i_off s2_off a u qr_acc pl_acc : Nat)
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hi : i_off + 4 ≤ 2 * m + 1)
    (hpar : i_off % 2 = s2_off % 2)
    (ha : a ≤ 5) (hu : u ≤ 5) (hau : a % 2 ≠ u % 2)
    (hbal : pl_acc + evenIdx a u = qr_acc + oddIdx a u)
    (hqr_ub : rightUsed s2_off + (if s2_off % 2 = 0 then pl_acc else qr_acc) ≤ Q) :
    gBagL m s2_off qr_acc pl_acc + gBagR m n s2_off qr_acc pl_acc =
      l1Tape n (i_off + a) + l1Tape n (i_off + u) := by
  unfold gBagL gBagR l1Tape evenIdx oddIdx leftUsed rightUsed at *
  by_cases hs : s2_off % 2 = 0
  · rw [ite_true_eq hs] at hqr_ub ⊢; rw [ite_true_eq hs]
    by_cases ha0 : a % 2 = 0
    · have ha1 : ¬(a % 2 = 1) := by omega
      have hu1 : u % 2 = 1 := by omega
      have hia : (i_off + a) % 2 = 0 := by omega
      have hiu : ¬((i_off + u) % 2 = 0) := by omega
      rw [ite_true_eq ha0, ite_false_eq ha1] at hbal
      rw [ite_true_eq hia, ite_false_eq hiu]; omega
    · have ha1 : a % 2 = 1 := by omega
      have hu0 : u % 2 = 0 := by omega
      have hia : ¬((i_off + a) % 2 = 0) := by omega
      have hiu : (i_off + u) % 2 = 0 := by omega
      rw [ite_false_eq ha0, ite_true_eq ha1] at hbal
      rw [ite_false_eq hia, ite_true_eq hiu]; omega
  · rw [ite_false_eq hs] at hqr_ub ⊢; rw [ite_false_eq hs]
    by_cases ha0 : a % 2 = 0
    · have ha1 : ¬(a % 2 = 1) := by omega
      have hu1 : u % 2 = 1 := by omega
      have hia : ¬((i_off + a) % 2 = 0) := by omega
      have hiu : (i_off + u) % 2 = 0 := by omega
      rw [ite_true_eq ha0, ite_false_eq ha1] at hbal
      rw [ite_false_eq hia, ite_true_eq hiu]; omega
    · have ha1 : a % 2 = 1 := by omega
      have hu0 : u % 2 = 0 := by omega
      have hia : (i_off + a) % 2 = 0 := by omega
      have hiu : ¬((i_off + u) % 2 = 0) := by omega
      rw [ite_false_eq ha0, ite_true_eq ha1] at hbal
      rw [ite_true_eq hia, ite_false_eq hiu]; omega

private theorem run_gsteps_bag {m n Q i_off s2_off : Nat}
    (hn : 2 * m + 2 * Q + 3 ≤ n)
    (hi : i_off + 4 ≤ 2 * m + 1)
    (hpar : i_off % 2 = s2_off % 2) :
    (a u : Nat) → (steps : List (Nat × Nat)) → (qr_acc pl_acc : Nat) → (st : BagState n) →
    a ≤ 4 →
    pl_acc + evenIdx a u = qr_acc + oddIdx a u →
    validGStepsAux a u steps = true →
    s2_off + 2 * (qr_acc + (qrOwners a u steps).length) ≤ 2 * Q + 1 →
    st.L = gBagL m s2_off qr_acc pl_acc →
    st.R = gBagR m n s2_off qr_acc pl_acc →
    st.cur.val = l1Tape n (i_off + u) →
    ∃ st' : BagState n,
      st'.tree.root = st.tree.root ∧
      (∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → st'.tree.par x = st.tree.par x) ∧
      st'.L = m + 1 + leftUsed (s2_off + 2 * (qr_acc + (qrOwners a u steps).length)) ∧
      st'.R = n - m - 1 - rightUsed (s2_off + 2 * (qr_acc + (qrOwners a u steps).length)) ∧
      st'.cur.val = l1Tape n (i_off + 5) ∧
      (∀ (q : Nat) (hq : q < (qrOwners a u steps).length)
         (hlt : s2Tape m n (s2_off + 1 + 2 * (qr_acc + q)) < n + 1),
        (st'.tree.par ⟨s2Tape m n (s2_off + 1 + 2 * (qr_acc + q)), hlt⟩).val =
          l1Tape n (i_off + (qrOwners a u steps)[q]'hq)) ∧
      (∀ (p : Nat) (hp : p < (plOwners a u steps).length)
         (hlt : s2Tape m n (s2_off + 2 + 2 * (pl_acc + p)) < n + 1),
        (st'.tree.par ⟨s2Tape m n (s2_off + 2 + 2 * (pl_acc + p)), hlt⟩).val =
          l1Tape n (i_off + (plOwners a u steps)[p]'hp))
  | _, _, [], _, _, _, _, _, hv, _, _, _, _ => by simp [validGStepsAux] at hv
  | a, u, [(v, extra)], qr_acc, pl_acc, st, _, hbal, hv, hs_ub, hL, hR, hcur => by
      simp only [validGStepsAux, decide_eq_true_eq] at hv
      rcases hv with ⟨_, _, hau, rfl, rfl, hdep_pos⟩
      have hbal' := pl_qr_step_balance a 4 5 extra pl_acc qr_acc hau (by decide) hbal
      let qr := stepQr a 5 extra
      let pl := stepPl a 5 extra
      let qr' := qr_acc + qr
      let pl' := pl_acc + pl
      have hqp_eq : pl' = qr' := by
        have hev : evenIdx 4 5 = 2 := rfl
        have hod : oddIdx 4 5 = 2 := rfl
        rw [hev, hod] at hbal'; dsimp [pl', qr', pl, qr]; omega
      have hqr_len : (qrOwners a 4 [(5, extra)]).length = qr := by simp [qrOwners, qr]
      have hpl_len : (plOwners a 4 [(5, extra)]).length = pl := by simp [plOwners, pl]
      rw [hqr_len] at hs_ub
      have hqp_pos : 1 ≤ qr + pl := by
        have := stepPl_add_stepQr a 5 extra; dsimp [qr, pl]; omega
      let L' := gBagL m s2_off qr' pl'
      let R' := gBagR m n s2_off qr' pl'
      let vNext : Fin (n + 1) := ⟨l1Tape n (i_off + 5), l1Tape_lt_succ m n _ (by omega) (by omega)⟩
      have hLL' : st.L ≤ L' := by
        rw [hL]; dsimp [L', qr', pl']; unfold gBagL; split <;> omega
      have hR'R : R' ≤ st.R := by
        rw [hR]; dsimp [R', qr', pl']; unfold gBagR; split <;> omega
      have hL'R' : L' ≤ R' := by
        dsimp [L', R']; unfold gBagL gBagR leftUsed rightUsed; split <;> omega
      have hsum' : L' + R' = st.cur.val + vNext.val := by
        rw [hcur]; dsimp [vNext, L', R']
        exact gBag_sum_eq m n Q i_off s2_off 4 5 qr' pl' hn hi hpar (by omega) (by omega)
          (by decide) hbal' (by unfold rightUsed; split <;> omega)
      have hv_out : vNext.val < L' ∨ R' < vNext.val := by
        by_cases hlast : i_off + 4 = 2 * m + 1
        · left
          have hv_eq : vNext.val = m + 1 := by
            dsimp [vNext]; have h5 : i_off + 5 = 2 * m + 2 := by omega
            rw [h5]; exact l1Tape_2m2 m n
          have hpos_lu : 1 ≤ leftUsed s2_off + (if s2_off % 2 = 0 then qr' else pl') := by
            dsimp [qr', pl']; unfold leftUsed; split <;> omega
          dsimp [L']; unfold gBagL; omega
        · rcases l1Tape_out_of_s1Bag m n (i_off + 5) (by omega) (by omega) (by omega) with h1 | h2
          · left; dsimp [vNext, L']; unfold gBagL; omega
          · right; dsimp [vNext, R']; unfold gBagR; omega
      let st' := st.stepRaw vNext L' R' hLL' hL'R' hR'R hsum' hv_out
      refine ⟨st', rfl,
        fun x hx => st.stepRaw_par_outside vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
          (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        ?_, ?_, rfl, ?_, ?_⟩
      · rw [hqr_len]; dsimp [st', BagState.stepRaw, L', gBagL, qr']; unfold leftUsed; split <;> omega
      · rw [hqr_len]; dsimp [st', BagState.stepRaw, R', gBagR, qr']; unfold rightUsed; split <;> omega
      · intro q hq hlt
        have hq_lt : q < qr := by rw [← hqr_len]; exact hq
        have hown : (qrOwners a 4 [(5, extra)])[q]'hq = 4 := by simp [qrOwners]
        rw [hown]
        let x : Fin (n + 1) := ⟨s2Tape m n (s2_off + 1 + 2 * (qr_acc + q)), hlt⟩
        by_cases hs0 : s2_off % 2 = 0
        · have hx_val : x.val = m + 1 + leftUsed s2_off + qr_acc + q := by
            dsimp [x]; unfold s2Tape leftUsed
            have ho : (s2_off + 1 + 2 * (qr_acc + q)) % 2 = 1 := by omega
            rw [ite_true_eq ho]; omega
          have hk := st.stepRaw_par_kept_left vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
            (by rw [hL, hx_val]; unfold gBagL; rw [ite_true_eq hs0]; omega)
            (by rw [hx_val]; dsimp [L', qr']; unfold gBagL; rw [ite_true_eq hs0]; omega)
          change (st'.tree.par x).val = l1Tape n (i_off + 4)
          rw [hk]; exact hcur
        · have hx_val : x.val = n - m - 1 - rightUsed s2_off - qr_acc - q := by
            dsimp [x]; unfold s2Tape rightUsed
            have he : ¬((s2_off + 1 + 2 * (qr_acc + q)) % 2 = 1) := by omega
            rw [ite_false_eq he]; omega
          have hk := st.stepRaw_par_kept_right vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
            (by rw [hx_val]; dsimp [R', qr']; unfold gBagR rightUsed; rw [ite_false_eq hs0]; omega)
            (by rw [hR, hx_val]; unfold gBagR rightUsed; rw [ite_false_eq hs0]; omega)
          change (st'.tree.par x).val = l1Tape n (i_off + 4)
          rw [hk]; exact hcur
      · intro p hp hlt
        have hp_lt : p < pl := by rw [← hpl_len]; exact hp
        have hown : (plOwners a 4 [(5, extra)])[p]'hp = 4 := by simp [plOwners]
        rw [hown]
        let x : Fin (n + 1) := ⟨s2Tape m n (s2_off + 2 + 2 * (pl_acc + p)), hlt⟩
        by_cases hs0 : s2_off % 2 = 0
        · have hx_val : x.val = n - m - 1 - rightUsed s2_off - pl_acc - p := by
            dsimp [x]; unfold s2Tape rightUsed
            have he : ¬((s2_off + 2 + 2 * (pl_acc + p)) % 2 = 1) := by omega
            rw [ite_false_eq he]; omega
          have hk := st.stepRaw_par_kept_right vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
            (by rw [hx_val]; dsimp [R', pl']; unfold gBagR rightUsed; rw [ite_true_eq hs0]; omega)
            (by rw [hR, hx_val]; unfold gBagR rightUsed; rw [ite_true_eq hs0]; omega)
          change (st'.tree.par x).val = l1Tape n (i_off + 4)
          rw [hk]; exact hcur
        · have hx_val : x.val = m + 1 + leftUsed s2_off + pl_acc + p := by
            dsimp [x]; unfold s2Tape leftUsed
            have ho : (s2_off + 2 + 2 * (pl_acc + p)) % 2 = 1 := by omega
            rw [ite_true_eq ho]; omega
          have hk := st.stepRaw_par_kept_left vNext L' R' hLL' hL'R' hR'R hsum' hv_out x
            (by rw [hL, hx_val]; unfold gBagL; rw [ite_false_eq hs0]; omega)
            (by rw [hx_val]; dsimp [L', pl']; unfold gBagL; rw [ite_false_eq hs0]; omega)
          change (st'.tree.par x).val = l1Tape n (i_off + 4)
          rw [hk]; exact hcur
  | a, u, (v, extra) :: next :: rest, qr_acc, pl_acc, st, _, hbal, hv, hs_ub, hL, hR, hcur => by
      simp only [validGStepsAux, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hu1, hu4, hv1, hv4, hau, hvu, _⟩, hrest⟩
      have hbal' := pl_qr_step_balance a u v extra pl_acc qr_acc hau hvu hbal
      let qr := stepQr a v extra
      let pl := stepPl a v extra
      let qr1 := qr_acc + qr
      let pl1 := pl_acc + pl
      have hqr_split : (qrOwners a u ((v, extra) :: next :: rest)).length =
          qr + (qrOwners u v (next :: rest)).length := by simp [qrOwners, qr]
      have hpl_split : (plOwners a u ((v, extra) :: next :: rest)).length =
          pl + (plOwners u v (next :: rest)).length := by simp [plOwners, pl]
      have ⟨hlen_tot, _, _⟩ := qr_pl_lengths_of_valid u v (next :: rest) pl1 qr1 hbal' hrest
      have hpl1_ub : pl1 ≤ qr_acc + (qrOwners a u ((v, extra) :: next :: rest)).length := by
        rw [hqr_split]; dsimp [pl1, qr1] at hlen_tot ⊢; omega
      have hqr1_ub : qr1 ≤ qr_acc + (qrOwners a u ((v, extra) :: next :: rest)).length := by
        rw [hqr_split]; dsimp [qr1]; omega
      let L1 := gBagL m s2_off qr1 pl1
      let R1 := gBagR m n s2_off qr1 pl1
      let vNext : Fin (n + 1) := ⟨l1Tape n (i_off + v), l1Tape_lt_succ m n _ (by omega) (by omega)⟩
      have hLL1 : st.L ≤ L1 := by
        rw [hL]; dsimp [L1, qr1, pl1]; unfold gBagL; split <;> omega
      have hR1R : R1 ≤ st.R := by
        rw [hR]; dsimp [R1, qr1, pl1]; unfold gBagR; split <;> omega
      have hL1R1 : L1 ≤ R1 := by
        dsimp [L1, R1]; unfold gBagL gBagR leftUsed rightUsed; split <;> omega
      have hsum1 : L1 + R1 = st.cur.val + vNext.val := by
        rw [hcur]; dsimp [vNext, L1, R1]
        exact gBag_sum_eq m n Q i_off s2_off u v qr1 pl1 hn hi hpar (by omega) (by omega)
          hvu.symm hbal' (by unfold rightUsed; split <;> omega)
      have hv_out : vNext.val < L1 ∨ R1 < vNext.val := by
        rcases l1Tape_out_of_s1Bag m n (i_off + v) (by omega) (by omega) (by omega) with h1 | h2
        · left; dsimp [vNext, L1]; unfold gBagL; omega
        · right; dsimp [vNext, R1]; unfold gBagR; omega
      let st1 := st.stepRaw vNext L1 R1 hLL1 hL1R1 hR1R hsum1 hv_out
      obtain ⟨st2, hrt2, hout2, hL2, hR2, hcur2, hqr2, hpl2⟩ :=
        run_gsteps_bag hn hi hpar u v (next :: rest) qr1 pl1 st1 hu4 hbal' hrest
          (by rw [hqr_split] at hs_ub; dsimp [qr1]; omega) rfl rfl rfl
      refine ⟨st2, hrt2,
        fun x hx => (hout2 x (hx.elim (fun h => Or.inl (by change x.val < L1; omega))
                                      (fun h => Or.inr (by change R1 < x.val; omega)))).trans
          (st.stepRaw_par_outside vNext L1 R1 hLL1 hL1R1 hR1R hsum1 hv_out x
            (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))),
        by rw [hqr_split]; dsimp [qr1] at hL2; simpa [Nat.add_assoc] using hL2,
        by rw [hqr_split]; dsimp [qr1] at hR2; simpa [Nat.add_assoc] using hR2,
        hcur2, ?_, ?_⟩
      · intro q hq hlt
        by_cases hq0 : q < qr
        · have hown : (qrOwners a u ((v, extra) :: next :: rest))[q]'hq = u := by
            have hdef : qrOwners a u ((v, extra) :: next :: rest) =
                List.replicate qr u ++ qrOwners u v (next :: rest) := rfl
            have hg := list_getElem_of_eq' hdef q hq (by rw [← hdef]; exact hq)
            rw [hg, List.getElem_append_left (by simp; exact hq0)]
            exact List.getElem_replicate _
          rw [hown]
          let x : Fin (n + 1) := ⟨s2Tape m n (s2_off + 1 + 2 * (qr_acc + q)), hlt⟩
          by_cases hs0 : s2_off % 2 = 0
          · have hx_val : x.val = m + 1 + leftUsed s2_off + qr_acc + q := by
              dsimp [x]; unfold s2Tape leftUsed
              have ho : (s2_off + 1 + 2 * (qr_acc + q)) % 2 = 1 := by omega
              rw [ite_true_eq ho]; omega
            have hx_out1 : x.val < st1.L ∨ st1.R < x.val :=
              Or.inl (by change x.val < L1; rw [hx_val]; dsimp [L1, qr1]; unfold gBagL; rw [ite_true_eq hs0]; omega)
            have hk := st.stepRaw_par_kept_left vNext L1 R1 hLL1 hL1R1 hR1R hsum1 hv_out x
              (by rw [hL, hx_val]; unfold gBagL; rw [ite_true_eq hs0]; omega)
              (by rw [hx_val]; dsimp [L1, qr1]; unfold gBagL; rw [ite_true_eq hs0]; omega)
            change (st2.tree.par x).val = l1Tape n (i_off + u)
            rw [hout2 x hx_out1, hk]; exact hcur
          · have hx_val : x.val = n - m - 1 - rightUsed s2_off - qr_acc - q := by
              dsimp [x]; unfold s2Tape rightUsed
              have he : ¬((s2_off + 1 + 2 * (qr_acc + q)) % 2 = 1) := by omega
              rw [ite_false_eq he]; omega
            have hx_out1 : x.val < st1.L ∨ st1.R < x.val :=
              Or.inr (by change R1 < x.val; rw [hx_val]; dsimp [R1, qr1]; unfold gBagR rightUsed; rw [ite_false_eq hs0]; omega)
            have hk := st.stepRaw_par_kept_right vNext L1 R1 hLL1 hL1R1 hR1R hsum1 hv_out x
              (by rw [hx_val]; dsimp [R1, qr1]; unfold gBagR rightUsed; rw [ite_false_eq hs0]; omega)
              (by rw [hR, hx_val]; unfold gBagR rightUsed; rw [ite_false_eq hs0]; omega)
            change (st2.tree.par x).val = l1Tape n (i_off + u)
            rw [hout2 x hx_out1, hk]; exact hcur
        · let q' := q - qr
          have hq' : q' < (qrOwners u v (next :: rest)).length := by
            rw [hqr_split] at hq; dsimp [q']; omega
          have hown : (qrOwners a u ((v, extra) :: next :: rest))[q]'hq =
              (qrOwners u v (next :: rest))[q']'hq' := by
            have hdef : qrOwners a u ((v, extra) :: next :: rest) =
                List.replicate qr u ++ qrOwners u v (next :: rest) := rfl
            have hg := list_getElem_of_eq' hdef q hq (by rw [← hdef]; exact hq)
            rw [hg, List.getElem_append_right (by simp; omega)]
            congr 1; simp [q']
          rw [hown]
          have hidx : qr_acc + q = qr1 + q' := by dsimp [qr1, q']; omega
          simpa [hidx] using hqr2 q' hq' (by simpa [hidx] using hlt)
      · intro p hp hlt
        by_cases hp0 : p < pl
        · have hown : (plOwners a u ((v, extra) :: next :: rest))[p]'hp = u := by
            have hdef : plOwners a u ((v, extra) :: next :: rest) =
                List.replicate pl u ++ plOwners u v (next :: rest) := rfl
            have hg := list_getElem_of_eq' hdef p hp (by rw [← hdef]; exact hp)
            rw [hg, List.getElem_append_left (by simp; exact hp0)]
            exact List.getElem_replicate _
          rw [hown]
          let x : Fin (n + 1) := ⟨s2Tape m n (s2_off + 2 + 2 * (pl_acc + p)), hlt⟩
          by_cases hs0 : s2_off % 2 = 0
          · have hx_val : x.val = n - m - 1 - rightUsed s2_off - pl_acc - p := by
              dsimp [x]; unfold s2Tape rightUsed
              have he : ¬((s2_off + 2 + 2 * (pl_acc + p)) % 2 = 1) := by omega
              rw [ite_false_eq he]; omega
            have hx_out1 : x.val < st1.L ∨ st1.R < x.val :=
              Or.inr (by change R1 < x.val; rw [hx_val]; dsimp [R1, pl1]; unfold gBagR rightUsed; rw [ite_true_eq hs0]; omega)
            have hk := st.stepRaw_par_kept_right vNext L1 R1 hLL1 hL1R1 hR1R hsum1 hv_out x
              (by rw [hx_val]; dsimp [R1, pl1]; unfold gBagR rightUsed; rw [ite_true_eq hs0]; omega)
              (by rw [hR, hx_val]; unfold gBagR rightUsed; rw [ite_true_eq hs0]; omega)
            change (st2.tree.par x).val = l1Tape n (i_off + u)
            rw [hout2 x hx_out1, hk]; exact hcur
          · have hx_val : x.val = m + 1 + leftUsed s2_off + pl_acc + p := by
              dsimp [x]; unfold s2Tape leftUsed
              have ho : (s2_off + 2 + 2 * (pl_acc + p)) % 2 = 1 := by omega
              rw [ite_true_eq ho]; omega
            have hx_out1 : x.val < st1.L ∨ st1.R < x.val :=
              Or.inl (by change x.val < L1; rw [hx_val]; dsimp [L1, pl1]; unfold gBagL; rw [ite_false_eq hs0]; omega)
            have hk := st.stepRaw_par_kept_left vNext L1 R1 hLL1 hL1R1 hR1R hsum1 hv_out x
              (by rw [hL, hx_val]; unfold gBagL; rw [ite_false_eq hs0]; omega)
              (by rw [hx_val]; dsimp [L1, pl1]; unfold gBagL; rw [ite_false_eq hs0]; omega)
            change (st2.tree.par x).val = l1Tape n (i_off + u)
            rw [hout2 x hx_out1, hk]; exact hcur
        · let p' := p - pl
          have hp' : p' < (plOwners u v (next :: rest)).length := by
            rw [hpl_split] at hp; dsimp [p']; omega
          have hown : (plOwners a u ((v, extra) :: next :: rest))[p]'hp =
              (plOwners u v (next :: rest))[p']'hp' := by
            have hdef : plOwners a u ((v, extra) :: next :: rest) =
                List.replicate pl u ++ plOwners u v (next :: rest) := rfl
            have hg := list_getElem_of_eq' hdef p hp (by rw [← hdef]; exact hp)
            rw [hg, List.getElem_append_right (by simp; omega)]
            congr 1; simp [p']
          rw [hown]
          have hidx : pl_acc + p = pl1 + p' := by dsimp [pl1, p']; omega
          simpa [hidx] using hpl2 p' hp' (by simpa [hidx] using hlt)

/-- **4-Parent Stage-1 Block Theorem (`Stage1State.appendGadget4`)** -/
theorem Stage1State.appendGadget4 {m n Q : Nat} {B_done : List (List Nat)} {ds_done : List Nat}
    {st : BagState n} (S : Stage1State m n Q B_done ds_done st)
    (steps : List (Nat × Nat)) (hv : validGSteps steps = true)
    (b₁ b₂ b₃ b₄ : List Nat) (hb : ValidBranches [b₁, b₂, b₃, b₄])
    (cw : List StarParity)
    (hlen_cw : (gadgetWord steps).length = cw.length)
    (ho1 : countO b₁ = countPar .o (demandOf 1 (gadgetWord steps) cw))
    (he1 : countE b₁ = countPar .e (demandOf 1 (gadgetWord steps) cw))
    (ho2 : countO b₂ = countPar .o (demandOf 2 (gadgetWord steps) cw))
    (he2 : countE b₂ = countPar .e (demandOf 2 (gadgetWord steps) cw))
    (ho3 : countO b₃ = countPar .o (demandOf 3 (gadgetWord steps) cw))
    (he3 : countE b₃ = countPar .e (demandOf 3 (gadgetWord steps) cw))
    (ho4 : countO b₄ = countPar .o (demandOf 4 (gadgetWord steps) cw))
    (he4 : countE b₄ = countPar .e (demandOf 4 (gadgetWord steps) cw))
    (hi_next : B_done.length + 4 ≤ 2 * m + 1)
    (hs_next : ds_done.length + cw.length ≤ 2 * Q + 1) :
    ∃ (b₁' b₂' b₃' b₄' ds4 : List Nat) (st' : BagState n),
      BranchEquiv [b₁, b₂, b₃, b₄] [b₁', b₂', b₃', b₄'] ∧
      MatchesParities ds4 cw ∧
      Stage1State m n Q (B_done ++ [b₁', b₂', b₃', b₄']) (ds_done ++ ds4) st' := by
  have hn := S.hn
  let gw := gadgetWord steps
  obtain ⟨hpl_qr, hgw_len, hgw_mem⟩ := gadgetWord_props hv
  obtain ⟨b₁', hbe1, _, hpf1⟩ := arrangeSingle b₁ (demandOf 1 gw cw) ho1 he1
  obtain ⟨b₂', hbe2, _, hpf2⟩ := arrangeSingle b₂ (demandOf 2 gw cw) ho2 he2
  obtain ⟨b₃', hbe3, _, hpf3⟩ := arrangeSingle b₃ (demandOf 3 gw cw) ho3 he3
  obtain ⟨b₄', hbe4, _, hpf4⟩ := arrangeSingle b₄ (demandOf 4 gw cw) ho4 he4
  have hbe4_all : BranchEquiv [b₁, b₂, b₃, b₄] [b₁', b₂', b₃', b₄'] :=
    hbe1.append (hbe2.append (hbe3.append hbe4))
  have hb' : ValidBranches [b₁', b₂', b₃', b₄'] := hbe4_all.valid hb
  have hm1 : b₁'.map parityOf = demandOf 1 gw cw := by simpa [parFlat] using hpf1
  have hm2 : b₂'.map parityOf = demandOf 2 gw cw := by simpa [parFlat] using hpf2
  have hm3 : b₃'.map parityOf = demandOf 3 gw cw := by simpa [parFlat] using hpf3
  have hm4 : b₄'.map parityOf = demandOf 4 gw cw := by simpa [parFlat] using hpf4
  let ds4 := weave4 gw b₁' b₂' b₃' b₄'
  obtain ⟨hmp4, hdl4, hsum4, hsl4⟩ := weave4_spec gw cw b₁' b₂' b₃' b₄' hlen_cw hgw_mem
    (hb' b₁' (by simp)).2 (hb' b₂' (by simp)).2 (hb' b₃' (by simp)).2 (hb' b₄' (by simp)).2
    hm1 hm2 hm3 hm4
  have h2qr : 2 * (qrOwners 0 1 steps).length = cw.length := hgw_len.symm.trans hlen_cw
  have hgw_len_eq : gw.length = 2 * (qrOwners 0 1 steps).length := hgw_len
  obtain ⟨st', hrt', hout', hL', hR', hcur', hqr_par, hpl_par⟩ :=
    run_gsteps_bag (m := m) (n := n) (Q := Q) (i_off := B_done.length) (s2_off := ds_done.length)
      hn hi_next S.hpar_eq 0 1 steps 0 0 st (by decide) rfl hv
      (by simp [h2qr]; exact hs_next)
      (by unfold gBagL; simp [S.hL])
      (by unfold gBagR; simp [S.hR])
      S.hcur
  have hgw_par : ∀ (k : Nat) (hk : k < gw.length)
      (hlt : s2Tape m n (ds_done.length + 1 + k) < n + 1),
      (st'.tree.par ⟨s2Tape m n (ds_done.length + 1 + k), hlt⟩).val =
        l1Tape n (B_done.length + gw[k]'hk) := by
    intro k hk hlt
    by_cases hke : k % 2 = 0
    · let q := k / 2
      have hkq : k = 2 * q := by dsimp [q]; omega
      have hq_lt : q < (qrOwners 0 1 steps).length := by omega
      have hge := interleave_getElem_even (qrOwners 0 1 steps) (plOwners 0 1 steps) hpl_qr.symm q hq_lt
      have hk2 : gw[k]'hk = (interleave (qrOwners 0 1 steps) (plOwners 0 1 steps))[2 * q]'(by
          rw [interleave_length _ _ hpl_qr.symm]; omega) := by
        dsimp [gw, gadgetWord]; congr 1
      rw [hk2, hge]
      have hidx : ds_done.length + 1 + k = ds_done.length + 1 + 2 * (0 + q) := by omega
      simpa [hidx] using hqr_par q hq_lt (by simpa [hidx] using hlt)
    · let p := k / 2
      have hkp : k = 2 * p + 1 := by dsimp [p]; omega
      have hp_lt : p < (plOwners 0 1 steps).length := by omega
      have hgo := interleave_getElem_odd (qrOwners 0 1 steps) (plOwners 0 1 steps) hpl_qr.symm p hp_lt
      have hk2 : gw[k]'hk = (interleave (qrOwners 0 1 steps) (plOwners 0 1 steps))[2 * p + 1]'(by
          rw [interleave_length _ _ hpl_qr.symm]; omega) := by
        dsimp [gw, gadgetWord]; congr 1
      rw [hk2, hgo]
      have hidx : ds_done.length + 1 + k = ds_done.length + 2 + 2 * (0 + p) := by omega
      simpa [hidx] using hpl_par p hp_lt (by simpa [hidx] using hlt)
  have hds4_cw : ds4.length = cw.length := hmp4.1
  have hds4_len4 : ds4.length = b₁'.length + b₂'.length + b₃'.length + b₄'.length := hdl4
  have hds4_sum4 : ds4.sum = b₁'.sum + b₂'.sum + b₃'.sum + b₄'.sum := hsum4
  refine ⟨b₁', b₂', b₃', b₄', ds4, st', hbe4_all, hmp4,
    hn, (congrArg Fin.val hrt').trans S.hroot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append, hds4_cw, ← h2qr]
    have h4 : [b₁', b₂', b₃', b₄'].length = 4 := rfl
    rw [h4]; have := S.hpar_eq; omega
  · rw [List.length_append]; exact hi_next
  · rw [List.length_append, hds4_cw]; exact hs_next
  · simp only [Nat.zero_add] at hL'
    rw [hL', h2qr, List.length_append, hds4_cw]
  · simp only [Nat.zero_add] at hR'
    rw [hR', h2qr, List.length_append, hds4_cw]
  · rw [List.length_append]; simpa [Nat.add_assoc] using hcur'
  · intro i hi1 hi2 hlt
    let x : Fin (n + 1) := ⟨l1Tape n i, hlt⟩
    have hx_out : x.val < st.L ∨ st.R < x.val := by
      rcases l1Tape_out_of_s1Bag m n i (by omega) hi1 hi2 with h1 | h2
      · left; dsimp [x]; rw [S.hL]; omega
      · right; dsimp [x]; rw [S.hR]; omega
    rw [hrt']; exact (hout' x hx_out).trans (S.hl1_par i hi1 hi2 hlt)
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact S.hds_pos x h1
    · exact hmp4.2.1 x h2
  · simp [List.length_append, List.sum_append, S.hds_len_eq, hds4_len4]; omega
  · simp [List.sum_append, S.hds_sum, hds4_sum4]; omega
  · intro i hi
    have hi_len : i < B_done.length + 4 := by simpa [List.length_append] using hi
    by_cases hi_old : i < B_done.length
    · obtain ⟨slots, hslen, hsnd, hsk⟩ := S.hslots i hi_old
      have hbi : (B_done ++ [b₁', b₂', b₃', b₄'])[i]'hi = B_done[i]'hi_old :=
        List.getElem_append_left hi_old
      refine ⟨slots, by rw [hbi]; exact hslen, hsnd, fun j hj => ?_⟩
      obtain ⟨hpos, hub, hrest⟩ := hsk j hj
      refine ⟨hpos, by rw [List.length_append]; omega, fun hidx hj_b hlt => ?_⟩
      have hidx_old : slots[j]'hj - 1 < ds_done.length := by omega
      have hjb_old : j < (B_done[i]'hi_old).length := by rw [← hbi]; exact hj_b
      obtain ⟨hds_eq, hpar_j⟩ := hrest hidx_old hjb_old hlt
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_left hidx_old, hds_eq]
        exact list_getElem_of_eq' hbi.symm j hjb_old hj_b
      · let x : Fin (n + 1) := ⟨s2Tape m n (slots[j]'hj), hlt⟩
        have hx_out : x.val < st.L ∨ st.R < x.val := by
          rcases s2Tape_out_before m n Q ds_done.length (slots[j]'hj) hn S.hs_le hpos hub with h1 | h2
          · left; dsimp [x]; rw [S.hL]; exact h1
          · right; dsimp [x]; rw [S.hR]; exact h2
        rw [hout' x hx_out]; exact hpar_j
    · let p := i - B_done.length + 1
      have hp4 : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by dsimp [p]; omega
      have hbi_eq : (B_done ++ [b₁', b₂', b₃', b₄'])[i]'hi = branchAt4 b₁' b₂' b₃' b₄' p := by
        have hr := List.getElem_append_right (by omega : B_done.length ≤ i) (h₂ := hi)
        rw [hr]
        rcases hp4 with h1 | h2 | h3 | h4
        · have hz : i - B_done.length = 0 := by dsimp [p] at h1; omega
          simp [hz, branchAt4, h1]
        · have hz : i - B_done.length = 1 := by dsimp [p] at h2; omega
          simp [hz, branchAt4, h2]
        · have hz : i - B_done.length = 2 := by dsimp [p] at h3; omega
          simp [hz, branchAt4, h3]
        · have hz : i - B_done.length = 3 := by dsimp [p] at h4; omega
          simp [hz, branchAt4, h4]
      obtain ⟨hsl_len, hsl_k⟩ := hsl4 p hp4 (ds_done.length + 1)
      let sl := slotsOf p (ds_done.length + 1) gw
      have hhb_sl (j : Nat) (hj : j < sl.length) :
          ds_done.length + 1 ≤ sl[j]'hj ∧ sl[j]'hj < ds_done.length + 1 + ds4.length :=
        ⟨(hsl_k j hj).1, (hsl_k j hj).2.1⟩
      refine ⟨sl, by rw [hbi_eq]; exact hsl_len, slotsOf_nodup p (ds_done.length + 1) gw,
        fun j hj => ?_⟩
      have hb1 : ds_done.length + 1 ≤ sl[j]'hj := (hhb_sl j hj).1
      have hb2 : sl[j]'hj < ds_done.length + 1 + ds4.length := (hhb_sl j hj).2
      have hsub := (hsl_k j hj).2.2
      refine ⟨by omega, by rw [List.length_append]; omega, fun hidx hj_b hlt => ?_⟩
      have hk_gw : sl[j]'hj - (ds_done.length + 1) < gw.length := by
        rw [hlen_cw, ← hds4_cw]; omega
      have hk_ds : sl[j]'hj - (ds_done.length + 1) < ds4.length := by omega
      have hj_sp : j < (branchAt4 b₁' b₂' b₃' b₄' p).length := by
        have hlen_sl : sl.length = (branchAt4 b₁' b₂' b₃' b₄' p).length := hsl_len
        omega
      obtain ⟨hgj, hdj⟩ := hsub hk_gw hk_ds hj_sp
      refine ⟨?_, ?_⟩
      · have hr := List.getElem_append_right (by omega : ds_done.length ≤ sl[j]'hj - 1) (h₂ := hidx)
        rw [hr]
        have hget_ds4 : ds4[sl[j]'hj - 1 - ds_done.length]'(by omega) =
            ds4[sl[j]'hj - (ds_done.length + 1)]'hk_ds := by congr 1; omega
        rw [hget_ds4, hdj]
        exact list_getElem_of_eq' hbi_eq.symm j hj_sp hj_b
      · let k := sl[j]'hj - (ds_done.length + 1)
        have hs_eq : sl[j]'hj = ds_done.length + 1 + k := by dsimp [k]; omega
        have hip : i + 1 = B_done.length + p := by dsimp [p]; omega
        have hpar_k := hgw_par k hk_gw (by simpa [hs_eq] using hlt)
        have hgj' : gw[k]'hk_gw = p := hgj
        rw [hgj', ← hip] at hpar_k
        simpa [hs_eq] using hpar_k

/-! ## 5. Master Bridge Theorem (`Stage1State.finish`) -/

private theorem nodup_getElem_inj {α : Type} : {l : List α} → l.Nodup →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, hnd, 0, j + 1, _, hj, heq => by
      have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [← heq] at hmem
      exact absurd hmem (List.nodup_cons.mp hnd).1
  | _ :: xs, hnd, i + 1, 0, hi, _, heq => by
      have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [heq] at hmem
      exact absurd hmem (List.nodup_cons.mp hnd).1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq =>
      congrArg (· + 1) (nodup_getElem_inj (List.nodup_cons.mp hnd).2 i j
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
        (by simpa using heq))

/-- **Master Stage-1 + Stage-2 Bridge Theorem (`Stage1State.finish`)** -/
theorem Stage1State.finish {m n Q : Nat} {B : List (List Nat)} {ds : List Nat}
    {st : BagState n} (hB : ValidBranches B)
    (S : Stage1State m n Q B ds st)
    (hB_len : B.length = 2 * m + 1)
    (hds_len : ds.length = 2 * Q + 1)
    (hn_eq : n = (treeOfBranches B hB).numEdges)
    (hatt : Attainable (ds.map parityOf)) :
    HasZeroCenteredGraceful (treeOfBranches B hB).numEdges (treeOfBranches B hB).toGraph .center := by
  subst hn_eq
  let N := (treeOfBranches B hB).numEdges
  have hN_def : (treeOfBranches B hB).numEdges = N := rfl
  have hn_lb : 2 * m + 2 * Q + 3 ≤ N := S.hn
  have hne_formula : N = (2 * m + 1) + (2 * Q + 1) + ds.sum := by
    dsimp [N]; rw [treeOfBranches_numEdges, hB_len, ← S.hds_len_eq, hds_len, ← S.hds_sum]
  have hL_s2 : st.L = m + 2 + Q := by
    rw [S.hL, hds_len]; unfold leftUsed; omega
  have hR_s2 : st.R = N - m - 1 - Q := by
    rw [S.hR, hds_len]; unfold rightUsed; omega
  have hcur_s2 : st.cur.val = s2Tape m N 1 := by
    rw [S.hcur, hB_len, l1Tape_2m2]; simp [s2Tape]
  have hsum_s2 : st.L + st.R = s2Tape m N 0 + s2Tape m N 1 := by
    rw [hL_s2, hR_s2]; unfold s2Tape; dsimp; omega
  have hmp_ds : MatchesParities ds (ds.map parityOf) :=
    ⟨by simp, S.hds_pos, rfl⟩
  obtain ⟨G, hrtG, hparG, hslot2⟩ :=
    hatt.2 (m := m) (Q := Q) (off := 0) st ds hn_lb
      (by simp [hds_len]) hmp_ds hcur_s2 hsum_s2
      (by omega) (by omega) (by rw [hL_s2, hR_s2]; omega)
  have hG_root0 : G.root.val = 0 := by rw [hrtG]; exact S.hroot
  have hlenA : (treeOfBranches B hB).branchesA.length = B.length := mkBranchesA_length B hB
  let getSlots (i : Fin (treeOfBranches B hB).branchesA.length) : List Nat :=
    Classical.choose (S.hslots i.val (hlenA ▸ i.isLt))
  have getSlots_spec (i : Fin (treeOfBranches B hB).branchesA.length) :=
    Classical.choose_spec (S.hslots i.val (hlenA ▸ i.isLt))
  have hstars_eq (i : Fin (treeOfBranches B hB).branchesA.length) :
      ((treeOfBranches B hB).branchesA[i]).stars = B[i.val]'(hlenA ▸ i.isLt) :=
    (mkBranchesA_getElem B hB i.val (hlenA ▸ i.isLt)).2
  have hp_zero (i : Fin (treeOfBranches B hB).branchesA.length) :
      ((treeOfBranches B hB).branchesA[i]).p = 0 :=
    (mkBranchesA_getElem B hB i.val (hlenA ▸ i.isLt)).1
  have hj_in_slots (i : Fin (treeOfBranches B hB).branchesA.length)
      (j : Fin ((treeOfBranches B hB).branchesA[i]).stars.length) :
      j.val < (getSlots i).length := by
    rw [(getSlots_spec i).1, ← hstars_eq i]; exact j.isLt
  have hslot_bounds (i : Fin (treeOfBranches B hB).branchesA.length)
      (j : Fin ((treeOfBranches B hB).branchesA[i]).stars.length) :
      1 ≤ (getSlots i)[j.val]'(hj_in_slots i j) ∧
      (getSlots i)[j.val]'(hj_in_slots i j) ≤ 2 * Q + 1 := by
    have h1 := ((getSlots_spec i).2.2 j.val (hj_in_slots i j)).1
    have h2 := ((getSlots_spec i).2.2 j.val (hj_in_slots i j)).2.1
    exact ⟨h1, by rw [← hds_len]; exact h2⟩
  have hslot_lt_ds (i : Fin (treeOfBranches B hB).branchesA.length)
      (j : Fin ((treeOfBranches B hB).branchesA[i]).stars.length) :
      (getSlots i)[j.val]'(hj_in_slots i j) - 1 < ds.length := by
    have ⟨h1, h2⟩ := hslot_bounds i j
    omega
  let getKids (i : Fin (treeOfBranches B hB).branchesA.length)
      (j : Fin ((treeOfBranches B hB).branchesA[i]).stars.length) :
      List (Fin (N + 1)) :=
    Classical.choose (hslot2 ((getSlots i)[j.val]'(hj_in_slots i j) - 1) (hslot_lt_ds i j))
  have getKids_spec (i : Fin (treeOfBranches B hB).branchesA.length)
      (j : Fin ((treeOfBranches B hB).branchesA[i]).stars.length) :=
    Classical.choose_spec (hslot2 ((getSlots i)[j.val]'(hj_in_slots i j) - 1) (hslot_lt_ds i j))
  have no_aL2_false (i : Fin (treeOfBranches B hB).branchesA.length)
      (k : Fin ((treeOfBranches B hB).branchesA[i]).p) : False := by
    have hk : (k : Nat) < ((treeOfBranches B hB).branchesA[i]).p := k.isLt
    have hp0 : ((treeOfBranches B hB).branchesA[i]).p = 0 := hp_zero i
    omega
  let φ : H3Vertex (treeOfBranches B hB) → Fin (N + 1)
    | .center => G.root
    | .l1Leaf idx => absurd idx.isLt (Nat.not_lt_zero _)
    | .bRoot idx => absurd idx.isLt (Nat.not_lt_zero _)
    | .bLeaf idx _ => absurd idx.isLt (Nat.not_lt_zero _)
    | .aL2Leaf i k => (no_aL2_false i k).elim
    | .aRoot i =>
        ⟨l1Tape N (i.val + 1),
          l1Tape_lt_succ m N (i.val + 1) (by omega) (by have := i.isLt; omega)⟩
    | .aL2Star i j =>
        ⟨s2Tape m N ((getSlots i)[j.val]'(hj_in_slots i j)),
          s2Tape_lt_succ m N Q _ (hslot_bounds i j).2 hn_lb⟩
    | .aL3Leaf i j k =>
        let kids := getKids i j
        have hk_len : kids.length = ((treeOfBranches B hB).branchesA[i]).stars[j] := by
          have hkl := (getKids_spec i j).1
          have hjb : j.val < (B[i.val]'(hlenA ▸ i.isLt)).length := by rw [← hstars_eq i]; exact j.isLt
          have hlt := s2Tape_lt_succ m N Q ((getSlots i)[j.val]'(hj_in_slots i j)) (hslot_bounds i j).2 hn_lb
          have hds_b := (((getSlots_spec i).2.2 j.val (hj_in_slots i j)).2.2 (hslot_lt_ds i j) hjb hlt).1
          rw [hkl, hds_b]
          exact (list_getElem_of_eq' (hstars_eq i) j.val j.isLt hjb).symm
        kids[k.val]'(by rw [hk_len]; exact k.isLt)
  apply (treeOfBranches B hB).zeroCentered_of_parentTree G φ (Or.inl hG_root0) rfl
  · intro v hv
    cases v with
    | center => exact absurd rfl hv
    | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bRoot idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bLeaf idx _ => exact absurd idx.isLt (Nat.not_lt_zero _)
    | aL2Leaf i k => exact (no_aL2_false i k).elim
    | aRoot i =>
        intro heq
        have hv_val := congrArg Fin.val heq
        dsimp [φ] at hv_val
        have hpos := l1Tape_pos m N (i.val + 1) (by omega) (by omega) (by have := i.isLt; omega)
        omega
    | aL2Star i j =>
        intro heq
        have hv_val := congrArg Fin.val heq
        dsimp [φ] at hv_val
        have hpos := s2Tape_pos m N Q ((getSlots i)[j.val]'(hj_in_slots i j)) (hslot_bounds i j).2 hn_lb
        omega
    | aL3Leaf i j k =>
        dsimp [φ]
        exact ((getKids_spec i j).2.2 _ (List.getElem_mem _)).2.2.2.1
  · intro v hv
    cases v with
    | center => exact absurd rfl hv
    | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bRoot idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bLeaf idx _ => exact absurd idx.isLt (Nat.not_lt_zero _)
    | aL2Leaf i k => exact (no_aL2_false i k).elim
    | aRoot i =>
        dsimp [φ, H3Vertex.parent]
        have hi1 : 1 ≤ i.val + 1 := by omega
        have hi2 : i.val + 1 ≤ 2 * m + 1 := by have := i.isLt; omega
        have hlt := l1Tape_lt_succ m N (i.val + 1) (by omega) (by omega)
        let x : Fin (N + 1) := ⟨l1Tape N (i.val + 1), hlt⟩
        have hx_out : x.val < st.L ∨ st.R < x.val := by
          rcases l1Tape_out_of_s1Bag m N (i.val + 1) (by omega) hi1 hi2 with h1 | h2
          · left; dsimp [x]; rw [hL_s2]; omega
          · right; dsimp [x]; rw [hR_s2]; omega
        rw [hparG x hx_out, S.hl1_par (i.val + 1) hi1 hi2 hlt, hrtG]
    | aL2Star i j =>
        dsimp [φ, H3Vertex.parent]
        apply Fin.ext
        obtain ⟨hs1, hs2, hrest⟩ := (getSlots_spec i).2.2 j.val (hj_in_slots i j)
        have hjb : j.val < (B[i.val]'(hlenA ▸ i.isLt)).length := by rw [← hstars_eq i]; exact j.isLt
        have hlt := s2Tape_lt_succ m N Q ((getSlots i)[j.val]'(hj_in_slots i j)) (hslot_bounds i j).2 hn_lb
        have hpar_s1 := (hrest (hslot_lt_ds i j) hjb hlt).2
        let x : Fin (N + 1) := ⟨s2Tape m N ((getSlots i)[j.val]'(hj_in_slots i j)), hlt⟩
        have hx_out : x.val < st.L ∨ st.R < x.val := by
          rcases s2Tape_out_of_leafPool m N Q ((getSlots i)[j.val]'(hj_in_slots i j))
              (hslot_bounds i j).2 hn_lb with h1 | h2
          · left; dsimp [x]; rw [hL_s2]; exact h1
          · right; dsimp [x]; rw [hR_s2]; exact h2
        change (G.par x).val = l1Tape N (i.val + 1)
        rw [hparG x hx_out]
        exact hpar_s1
    | aL3Leaf i j k =>
        have hs1 := (hslot_bounds i j).1
        have hkp := ((getKids_spec i j).2.2 (φ (.aL3Leaf i j k))
          (by dsimp [φ]; exact List.getElem_mem _)).2.2.2.2
        have hidx : 0 + 1 + ((getSlots i)[j.val]'(hj_in_slots i j) - 1) =
            (getSlots i)[j.val]'(hj_in_slots i j) := by omega
        rw [hidx] at hkp
        apply Fin.ext
        exact hkp
  · intro u v hu hv hpeq hφeq
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bRoot idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | bLeaf idx _ => exact absurd idx.isLt (Nat.not_lt_zero _)
    | aL2Leaf i k => exact (no_aL2_false i k).elim
    | aRoot i1 =>
        cases v with
        | center => exact absurd rfl hv
        | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
        | bRoot idx => exact absurd idx.isLt (Nat.not_lt_zero _)
        | bLeaf idx _ => exact absurd idx.isLt (Nat.not_lt_zero _)
        | aL2Leaf i k => exact (no_aL2_false i k).elim
        | aL2Star _ _ => simp [H3Vertex.parent] at hpeq
        | aL3Leaf _ _ _ => simp [H3Vertex.parent] at hpeq
        | aRoot i2 =>
            have hval := congrArg Fin.val hφeq
            dsimp [φ] at hval
            have hinj := l1Tape_inj m N (i1.val + 1) (i2.val + 1) (by omega)
              ⟨by omega, by have := i1.isLt; omega⟩
              ⟨by omega, by have := i2.isLt; omega⟩ hval
            exact congrArg H3Vertex.aRoot (Fin.ext (by omega))
    | aL2Star i1 j1 =>
        cases v with
        | center => exact absurd rfl hv
        | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
        | bRoot idx => exact absurd idx.isLt (Nat.not_lt_zero _)
        | bLeaf idx _ => exact absurd idx.isLt (Nat.not_lt_zero _)
        | aL2Leaf i k => exact (no_aL2_false i k).elim
        | aRoot _ => simp [H3Vertex.parent] at hpeq
        | aL3Leaf _ _ _ => simp [H3Vertex.parent] at hpeq
        | aL2Star i2 j2 =>
            simp only [H3Vertex.parent, H3Vertex.aRoot.injEq] at hpeq
            subst hpeq
            have hval := congrArg Fin.val hφeq
            dsimp [φ] at hval
            have hj1 := hj_in_slots i1 j1
            have hj2 := hj_in_slots i1 j2
            have hb_1 := hslot_bounds i1 j1
            have hb_2 := hslot_bounds i1 j2
            have hslot_eq := s2Tape_inj m N Q ((getSlots i1)[j1.val]'hj1)
              ((getSlots i1)[j2.val]'hj2) hb_1 hb_2 hn_lb hval
            have hj_eq := nodup_getElem_inj (getSlots_spec i1).2.1 j1.val j2.val hj1 hj2 hslot_eq
            exact congrArg (H3Vertex.aL2Star i1) (Fin.ext hj_eq)
    | aL3Leaf i1 j1 k1 =>
        cases v with
        | center => exact absurd rfl hv
        | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
        | bRoot idx => exact absurd idx.isLt (Nat.not_lt_zero _)
        | bLeaf idx _ => exact absurd idx.isLt (Nat.not_lt_zero _)
        | aL2Leaf i k => exact (no_aL2_false i k).elim
        | aRoot _ => simp [H3Vertex.parent] at hpeq
        | aL2Star _ _ => simp [H3Vertex.parent] at hpeq
        | aL3Leaf i2 j2 k2 =>
            simp only [H3Vertex.parent, H3Vertex.aL2Star.injEq] at hpeq
            rcases hpeq with ⟨rfl, hjeq⟩
            have hj_eq : j1 = j2 := eq_of_heq hjeq
            subst hj_eq
            dsimp [φ] at hφeq
            have hk_eq := nodup_getElem_inj (getKids_spec i1 j1).2.1 k1.val k2.val _ _ hφeq
            exact congrArg (H3Vertex.aL3Leaf i1 j1) (Fin.ext hk_eq)

/-! ## 6. Algebraic Simultaneous Step-Pumping on `gadgetWord` -/

def pumpGStep : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | (v, extra) :: rest, 0, δ => (v, extra + δ) :: rest
  | step :: rest, st + 1, δ => step :: pumpGStep rest st δ

theorem validGStepsAux_pump : (a u : Nat) → (steps : List (Nat × Nat)) → (st δ : Nat) →
    validGStepsAux a u steps = true → validGStepsAux a u (pumpGStep steps st δ) = true
  | _, _, [], _, _, h => by simp [validGStepsAux] at h
  | a, u, [(v, extra)], 0, δ, h => by
      simp only [validGStepsAux, pumpGStep, decide_eq_true_eq] at h ⊢
      dsimp [stepDep] at h ⊢
      rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, by omega⟩
  | _, _, [_], _ + 1, _, h => by simpa [pumpGStep] using h
  | a, u, (v, extra) :: next :: rest, 0, δ, h => by
      simp only [validGStepsAux, pumpGStep, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      dsimp [stepDep] at h ⊢
      rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hr⟩
      exact ⟨⟨h1, h2, h3, h4, h5, h6, by omega⟩, hr⟩
  | a, u, (v, extra) :: next :: rest, st + 1, δ, h => by
      simp only [validGStepsAux, Bool.and_eq_true] at h
      have ih := validGStepsAux_pump u v (next :: rest) st δ h.2
      dsimp only [pumpGStep]
      cases hne : pumpGStep (next :: rest) st δ with
      | nil =>
          rcases next with ⟨vn, en⟩
          cases st <;> simp [pumpGStep] at hne
      | cons hd tl =>
          simp only [validGStepsAux, Bool.and_eq_true]
          rw [← hne]
          exact ⟨h.1, ih⟩

theorem validGSteps_pump {steps : List (Nat × Nat)} (st δ : Nat)
    (hv : validGSteps steps = true) : validGSteps (pumpGStep steps st δ) = true :=
  validGStepsAux_pump 0 1 steps st δ hv

/-- Step range lookup: returns `some (u_st, q0, q1, p0, p1)` for step `st`. -/
def gStepRange : Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat →
    Option (Nat × Nat × Nat × Nat × Nat)
  | _, _, _, _, [], _ => none
  | a, u, qAcc, pAcc, (v, extra) :: _, 0 =>
      some (u, qAcc, qAcc + stepQr a v extra, pAcc, pAcc + stepPl a v extra)
  | a, u, qAcc, pAcc, (v, extra) :: rest, st + 1 =>
      gStepRange u v (qAcc + stepQr a v extra) (pAcc + stepPl a v extra) rest st

private theorem replicate_add_local {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem take_exact_prefix {α : Type} : (pre rest : List α) →
    (pre ++ rest).take pre.length = pre
  | [], _ => rfl
  | x :: xs, rest => congrArg (x :: ·) (take_exact_prefix xs rest)

private theorem drop_exact_prefix {α : Type} : (pre rest : List α) →
    (pre ++ rest).drop pre.length = rest
  | [], _ => rfl
  | _ :: xs, rest => drop_exact_prefix xs rest

private theorem take_of_length_eq {α : Type} (pre rest : List α) (k : Nat) (hk : k = pre.length) :
    (pre ++ rest).take k = pre := by
  subst hk; exact take_exact_prefix pre rest

private theorem drop_of_length_eq {α : Type} (pre rest : List α) (k : Nat) (hk : k = pre.length) :
    (pre ++ rest).drop k = rest := by
  subst hk; exact drop_exact_prefix pre rest

private theorem take_add_split {α : Type} : (a b : Nat) → (l : List α) →
    l.take (a + b) = l.take a ++ (l.drop a).take b
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | a + 1, b, x :: xs => by
      rw [Nat.succ_add]
      exact congrArg (x :: ·) (take_add_split a b xs)

private theorem take_succ_getElem_local {α : Type} : (l : List α) → (m : Nat) → (hm : m < l.length) →
    l.take (m + 1) = l.take m ++ [l[m]'hm]
  | [], _, hm => by simp at hm
  | x :: _, 0, _ => rfl
  | x :: xs, m + 1, hm => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (take_succ_getElem_local xs m (Nat.lt_of_succ_lt_succ hm))

private theorem drop_eq_getElem_cons_local {α : Type} : (l : List α) → (m : Nat) → (hm : m < l.length) →
    l.drop m = (l[m]'hm) :: l.drop (m + 1)
  | [], _, hm => by simp at hm
  | _ :: _, 0, _ => rfl
  | _ :: xs, m + 1, hm =>
      drop_eq_getElem_cons_local xs m (Nat.lt_of_succ_lt_succ hm)

private theorem drop_take_sub_local {α : Type} : (pos k : Nat) → (L : List α) →
    (L.drop pos).take k = (L.take (pos + k)).drop pos
  | 0, k, L => by simp
  | _ + 1, _, [] => by simp
  | p + 1, k, _ :: xs => by
      have h : p + 1 + k = (p + k) + 1 := by omega
      rw [h]; simpa using drop_take_sub_local p k xs

private theorem take_take_le_local {α : Type} : (a b : Nat) → (L : List α) → a ≤ b →
    (L.take b).take a = L.take a
  | 0, _, _, _ => by simp
  | _ + 1, 0, _, h => by omega
  | _ + 1, _ + 1, [], _ => rfl
  | a + 1, b + 1, x :: xs, h =>
      congrArg (x :: ·) (take_take_le_local a b xs (by omega))

private theorem gStepRange_qAcc_le :
    (rest : List (Nat × Nat)) → (a u qAcc pAcc st u_st q0 q1 p0 p1 : Nat) →
    gStepRange a u qAcc pAcc rest st = some (u_st, q0, q1, p0, p1) → qAcc ≤ q0 ∧ pAcc ≤ p0
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp [gStepRange] at h
  | (_ :: _), _, _, _, _, 0, _, _, _, _, _, h => by
      simp only [gStepRange, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, _, rfl, _⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | (v, extra) :: rs, a, u, qAcc, pAcc, st + 1, u_st, q0, q1, p0, p1, h => by
      dsimp [gStepRange] at h
      have ⟨h1, h2⟩ := gStepRange_qAcc_le rs u v (qAcc + stepQr a v extra) (pAcc + stepPl a v extra)
        st u_st q0 q1 p0 p1 h
      exact ⟨by omega, by omega⟩

private theorem qrOwners_pump_split :
    (a u qAcc pAcc : Nat) → (steps : List (Nat × Nat)) →
    (st δ u_st q0 q1 p0 p1 qm : Nat) →
    gStepRange a u qAcc pAcc steps st = some (u_st, q0, q1, p0, p1) →
    q0 ≤ qAcc + qm → qAcc + qm ≤ q1 →
    qrOwners a u (pumpGStep steps st δ) =
      (qrOwners a u steps).take qm ++ List.replicate δ u_st ++ (qrOwners a u steps).drop qm
  | _, _, _, _, [], _, _, _, _, _, _, _, _, h, _, _ => by simp [gStepRange] at h
  | a, u, qAcc, pAcc, (v, extra) :: rest, 0, δ, u_st, q0, q1, p0, p1, qm, h, hlo, hhi => by
      simp only [gStepRange, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hqm_le : qm ≤ stepQr a v extra := by omega
      have hqr_add : stepQr a v (extra + δ) = qm + δ + (stepQr a v extra - qm) := by
        unfold stepQr at hqm_le ⊢
        by_cases hg : gHigher a v = true <;> simp [hg] at hqm_le ⊢ <;> omega
      have hqr_orig : stepQr a v extra = qm + (stepQr a v extra - qm) := by omega
      dsimp [pumpGStep, qrOwners]
      rw [hqr_add, replicate_add_local, replicate_add_local]
      have hpre : List.replicate (stepQr a v extra) u ++ qrOwners u v rest =
          List.replicate qm u ++ (List.replicate (stepQr a v extra - qm) u ++ qrOwners u v rest) := by
        conv => lhs; rw [hqr_orig, replicate_add_local, List.append_assoc]
      have htk := take_of_length_eq (List.replicate qm u)
        (List.replicate (stepQr a v extra - qm) u ++ qrOwners u v rest) qm List.length_replicate.symm
      have hdr := drop_of_length_eq (List.replicate qm u)
        (List.replicate (stepQr a v extra - qm) u ++ qrOwners u v rest) qm List.length_replicate.symm
      rw [hpre, htk, hdr]
      simp only [List.append_assoc]
  | a, u, qAcc, pAcc, (v, extra) :: rest, st + 1, δ, u_st, q0, q1, p0, p1, qm, h, hlo, hhi => by
      dsimp [gStepRange] at h
      have hge_step : qAcc + stepQr a v extra ≤ q0 := (gStepRange_qAcc_le rest _ _ _ _ _ _ _ _ _ _ h).1
      let qm' := qm - stepQr a v extra
      have ih := qrOwners_pump_split u v (qAcc + stepQr a v extra) (pAcc + stepPl a v extra)
        rest st δ u_st q0 q1 p0 p1 qm' h (by dsimp [qm']; omega) (by dsimp [qm']; omega)
      dsimp [pumpGStep, qrOwners]
      rw [ih]
      have hqm_split : qm = (List.replicate (stepQr a v extra) u).length + qm' := by
        simp [qm']; omega
      rw [hqm_split, List.take_append, List.drop_append]
      simp [List.append_assoc]

private theorem plOwners_pump_split :
    (a u qAcc pAcc : Nat) → (steps : List (Nat × Nat)) →
    (st δ u_st q0 q1 p0 p1 pm : Nat) →
    gStepRange a u qAcc pAcc steps st = some (u_st, q0, q1, p0, p1) →
    p0 ≤ pAcc + pm → pAcc + pm ≤ p1 →
    plOwners a u (pumpGStep steps st δ) =
      (plOwners a u steps).take pm ++ List.replicate δ u_st ++ (plOwners a u steps).drop pm
  | _, _, _, _, [], _, _, _, _, _, _, _, _, h, _, _ => by simp [gStepRange] at h
  | a, u, qAcc, pAcc, (v, extra) :: rest, 0, δ, u_st, q0, q1, p0, p1, pm, h, hlo, hhi => by
      simp only [gStepRange, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hpm_le : pm ≤ stepPl a v extra := by omega
      have hpl_add : stepPl a v (extra + δ) = pm + δ + (stepPl a v extra - pm) := by
        unfold stepPl at hpm_le ⊢
        by_cases hg : gHigher a v = true <;> simp [hg] at hpm_le ⊢ <;> omega
      have hpl_orig : stepPl a v extra = pm + (stepPl a v extra - pm) := by omega
      dsimp [pumpGStep, plOwners]
      rw [hpl_add, replicate_add_local, replicate_add_local]
      have hpre : List.replicate (stepPl a v extra) u ++ plOwners u v rest =
          List.replicate pm u ++ (List.replicate (stepPl a v extra - pm) u ++ plOwners u v rest) := by
        conv => lhs; rw [hpl_orig, replicate_add_local, List.append_assoc]
      have htk := take_of_length_eq (List.replicate pm u)
        (List.replicate (stepPl a v extra - pm) u ++ plOwners u v rest) pm List.length_replicate.symm
      have hdr := drop_of_length_eq (List.replicate pm u)
        (List.replicate (stepPl a v extra - pm) u ++ plOwners u v rest) pm List.length_replicate.symm
      rw [hpre, htk, hdr]
      simp only [List.append_assoc]
  | a, u, qAcc, pAcc, (v, extra) :: rest, st + 1, δ, u_st, q0, q1, p0, p1, pm, h, hlo, hhi => by
      dsimp [gStepRange] at h
      have hge_step : pAcc + stepPl a v extra ≤ p0 := (gStepRange_qAcc_le rest _ _ _ _ _ _ _ _ _ _ h).2
      let pm' := pm - stepPl a v extra
      have ih := plOwners_pump_split u v (qAcc + stepQr a v extra) (pAcc + stepPl a v extra)
        rest st δ u_st q0 q1 p0 p1 pm' h (by dsimp [pm']; omega) (by dsimp [pm']; omega)
      dsimp [pumpGStep, plOwners]
      rw [ih]
      have hpm_split : pm = (List.replicate (stepPl a v extra) u).length + pm' := by
        simp [pm']; omega
      rw [hpm_split, List.take_append, List.drop_append]
      simp [List.append_assoc]

private theorem interleave_take_drop {α : Type} (qr pl : List α) (hlen : qr.length = pl.length)
    (pos0 : Nat) (hpos0 : pos0 ≤ 2 * qr.length) (δ : Nat) (u : α) :
    interleave (qr.take ((pos0 + 1) / 2) ++ List.replicate δ u ++ qr.drop ((pos0 + 1) / 2))
               (pl.take (pos0 / 2) ++ List.replicate δ u ++ pl.drop (pos0 / 2)) =
      (interleave qr pl).take pos0 ++ List.replicate (2 * δ) u ++ (interleave qr pl).drop pos0 := by
  by_cases he : pos0 % 2 = 0
  · let m := pos0 / 2
    have hm_le : m ≤ qr.length := by dsimp [m]; omega
    have hq_div : (pos0 + 1) / 2 = m := by dsimp [m]; omega
    have hp_div : pos0 / 2 = m := rfl
    rw [hq_div, hp_div]
    have htl : (qr.take m).length = (pl.take m).length := by simp [hlen]
    rw [List.append_assoc (qr.take m), List.append_assoc (pl.take m),
        interleave_append_eq _ _ _ _ htl,
        interleave_append_eq _ _ _ _ rfl,
        interleave_replicate_same]
    have horig : interleave qr pl =
        interleave (qr.take m) (pl.take m) ++ interleave (qr.drop m) (pl.drop m) := by
      conv => lhs; rw [← List.take_append_drop m qr, ← List.take_append_drop m pl]
      exact interleave_append_eq _ _ _ _ htl
    have hpre_len : pos0 = (interleave (qr.take m) (pl.take m)).length := by
      rw [interleave_length _ _ htl]; simp; omega
    have htk := take_of_length_eq (interleave (qr.take m) (pl.take m))
      (interleave (qr.drop m) (pl.drop m)) pos0 hpre_len
    have hdr := drop_of_length_eq (interleave (qr.take m) (pl.take m))
      (interleave (qr.drop m) (pl.drop m)) pos0 hpre_len
    rw [horig, htk, hdr]
    simp only [List.append_assoc]
  · let m := pos0 / 2
    have hm_lt : m < qr.length := by dsimp [m]; omega
    have hq_div : (pos0 + 1) / 2 = m + 1 := by dsimp [m]; omega
    have hp_div : pos0 / 2 = m := rfl
    rw [hq_div, hp_div]
    have htake_succ : qr.take (m + 1) = qr.take m ++ [qr[m]'hm_lt] :=
      take_succ_getElem_local qr m hm_lt
    have hdrop_m : qr.drop m = (qr[m]'hm_lt) :: qr.drop (m + 1) :=
      drop_eq_getElem_cons_local qr m hm_lt
    have htl : (qr.take m).length = (pl.take m).length := by simp [hlen]
    rw [htake_succ]
    have h1 : (qr.take m ++ [qr[m]'hm_lt]) ++ List.replicate δ u ++ qr.drop (m + 1) =
        qr.take m ++ ((qr[m]'hm_lt) :: (List.replicate δ u ++ qr.drop (m + 1))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h2 : pl.take m ++ List.replicate δ u ++ pl.drop m =
        pl.take m ++ (List.replicate δ u ++ pl.drop m) := by simp only [List.append_assoc]
    rw [h1, h2, interleave_append_eq _ _ _ _ htl]
    have hswap1 := interleave_cons_swap (qr[m]'hm_lt)
      (List.replicate δ u ++ qr.drop (m + 1)) (List.replicate δ u ++ pl.drop m)
      (by simp [hlen]; omega)
    have hmid : interleave ((qr[m]'hm_lt) :: (List.replicate δ u ++ qr.drop (m + 1)))
                           (List.replicate δ u ++ pl.drop m) =
        [qr[m]'hm_lt] ++ List.replicate (2 * δ) u ++ interleave (pl.drop m) (qr.drop (m + 1)) := by
      rw [hswap1, interleave_append_eq _ _ _ _ rfl, interleave_replicate_same]; rfl
    rw [hmid]
    have hswap0 := interleave_cons_swap (qr[m]'hm_lt) (qr.drop (m + 1)) (pl.drop m)
      (by simp [hlen]; omega)
    have horig : interleave qr pl =
        (interleave (qr.take m) (pl.take m) ++ [qr[m]'hm_lt]) ++
          interleave (pl.drop m) (qr.drop (m + 1)) := by
      conv => lhs; rw [← List.take_append_drop m qr, ← List.take_append_drop m pl]
      rw [interleave_append_eq _ _ _ _ htl, hdrop_m, hswap0]
      simp only [List.append_assoc, List.singleton_append]
    have hpre_len : pos0 = (interleave (qr.take m) (pl.take m) ++ [qr[m]'hm_lt]).length := by
      simp [interleave_length _ _ htl]; omega
    have htk := take_of_length_eq (interleave (qr.take m) (pl.take m) ++ [qr[m]'hm_lt])
      (interleave (pl.drop m) (qr.drop (m + 1))) pos0 hpre_len
    have hdr := drop_of_length_eq (interleave (qr.take m) (pl.take m) ++ [qr[m]'hm_lt])
      (interleave (pl.drop m) (qr.drop (m + 1))) pos0 hpre_len
    rw [horig, htk, hdr]
    simp only [List.append_assoc]

/-- **Single-Step Run-Shifted `gadgetWord` Pumping Theorem** -/
theorem gadgetWord_pump_at {steps : List (Nat × Nat)}
    (hv : validGSteps steps = true)
    (st δ u q0 q1 p0 p1 pos pos0 : Nat)
    (hrng : gStepRange 0 1 0 0 steps st = some (u, q0, q1, p0, p1))
    (hq : q0 ≤ (pos0 + 1) / 2 ∧ (pos0 + 1) / 2 ≤ q1)
    (hp : p0 ≤ pos0 / 2 ∧ pos0 / 2 ≤ p1)
    (hpos_le : pos ≤ pos0)
    (hpos0_ub : pos0 ≤ (gadgetWord steps).length)
    (hrun : ((gadgetWord steps).drop pos).take (pos0 - pos) = List.replicate (pos0 - pos) u) :
    gadgetWord (pumpGStep steps st δ) =
      (gadgetWord steps).take pos ++ List.replicate (2 * δ) u ++ (gadgetWord steps).drop pos := by
  obtain ⟨hpl_qr, hgw_len, _⟩ := gadgetWord_props hv
  have hqr_eq := qrOwners_pump_split 0 1 0 0 steps st δ u q0 q1 p0 p1 ((pos0 + 1) / 2)
    hrng (by omega) (by omega)
  have hpl_eq := plOwners_pump_split 0 1 0 0 steps st δ u q0 q1 p0 p1 (pos0 / 2)
    hrng (by omega) (by omega)
  have hw0 : gadgetWord (pumpGStep steps st δ) =
      (gadgetWord steps).take pos0 ++ List.replicate (2 * δ) u ++ (gadgetWord steps).drop pos0 := by
    unfold gadgetWord
    rw [hqr_eq, hpl_eq]
    exact interleave_take_drop (qrOwners 0 1 steps) (plOwners 0 1 steps) hpl_qr.symm
      pos0 (by rw [← hgw_len]; exact hpos0_ub) δ u
  rw [hw0]
  let w := gadgetWord steps
  have hw_len : pos0 ≤ w.length := hpos0_ub
  have hsplit_take : w.take pos0 = w.take pos ++ List.replicate (pos0 - pos) u := by
    have hpos0_eq : pos0 = pos + (pos0 - pos) := by omega
    conv => lhs; rw [hpos0_eq, take_add_split pos (pos0 - pos) w]
    dsimp only [w]
    rw [hrun]
  have hsplit_drop : w.drop pos = List.replicate (pos0 - pos) u ++ w.drop pos0 := by
    have h := List.take_append_drop (pos0 - pos) (w.drop pos)
    rw [hrun, List.drop_drop, show pos + (pos0 - pos) = pos0 by omega] at h
    exact h.symm
  have hcomm : List.replicate (pos0 - pos) u ++ List.replicate (2 * δ) u =
      List.replicate (2 * δ) u ++ List.replicate (pos0 - pos) u := by
    rw [← replicate_add_local, ← replicate_add_local, Nat.add_comm]
  change w.take pos0 ++ List.replicate (2 * δ) u ++ w.drop pos0 =
    w.take pos ++ List.replicate (2 * δ) u ++ w.drop pos
  rw [hsplit_take, hsplit_drop]
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.replicate (pos0 - pos) u), hcomm, List.append_assoc]

theorem gStepRange_pump_ge :
    (a u qAcc pAcc : Nat) → (steps : List (Nat × Nat)) →
    (st st_later δ u_st q0 q1 p0 p1 : Nat) →
    st ≤ st_later →
    gStepRange a u qAcc pAcc steps st = some (u_st, q0, q1, p0, p1) →
    ∃ q1' p1', q1 ≤ q1' ∧ p1 ≤ p1' ∧
      gStepRange a u qAcc pAcc (pumpGStep steps st_later δ) st = some (u_st, q0, q1', p0, p1')
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, h => by simp [gStepRange] at h
  | a, u, qAcc, pAcc, (v, extra) :: _, 0, 0, δ, u_st, q0, q1, p0, p1, _, h => by
      simp only [gStepRange, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨qAcc + stepQr a v (extra + δ), pAcc + stepPl a v (extra + δ),
        by unfold stepQr; split <;> omega,
        by unfold stepPl; split <;> omega, rfl⟩
  | a, u, qAcc, pAcc, (v, extra) :: _, 0, _ + 1, _, u_st, q0, q1, p0, p1, _, h => by
      simp only [gStepRange, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨qAcc + stepQr a v extra, pAcc + stepPl a v extra, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | _, _, _, _, _ :: _, _ + 1, 0, _, _, _, _, _, _, hle, _ => by omega
  | a, u, qAcc, pAcc, (v, extra) :: rest, st + 1, st_later + 1, δ, u_st, q0, q1, p0, p1, hle, h =>
      gStepRange_pump_ge u v (qAcc + stepQr a v extra) (pAcc + stepPl a v extra)
        rest st st_later δ u_st q0 q1 p0 p1 (by omega) h

theorem run_preserved_of_insert_ge {α : Type} (w : List α) (pos pos0 pos_j c : Nat) (u u_j : α)
    (hpos : pos ≤ pos0) (hpos0 : pos0 ≤ w.length)
    (hge : pos ≤ pos_j) (huj : pos_j < pos0 → u_j = u)
    (hrun : (w.drop pos).take (pos0 - pos) = List.replicate (pos0 - pos) u) :
    let w' := w.take pos_j ++ List.replicate c u_j ++ w.drop pos_j
    pos0 ≤ w'.length ∧ (w'.drop pos).take (pos0 - pos) = List.replicate (pos0 - pos) u := by
  intro w'
  have hlen' : pos0 ≤ w'.length := by
    dsimp [w']; simp [List.length_append, List.length_take, List.length_drop]; omega
  refine ⟨hlen', ?_⟩
  by_cases hlt : pos_j < pos0
  · have heq_u : u_j = u := huj hlt
    let d1 := pos_j - pos
    let d2 := pos0 - pos_j
    have hd_sum : pos0 - pos = d1 + d2 := by dsimp [d1, d2]; omega
    have hw_drop_pos : w.drop pos =
        List.replicate d1 u ++ (List.replicate d2 u ++ w.drop pos0) := by
      have h := List.take_append_drop (pos0 - pos) (w.drop pos)
      rw [hrun, List.drop_drop, show pos + (pos0 - pos) = pos0 by omega, hd_sum,
          replicate_add_local] at h
      simp only [List.append_assoc] at h
      exact h.symm
    have hw_grp : w = (w.take pos ++ List.replicate d1 u) ++ (List.replicate d2 u ++ w.drop pos0) := by
      conv => lhs; rw [← List.take_append_drop pos w, hw_drop_pos]
      simp only [List.append_assoc]
    have hpre_len : pos_j = (w.take pos ++ List.replicate d1 u).length := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_replicate]
      dsimp [d1]; omega
    have hw'_eq : w' = w.take pos ++
        (List.replicate d1 u ++ List.replicate c u ++ List.replicate d2 u ++ w.drop pos0) := by
      have htk_w : w.take pos_j = w.take pos ++ List.replicate d1 u := by
        conv => lhs; rw [hw_grp]
        exact take_of_length_eq (w.take pos ++ List.replicate d1 u)
          (List.replicate d2 u ++ w.drop pos0) pos_j hpre_len
      have hdr_w : w.drop pos_j = List.replicate d2 u ++ w.drop pos0 := by
        conv => lhs; rw [hw_grp]
        exact drop_of_length_eq (w.take pos ++ List.replicate d1 u)
          (List.replicate d2 u ++ w.drop pos0) pos_j hpre_len
      dsimp [w']
      rw [heq_u, htk_w, hdr_w]
      simp only [List.append_assoc]
    have htp_len : pos = (w.take pos).length := (List.length_take_of_le (by omega)).symm
    rw [hw'_eq, drop_of_length_eq (w.take pos) _ pos htp_len]
    have hrep_merge : List.replicate d1 u ++ List.replicate c u ++ List.replicate d2 u =
        List.replicate (pos0 - pos) u ++ List.replicate c u := by
      rw [← replicate_add_local, ← replicate_add_local, ← replicate_add_local]
      congr 1; dsimp [d1, d2]; omega
    rw [hrep_merge, List.append_assoc (List.replicate (pos0 - pos) u)]
    exact take_of_length_eq (List.replicate (pos0 - pos) u)
      (List.replicate c u ++ w.drop pos0) (pos0 - pos) List.length_replicate.symm
  · have hge0 : pos0 ≤ pos_j := by omega
    have hw'_pre : w'.take pos0 = w.take pos0 := by
      dsimp [w']
      rw [List.append_assoc, List.take_append_of_le_length]
      · exact take_take_le_local pos0 pos_j w hge0
      · rw [List.length_take]; omega
    have h1 := drop_take_sub_local pos (pos0 - pos) w'
    have h2 := drop_take_sub_local pos (pos0 - pos) w
    have hadd : pos + (pos0 - pos) = pos0 := by omega
    rw [hadd] at h1 h2
    rw [h1, hw'_pre, ← h2, hrun]

/-! ### Multi-Operation Right-to-Left Simultaneous Stage-1 + Stage-2 Pumping (`PumpOp`) -/

/-- One certified pumping site `(st, pos, pos0, u, par)` on a base 4-parent gadget + Stage-2 word. -/
structure PumpSite where
  st : Nat
  pos : Nat
  pos0 : Nat
  u : Nat
  par : StarParity
deriving DecidableEq, Repr

/-- Boolean certificate that a single `PumpSite` is valid on `(steps₀, gw₀)`. -/
def validPumpSite (steps₀ : List (Nat × Nat)) (gw₀ : List Nat) (op : PumpSite) : Bool :=
  match gStepRange 0 1 0 0 steps₀ op.st with
  | none => false
  | some (u_st, q0, q1, p0, p1) =>
      decide (u_st = op.u ∧
        q0 ≤ (op.pos0 + 1) / 2 ∧ (op.pos0 + 1) / 2 ≤ q1 ∧
        p0 ≤ op.pos0 / 2 ∧ op.pos0 / 2 ≤ p1 ∧
        op.pos ≤ op.pos0 ∧ op.pos0 ≤ gw₀.length ∧
        (gw₀.drop op.pos).take (op.pos0 - op.pos) = List.replicate (op.pos0 - op.pos) op.u)

/-- Boolean certificate that a list of `PumpSite`s is ordered for right-to-left simultaneous pumping. -/
def validPumpSites (steps₀ : List (Nat × Nat)) (gw₀ : List Nat) : List PumpSite → Bool
  | [] => true
  | op :: rest =>
      validPumpSite steps₀ gw₀ op &&
      rest.all (fun nxt =>
        decide (op.st ≤ nxt.st ∧ op.pos ≤ nxt.pos ∧ (nxt.pos < op.pos0 → nxt.u = op.u))) &&
      validPumpSites steps₀ gw₀ rest

/-- Apply right-to-left `(site, δ)` pairs to `steps`. -/
def applyPumpSteps (steps₀ : List (Nat × Nat)) : List (PumpSite × Nat) → List (Nat × Nat)
  | [] => steps₀
  | (op, δ) :: rest => pumpGStep (applyPumpSteps steps₀ rest) op.st δ

/-- Apply right-to-left `(site, δ)` pairs to companion Stage-2 parity word `cw`. -/
def applyPumpCW (cw₀ : List StarParity) : List (PumpSite × Nat) → List StarParity
  | [] => cw₀
  | (op, δ) :: rest =>
      let cw := applyPumpCW cw₀ rest
      cw.take op.pos ++ List.replicate (2 * δ) op.par ++ cw.drop op.pos

/-- Extra `(o/e)` count contributed by `List (PumpSite × Nat)` for owner `p` and parity `q`. -/
def pumpedExtraCount (p : Nat) (q : StarParity) : List (PumpSite × Nat) → Nat
  | [] => 0
  | (op, δ) :: rest =>
      (if op.u = p ∧ op.par = q then 2 * δ else 0) + pumpedExtraCount p q rest

private theorem gStepRange_applyPumpSteps_ge (steps₀ : List (Nat × Nat)) :
    (ops : List (PumpSite × Nat)) → (st u_st q0 q1 p0 p1 : Nat) →
    (∀ x ∈ ops, st ≤ x.1.st) →
    gStepRange 0 1 0 0 steps₀ st = some (u_st, q0, q1, p0, p1) →
    ∃ q1' p1', q1 ≤ q1' ∧ p1 ≤ p1' ∧
      gStepRange 0 1 0 0 (applyPumpSteps steps₀ ops) st = some (u_st, q0, q1', p0, p1')
  | [], _, _, q0, q1, p0, p1, _, h => ⟨q1, p1, Nat.le_refl _, Nat.le_refl _, h⟩
  | (op, δ) :: rest, st, u_st, q0, q1, p0, p1, hall, h => by
      obtain ⟨q1_r, p1_r, hq_r, hp_r, hr_r⟩ := gStepRange_applyPumpSteps_ge steps₀ rest
        st u_st q0 q1 p0 p1 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) h
      have hle : st ≤ op.st := hall (op, δ) List.mem_cons_self
      obtain ⟨q1', p1', hq', hp', hr'⟩ := gStepRange_pump_ge 0 1 0 0 (applyPumpSteps steps₀ rest)
        st op.st δ u_st q0 q1_r p0 p1_r hle hr_r
      exact ⟨q1', p1', Nat.le_trans hq_r hq', Nat.le_trans hp_r hp', hr'⟩

private theorem demandOf_insert_pair (p u c pos : Nat) (par : StarParity)
    (gw : List Nat) (cw : List StarParity) (hlen : gw.length = cw.length) (_hpos : pos ≤ gw.length) :
    countPar .o (demandOf p (gw.take pos ++ List.replicate c u ++ gw.drop pos)
                            (cw.take pos ++ List.replicate c par ++ cw.drop pos)) =
      countPar .o (demandOf p gw cw) + (if u = p ∧ par = .o then c else 0) ∧
    countPar .e (demandOf p (gw.take pos ++ List.replicate c u ++ gw.drop pos)
                            (cw.take pos ++ List.replicate c par ++ cw.drop pos)) =
      countPar .e (demandOf p gw cw) + (if u = p ∧ par = .e then c else 0) := by
  have htl : (gw.take pos).length = (cw.take pos).length := by simp [hlen]
  have hrl : (List.replicate c u).length = (List.replicate c par).length := by simp
  have horig : demandOf p gw cw =
      demandOf p (gw.take pos) (cw.take pos) ++ demandOf p (gw.drop pos) (cw.drop pos) := by
    conv => lhs; rw [← List.take_append_drop pos gw, ← List.take_append_drop pos cw]
    exact demandOf_append p _ _ _ _ htl
  rw [List.append_assoc (gw.take pos), List.append_assoc (cw.take pos),
      demandOf_append p _ _ _ _ htl, demandOf_append p _ _ _ _ hrl,
      demandOf_replicate]
  by_cases hup : u = p
  · subst hup
    cases par <;> simp [horig, countPar_append, countPar_replicate] <;> omega
  · simp [hup, horig, countPar_append]

private theorem fst_mem_of_mem_zip {α β : Type} : {xs : List α} → {ys : List β} → {p : α × β} →
    p ∈ List.zip xs ys → p.1 ∈ xs
  | [], _, _, h => by simp [List.zip] at h
  | _, [], _, h => by simp [List.zip] at h
  | x :: xs, y :: ys, p, h => by
      simp only [List.zip, List.zipWith, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fst_mem_of_mem_zip hr)

/-- **Simultaneous Multi-Parameter Stage-1 + Stage-2 Pumping Theorem (`pumpGOps_sound`)** -/
theorem pumpGOps_sound {steps₀ : List (Nat × Nat)} {cw₀ : List StarParity}
    (hv₀ : validGSteps steps₀ = true)
    (hlen₀ : (gadgetWord steps₀).length = cw₀.length) :
    (sites : List PumpSite) → (δs : List Nat) →
    sites.length = δs.length →
    validPumpSites steps₀ (gadgetWord steps₀) sites = true →
    let ops := List.zip sites δs
    let steps' := applyPumpSteps steps₀ ops
    let cw' := applyPumpCW cw₀ ops
    validGSteps steps' = true ∧
    (gadgetWord steps').length = cw'.length ∧
    (∀ (pos pos0 u : Nat),
      pos ≤ pos0 → pos0 ≤ (gadgetWord steps₀).length →
      (∀ s ∈ sites, pos ≤ s.pos ∧ (s.pos < pos0 → s.u = u)) →
      (((gadgetWord steps₀).drop pos).take (pos0 - pos) = List.replicate (pos0 - pos) u) →
      pos0 ≤ (gadgetWord steps').length ∧
      (((gadgetWord steps').drop pos).take (pos0 - pos) = List.replicate (pos0 - pos) u)) ∧
    (∀ p : Nat,
      countPar .o (demandOf p (gadgetWord steps') cw') =
        countPar .o (demandOf p (gadgetWord steps₀) cw₀) + pumpedExtraCount p .o ops ∧
      countPar .e (demandOf p (gadgetWord steps') cw') =
        countPar .e (demandOf p (gadgetWord steps₀) cw₀) + pumpedExtraCount p .e ops)
  | [], [], _, _ =>
      ⟨hv₀, hlen₀, fun _ _ _ _ hp0 _ hr => ⟨hp0, hr⟩,
        fun _ => ⟨rfl, rfl⟩⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | op :: rest_s, δ :: rest_d, hlen_sd, hvs => by
      simp only [validPumpSites, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvs
      rcases hvs with ⟨⟨hop_v, hord⟩, hrest_v⟩
      obtain ⟨hv_r, hlen_r, hrun_pres, hcnt_r⟩ :=
        pumpGOps_sound hv₀ hlen₀ rest_s rest_d (Nat.succ.inj hlen_sd) hrest_v
      unfold validPumpSite at hop_v
      cases hrng0 : gStepRange 0 1 0 0 steps₀ op.st with
      | none => rw [hrng0] at hop_v; simp at hop_v
      | some info =>
          rcases info with ⟨u_st, q0, q1, p0, p1⟩
          rw [hrng0] at hop_v
          simp only [decide_eq_true_eq] at hop_v
          rcases hop_v with ⟨hu_eq, hq0, hq1, hp0, hp1, hpos_le, hpos0_ub, hrun0⟩
          rw [hu_eq] at hrng0
          have hall_st : ∀ x ∈ List.zip rest_s rest_d, op.st ≤ x.1.st := by
            intro x hx
            have hmem : x.1 ∈ rest_s := fst_mem_of_mem_zip hx
            exact (hord x.1 hmem).1
          obtain ⟨q1', p1', hq1', hp1', hrng_r⟩ :=
            gStepRange_applyPumpSteps_ge steps₀ (List.zip rest_s rest_d)
              op.st op.u q0 q1 p0 p1 hall_st hrng0
          obtain ⟨hpos0_r, hrun_r⟩ := hrun_pres op.pos op.pos0 op.u hpos_le hpos0_ub
            (fun s hs => ⟨(hord s hs).2.1, (hord s hs).2.2⟩) hrun0
          let steps_r := applyPumpSteps steps₀ (List.zip rest_s rest_d)
          let cw_r := applyPumpCW cw₀ (List.zip rest_s rest_d)
          have hgw_eq : gadgetWord (pumpGStep steps_r op.st δ) =
              (gadgetWord steps_r).take op.pos ++ List.replicate (2 * δ) op.u ++
                (gadgetWord steps_r).drop op.pos :=
            gadgetWord_pump_at hv_r op.st δ op.u q0 q1' p0 p1' op.pos op.pos0
              hrng_r ⟨hq0, Nat.le_trans hq1 hq1'⟩ ⟨hp0, Nat.le_trans hp1 hp1'⟩
              hpos_le hpos0_r hrun_r
          have hv_new : validGSteps (pumpGStep steps_r op.st δ) = true :=
            validGSteps_pump op.st δ hv_r
          have hpos_r_ub : op.pos ≤ (gadgetWord steps_r).length := Nat.le_trans hpos_le hpos0_r
          have hzip_cons : List.zip (op :: rest_s) (δ :: rest_d) = (op, δ) :: List.zip rest_s rest_d := rfl
          refine ⟨by simpa [hzip_cons, applyPumpSteps] using hv_new, ?_, ?_, ?_⟩
          · change (gadgetWord (pumpGStep steps_r op.st δ)).length =
              (cw_r.take op.pos ++ List.replicate (2 * δ) op.par ++ cw_r.drop op.pos).length
            rw [hgw_eq]
            dsimp only [steps_r, cw_r] at *
            simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate]
            omega
          · intro pos pos0 u hple hp0ub hall_new hrun_init
            obtain ⟨hp0_mid, hrun_mid⟩ := hrun_pres pos pos0 u hple hp0ub
              (fun s hs => hall_new s (List.mem_cons_of_mem _ hs)) hrun_init
            have hop_ord := hall_new op List.mem_cons_self
            change pos0 ≤ (gadgetWord (pumpGStep steps_r op.st δ)).length ∧
              (((gadgetWord (pumpGStep steps_r op.st δ)).drop pos).take (pos0 - pos) =
                List.replicate (pos0 - pos) u)
            rw [hgw_eq]
            exact run_preserved_of_insert_ge (gadgetWord steps_r) pos pos0 op.pos (2 * δ) u op.u
              hple hp0_mid hop_ord.1 hop_ord.2 hrun_mid
          · intro p
            change countPar .o (demandOf p (gadgetWord (pumpGStep steps_r op.st δ))
                (cw_r.take op.pos ++ List.replicate (2 * δ) op.par ++ cw_r.drop op.pos)) =
                countPar .o (demandOf p (gadgetWord steps₀) cw₀) +
                  ((if op.u = p ∧ op.par = .o then 2 * δ else 0) +
                    pumpedExtraCount p .o (List.zip rest_s rest_d)) ∧
              countPar .e (demandOf p (gadgetWord (pumpGStep steps_r op.st δ))
                (cw_r.take op.pos ++ List.replicate (2 * δ) op.par ++ cw_r.drop op.pos)) =
                countPar .e (demandOf p (gadgetWord steps₀) cw₀) +
                  ((if op.u = p ∧ op.par = .e then 2 * δ else 0) +
                    pumpedExtraCount p .e (List.zip rest_s rest_d))
            rw [hgw_eq]
            obtain ⟨ho_step, he_step⟩ := demandOf_insert_pair p op.u (2 * δ) op.pos op.par
              (gadgetWord steps_r) cw_r hlen_r hpos_r_ub
            obtain ⟨ho_prev, he_prev⟩ := hcnt_r p
            exact ⟨by rw [ho_step, ho_prev]; omega, by rw [he_step, he_prev]; omega⟩

end GracefulDiam6
