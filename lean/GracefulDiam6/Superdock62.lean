import GracefulDiam6.Superdock62Certs

namespace GracefulDiam6

/-! # Formalization of Theorem T_6^{(4t, 2)} & Complete-Tree Superdock Conjecture 6.2

This module completes the zero-`sorry`, zero-Mathlib Lean 4 proofs of:
1. **`theorem_T6_4t_2_zeroCentered`**: Every complete diameter-6 tree with `4t` (`t ≥ 1`)
   two-child height-3 branches, `2u + 1` (`u ≥ 0`) odd-child height-3 branches, arbitrary
   `L_3` star sizes `s(w) ≥ 1`, and arbitrary center leaves `r_0 ≥ 0` has diameter 6 and
   admits a 0-centered graceful labeling.
2. **`superdock_conjecture_6_2_zeroCentered`** (complete-tree case of Superdock 2013 Conjecture 6.2;
   `arXiv:1403.1564`, p. 80): Every complete diameter-6 tree with **4 arbitrary positive even-child**
   height-3 branches (`2k_1, 2k_2, 2k_3, 2k_4 ≥ 2`), `2u + 1` (`u ≥ 0`) odd-child height-3
   branches, arbitrary `L_3` star sizes `s(w) ≥ 1`, and arbitrary center leaves `r_0 ≥ 0`
   has diameter 6 and admits a 0-centered graceful labeling. -/

/-! ## 1. Symbolic Stage-2 Evaluation & Simultaneous Pumping Algebra -/

private theorem ite_true_s62 {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : P) :
    (if P then t else e) = t := by
  by_cases hp : P
  · simp [hp]
  · exact absurd h hp

private theorem ite_false_s62 {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : ¬P) :
    (if P then t else e) = e := by
  by_cases hp : P
  · exact absurd hp h
  · simp [hp]

private theorem mem_fin4_list (i : Fin 4) : i ∈ [(0 : Fin 4), 1, 2, 3] := by
  rcases i with ⟨v, hv⟩
  have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv4 with h | h | h | h
  · have heq : (⟨v, hv⟩ : Fin 4) = 0 := Fin.ext h; rw [heq]; decide
  · have heq : (⟨v, hv⟩ : Fin 4) = 1 := Fin.ext h; rw [heq]; decide
  · have heq : (⟨v, hv⟩ : Fin 4) = 2 := Fin.ext h; rw [heq]; decide
  · have heq : (⟨v, hv⟩ : Fin 4) = 3 := Fin.ext h; rw [heq]; decide

private theorem le_sum_of_mem_nat {x : Nat} : {l : List Nat} → x ∈ l → x ≤ l.sum
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hr
      · omega
      · have ih := le_sum_of_mem_nat hr; omega

private theorem mem_0123 : {k : Nat} → k ≤ 3 → k ∈ [0, 1, 2, 3]
  | 0, _ | 1, _ | 2, _ | 3, _ => by decide
  | _ + 4, h => by omega

private theorem mem_01234 : {k : Nat} → k ≤ 4 → k ∈ [0, 1, 2, 3, 4]
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => by decide
  | _ + 5, h => by omega

private theorem replicate_add_par (a b : Nat) (x : StarParity) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem take_exact_len {α : Type} : (pre rest : List α) → (k : Nat) →
    k = pre.length → (pre ++ rest).take k = pre
  | [], _, _, hk => by subst hk; rfl
  | x :: xs, rest, _, hk => by
      subst hk; exact congrArg (x :: ·) (take_exact_len xs rest xs.length rfl)

private theorem drop_exact_len {α : Type} : (pre rest : List α) → (k : Nat) →
    k = pre.length → (pre ++ rest).drop k = rest
  | [], _, _, hk => by subst hk; rfl
  | _ :: xs, rest, _, hk => by
      subst hk; exact drop_exact_len xs rest xs.length rfl

theorem evalSymWord_append (a b : Fin 4 → Nat) (u v : List SymTok) :
    evalSymWord a b (u ++ v) = evalSymWord a b u ++ evalSymWord a b v := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [evalSymWord, ih, List.append_assoc]

theorem evalSymWord_map_litOfPar (a b : Fin 4 → Nat) : (cw : List StarParity) →
    evalSymWord a b (cw.map litOfPar) = cw
  | [] => rfl
  | .o :: cs => congrArg (StarParity.o :: ·) (evalSymWord_map_litOfPar a b cs)
  | .e :: cs => congrArg (StarParity.e :: ·) (evalSymWord_map_litOfPar a b cs)

theorem evalSymWord_replicate_litE (a b : Fin 4 → Nat) : (k : Nat) →
    evalSymWord a b (List.replicate k .litE) = List.replicate k .e
  | 0 => rfl
  | k + 1 => congrArg (StarParity.e :: ·) (evalSymWord_replicate_litE a b k)

private def NonDecPos : List (PumpSite × PumpVarKind) → Prop
  | [] => True
  | (op, _) :: rest => (∀ x ∈ rest, op.pos ≤ x.1.pos) ∧ NonDecPos rest

private theorem nonDecPos_of_validPumpSites {steps₀ : List (Nat × Nat)} {gw₀ : List Nat} :
    (ops : List (PumpSite × PumpVarKind)) →
    gw₀.length = cwLen →
    validPumpSites steps₀ gw₀ (ops.map Prod.fst) = true →
    NonDecPos ops ∧ (∀ x ∈ ops, x.1.pos ≤ cwLen)
  | [], _, _ => ⟨trivial, fun _ h => False.elim (List.not_mem_nil h)⟩
  | (op, vk) :: rest, hlen, hv => by
      simp only [List.map_cons, validPumpSites, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hop_v, hord⟩, hrest_v⟩
      obtain ⟨hnd_r, hub_r⟩ := nonDecPos_of_validPumpSites rest hlen hrest_v
      have hop_ub : op.pos ≤ cwLen := by
        unfold validPumpSite at hop_v
        cases hr : gStepRange 0 1 0 0 steps₀ op.st with
        | none => simp [hr] at hop_v
        | some info =>
            rcases info with ⟨u_st, q0, q1, p0, p1⟩
            simp only [hr, decide_eq_true_eq] at hop_v
            omega
      refine ⟨⟨fun x hx => (hord x.1 (List.mem_map_of_mem hx)).2.1, hnd_r⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hop_ub
      · exact hub_r x hxr

def evalPumpOps (a b : Fin 4 → Nat) (ops : List (PumpSite × PumpVarKind)) : List (PumpSite × Nat) :=
  ops.map (fun x => (x.1, x.2.evalDelta a b))

private theorem evalSymTok_vk (a b : Fin 4 → Nat) (vk : PumpVarKind) :
    evalSymTok a b vk.toSymTok = List.replicate (2 * vk.evalDelta a b) vk.toPar := by
  cases vk <;> rfl

private theorem applyPumpSym_eval_aux (a b : Fin 4 → Nat) (cw₀ : List StarParity) :
    (ops : List (PumpSite × PumpVarKind)) →
    NonDecPos ops →
    (∀ x ∈ ops, x.1.pos ≤ cw₀.length ∧ x.1.par = x.2.toPar) →
    (∀ k : Nat, k ≤ cw₀.length → (∀ x ∈ ops, k ≤ x.1.pos) →
      ∃ w_tail : List SymTok,
        applyPumpSym (cw₀.map litOfPar) ops = (cw₀.take k).map litOfPar ++ w_tail) ∧
    evalSymWord a b (applyPumpSym (cw₀.map litOfPar) ops) =
      applyPumpCW cw₀ (evalPumpOps a b ops)
  | [], _, _ =>
      ⟨fun k _ _ => ⟨(cw₀.drop k).map litOfPar, by rw [← List.map_append, List.take_append_drop]; rfl⟩,
       evalSymWord_map_litOfPar a b cw₀⟩
  | (op, vk) :: rest, ⟨hord, hnd_r⟩, hall => by
      have hop_in := hall (op, vk) List.mem_cons_self
      obtain ⟨hpre_r, heval_r⟩ := applyPumpSym_eval_aux a b cw₀ rest hnd_r
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      obtain ⟨w_tail, hw_split⟩ := hpre_r op.pos hop_in.1 hord
      let pre_sym := (cw₀.take op.pos).map litOfPar
      have hpre_sym_len : op.pos = pre_sym.length := by
        dsimp [pre_sym]; rw [List.length_map, List.length_take_of_le hop_in.1]
      have hpre_cw_len : op.pos = (cw₀.take op.pos).length :=
        (List.length_take_of_le hop_in.1).symm
      have hw_new : applyPumpSym (cw₀.map litOfPar) ((op, vk) :: rest) =
          pre_sym ++ [vk.toSymTok] ++ w_tail := by
        dsimp only [applyPumpSym]
        rw [hw_split, take_exact_len pre_sym w_tail op.pos hpre_sym_len,
            drop_exact_len pre_sym w_tail op.pos hpre_sym_len]
      have hcw_split : applyPumpCW cw₀ (evalPumpOps a b rest) =
          cw₀.take op.pos ++ evalSymWord a b w_tail := by
        rw [← heval_r, hw_split, evalSymWord_append, evalSymWord_map_litOfPar]
      refine ⟨?_, ?_⟩
      · intro k _ hk_all
        have hk_pos : k ≤ op.pos := hk_all (op, vk) List.mem_cons_self
        have h1 : cw₀.take op.pos = cw₀.take k ++ (cw₀.take op.pos).drop k := by
          have ht := (List.take_append_drop k (cw₀.take op.pos)).symm
          have hm : (cw₀.take op.pos).take k = cw₀.take k := by
            rw [List.take_take, Nat.min_eq_left hk_pos]
          rw [hm] at ht; exact ht
        refine ⟨((cw₀.take op.pos).drop k).map litOfPar ++ [vk.toSymTok] ++ w_tail, ?_⟩
        rw [hw_new]
        dsimp [pre_sym]
        conv => lhs; arg 1; arg 1; rw [h1]
        simp [List.map_append, List.append_assoc]
      · rw [hw_new, evalSymWord_append, evalSymWord_append]
        have hcons_ops : evalPumpOps a b ((op, vk) :: rest) =
            (op, vk.evalDelta a b) :: evalPumpOps a b rest := rfl
        rw [hcons_ops]
        dsimp only [applyPumpCW]
        rw [hcw_split,
            take_exact_len (cw₀.take op.pos) (evalSymWord a b w_tail) op.pos hpre_cw_len,
            drop_exact_len (cw₀.take op.pos) (evalSymWord a b w_tail) op.pos hpre_cw_len]
        dsimp [pre_sym, evalSymWord]
        rw [evalSymWord_map_litOfPar, evalSymTok_vk, ← hop_in.2, List.append_nil]

theorem evalSymWord_applyPumpSym (a b : Fin 4 → Nat)
    {steps₀ : List (Nat × Nat)} {gw₀ : List Nat} (cw₀ : List StarParity)
    (ops : List (PumpSite × PumpVarKind))
    (hlen : gw₀.length = cw₀.length)
    (hv : validPumpSites steps₀ gw₀ (ops.map Prod.fst) = true)
    (hpar : ∀ x ∈ ops, x.1.par = x.2.toPar) :
    evalSymWord a b (applyPumpSym (cw₀.map litOfPar) ops) =
      applyPumpCW cw₀ (evalPumpOps a b ops) := by
  obtain ⟨hnd, hub⟩ := nonDecPos_of_validPumpSites ops hlen hv
  exact (applyPumpSym_eval_aux a b cw₀ ops hnd (fun x hx => ⟨hub x hx, hpar x hx⟩)).2

private theorem pumpedExtraCount_filter_o (a b : Fin 4 → Nat) (i : Fin 4) :
    (ops : List (PumpSite × PumpVarKind)) →
    (∀ x ∈ ops, x.1.u = x.2.ownerIdx.val + 1 ∧ x.1.par = x.2.toPar) →
    pumpedExtraCount (i.val + 1) .o (evalPumpOps a b ops) =
      (ops.filter (fun x => x.2 == .oo i)).length * (2 * a i)
  | [], _ => by simp [evalPumpOps, pumpedExtraCount]
  | (op, vk) :: rest, hall => by
      have h0 := hall (op, vk) List.mem_cons_self
      have ih := pumpedExtraCount_filter_o a b i rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hcons : evalPumpOps a b ((op, vk) :: rest) = (op, vk.evalDelta a b) :: evalPumpOps a b rest := rfl
      rw [hcons]
      dsimp only [pumpedExtraCount]
      rw [ih]
      cases vk with
      | oo j =>
          dsimp only [PumpVarKind.ownerIdx, PumpVarKind.toPar] at h0
          have hdel : PumpVarKind.evalDelta a b (.oo j) = a j := rfl
          rw [hdel]
          by_cases hij : j = i
          · subst hij
            have hbeq : (PumpVarKind.oo j == PumpVarKind.oo j) = true := beq_self_eq_true _
            rw [ite_true_s62 h0, List.filter_cons_of_pos (by dsimp; exact hbeq),
                List.length_cons, Nat.add_mul, Nat.one_mul]
            exact Nat.add_comm _ _
          · have hbeq : (PumpVarKind.oo j == PumpVarKind.oo i) = false :=
              beq_false_of_ne (by intro h; cases h; exact hij rfl)
            have hne_u : ¬(op.u = i.val + 1 ∧ op.par = .o) := by
              intro hc; apply hij; apply Fin.ext; omega
            rw [ite_false_s62 hne_u, List.filter_cons_of_neg (by dsimp; rw [hbeq]; decide), Nat.zero_add]
      | e4 j =>
          dsimp only [PumpVarKind.ownerIdx, PumpVarKind.toPar] at h0
          have hbeq : (PumpVarKind.e4 j == PumpVarKind.oo i) = false := rfl
          have hne_p : ¬(op.u = i.val + 1 ∧ op.par = .o) := by
            intro hc; rw [h0.2] at hc; cases hc.2
          rw [ite_false_s62 hne_p, List.filter_cons_of_neg (by dsimp; rw [hbeq]; decide), Nat.zero_add]

private theorem pumpedExtraCount_filter_e (a b : Fin 4 → Nat) (i : Fin 4) :
    (ops : List (PumpSite × PumpVarKind)) →
    (∀ x ∈ ops, x.1.u = x.2.ownerIdx.val + 1 ∧ x.1.par = x.2.toPar) →
    pumpedExtraCount (i.val + 1) .e (evalPumpOps a b ops) =
      (ops.filter (fun x => x.2 == .e4 i)).length * (4 * b i)
  | [], _ => by simp [evalPumpOps, pumpedExtraCount]
  | (op, vk) :: rest, hall => by
      have h0 := hall (op, vk) List.mem_cons_self
      have ih := pumpedExtraCount_filter_e a b i rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hcons : evalPumpOps a b ((op, vk) :: rest) = (op, vk.evalDelta a b) :: evalPumpOps a b rest := rfl
      rw [hcons]
      dsimp only [pumpedExtraCount]
      rw [ih]
      cases vk with
      | e4 j =>
          dsimp only [PumpVarKind.ownerIdx, PumpVarKind.toPar] at h0
          have hdel : 2 * PumpVarKind.evalDelta a b (.e4 j) = 4 * b j := by
            dsimp [PumpVarKind.evalDelta]; omega
          by_cases hij : j = i
          · subst hij
            have hbeq : (PumpVarKind.e4 j == PumpVarKind.e4 j) = true := beq_self_eq_true _
            rw [ite_true_s62 h0, hdel, List.filter_cons_of_pos (by dsimp; exact hbeq),
                List.length_cons, Nat.add_mul, Nat.one_mul]
            exact Nat.add_comm _ _
          · have hbeq : (PumpVarKind.e4 j == PumpVarKind.e4 i) = false :=
              beq_false_of_ne (by intro h; cases h; exact hij rfl)
            have hne_u : ¬(op.u = i.val + 1 ∧ op.par = .e) := by
              intro hc; apply hij; apply Fin.ext; omega
            rw [ite_false_s62 hne_u, List.filter_cons_of_neg (by dsimp; rw [hbeq]; decide), Nat.zero_add]
      | oo j =>
          dsimp only [PumpVarKind.ownerIdx, PumpVarKind.toPar] at h0
          have hbeq : (PumpVarKind.oo j == PumpVarKind.e4 i) = false := rfl
          have hne_p : ¬(op.u = i.val + 1 ∧ op.par = .e) := by
            intro hc; rw [h0.2] at hc; cases hc.2
          rw [ite_false_s62 hne_p, List.filter_cons_of_neg (by dsimp; rw [hbeq]; decide), Nat.zero_add]

theorem checkPumpVarsMatchFams_sound (a b : Fin 4 → Nat)
    (fs : EvenFam8 × EvenFam8 × EvenFam8 × EvenFam8)
    (ops : List (PumpSite × PumpVarKind))
    (hok : checkPumpVarsMatchFams fs ops = true) :
    (∀ x ∈ ops, x.1.par = x.2.toPar) ∧
    (∀ i : Fin 4,
      pumpedExtraCount (i.val + 1) .o (evalPumpOps a b ops) =
        (if (getFam4 fs i).hasO then 2 * a i else 0) ∧
      pumpedExtraCount (i.val + 1) .e (evalPumpOps a b ops) =
        (if (getFam4 fs i).hasE then 4 * b i else 0)) := by
  unfold checkPumpVarsMatchFams at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hall_u, hall_i⟩
  have hu : ∀ x ∈ ops, x.1.u = x.2.ownerIdx.val + 1 ∧ x.1.par = x.2.toPar :=
    fun x hx => hall_u x hx
  refine ⟨fun x hx => (hu x hx).2, fun i => ?_⟩
  obtain ⟨hcO, hcE⟩ := hall_i i (mem_fin4_list i)
  have hfeqO : (ops.filter (fun x => x.2 == .oo i)) = (ops.filter (fun (_, vk) => vk == .oo i)) := rfl
  have hfeqE : (ops.filter (fun x => x.2 == .e4 i)) = (ops.filter (fun (_, vk) => vk == .e4 i)) := rfl
  rw [pumpedExtraCount_filter_o a b i ops hu, pumpedExtraCount_filter_e a b i ops hu, hfeqO, hfeqE, hcO, hcE]
  constructor
  · cases (getFam4 fs i).hasO <;> simp
  · cases (getFam4 fs i).hasE <;> simp

/-! ### Stage-2 Soundness of `SymNiceAtom` and `SymTermAtom` -/

private theorem e4Toks_eval (a b : Fin 4 → Nat) : (xs : List (Fin 4)) →
    ∃ q : Nat, evalSymWord a b (e4Toks xs) = repWord q [.e, .e, .e, .e]
  | [] => ⟨0, rfl⟩
  | i :: rs => by
      obtain ⟨qr, ihr⟩ := e4Toks_eval a b rs
      refine ⟨b i + qr, ?_⟩
      have hcons : e4Toks (i :: rs) = .varE4 i :: e4Toks rs := rfl
      rw [hcons]; dsimp only [evalSymWord, evalSymTok]
      have h4 : 2 * (2 * b i) = 4 * b i := by omega
      rw [h4, ← repWord_e4_eq_replicate (b i), ihr, ← repWord_add]

private theorem nice_e4Toks (a b : Fin 4 → Nat) (xs : List (Fin 4)) :
    NiceChain (evalSymWord a b (e4Toks xs)) := by
  obtain ⟨q, hq⟩ := e4Toks_eval a b xs
  rw [hq]; exact nice_e4.rep q

private theorem e_comm_e4Toks (a b : Fin 4 → Nat) (xs : List (Fin 4)) :
    [StarParity.e] ++ evalSymWord a b (e4Toks xs) =
      evalSymWord a b (e4Toks xs) ++ [StarParity.e] := by
  obtain ⟨q, hq⟩ := e4Toks_eval a b xs
  rw [hq, repWord_e4_eq_replicate]
  have h1 : [StarParity.e] ++ List.replicate (4 * q) .e = List.replicate (1 + 4 * q) .e := by
    rw [replicate_add_par]; rfl
  have h2 : List.replicate (4 * q) StarParity.e ++ [.e] = List.replicate (4 * q + 1) .e := by
    rw [replicate_add_par]; rfl
  rw [h1, h2]; congr 1; omega

private theorem e_cons_e4Toks (a b : Fin 4 → Nat) (xs : List (Fin 4)) (rest : List StarParity) :
    StarParity.e :: (evalSymWord a b (e4Toks xs) ++ rest) =
      evalSymWord a b (e4Toks xs) ++ (StarParity.e :: rest) := by
  have h := congrArg (· ++ rest) (e_comm_e4Toks a b xs)
  simp only [List.append_assoc, List.singleton_append] at h
  exact h

private theorem e4Toks_snoc_e (a b : Fin 4 → Nat) (xs : List (Fin 4)) :
    evalSymWord a b (e4Toks xs) ++ [StarParity.e] =
      StarParity.e :: evalSymWord a b (e4Toks xs) :=
  (e_comm_e4Toks a b xs).symm

private theorem expandBlocks_rep_false : (k : Nat) →
    expandBlocks (List.replicate k false) = List.replicate (2 * k) .o
  | 0 => rfl
  | k + 1 => by
      have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [List.replicate_succ, expandBlocks, expandBlocks_rep_false k, h2, replicate_add_par]
      rfl

private theorem expandBlocks_rep_true : (k : Nat) →
    expandBlocks (List.replicate k true) = List.replicate (2 * (2 * k)) .e
  | 0 => rfl
  | k + 1 => by
      have h4 : 2 * (2 * (k + 1)) = 4 + 2 * (2 * k) := by omega
      rw [List.replicate_succ, expandBlocks, expandBlocks_rep_true k, h4, replicate_add_par]
      rfl

private theorem blkToks_eval (a b : Fin 4 → Nat) : (xs : List SymBlk) →
    ∃ bs : List Bool, evalSymWord a b (blkToks xs) = expandBlocks bs
  | [] => ⟨[], rfl⟩
  | .varOO i :: rs => by
      obtain ⟨bs, ih⟩ := blkToks_eval a b rs
      refine ⟨List.replicate (a i) false ++ bs, ?_⟩
      have hcons : blkToks (.varOO i :: rs) = .varOO i :: blkToks rs := rfl
      rw [hcons]; dsimp only [ evalSymWord, evalSymTok]
      rw [ih, expandBlocks_append, expandBlocks_rep_false]
  | .varE4 i :: rs => by
      obtain ⟨bs, ih⟩ := blkToks_eval a b rs
      refine ⟨List.replicate (b i) true ++ bs, ?_⟩
      have hcons : blkToks (.varE4 i :: rs) = .varE4 i :: blkToks rs := rfl
      rw [hcons]; dsimp only [evalSymWord, evalSymTok]
      rw [ih, expandBlocks_append, expandBlocks_rep_true]

private theorem oRunToks_eval (a b : Fin 4 → Nat) : (xs : List ORunTok) →
    ∃ m : Nat, evalSymWord a b (oRunToks xs) = List.replicate (countORunLit xs + 2 * m) .o
  | [] => ⟨0, rfl⟩
  | .litO :: rs => by
      obtain ⟨m, ih⟩ := oRunToks_eval a b rs
      refine ⟨m, ?_⟩
      have hcons : oRunToks (.litO :: rs) = .litO :: oRunToks rs := rfl
      rw [hcons]; dsimp only [countORunLit, evalSymWord, evalSymTok]
      rw [ih]; change StarParity.o :: List.replicate (countORunLit rs + 2 * m) .o = _
      rw [← List.replicate_succ]; congr 1; omega
  | .varOO i :: rs => by
      obtain ⟨m, ih⟩ := oRunToks_eval a b rs
      refine ⟨a i + m, ?_⟩
      have hcons : oRunToks (.varOO i :: rs) = .varOO i :: oRunToks rs := rfl
      rw [hcons]; dsimp only [countORunLit, evalSymWord, evalSymTok]
      rw [ih, ← replicate_add_par]; congr 1; omega

theorem SymNiceAtom.niceChain (a b : Fin 4 → Nat) (at_sym : SymNiceAtom)
    (hv : at_sym.valid = true) :
    NiceChain (evalSymWord a b at_sym.toSymWord) := by
  cases at_sym with
  | litO => exact nice_o
  | varOO i =>
      dsimp [SymNiceAtom.toSymWord, evalSymWord, evalSymTok]
      rw [List.append_nil]; exact nice_o.replicate_singleton (2 * a i)
  | varE4 i =>
      dsimp [SymNiceAtom.toSymWord, evalSymWord, evalSymTok]
      have h4 : 2 * (2 * b i) = 4 * b i := by omega
      rw [List.append_nil, h4, ← repWord_e4_eq_replicate (b i)]
      exact nice_e4.rep (b i)
  | eoooe pre1 post1 =>
      simp only [SymNiceAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      rw [e_cons_e4Toks, e4Toks_snoc_e]
      have heq : evalSymWord a b (e4Toks pre1) ++
          (.e :: .o :: .o :: .o :: .e :: evalSymWord a b (e4Toks post1)) =
          (evalSymWord a b (e4Toks pre1) ++ [.e, .o, .o, .o, .e]) ++
            evalSymWord a b (e4Toks post1) := by simp [List.append_assoc]
      rw [heq]
      exact ((nice_e4Toks a b pre1).append nice_eoooe).append (nice_e4Toks a b post1)
  | eoE4d2Oe pre1 midE post1 =>
      simp only [SymNiceAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨qm, hqm⟩ := e4Toks_eval a b midE
      rw [e_cons_e4Toks, e4Toks_snoc_e, hqm, repWord_e4_eq_replicate]
      have hmid_eq : evalSymWord a b (e4Toks pre1) ++
          (.e :: .o :: .e :: (List.replicate (4 * qm) .e ++ (.e :: .o :: .e :: evalSymWord a b (e4Toks post1)))) =
          (evalSymWord a b (e4Toks pre1) ++
            ([.e, .o] ++ List.replicate (2 + 4 * qm) .e ++ [.o, .e])) ++
            evalSymWord a b (e4Toks post1) := by
        have hr : List.replicate (2 + 4 * qm) StarParity.e = [.e] ++ List.replicate (4 * qm) .e ++ [.e] := by
          have ha : 2 + 4 * qm = 1 + (4 * qm + 1) := by omega
          rw [ha, replicate_add_par, replicate_add_par]; simp only [List.append_assoc]; rfl
        rw [hr]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hmid_eq]
      exact ((nice_e4Toks a b pre1).append (nice_eo_e4d2_oe qm)).append (nice_e4Toks a b post1)
  | eeoeoeeooe => exact nice_eeoeoeeooe
  | eeBlocksEE pre1 pre2 oRun post2 post1 =>
      dsimp [SymNiceAtom.valid] at hv
      simp only [decide_eq_true_eq] at hv
      simp only [SymNiceAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨bs1, hbs1⟩ := blkToks_eval a b pre2
      obtain ⟨bs2, hbs2⟩ := blkToks_eval a b post2
      obtain ⟨mo, hmo⟩ := oRunToks_eval a b oRun
      let ko := countORunLit oRun / 2 + mo
      have horun_eq : evalSymWord a b (oRunToks oRun) = expandBlocks (List.replicate ko false) := by
        rw [hmo, expandBlocks_rep_false]; congr 1; dsimp [ko]; omega
      let bsAll := bs1 ++ List.replicate ko false ++ bs2
      have hcore : NiceChain ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bsAll ++ [.e, .e]) :=
        nice_ee_blocks_tail nice_ee_o2k_ee bsAll 0
      rw [e_cons_e4Toks, e4Toks_snoc_e, hbs1, horun_eq, hbs2]
      have hfin : evalSymWord a b (e4Toks pre1) ++
          (.e :: .e :: (expandBlocks bs1 ++ (expandBlocks (List.replicate ko false) ++
            (expandBlocks bs2 ++ (.e :: .e :: evalSymWord a b (e4Toks post1)))))) =
          (evalSymWord a b (e4Toks pre1) ++
            ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bsAll ++ [.e, .e])) ++
            evalSymWord a b (e4Toks post1) := by
        dsimp [bsAll]
        rw [expandBlocks_append, expandBlocks_append]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hfin]
      exact ((nice_e4Toks a b pre1).append hcore).append (nice_e4Toks a b post1)
  | eeBlocksA2 pre1 pre2 oRun em1 em2 post1 =>
      dsimp [SymNiceAtom.valid] at hv
      simp only [decide_eq_true_eq] at hv
      obtain ⟨hge1, hodd_o⟩ := hv
      simp only [SymNiceAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨bs1, hbs1⟩ := blkToks_eval a b pre2
      obtain ⟨mo, hmo⟩ := oRunToks_eval a b oRun
      obtain ⟨q1, hq1⟩ := e4Toks_eval a b em1
      obtain ⟨q2, hq2⟩ := e4Toks_eval a b em2
      let D := countORunLit oRun / 2 + mo
      let EC := q1 + q2
      have horun_eq : evalSymWord a b (oRunToks oRun) = List.replicate (1 + 2 * D) .o := by
        rw [hmo]; congr 1; dsimp [D]; omega
      let S_A2 : List StarParity := List.replicate (1 + 2 * D) .o ++ List.replicate (3 + 4 * EC) .e ++ [.o, .e]
      have hS_A2 : ∀ k : Nat, NiceChain ([.e, .e] ++ List.replicate (2 * k) .o ++ S_A2) := by
        intro k
        have hm : ([StarParity.e, .e] ++ List.replicate (2 * k) .o ++ S_A2) =
            ([.e, .e] ++ List.replicate (1 + 2 * (k + D)) .o ++
              List.replicate (3 + 4 * EC) .e ++ [.o, .e]) := by
          dsimp [S_A2]
          have ho : List.replicate (2 * k) StarParity.o ++ List.replicate (1 + 2 * D) .o =
              List.replicate (1 + 2 * (k + D)) .o := by
            rw [← replicate_add_par]; congr 1; omega
          simp only [List.append_assoc]
          rw [← List.append_assoc (List.replicate (2 * k) StarParity.o), ho]
        rw [hm]; exact nice_A_2param (k + D) EC
      have hcore : NiceChain ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs1 ++ S_A2) :=
        nice_ee_blocks_tail hS_A2 bs1 0
      rw [e_cons_e4Toks, e4Toks_snoc_e, hbs1, horun_eq, hq1, hq2,
          repWord_e4_eq_replicate, repWord_e4_eq_replicate]
      have hfin : evalSymWord a b (e4Toks pre1) ++
          (.e :: .e :: (expandBlocks bs1 ++ (List.replicate (1 + 2 * D) .o ++
            (.e :: (List.replicate (4 * q1) .e ++ (.e :: (List.replicate (4 * q2) .e ++
              (.e :: .o :: .e :: evalSymWord a b (e4Toks post1))))))))) =
          (evalSymWord a b (e4Toks pre1) ++
            ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs1 ++ S_A2)) ++
            evalSymWord a b (e4Toks post1) := by
        dsimp [S_A2]
        have hr3 : List.replicate (3 + 4 * EC) StarParity.e =
            [.e] ++ List.replicate (4 * q1) .e ++ [.e] ++ List.replicate (4 * q2) .e ++ [.e] := by
          have ha : 3 + 4 * EC = 1 + (4 * q1 + (1 + (4 * q2 + 1))) := by dsimp [EC]; omega
          rw [ha, replicate_add_par, replicate_add_par, replicate_add_par, replicate_add_par]
          simp only [List.append_assoc]; rfl
        rw [hr3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hfin]
      exact ((nice_e4Toks a b pre1).append hcore).append (nice_e4Toks a b post1)

theorem SymTermAtom.attainable (a b : Fin 4 → Nat) (t_sym : SymTermAtom)
    (hv : t_sym.valid = true) :
    Attainable (evalSymWord a b t_sym.toSymWord) := by
  cases t_sym with
  | e1 => exact att_e
  | e2 => exact att_ee
  | e3 xs1 xs2 =>
      simp only [SymTermAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      rw [e_cons_e4Toks, e_cons_e4Toks]
      have hassoc : evalSymWord a b (e4Toks xs1) ++
          (.e :: (evalSymWord a b (e4Toks xs2) ++ [.e, .e])) =
          (evalSymWord a b (e4Toks xs1) ++ evalSymWord a b (e4Toks xs2)) ++ [.e, .e, .e] := by
        have h1 := e_cons_e4Toks a b xs2 [.e, .e]
        rw [h1]; simp [List.append_assoc]
      rw [hassoc]
      exact ((nice_e4Toks a b xs1).append (nice_e4Toks a b xs2)).append_att att_eee
  | eeeo => exact att_eeeo
  | oeooo => exact att_oeooo
  | oeoooo => exact att_oeoooo
  | eeTailNil pre1 pre2 oRun =>
      dsimp [SymTermAtom.valid] at hv; simp only [decide_eq_true_eq] at hv
      simp only [SymTermAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨bs1, hbs1⟩ := blkToks_eval a b pre2
      obtain ⟨mo, hmo⟩ := oRunToks_eval a b oRun
      let K := countORunLit oRun / 2 + mo
      have hor : evalSymWord a b (oRunToks oRun) = List.replicate (2 * K) .o := by
        rw [hmo]; congr 1; dsimp [K]; omega
      have hS : ∀ k : Nat, Attainable ([.e, .e] ++ List.replicate (2 * k) .o ++ List.replicate (2 * K) .o) := by
        intro k
        have hm : ([StarParity.e, .e] ++ List.replicate (2 * k) .o ++ List.replicate (2 * K) .o) =
            ([.e, .e] ++ List.replicate (2 * (k + K)) .o) := by
          simp only [List.append_assoc, ← replicate_add_par]
          congr 2; omega
        rw [hm]; exact att_ee_o2k (k + K)
      have hcore := att_ee_blocks_tail hS bs1 0
      rw [e_cons_e4Toks, hbs1, hor]
      have hfin : evalSymWord a b (e4Toks pre1) ++
          (.e :: .e :: (expandBlocks bs1 ++ List.replicate (2 * K) .o)) =
          evalSymWord a b (e4Toks pre1) ++
            ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs1 ++ List.replicate (2 * K) .o) := by
        rfl
      rw [hfin]; exact (nice_e4Toks a b pre1).append_att hcore
  | eeTailEooooo pre1 pre2 oRun =>
      dsimp [SymTermAtom.valid] at hv; simp only [decide_eq_true_eq] at hv
      simp only [SymTermAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨bs1, hbs1⟩ := blkToks_eval a b pre2
      obtain ⟨mo, hmo⟩ := oRunToks_eval a b oRun
      let D := (countORunLit oRun - 2) / 2 + mo
      have hor : evalSymWord a b (oRunToks oRun) = List.replicate (2 + 2 * D) .o := by
        rw [hmo]; congr 1; dsimp [D]; omega
      let S_t : List StarParity := List.replicate (2 + 2 * D) .o ++ [.e, .o, .o, .o, .o, .o]
      have hS : ∀ k : Nat, Attainable ([.e, .e] ++ List.replicate (2 * k) .o ++ S_t) := by
        intro k
        have hm : ([StarParity.e, .e] ++ List.replicate (2 * k) .o ++ S_t) =
            ([.e, .e] ++ List.replicate (2 + 2 * (k + D)) .o ++ [.e, .o, .o, .o, .o, .o]) := by
          dsimp [S_t]
          have ho : List.replicate (2 * k) StarParity.o ++ List.replicate (2 + 2 * D) .o =
              List.replicate (2 + 2 * (k + D)) .o := by rw [← replicate_add_par]; congr 1; omega
          rw [← List.append_assoc (List.replicate (2 * k) StarParity.o), ho]
        rw [hm]; exact att_ee_o2d2_eooooo (k + D)
      have hcore := att_ee_blocks_tail hS bs1 0
      rw [e_cons_e4Toks, hbs1, hor]
      have hfin : evalSymWord a b (e4Toks pre1) ++
          (.e :: .e :: (expandBlocks bs1 ++ (List.replicate (2 + 2 * D) .o ++ [.e, .o, .o, .o, .o, .o]))) =
          evalSymWord a b (e4Toks pre1) ++
            ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs1 ++ S_t) := by
        dsimp [S_t]
      rw [hfin]; exact (nice_e4Toks a b pre1).append_att hcore
  | eeTailEoo pre1 pre2 oRun =>
      dsimp [SymTermAtom.valid] at hv; simp only [decide_eq_true_eq] at hv
      simp only [SymTermAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨bs1, hbs1⟩ := blkToks_eval a b pre2
      obtain ⟨mo, hmo⟩ := oRunToks_eval a b oRun
      let D := (countORunLit oRun - 5) / 2 + mo
      have hor : evalSymWord a b (oRunToks oRun) = List.replicate (5 + 2 * D) .o := by
        rw [hmo]; congr 1; dsimp [D]; omega
      let S_t : List StarParity := List.replicate (5 + 2 * D) .o ++ [.e, .o, .o]
      have hS : ∀ k : Nat, Attainable ([.e, .e] ++ List.replicate (2 * k) .o ++ S_t) := by
        intro k
        have hm : ([StarParity.e, .e] ++ List.replicate (2 * k) .o ++ S_t) =
            ([.e, .e] ++ List.replicate (5 + 2 * (k + D)) .o ++ [.e, .o, .o]) := by
          dsimp [S_t]
          have ho : List.replicate (2 * k) StarParity.o ++ List.replicate (5 + 2 * D) .o =
              List.replicate (5 + 2 * (k + D)) .o := by rw [← replicate_add_par]; congr 1; omega
          rw [← List.append_assoc (List.replicate (2 * k) StarParity.o), ho]
        rw [hm]; exact att_ee_o2d5_eoo (k + D)
      have hcore := att_ee_blocks_tail hS bs1 0
      rw [e_cons_e4Toks, hbs1, hor]
      have hfin : evalSymWord a b (e4Toks pre1) ++
          (.e :: .e :: (expandBlocks bs1 ++ (List.replicate (5 + 2 * D) .o ++ [.e, .o, .o]))) =
          evalSymWord a b (e4Toks pre1) ++
            ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs1 ++ S_t) := by
        dsimp [S_t]
      rw [hfin]; exact (nice_e4Toks a b pre1).append_att hcore
  | eeTailEo pre1 pre2 oRun =>
      dsimp [SymTermAtom.valid] at hv; simp only [decide_eq_true_eq] at hv
      simp only [SymTermAtom.toSymWord, evalSymWord_append, evalSymWord, evalSymTok,
        List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨bs1, hbs1⟩ := blkToks_eval a b pre2
      obtain ⟨mo, hmo⟩ := oRunToks_eval a b oRun
      let D := (countORunLit oRun - 6) / 2 + mo
      have hor : evalSymWord a b (oRunToks oRun) = List.replicate (6 + 2 * D) .o := by
        rw [hmo]; congr 1; dsimp [D]; omega
      let S_t : List StarParity := List.replicate (6 + 2 * D) .o ++ [.e, .o]
      have hS : ∀ k : Nat, Attainable ([.e, .e] ++ List.replicate (2 * k) .o ++ S_t) := by
        intro k
        have hm : ([StarParity.e, .e] ++ List.replicate (2 * k) .o ++ S_t) =
            ([.e, .e] ++ List.replicate (6 + 2 * (k + D)) .o ++ [.e, .o]) := by
          dsimp [S_t]
          have ho : List.replicate (2 * k) StarParity.o ++ List.replicate (6 + 2 * D) .o =
              List.replicate (6 + 2 * (k + D)) .o := by rw [← replicate_add_par]; congr 1; omega
          rw [← List.append_assoc (List.replicate (2 * k) StarParity.o), ho]
        rw [hm]; exact att_ee_o2d6_eo (k + D)
      have hcore := att_ee_blocks_tail hS bs1 0
      rw [e_cons_e4Toks, hbs1, hor]
      have hfin : evalSymWord a b (e4Toks pre1) ++
          (.e :: .e :: (expandBlocks bs1 ++ (List.replicate (6 + 2 * D) .o ++ [.e, .o]))) =
          evalSymWord a b (e4Toks pre1) ++
            ([.e, .e] ++ List.replicate (2 * 0) .o ++ expandBlocks bs1 ++ S_t) := by
        dsimp [S_t]
      rw [hfin]; exact (nice_e4Toks a b pre1).append_att hcore

theorem symNiceList_niceChain (a b : Fin 4 → Nat) : (ns : List SymNiceAtom) →
    ns.all SymNiceAtom.valid = true →
    NiceChain (evalSymWord a b (symNiceListWord ns))
  | [], _ => NiceChain.nil
  | x :: xs, hv => by
      simp only [List.all_cons, Bool.and_eq_true] at hv
      dsimp only [symNiceListWord]
      rw [evalSymWord_append]
      exact (x.niceChain a b hv.1).append (symNiceList_niceChain a b xs hv.2)

theorem symAtoms_attainable (a b : Fin 4 → Nat) (ns : List SymNiceAtom)
    (topt : Option SymTermAtom) (hv : symAtomsValid ns topt = true)
    (hne : evalSymWord a b (symAtomsWord ns topt) ≠ []) :
    Attainable (evalSymWord a b (symAtomsWord ns topt)) := by
  unfold symAtomsValid at hv
  simp only [Bool.and_eq_true] at hv
  have hnc := symNiceList_niceChain a b ns hv.1
  cases topt with
  | none =>
      dsimp [symAtomsWord] at hne ⊢
      rw [List.append_nil] at hne ⊢
      exact hnc.2 hne
  | some t =>
      dsimp [symAtomsWord]
      rw [evalSymWord_append]
      exact hnc.append_att (t.attainable a b hv.2)

/-! ## 2. Declarative `Stage1Plan` Executor & 5-Comparator 4-Sorting Network -/

theorem BranchEquiv.invariants {B₁ B₂ : List (List Nat)} (heq : BranchEquiv B₁ B₂) :
    B₁.length = B₂.length ∧
    (B₁.map List.length).sum = (B₂.map List.length).sum ∧
    (B₁.map List.sum).sum = (B₂.map List.sum).sum := by
  induction heq with
  | refl _ => exact ⟨rfl, rfl, rfl⟩
  | perm lp => exact ⟨lp.length_eq, lp.sum_map_eq List.length, lp.sum_map_eq List.sum⟩
  | permStars lps =>
      refine ⟨lps.length_eq, ?_⟩
      induction lps with
      | nil => exact ⟨rfl, rfl⟩
      | cons hs _ ih =>
          simp only [List.map_cons, List.sum_cons, hs.length_eq, hs.sum_eq, ih.1, ih.2, and_self]
  | trans _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1, ih1.2.2.trans ih2.2.2⟩

theorem BranchEquiv.numEdges_eq {B₁ B₂ : List (List Nat)}
    (h₁ : ValidBranches B₁) (h₂ : ValidBranches B₂) (heq : BranchEquiv B₁ B₂) :
    (treeOfBranches B₁ h₁).numEdges = (treeOfBranches B₂ h₂).numEdges := by
  obtain ⟨hl, hsl, hss⟩ := heq.invariants
  rw [treeOfBranches_numEdges, treeOfBranches_numEdges, hl, hsl, hss]

private theorem sum_ge_length_of_pos : (s : List Nat) → (∀ x ∈ s, 1 ≤ x) → s.length ≤ s.sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have ih := sum_ge_length_of_pos xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.sum_cons]; omega

private theorem branches_sum_ge_len_sum : (B : List (List Nat)) → ValidBranches B →
    (B.map List.length).sum ≤ (B.map List.sum).sum
  | [], _ => Nat.le_refl 0
  | s :: bs, hB => by
      have hs := sum_ge_length_of_pos s (hB s List.mem_cons_self).2
      have ih := branches_sum_ge_len_sum bs (fun t ht => hB t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons, List.sum_cons]; omega

theorem demandOf_length_filter (p : Nat) : (gw : List Nat) → (cw : List StarParity) →
    gw.length = cw.length →
    (demandOf p gw cw).length = (gw.filter (· == p)).length
  | [], [], _ => rfl
  | g :: gs, c :: cs, h => by
      have ih := demandOf_length_filter p gs cs (Nat.succ.inj h)
      dsimp only [demandOf, List.filter]
      by_cases hgp : g = p
      · subst hgp; simp [ih]
      · have hbeq : (g == p) = false := beq_false_of_ne hgp
        simp [hgp, hbeq, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem demandOf_sum_lengths : (gw : List Nat) → (cw : List StarParity) →
    gw.length = cw.length →
    (∀ p ∈ gw, p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) →
    (demandOf 1 gw cw).length + (demandOf 2 gw cw).length +
      (demandOf 3 gw cw).length + (demandOf 4 gw cw).length = cw.length
  | [], [], _, _ => rfl
  | g :: gs, c :: cs, hlen, hmem => by
      have ih := demandOf_sum_lengths gs cs (Nat.succ.inj hlen)
        (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
      have hg := hmem g List.mem_cons_self
      rcases hg with rfl | rfl | rfl | rfl <;> (dsimp [demandOf]; omega)
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

inductive Stage1Item where
  | odd (s : List Nat)
  | block4 (steps : List (Nat × Nat)) (b₁ b₂ b₃ b₄ : List Nat) (cw : List StarParity)

def Stage1Item.branches : Stage1Item → List (List Nat)
  | .odd s => [s]
  | .block4 _ b₁ b₂ b₃ b₄ _ => [b₁, b₂, b₃, b₄]

def Stage1Item.parWord : Stage1Item → List StarParity
  | .odd s => s.map parityOf
  | .block4 _ _ _ _ _ cw => cw

def Stage1Item.Valid : Stage1Item → Prop
  | .odd s => ValidBranches [s] ∧ s.length % 2 = 1
  | .block4 steps b₁ b₂ b₃ b₄ cw =>
      validGSteps steps = true ∧
      ValidBranches [b₁, b₂, b₃, b₄] ∧
      (gadgetWord steps).length = cw.length ∧
      countO b₁ = countPar .o (demandOf 1 (gadgetWord steps) cw) ∧
      countE b₁ = countPar .e (demandOf 1 (gadgetWord steps) cw) ∧
      countO b₂ = countPar .o (demandOf 2 (gadgetWord steps) cw) ∧
      countE b₂ = countPar .e (demandOf 2 (gadgetWord steps) cw) ∧
      countO b₃ = countPar .o (demandOf 3 (gadgetWord steps) cw) ∧
      countE b₃ = countPar .e (demandOf 3 (gadgetWord steps) cw) ∧
      countO b₄ = countPar .o (demandOf 4 (gadgetWord steps) cw) ∧
      countE b₄ = countPar .e (demandOf 4 (gadgetWord steps) cw)

def planBranches (plan : List Stage1Item) : List (List Nat) :=
  plan.flatMap Stage1Item.branches

def planParWord (plan : List Stage1Item) : List StarParity :=
  plan.flatMap Stage1Item.parWord

theorem planBranches_nil : planBranches [] = [] := rfl
theorem planBranches_cons (it : Stage1Item) (rest : List Stage1Item) :
    planBranches (it :: rest) = it.branches ++ planBranches rest := rfl
theorem planBranches_append (p₁ p₂ : List Stage1Item) :
    planBranches (p₁ ++ p₂) = planBranches p₁ ++ planBranches p₂ :=
  List.flatMap_append

theorem planParWord_nil : planParWord [] = [] := rfl
theorem planParWord_cons (it : Stage1Item) (rest : List Stage1Item) :
    planParWord (it :: rest) = it.parWord ++ planParWord rest := rfl
theorem planParWord_append (p₁ p₂ : List Stage1Item) :
    planParWord (p₁ ++ p₂) = planParWord p₁ ++ planParWord p₂ :=
  List.flatMap_append

private theorem item_props {it : Stage1Item} (hv : it.Valid) :
    ValidBranches it.branches ∧
    (it.branches.map List.length).sum = it.parWord.length ∧
    it.branches.length % 2 = it.parWord.length % 2 := by
  cases it with
  | odd s =>
      rcases hv with ⟨hvb, hodd⟩
      refine ⟨hvb, by simp [Stage1Item.branches, Stage1Item.parWord], ?_⟩
      simp [Stage1Item.branches, Stage1Item.parWord]; omega
  | block4 steps b₁ b₂ b₃ b₄ cw =>
      rcases hv with ⟨hvg, hvb, hlen_cw, ho1, he1, ho2, he2, ho3, he3, ho4, he4⟩
      obtain ⟨_, hgw_even, hgw_mem⟩ := gadgetWord_props hvg
      have hsum4 := demandOf_sum_lengths (gadgetWord steps) cw hlen_cw hgw_mem
      have hb1 : b₁.length = (demandOf 1 (gadgetWord steps) cw).length := by
        rw [← countO_add_countE, ho1, he1, countPar_total]
      have hb2 : b₂.length = (demandOf 2 (gadgetWord steps) cw).length := by
        rw [← countO_add_countE, ho2, he2, countPar_total]
      have hb3 : b₃.length = (demandOf 3 (gadgetWord steps) cw).length := by
        rw [← countO_add_countE, ho3, he3, countPar_total]
      have hb4 : b₄.length = (demandOf 4 (gadgetWord steps) cw).length := by
        rw [← countO_add_countE, ho4, he4, countPar_total]
      refine ⟨hvb, ?_, ?_⟩
      · simp only [Stage1Item.branches, Stage1Item.parWord, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        omega
      · simp only [Stage1Item.branches, Stage1Item.parWord, List.length_cons, List.length_nil]
        omega

private theorem plan_props : (plan : List Stage1Item) → (∀ it ∈ plan, it.Valid) →
    ValidBranches (planBranches plan) ∧
    ((planBranches plan).map List.length).sum = (planParWord plan).length ∧
    (planBranches plan).length % 2 = (planParWord plan).length % 2
  | [], _ => ⟨fun _ h => False.elim (List.not_mem_nil h), rfl, rfl⟩
  | it :: rest, hall => by
      obtain ⟨hv1, hl1, hp1⟩ := item_props (hall it List.mem_cons_self)
      obtain ⟨hv2, hl2, hp2⟩ := plan_props rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [planBranches_cons, planParWord_cons]
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · exact hv1 s h1
        · exact hv2 s h2
      · rw [List.map_append, List.sum_append, List.length_append, hl1, hl2]
      · rw [List.length_append, List.length_append]; omega

private theorem runPlan_aux {m n Q : Nat} :
    (plan : List Stage1Item) →
    ∀ {B_done : List (List Nat)} {ds_done : List Nat} {st : BagState n},
      Stage1State m n Q B_done ds_done st →
      (∀ it ∈ plan, it.Valid) →
      B_done.length + (planBranches plan).length ≤ 2 * m + 1 →
      ds_done.length + (planParWord plan).length ≤ 2 * Q + 1 →
      ∃ (B_ext : List (List Nat)) (ds_ext : List Nat) (st' : BagState n),
        BranchEquiv (planBranches plan) B_ext ∧
        ds_ext.map parityOf = planParWord plan ∧
        Stage1State m n Q (B_done ++ B_ext) (ds_done ++ ds_ext) st'
  | [], B_done, ds_done, st, S, _, _, _ =>
      ⟨[], [], st, .refl [], rfl, by simpa using S⟩
  | it :: rest, B_done, ds_done, st, S, hall, hi_bound, hs_bound => by
      have hit_v := hall it List.mem_cons_self
      have hrest_v : ∀ x ∈ rest, x.Valid := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      rw [planBranches_cons, List.length_append] at hi_bound
      rw [planParWord_cons, List.length_append] at hs_bound
      rw [planBranches_cons, planParWord_cons]
      cases it with
      | odd s =>
          rcases hit_v with ⟨hvb_s, hodd_s⟩
          have hs_len : (Stage1Item.odd s).parWord.length = s.length := by
            simp [Stage1Item.parWord]
          obtain ⟨st1, S1⟩ := S.stepOdd s (hvb_s s List.mem_cons_self) hodd_s
            (by dsimp [Stage1Item.branches] at hi_bound; omega)
            (by rw [hs_len] at hs_bound; omega)
          obtain ⟨B_r, ds_r, st2, hbe_r, hmap_r, S2⟩ := runPlan_aux rest S1 hrest_v
            (by rw [List.length_append]; dsimp [Stage1Item.branches] at hi_bound ⊢; omega)
            (by rw [List.length_append]; rw [hs_len] at hs_bound; omega)
          refine ⟨[s] ++ B_r, s ++ ds_r, st2, (BranchEquiv.refl [s]).append hbe_r, ?_, ?_⟩
          · rw [List.map_append, hmap_r]; rfl
          · simpa [List.append_assoc] using S2
      | block4 steps b₁ b₂ b₃ b₄ cw =>
          rcases hit_v with ⟨hvg, hvb4, hlen_cw, ho1, he1, ho2, he2, ho3, he3, ho4, he4⟩
          obtain ⟨b₁', b₂', b₃', b₄', ds4, st1, hbe4, hmp4, S1⟩ :=
            S.appendGadget4 steps hvg b₁ b₂ b₃ b₄ hvb4 cw hlen_cw
              ho1 he1 ho2 he2 ho3 he3 ho4 he4
              (by dsimp [Stage1Item.branches] at hi_bound; omega)
              (by dsimp [Stage1Item.parWord] at hs_bound; omega)
          obtain ⟨B_r, ds_r, st2, hbe_r, hmap_r, S2⟩ := runPlan_aux rest S1 hrest_v
            (by rw [List.length_append]; dsimp [Stage1Item.branches] at hi_bound ⊢; omega)
            (by rw [List.length_append, hmp4.1]; dsimp [Stage1Item.parWord] at hs_bound; omega)
          refine ⟨[b₁', b₂', b₃', b₄'] ++ B_r, ds4 ++ ds_r, st2, hbe4.append hbe_r, ?_, ?_⟩
          · rw [List.map_append, hmp4.2.2, hmap_r]; rfl
          · simpa [List.append_assoc] using S2

/-- **Master Declarative Stage-1 Plan Executor**:
    Reduces any 0-centered labeling proof on `B₀` to constructing a `List Stage1Item`! -/
theorem executeStage1Plan {B₀ : List (List Nat)} (hB₀ : ValidBranches B₀)
    (plan : List Stage1Item)
    (hbe₀ : BranchEquiv B₀ (planBranches plan))
    (hlen_odd : B₀.length % 2 = 1)
    (hvalid : ∀ it ∈ plan, it.Valid)
    (hatt : Attainable (planParWord plan)) :
    HasZeroCenteredGraceful (treeOfBranches B₀ hB₀).numEdges (treeOfBranches B₀ hB₀).toGraph .center := by
  obtain ⟨hBp_val, hlen_sum, hpar_mod⟩ := plan_props plan hvalid
  have hBp_len_eq : (planBranches plan).length = B₀.length := hbe₀.length_eq.symm
  have hBp_odd : (planBranches plan).length % 2 = 1 := by omega
  have hW_odd : (planParWord plan).length % 2 = 1 := by omega
  let m := (planBranches plan).length / 2
  let Q := (planParWord plan).length / 2
  have hm_eq : (planBranches plan).length = 2 * m + 1 := by dsimp [m]; omega
  have hQ_eq : (planParWord plan).length = 2 * Q + 1 := by dsimp [Q]; omega
  let N := (treeOfBranches B₀ hB₀).numEdges
  have hN_plan : N = (treeOfBranches (planBranches plan) hBp_val).numEdges :=
    hbe₀.numEdges_eq hB₀ hBp_val
  have hN_lb : 2 * m + 2 * Q + 3 ≤ N := by
    rw [hN_plan, treeOfBranches_numEdges]
    have hsum_lb := branches_sum_ge_len_sum (planBranches plan) hBp_val
    omega
  obtain ⟨st₀, S₀⟩ := stage1_init m N Q hN_lb
  obtain ⟨B_fin, ds_fin, st_fin, hbe_fin, hmap_fin, S_fin⟩ :=
    runPlan_aux plan S₀ hvalid (by simp [hm_eq]) (by simp [hQ_eq])
  simp only [List.nil_append] at S_fin
  have hbe_tot : BranchEquiv B₀ B_fin := .trans hbe₀ hbe_fin
  have hB_fin_val : ValidBranches B_fin := hbe_tot.valid hB₀
  have hN_fin : N = (treeOfBranches B_fin hB_fin_val).numEdges :=
    hbe_tot.numEdges_eq hB₀ hB_fin_val
  have hB_fin_len : B_fin.length = 2 * m + 1 := by
    rw [← hbe_fin.length_eq]; exact hm_eq
  have hds_fin_len : ds_fin.length = 2 * Q + 1 := by
    have h1 := congrArg List.length hmap_fin
    rw [List.length_map] at h1; omega
  have hzc_fin := S_fin.finish hB_fin_val hB_fin_len hds_fin_len hN_fin
    (by rw [hmap_fin]; exact hatt)
  exact hbe_tot.zeroCentered hB₀ hB_fin_val hzc_fin

/-! ### 5-Comparator Involutive 4-Element Sorting Network -/

abbrev Tuple4 (α : Type) := α × α × α × α

def listOf4 {α : Type} (t : Tuple4 α) : List α :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2]

def mapTuple4 {α β : Type} (f : α → β) (t : Tuple4 α) : Tuple4 β :=
  (f t.1, f t.2.1, f t.2.2.1, f t.2.2.2)

def cStep01 {α : Type} (sw : Bool) (t : Tuple4 α) : Tuple4 α :=
  if sw then (t.2.1, t.1, t.2.2.1, t.2.2.2) else t

def cStep23 {α : Type} (sw : Bool) (t : Tuple4 α) : Tuple4 α :=
  if sw then (t.1, t.2.1, t.2.2.2, t.2.2.1) else t

def cStep02 {α : Type} (sw : Bool) (t : Tuple4 α) : Tuple4 α :=
  if sw then (t.2.2.1, t.2.1, t.1, t.2.2.2) else t

def cStep13 {α : Type} (sw : Bool) (t : Tuple4 α) : Tuple4 α :=
  if sw then (t.1, t.2.2.2, t.2.2.1, t.2.1) else t

def cStep12 {α : Type} (sw : Bool) (t : Tuple4 α) : Tuple4 α :=
  if sw then (t.1, t.2.2.1, t.2.1, t.2.2.2) else t

private def cStep01_lperm {α : Type} (sw : Bool) (t : Tuple4 α) :
    LPerm (listOf4 t) (listOf4 (cStep01 sw t)) := by
  rcases t with ⟨a, b, c, d⟩; cases sw
  · exact LPerm.refl _
  · exact LPerm.swap b a [c, d]

private def cStep23_lperm {α : Type} (sw : Bool) (t : Tuple4 α) :
    LPerm (listOf4 t) (listOf4 (cStep23 sw t)) := by
  rcases t with ⟨a, b, c, d⟩; cases sw
  · exact LPerm.refl _
  · exact .cons a (.cons b (.swap d c []))

private def cStep12_lperm {α : Type} (sw : Bool) (t : Tuple4 α) :
    LPerm (listOf4 t) (listOf4 (cStep12 sw t)) := by
  rcases t with ⟨a, b, c, d⟩; cases sw
  · exact LPerm.refl _
  · exact .cons a (.swap c b [d])

private def cStep02_lperm {α : Type} (sw : Bool) (t : Tuple4 α) :
    LPerm (listOf4 t) (listOf4 (cStep02 sw t)) := by
  rcases t with ⟨a, b, c, d⟩; cases sw
  · exact LPerm.refl _
  · exact .trans (.swap b a [c, d])
      (.trans (.cons b (.swap c a [d])) (.swap c b [a, d]))

private def cStep13_lperm {α : Type} (sw : Bool) (t : Tuple4 α) :
    LPerm (listOf4 t) (listOf4 (cStep13 sw t)) := by
  rcases t with ⟨a, b, c, d⟩; cases sw
  · exact LPerm.refl _
  · exact .trans (.cons a (.swap c b [d]))
      (.trans (.cons a (.cons c (.swap d b []))) (.cons a (.swap d c [b])))

def sort4WithSwitches {α : Type} (key : α → Nat) (t0 : Tuple4 α) :
    Tuple4 α × (Bool × Bool × Bool × Bool × Bool) :=
  let sw1 := !decide (key t0.1 ≤ key t0.2.1)
  let t1 := cStep01 sw1 t0
  let sw2 := !decide (key t1.2.2.1 ≤ key t1.2.2.2)
  let t2 := cStep23 sw2 t1
  let sw3 := !decide (key t2.1 ≤ key t2.2.2.1)
  let t3 := cStep02 sw3 t2
  let sw4 := !decide (key t3.2.1 ≤ key t3.2.2.2)
  let t4 := cStep13 sw4 t3
  let sw5 := !decide (key t4.2.1 ≤ key t4.2.2.1)
  let t5 := cStep12 sw5 t4
  (t5, (sw1, sw2, sw3, sw4, sw5))

def applySwitchesFwd {α : Type} (sws : Bool × Bool × Bool × Bool × Bool) (t : Tuple4 α) : Tuple4 α :=
  cStep12 sws.2.2.2.2 (cStep13 sws.2.2.2.1 (cStep02 sws.2.2.1 (cStep23 sws.2.1 (cStep01 sws.1 t))))

def applySwitchesRev {α : Type} (sws : Bool × Bool × Bool × Bool × Bool) (t : Tuple4 α) : Tuple4 α :=
  cStep01 sws.1 (cStep23 sws.2.1 (cStep02 sws.2.2.1 (cStep13 sws.2.2.2.1 (cStep12 sws.2.2.2.2 t))))

private theorem applySwitches_rev_fwd {α : Type} (sws : Bool × Bool × Bool × Bool × Bool) (t : Tuple4 α) :
    applySwitchesRev sws (applySwitchesFwd sws t) = t := by
  rcases sws with ⟨s1, s2, s3, s4, s5⟩
  rcases t with ⟨a, b, c, d⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> rfl

private theorem mapTuple4_rev {α β : Type} (f : α → β) (sws : Bool × Bool × Bool × Bool × Bool) (t : Tuple4 α) :
    mapTuple4 f (applySwitchesRev sws t) = applySwitchesRev sws (mapTuple4 f t) := by
  rcases sws with ⟨s1, s2, s3, s4, s5⟩
  rcases t with ⟨a, b, c, d⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> rfl

private theorem mapTuple4_fwd {α β : Type} (f : α → β) (sws : Bool × Bool × Bool × Bool × Bool) (t : Tuple4 α) :
    mapTuple4 f (applySwitchesFwd sws t) = applySwitchesFwd sws (mapTuple4 f t) := by
  rcases sws with ⟨s1, s2, s3, s4, s5⟩
  rcases t with ⟨a, b, c, d⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> rfl

private def applySwitchesFwd_lperm {α : Type} (sws : Bool × Bool × Bool × Bool × Bool) (t : Tuple4 α) :
    LPerm (listOf4 t) (listOf4 (applySwitchesFwd sws t)) :=
  .trans (cStep01_lperm sws.1 t)
    (.trans (cStep23_lperm sws.2.1 _)
      (.trans (cStep02_lperm sws.2.2.1 _)
        (.trans (cStep13_lperm sws.2.2.2.1 _)
          (cStep12_lperm sws.2.2.2.2 _))))

private def applySwitchesRev_lperm {α : Type} (sws : Bool × Bool × Bool × Bool × Bool) (t : Tuple4 α) :
    LPerm (listOf4 t) (listOf4 (applySwitchesRev sws t)) :=
  .trans (cStep12_lperm sws.2.2.2.2 t)
    (.trans (cStep13_lperm sws.2.2.2.1 _)
      (.trans (cStep02_lperm sws.2.2.1 _)
        (.trans (cStep23_lperm sws.2.1 _)
          (cStep01_lperm sws.1 _))))

private theorem sort4WithSwitches_eq_sort4Codes {α : Type} (key : α → Nat) (t : Tuple4 α) :
    (sort4WithSwitches key t).1 = applySwitchesFwd (sort4WithSwitches key t).2 t ∧
    mapTuple4 key (sort4WithSwitches key t).1 = sort4Codes (key t.1) (key t.2.1) (key t.2.2.1) (key t.2.2.2) := by
  rcases t with ⟨x0, x1, x2, x3⟩
  refine ⟨rfl, ?_⟩
  unfold sort4WithSwitches sort4Codes
  dsimp only
  let t0 : Tuple4 α := (x0, x1, x2, x3)
  let t1 := cStep01 (!decide (key t0.1 ≤ key t0.2.1)) t0
  have e1 : sort2Nat (key x0) (key x1) = (key t1.1, key t1.2.1) ∧
      key x2 = key t1.2.2.1 ∧ key x3 = key t1.2.2.2 := by
    dsimp [t1, t0, cStep01]; by_cases h : key x0 ≤ key x1 <;> simp [sort2Nat, h]
  conv => rhs; rw [e1.1, e1.2.1, e1.2.2]
  dsimp only
  let t2 := cStep23 (!decide (key t1.2.2.1 ≤ key t1.2.2.2)) t1
  have e2 : sort2Nat (key t1.2.2.1) (key t1.2.2.2) = (key t2.2.2.1, key t2.2.2.2) ∧
      key t1.1 = key t2.1 ∧ key t1.2.1 = key t2.2.1 := by
    dsimp [t2, cStep23]; by_cases h : key t1.2.2.1 ≤ key t1.2.2.2 <;> simp [sort2Nat, h]
  conv => rhs; rw [e2.1, e2.2.1, e2.2.2]
  dsimp only
  let t3 := cStep02 (!decide (key t2.1 ≤ key t2.2.2.1)) t2
  have e3 : sort2Nat (key t2.1) (key t2.2.2.1) = (key t3.1, key t3.2.2.1) ∧
      key t2.2.1 = key t3.2.1 ∧ key t2.2.2.2 = key t3.2.2.2 := by
    dsimp [t3, cStep02]; by_cases h : key t2.1 ≤ key t2.2.2.1 <;> simp [sort2Nat, h]
  conv => rhs; rw [e3.1, e3.2.1, e3.2.2]
  dsimp only
  let t4 := cStep13 (!decide (key t3.2.1 ≤ key t3.2.2.2)) t3
  have e4 : sort2Nat (key t3.2.1) (key t3.2.2.2) = (key t4.2.1, key t4.2.2.2) ∧
      key t3.1 = key t4.1 ∧ key t3.2.2.1 = key t4.2.2.1 := by
    dsimp [t4, cStep13]; by_cases h : key t3.2.1 ≤ key t3.2.2.2 <;> simp [sort2Nat, h]
  conv => rhs; rw [e4.1, e4.2.1, e4.2.2]
  dsimp only
  let t5 := cStep12 (!decide (key t4.2.1 ≤ key t4.2.2.1)) t4
  have e5 : sort2Nat (key t4.2.1) (key t4.2.2.1) = (key t5.2.1, key t5.2.2.1) ∧
      key t4.1 = key t5.1 ∧ key t4.2.2.2 = key t5.2.2.2 := by
    dsimp [t5, cStep12]; by_cases h : key t4.2.1 ≤ key t4.2.2.1 <;> simp [sort2Nat, h]
  conv => rhs; rw [e5.1, e5.2.1, e5.2.2]
  rfl

/-- **Universal 4-Element Alignment by Key**:
    Whenever `(key s.1, ...)` and `(key2 g.1, ...)` have the same `sort4Codes`, `s` permutes
    via `LPerm` to `s'` with `mapTuple4 key s' = mapTuple4 key2 g`! -/
theorem alignTuple4ByKey {α β : Type} (key : α → Nat) (key2 : β → Nat)
    (s : Tuple4 α) (g : Tuple4 β)
    (hsort : sort4Codes (key s.1) (key s.2.1) (key s.2.2.1) (key s.2.2.2) =
             sort4Codes (key2 g.1) (key2 g.2.1) (key2 g.2.2.1) (key2 g.2.2.2)) :
    ∃ s' : Tuple4 α,
      Nonempty (LPerm (listOf4 s) (listOf4 s')) ∧
      mapTuple4 key s' = mapTuple4 key2 g := by
  let resS := sort4WithSwitches key s
  let resG := sort4WithSwitches key2 g
  obtain ⟨hS_fwd, hS_codes⟩ := sort4WithSwitches_eq_sort4Codes key s
  obtain ⟨hG_fwd, hG_codes⟩ := sort4WithSwitches_eq_sort4Codes key2 g
  let s' := applySwitchesRev resG.2 resS.1
  have hlp1 : LPerm (listOf4 s) (listOf4 resS.1) := by
    dsimp [resS]; rw [hS_fwd]; exact applySwitchesFwd_lperm resS.2 s
  have hlp2 : LPerm (listOf4 resS.1) (listOf4 s') :=
    applySwitchesRev_lperm resG.2 resS.1
  refine ⟨s', ⟨.trans hlp1 hlp2⟩, ?_⟩
  dsimp [s', resS, resG]
  rw [mapTuple4_rev, hS_codes, hsort, ← hG_codes, hG_fwd, mapTuple4_fwd, applySwitches_rev_fwd]

/-! ## 3. Proof of Theorem T_6^{(4t, 2)} (`theorem_T6_4t_2_zeroCentered`) -/

private theorem allPerms4_sorted_ok :
    allPerms4.all (fun π => decide (sort4Codes π.1 π.2.1 π.2.2.1 π.2.2.2 = (0, 1, 2, 3))) = true := by
  decide

private theorem getB4_perm (b₀ b₁ b₂ b₃ : List Nat) (π : Nat × Nat × Nat × Nat)
    (hπ : π ∈ allPerms4) :
    let blk : Tuple4 (List Nat) := (b₀, b₁, b₂, b₃)
    let getB := fun k => match k with | 0 => b₀ | 1 => b₁ | 2 => b₂ | _ => b₃
    BranchEquiv (listOf4 blk) [getB π.1, getB π.2.1, getB π.2.2.1, getB π.2.2.2] := by
  intro blk getB
  have hsort_π : sort4Codes π.1 π.2.1 π.2.2.1 π.2.2.2 = (0, 1, 2, 3) :=
    of_decide_eq_true (List.all_eq_true.mp allPerms4_sorted_ok π hπ)
  have hπ_lt : π.1 < 4 ∧ π.2.1 < 4 ∧ π.2.2.1 < 4 ∧ π.2.2.2 < 4 := by
    have hall : allPerms4.all (fun p => decide (p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2.1 < 4 ∧ p.2.2.2 < 4)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall π hπ)
  let tagged : Tuple4 (Nat × List Nat) := ((0, b₀), (1, b₁), (2, b₂), (3, b₃))
  have hsort_tag : sort4Codes (Prod.fst tagged.1) (Prod.fst tagged.2.1)
      (Prod.fst tagged.2.2.1) (Prod.fst tagged.2.2.2) =
      sort4Codes (id π.1) (id π.2.1) (id π.2.2.1) (id π.2.2.2) := by
    dsimp [tagged, id]; rw [hsort_π]; rfl
  obtain ⟨s', ⟨hlp⟩, hkeys⟩ := alignTuple4ByKey Prod.fst id tagged π hsort_tag
  have hmem_tag : ∀ x ∈ listOf4 s', x.1 < 4 ∧ x.2 = getB x.1 := by
    intro x hx
    have hx0 : x ∈ listOf4 tagged := hlp.mem_iff.mpr hx
    simp only [tagged, listOf4, List.mem_cons, List.not_mem_nil, or_false] at hx0
    rcases hx0 with rfl | rfl | rfl | rfl
    · exact ⟨by dsimp; decide, rfl⟩
    · exact ⟨by dsimp; decide, rfl⟩
    · exact ⟨by dsimp; decide, rfl⟩
    · exact ⟨by dsimp; decide, rfl⟩
  rcases s' with ⟨p0, p1, p2, p3⟩
  dsimp [mapTuple4, id] at hkeys
  injection hkeys with hk0 hrest1
  injection hrest1 with hk1 hrest2
  injection hrest2 with hk2 hk3
  have hb0 := (hmem_tag p0 (by simp [listOf4])).2
  have hb1 := (hmem_tag p1 (by simp [listOf4])).2
  have hb2 := (hmem_tag p2 (by simp [listOf4])).2
  have hb3 := (hmem_tag p3 (by simp [listOf4])).2
  rw [hk0] at hb0; rw [hk1] at hb1; rw [hk2] at hb2; rw [hk3] at hb3
  have hmap_lp := hlp.map Prod.snd
  dsimp [tagged, listOf4, List.map] at hmap_lp
  rw [hb0, hb1, hb2, hb3] at hmap_lp
  exact .perm hmap_lp

private theorem mkSize2BlockItem (b₀ b₁ b₂ b₃ : List Nat)
    (hvb : ValidBranches [b₀, b₁, b₂, b₃])
    (hlen2 : b₀.length = 2 ∧ b₁.length = 2 ∧ b₂.length = 2 ∧ b₃.length = 2)
    (w8 : List StarParity) (hw8_len : w8.length = 8)
    (hmatch : g4MatchesTuple w8 (countE b₀, countE b₁, countE b₂, countE b₃) = true) :
    ∃ it : Stage1Item,
      BranchEquiv [b₀, b₁, b₂, b₃] it.branches ∧
      it.parWord = w8 ∧
      it.Valid := by
  unfold g4MatchesTuple at hmatch
  simp only [List.any_eq_true, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨gIdx, hg_mem, π, hπ_mem, he1, he2, he3, he4⟩
  let g : Fin 4 := ⟨gIdx % 4, Nat.mod_lt _ (by decide)⟩
  have hg4_ok := List.all_eq_true.mp checkG4Valid_true g (mem_fin4_list g)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg4_ok
  rcases hg4_ok with ⟨hvg, hgw_len, hf1, hf2, hf3, hf4⟩
  let getB := fun k => match k with | 0 => b₀ | 1 => b₁ | 2 => b₂ | _ => b₃
  have hbe := getB4_perm b₀ b₁ b₂ b₃ π hπ_mem
  have hvb' : ValidBranches [getB π.1, getB π.2.1, getB π.2.2.1, getB π.2.2.2] := hbe.valid hvb
  have hget_e : ∀ k, countE (getB k) = getTuple4 (countE b₀, countE b₁, countE b₂, countE b₃) k := by
    intro k; rcases k with _ | _ | _ | _ <;> rfl
  have hget_len : ∀ k, (getB k).length = 2 := by
    intro k; rcases k with _ | _ | _ | _ <;> simp [getB, hlen2.1, hlen2.2.1, hlen2.2.2.1, hlen2.2.2.2]
  let gw := gadgetWord (g4Steps g)
  have hgw_cw : gw.length = w8.length := hgw_len.trans hw8_len.symm
  have hd1 := (demandOf_length_filter 1 gw w8 hgw_cw).trans hf1
  have hd2 := (demandOf_length_filter 2 gw w8 hgw_cw).trans hf2
  have hd3 := (demandOf_length_filter 3 gw w8 hgw_cw).trans hf3
  have hd4 := (demandOf_length_filter 4 gw w8 hgw_cw).trans hf4
  refine ⟨.block4 (g4Steps g) (getB π.1) (getB π.2.1) (getB π.2.2.1) (getB π.2.2.2) w8,
    hbe, rfl, hvg, hvb', hgw_cw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := countO_add_countE (getB π.1); have h2 := (countPar_total (demandOf 1 gw w8)).trans hd1
    rw [hget_len, hget_e, ← he1] at h1; dsimp only [gw, g] at h1 h2 ⊢; omega
  · rw [hget_e]; exact he1.symm
  · have h1 := countO_add_countE (getB π.2.1); have h2 := (countPar_total (demandOf 2 gw w8)).trans hd2
    rw [hget_len, hget_e, ← he2] at h1; dsimp only [gw, g] at h1 h2 ⊢; omega
  · rw [hget_e]; exact he2.symm
  · have h1 := countO_add_countE (getB π.2.2.1); have h2 := (countPar_total (demandOf 3 gw w8)).trans hd3
    rw [hget_len, hget_e, ← he3] at h1; dsimp only [gw, g] at h1 h2 ⊢; omega
  · rw [hget_e]; exact he3.symm
  · have h1 := countO_add_countE (getB π.2.2.2); have h2 := (countPar_total (demandOf 4 gw w8)).trans hd4
    rw [hget_len, hget_e, ← he4] at h1; dsimp only [gw, g] at h1 h2 ⊢; omega
  · rw [hget_e]; exact he4.symm

private theorem mem_allTuples012 {e1 e2 e3 e4 : Nat}
    (h1 : e1 ≤ 2) (h2 : e2 ≤ 2) (h3 : e3 ≤ 2) (h4 : e4 ≤ 2) :
    (e1, e2, e3, e4) ∈ allTuples012 := by
  have he1 : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 := by omega
  have he2 : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 := by omega
  have he3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 := by omega
  have he4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 := by omega
  rcases he1 with rfl | rfl | rfl <;>
  rcases he2 with rfl | rfl | rfl <;>
  rcases he3 with rfl | rfl | rfl <;>
  rcases he4 with rfl | rfl | rfl <;> decide

private theorem mem_allWords5 (p3 p4 p5 p6 p7 : StarParity) :
    [p3, p4, p5, p6, p7] ∈ allWords5 := by
  cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> decide

private theorem g4Matches_of_odd_q (w8 : List StarParity) (hw8 : w8.length = 8)
    (e1 e2 e3 e4 : Nat) (h1 : e1 ≤ 2) (h2 : e2 ≤ 2) (h3 : e3 ≤ 2) (h4 : e4 ≤ 2)
    (hodd : (countPar .e w8) % 2 = 1)
    (hsum : e1 + e2 + e3 + e4 = countPar .e w8) :
    g4MatchesTuple w8 (e1, e2, e3, e4) = true := by
  match w8, hw8, hodd, hsum with
  | [p0, p1, p2, p3, p4, p5, p6, p7], _, hodd, hsum =>
      have hpre := checkOddQForPre3_all p0 p1 p2
      unfold checkOddQForPre3 at hpre
      have hsfx := List.all_eq_true.mp hpre [p3, p4, p5, p6, p7] (mem_allWords5 p3 p4 p5 p6 p7)
      dsimp only [List.cons_append, List.nil_append] at hsfx
      have hq_beq : (countPar .e [p0, p1, p2, p3, p4, p5, p6, p7] % 2 == 1) = true :=
        beq_iff_eq.mpr hodd
      rw [hq_beq, ite_true_s62 rfl] at hsfx
      have htup := List.all_eq_true.mp hsfx (e1, e2, e3, e4) (mem_allTuples012 h1 h2 h3 h4)
      have hs_beq : (e1 + e2 + e3 + e4 == countPar .e [p0, p1, p2, p3, p4, p5, p6, p7]) = true :=
        beq_iff_eq.mpr hsum
      rw [hs_beq, ite_true_s62 rfl] at htup
      exact htup
  | [], hw8, _, _ | [_], hw8, _, _ | [_, _], hw8, _, _ | [_, _, _], hw8, _, _
  | [_, _, _, _], hw8, _, _ | [_, _, _, _, _], hw8, _, _ | [_, _, _, _, _, _], hw8, _, _
  | [_, _, _, _, _, _, _], hw8, _, _ | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hw8, _, _ =>
      simp at hw8; try omega

private abbrev Block4 := List Nat × List Nat × List Nat × List Nat

private def block4List (blk : Block4) : List (List Nat) :=
  [blk.1, blk.2.1, blk.2.2.1, blk.2.2.2]

private def block4Q (blk : Block4) : Nat :=
  countE blk.1 + countE blk.2.1 + countE blk.2.2.1 + countE blk.2.2.2

private def ValidBlock4 (blk : Block4) : Prop :=
  ValidBranches (block4List blk) ∧
  blk.1.length = 2 ∧ blk.2.1.length = 2 ∧ blk.2.2.1.length = 2 ∧ blk.2.2.2.length = 2

private theorem block4_e_bounds {blk : Block4} (hv : ValidBlock4 blk) :
    countE blk.1 ≤ 2 ∧ countE blk.2.1 ≤ 2 ∧ countE blk.2.2.1 ≤ 2 ∧ countE blk.2.2.2 ≤ 2 ∧
    block4Q blk ≤ 8 := by
  have h1 := countO_add_countE blk.1; have h2 := countO_add_countE blk.2.1
  have h3 := countO_add_countE blk.2.2.1; have h4 := countO_add_countE blk.2.2.2
  rcases hv with ⟨_, l1, l2, l3, l4⟩
  dsimp [block4Q]; omega

private theorem chunkIntoBlocks4 : (t : Nat) → (B : List (List Nat)) →
    ValidBranches B → (∀ s ∈ B, s.length = 2) → B.length = 4 * t →
    ∃ blks : List Block4,
      B = blks.flatMap block4List ∧ (∀ blk ∈ blks, ValidBlock4 blk)
  | 0, B, _, _, hlen => by
      cases B with
      | nil => exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons _ _ => simp at hlen
  | t + 1, b0 :: b1 :: b2 :: b3 :: rest, hvb, h2, hlen => by
      obtain ⟨blks_r, heq_r, hv_r⟩ := chunkIntoBlocks4 t rest
        (fun s hs => hvb s (by simp [hs]))
        (fun s hs => h2 s (by simp [hs]))
        (by simp at hlen; omega)
      let blk0 : Block4 := (b0, b1, b2, b3)
      have hv0 : ValidBlock4 blk0 :=
        ⟨fun s hs => hvb s (by dsimp [blk0, block4List] at hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> simp),
         h2 b0 (by simp), h2 b1 (by simp), h2 b2 (by simp), h2 b3 (by simp)⟩
      refine ⟨blk0 :: blks_r, by rw [List.flatMap_cons, ← heq_r]; rfl, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hr
      · exact hv0
      · exact hv_r b hr
  | _ + 1, [], _, _, hlen => by simp at hlen
  | _ + 1, [_], _, _, hlen => by simp at hlen; omega
  | _ + 1, [_, _], _, _, hlen => by simp at hlen; omega
  | _ + 1, [_, _, _], _, _, hlen => by simp at hlen; omega

private theorem flatMap_block4List_lperm : {l₁ l₂ : List Block4} →
    LPerm l₁ l₂ → BranchEquiv (l₁.flatMap block4List) (l₂.flatMap block4List)
  | _, _, .nil => .refl []
  | _, _, .cons b h => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (BranchEquiv.refl (block4List b)).append (flatMap_block4List_lperm h)
  | _, _, .swap x y rest => by
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons]
      have hcomm : LPerm (block4List y ++ block4List x) (block4List x ++ block4List y) :=
        LPerm.appendComm (block4List y) (block4List x)
      have hassoc1 : block4List y ++ (block4List x ++ rest.flatMap block4List) =
          (block4List y ++ block4List x) ++ rest.flatMap block4List := by simp [List.append_assoc]
      have hassoc2 : block4List x ++ (block4List y ++ rest.flatMap block4List) =
          (block4List x ++ block4List y) ++ rest.flatMap block4List := by simp [List.append_assoc]
      rw [hassoc1, hassoc2]
      exact (BranchEquiv.perm hcomm).append (.refl _)
  | _, _, .trans h₁ h₂ => .trans (flatMap_block4List_lperm h₁) (flatMap_block4List_lperm h₂)

private theorem buildEvenQPlan : (blks : List Block4) →
    (∀ blk ∈ blks, ValidBlock4 blk ∧ block4Q blk % 2 = 0) →
    ∃ plan : List Stage1Item,
      BranchEquiv (blks.flatMap block4List) (planBranches plan) ∧
      (∀ it ∈ plan, it.Valid) ∧
      NiceChain (planParWord plan)
  | [], _ => ⟨[], .refl [], fun _ h => False.elim (List.not_mem_nil h), NiceChain.nil⟩
  | blk :: rest, hall => by
      obtain ⟨hv0, hev0⟩ := hall blk List.mem_cons_self
      obtain ⟨e1_b, e2_b, e3_b, e4_b, hq_le⟩ := block4_e_bounds hv0
      let k := block4Q blk / 2
      have hk_in : k ∈ [0, 1, 2, 3, 4] := mem_01234 (by dsimp [k]; omega)
      have hqe := List.all_eq_true.mp checkQECerts_true k hk_in
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hqe
      rcases hqe with ⟨⟨hns_val, hw8_len, hw8_q⟩, hall_tup⟩
      let w8 := evalStaticAtoms (qeCert k) none
      have hnc_w8 : NiceChain w8 := by
        dsimp [w8, evalStaticAtoms, symAtomsWord]
        rw [List.append_nil]
        unfold symAtomsValid at hns_val
        simp only [Bool.and_eq_true] at hns_val
        exact symNiceList_niceChain zeroVec4 zeroVec4 (qeCert k) hns_val.1
      have hmatch := List.all_eq_true.mp hall_tup (countE blk.1, countE blk.2.1, countE blk.2.2.1, countE blk.2.2.2)
        (mem_allTuples012 e1_b e2_b e3_b e4_b)
      have hsum_eq : (countE blk.1 + countE blk.2.1 + countE blk.2.2.1 + countE blk.2.2.2 == 2 * k) = true :=
        beq_iff_eq.mpr (by dsimp [k, block4Q] at *; omega)
      rw [hsum_eq, ite_true_s62 rfl] at hmatch
      obtain ⟨it0, hbe0, hpw0, hit0_v⟩ :=
        mkSize2BlockItem blk.1 blk.2.1 blk.2.2.1 blk.2.2.2 hv0.1 hv0.2 w8 hw8_len hmatch
      obtain ⟨plan_r, hbe_r, hvr, hnc_r⟩ := buildEvenQPlan rest
        (fun b hb => hall b (List.mem_cons_of_mem _ hb))
      refine ⟨it0 :: plan_r, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, planBranches_cons]; exact hbe0.append hbe_r
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hr
        · exact hit0_v
        · exact hvr x hr
      · rw [planParWord_cons, hpw0]; exact hnc_w8.append hnc_r

private theorem buildOddQPairsPlan : (blks : List Block4) →
    (∀ blk ∈ blks, ValidBlock4 blk ∧ block4Q blk % 2 = 1) →
    ∃ (plan : List Stage1Item) (rem : Option Block4),
      BranchEquiv (blks.flatMap block4List) (planBranches plan ++ (rem.toList.flatMap block4List)) ∧
      (∀ it ∈ plan, it.Valid) ∧
      NiceChain (planParWord plan) ∧
      (∀ b ∈ rem.toList, ValidBlock4 b ∧ block4Q b % 2 = 1)
  | [], _ => ⟨[], none, by simp [planBranches]; exact .refl [], fun _ h => False.elim (List.not_mem_nil h),
      NiceChain.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | [blk1], hall => ⟨[], some blk1, by simp [planBranches]; exact .refl _, fun _ h => False.elim (List.not_mem_nil h),
      NiceChain.nil, fun x hx => by simp at hx; rw [hx]; exact hall blk1 List.mem_cons_self⟩
  | b1 :: b2 :: rest, hall => by
      obtain ⟨hv1, ho1⟩ := hall b1 List.mem_cons_self
      obtain ⟨hv2, ho2⟩ := hall b2 (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨e11, e12, e13, e14, hq1_le⟩ := block4_e_bounds hv1
      obtain ⟨e21, e22, e23, e24, hq2_le⟩ := block4_e_bounds hv2
      let i1 := block4Q b1 / 2
      let i2 := block4Q b2 / 2
      have hi1_in : i1 ∈ [0, 1, 2, 3] := mem_0123 (by dsimp [i1]; omega)
      have hi2_in : i2 ∈ [0, 1, 2, 3] := mem_0123 (by dsimp [i2]; omega)
      have hq2_row := List.all_eq_true.mp (List.all_eq_true.mp checkQ2Certs_true i1 hi1_in) i2 hi2_in
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2_row
      rcases hq2_row with ⟨hns_val, hw16_len, hq_first, hq_second⟩
      let w16 := evalStaticAtoms (q2Cert i1 i2) none
      have hnc_w16 : NiceChain w16 := by
        dsimp [w16, evalStaticAtoms, symAtomsWord]; rw [List.append_nil]
        unfold symAtomsValid at hns_val; simp only [Bool.and_eq_true] at hns_val
        exact symNiceList_niceChain zeroVec4 zeroVec4 (q2Cert i1 i2) hns_val.1
      let w8_1 := w16.take 8
      let w8_2 := w16.drop 8
      have hw8_1_len : w8_1.length = 8 := by dsimp [w8_1, w16] at *; rw [List.length_take]; omega
      have hw8_2_len : w8_2.length = 8 := by dsimp [w8_2, w16] at *; rw [List.length_drop]; omega
      have hm1 := g4Matches_of_odd_q w8_1 hw8_1_len (countE b1.1) (countE b1.2.1) (countE b1.2.2.1) (countE b1.2.2.2)
        e11 e12 e13 e14 (by dsimp [w8_1, w16]; rw [hq_first]; omega) (by dsimp [w8_1, w16]; rw [hq_first]; dsimp [i1, block4Q] at *; omega)
      have hm2 := g4Matches_of_odd_q w8_2 hw8_2_len (countE b2.1) (countE b2.2.1) (countE b2.2.2.1) (countE b2.2.2.2)
        e21 e22 e23 e24 (by dsimp [w8_2, w16]; rw [hq_second]; omega) (by dsimp [w8_2, w16]; rw [hq_second]; dsimp [i2, block4Q] at *; omega)
      obtain ⟨it1, hbe1, hpw1, hit1_v⟩ := mkSize2BlockItem b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 hv1.1 hv1.2 w8_1 hw8_1_len hm1
      obtain ⟨it2, hbe2, hpw2, hit2_v⟩ := mkSize2BlockItem b2.1 b2.2.1 b2.2.2.1 b2.2.2.2 hv2.1 hv2.2 w8_2 hw8_2_len hm2
      obtain ⟨plan_r, rem_r, hbe_r, hvr, hnc_r, hrem_v⟩ := buildOddQPairsPlan rest
        (fun b hb => hall b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
      refine ⟨it1 :: it2 :: plan_r, rem_r, ?_, ?_, ?_, hrem_v⟩
      · rw [List.flatMap_cons, List.flatMap_cons, planBranches_cons, planBranches_cons]
        have hassoc : (it1.branches ++ (it2.branches ++ planBranches plan_r)) ++ rem_r.toList.flatMap block4List =
            it1.branches ++ (it2.branches ++ (planBranches plan_r ++ rem_r.toList.flatMap block4List)) := by
          simp [List.append_assoc]
        rw [hassoc]
        exact hbe1.append (hbe2.append hbe_r)
      · intro x hx; simp at hx; rcases hx with rfl | rfl | hr
        · exact hit1_v
        · exact hit2_v
        · exact hvr x hr
      · rw [planParWord_cons, planParWord_cons, hpw1, hpw2, ← List.append_assoc, List.take_append_drop]
        exact hnc_w16.append hnc_r

private theorem oddItems_props : (B : List (List Nat)) →
    ValidBranches B → (∀ s ∈ B, s.length % 2 = 1) →
    planBranches (B.map Stage1Item.odd) = B ∧
    planParWord (B.map Stage1Item.odd) = parFlat B ∧
    (∀ it ∈ B.map Stage1Item.odd, it.Valid)
  | [], _, _ => ⟨rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | s :: bs, hvb, hodd => by
      obtain ⟨hb_r, hp_r, hv_r⟩ := oddItems_props bs
        (fun t ht => hvb t (List.mem_cons_of_mem _ ht))
        (fun t ht => hodd t (List.mem_cons_of_mem _ ht))
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, planBranches_cons, hb_r]; rfl
      · rw [List.map_cons, planParWord_cons, hp_r, parFlat_cons]; rfl
      · intro it hit
        rcases List.mem_cons.mp hit with rfl | hr
        · exact ⟨fun t ht => by simp at ht; rw [ht]; exact hvb s List.mem_cons_self,
                 hodd s List.mem_cons_self⟩
        · exact hv_r it hr

private theorem filter_even_map_stars : (A : List BranchA) →
    ((A.map BranchA.stars).filter (fun s => decide (s.length % 2 = 0))).length =
      (A.filter (fun b => b.stars.length % 2 = 0)).length
  | [] => rfl
  | b :: bs => by
      dsimp only [List.map_cons, List.filter]
      by_cases h : b.stars.length % 2 = 0
      · simp [h, filter_even_map_stars bs]
      · simp [h, filter_even_map_stars bs]

/-- **Theorem $\mathcal{T}_6^{(4t, 2)}$ (`theorem_T6_4t_2_zeroCentered`)**:
    Every complete diameter-6 tree (`starsB = []`, `∀ b ∈ branchesA, b.p = 0`, arbitrary
    `centerLeaves ≥ 0`) with odd height-3 center degree `D = 4t + (2u + 1)` (`t ≥ 1, u ≥ 0`),
    where `4t` branches have `2` children and `2u + 1` branches have arbitrary positive odd
    child counts, has diameter 6 and admits a 0-centered graceful labeling. -/
theorem theorem_T6_4t_2_zeroCentered (T : Diam6Tree) (t : Nat)
    (ht : 1 ≤ t)
    (hB : T.toRootedH3Tree.starsB = [])
    (hp : ∀ b ∈ T.toRootedH3Tree.branchesA, b.p = 0)
    (hD_odd : T.toRootedH3Tree.branchesA.length % 2 = 1)
    (heven_cnt : (T.toRootedH3Tree.branchesA.filter (fun b => b.stars.length % 2 = 0)).length = 4 * t)
    (heven_two : ∀ b ∈ T.toRootedH3Tree.branchesA, b.stars.length % 2 = 0 → b.stars.length = 2) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  apply lemma2_free_leaf_peeling
  rw [strip_eq_treeOfBranches T.toRootedH3Tree hB hp]
  let A := T.toRootedH3Tree.branchesA
  let B₀ := A.map BranchA.stars
  have hB₀ : ValidBranches B₀ := validBranches_of_complete A
  have hB₀_odd : B₀.length % 2 = 1 := by dsimp [B₀]; rw [List.length_map]; exact hD_odd
  let pEv := fun s : List Nat => decide (s.length % 2 = 0)
  let B_even := B₀.filter pEv
  let B_odd := B₀.filter (fun s => !pEv s)
  have hlp_part : LPerm B₀ (B_even ++ B_odd) := LPerm.filterPartition pEv B₀
  have hvb_ev : ValidBranches B_even :=
    fun s hs => hB₀ s (List.mem_filter.mp hs).1
  have hvb_od : ValidBranches B_odd :=
    fun s hs => hB₀ s (List.mem_filter.mp hs).1
  have hev_len : B_even.length = 4 * t := by
    dsimp [B_even, B₀, pEv]; rw [filter_even_map_stars]; exact heven_cnt
  have hev_2 : ∀ s ∈ B_even, s.length = 2 := by
    intro s hs
    have hmem : s ∈ B₀ := (List.mem_filter.mp hs).1
    have hmod : s.length % 2 = 0 := of_decide_eq_true (List.mem_filter.mp hs).2
    rcases List.mem_map.mp hmem with ⟨b, hbA, rfl⟩
    exact heven_two b hbA hmod
  have hod_1 : ∀ s ∈ B_odd, s.length % 2 = 1 := by
    intro s hs
    have hnot : (!pEv s) = true := (List.mem_filter.mp hs).2
    dsimp [pEv] at hnot
    by_cases he : s.length % 2 = 0
    · simp [he] at hnot
    · omega
  obtain ⟨blks, hBe_eq, hblks_val⟩ := chunkIntoBlocks4 t B_even hvb_ev hev_2 hev_len
  let pQEv := fun blk : Block4 => decide (block4Q blk % 2 = 0)
  let evBlks := blks.filter pQEv
  let odBlks := blks.filter (fun blk => !pQEv blk)
  have hlp_blks : LPerm blks (evBlks ++ odBlks) := LPerm.filterPartition pQEv blks
  have hbe_blks : BranchEquiv B_even (evBlks.flatMap block4List ++ odBlks.flatMap block4List) := by
    rw [hBe_eq, ← List.flatMap_append]
    exact flatMap_block4List_lperm hlp_blks
  obtain ⟨plan_ev, hbe_pev, hv_pev, hnc_pev⟩ := buildEvenQPlan evBlks (fun b hb =>
    ⟨hblks_val b (List.mem_filter.mp hb).1, of_decide_eq_true (List.mem_filter.mp hb).2⟩)
  obtain ⟨plan_q2, remOpt, hbe_pq2, hv_pq2, hnc_pq2, hrem_val⟩ := buildOddQPairsPlan odBlks (fun b hb => by
    have hnot : (!pQEv b) = true := (List.mem_filter.mp hb).2
    dsimp [pQEv] at hnot
    have ho : block4Q b % 2 = 1 := by
      by_cases he : block4Q b % 2 = 0
      · simp [he] at hnot
      · omega
    exact ⟨hblks_val b (List.mem_filter.mp hb).1, ho⟩)
  obtain ⟨B_odd', P_odd, r, hbe_odd, hodd_odd', hpf_odd', hnc_odd, hr_lt4, _⟩ :=
    oddBranches_lemma21 B_odd hod_1
  have hvb_odd' : ValidBranches B_odd' := hbe_odd.valid hvb_od
  obtain ⟨hod_br, hod_pw, hod_v⟩ := oddItems_props B_odd' hvb_odd' hodd_odd'
  -- Reorder `(planBranches plan_ev ++ planBranches plan_q2 ++ rem) ++ B_odd'` so `rem` sits at the very end!
  cases remOpt with
  | none =>
      simp only [Option.toList, List.flatMap_nil, List.append_nil] at hbe_pq2
      let plan := plan_ev ++ plan_q2 ++ B_odd'.map Stage1Item.odd
      have hbe_all : BranchEquiv B₀ (planBranches plan) := by
        dsimp [plan]
        rw [planBranches_append, planBranches_append, hod_br]
        exact .trans (.perm hlp_part) ((BranchEquiv.trans hbe_blks (hbe_pev.append hbe_pq2)).append hbe_odd)
      have hv_all : ∀ it ∈ plan, it.Valid := by
        intro it hit; dsimp [plan] at hit
        rcases List.mem_append.mp hit with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hv_pev it h1
          · exact hv_pq2 it h2
        · exact hod_v it h3
      have hpw_all : planParWord plan = (planParWord plan_ev ++ planParWord plan_q2 ++ P_odd) ++ List.replicate r .e := by
        dsimp [plan]
        rw [planParWord_append, planParWord_append, hod_pw, hpf_odd']
        simp [List.append_assoc]
      have hnc_pre_all : NiceChain (planParWord plan_ev ++ planParWord plan_q2 ++ P_odd) :=
        (hnc_pev.append hnc_pq2).append hnc_odd
      have hatt_all : Attainable (planParWord plan) := by
        rw [hpw_all]
        by_cases hr0 : r = 0
        · subst hr0; simp only [List.replicate_zero, List.append_nil]
          apply hnc_pre_all.2
          intro hnil
          have hlen_pw := (plan_props plan hv_all).2.1
          rw [hpw_all, List.replicate_zero, List.append_nil, hnil, List.length_nil] at hlen_pw
          have hlen_b0 : B₀.length = (planBranches plan).length := hbe_all.length_eq
          have h4_le : 4 ≤ B₀.length := by
            have hpart_len : B₀.length = B_even.length + B_odd.length := by
              rw [hlp_part.length_eq, List.length_append]
            omega
          obtain ⟨s0, hs0_mem⟩ : ∃ s0, s0 ∈ planBranches plan := by
            cases hpb : planBranches plan with
            | nil => rw [hpb, List.length_nil] at hlen_b0; omega
            | cons x _ => exact ⟨x, List.mem_cons_self⟩
          have hs0_ne := ((plan_props plan hv_all).1 s0 hs0_mem).1
          have hpos_s0 : 1 ≤ s0.length := List.length_pos_iff.mpr hs0_ne
          have hle_sum : s0.length ≤ ((planBranches plan).map List.length).sum :=
            le_sum_of_mem_nat (List.mem_map_of_mem hs0_mem)
          omega
        · exact hnc_pre_all.append_att (att_e_rem r (by omega) hr_lt4)
      exact executeStage1Plan hB₀ plan hbe_all hB₀_odd hv_all hatt_all
  | some blkL =>
      have ⟨hvL, hoL⟩ := hrem_val blkL (by simp)
      obtain ⟨eL1, eL2, eL3, eL4, hqL_le⟩ := block4_e_bounds hvL
      let iq := block4Q blkL / 2
      have hiq_in : iq ∈ [0, 1, 2, 3] := mem_0123 (by dsimp [iq]; omega)
      have hr_in : r ∈ [0, 1, 2, 3] := mem_0123 (by omega)
      have hqr_row := List.all_eq_true.mp (List.all_eq_true.mp checkQRCerts_true iq hiq_in) r hr_in
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hqr_row
      rcases hqr_row with ⟨hqr_val, hwL_len, hwL_take, hwL_q⟩
      let ns_qr := (qrCert iq r).1
      let topt_qr := (qrCert iq r).2
      let wL := evalStaticAtoms ns_qr topt_qr
      have hatt_wL : Attainable wL :=
        symAtoms_attainable zeroVec4 zeroVec4 ns_qr topt_qr hqr_val
          (by
            intro h
            have hl : (evalStaticAtoms (qrCert iq r).1 (qrCert iq r).2).length = 0 := by
              simpa [evalStaticAtoms, ns_qr, topt_qr] using congrArg List.length h
            omega)
      let w8L := wL.drop r
      have hw8L_len : w8L.length = 8 := by dsimp [w8L, wL, ns_qr, topt_qr] at *; rw [List.length_drop, hwL_len]; omega
      have hmL := g4Matches_of_odd_q w8L hw8L_len (countE blkL.1) (countE blkL.2.1) (countE blkL.2.2.1) (countE blkL.2.2.2)
        eL1 eL2 eL3 eL4 (by dsimp [w8L, wL, ns_qr, topt_qr]; rw [hwL_q]; omega)
        (by dsimp [w8L, wL, ns_qr, topt_qr]; rw [hwL_q]; dsimp [iq, block4Q] at *; omega)
      obtain ⟨itL, hbeL, hpwL, hitL_v⟩ :=
        mkSize2BlockItem blkL.1 blkL.2.1 blkL.2.2.1 blkL.2.2.2 hvL.1 hvL.2 w8L hw8L_len hmL
      let plan := plan_ev ++ plan_q2 ++ B_odd'.map Stage1Item.odd ++ [itL]
      have hbe_all : BranchEquiv B₀ (planBranches plan) := by
        dsimp [plan]
        have h1 : planBranches [itL] = itL.branches := by simp [planBranches]
        rw [planBranches_append, planBranches_append, planBranches_append, hod_br, h1]
        have hrem_fl : (some blkL).toList.flatMap block4List = block4List blkL := by
          simp [Option.toList, block4List]
        rw [hrem_fl] at hbe_pq2
        have hmid : BranchEquiv B_even (planBranches plan_ev ++ planBranches plan_q2 ++ itL.branches) := by
          have hassoc : planBranches plan_ev ++ (planBranches plan_q2 ++ block4List blkL) =
              planBranches plan_ev ++ planBranches plan_q2 ++ block4List blkL := by simp [List.append_assoc]
          exact .trans hbe_blks (.trans (hbe_pev.append hbe_pq2)
            (by rw [hassoc]; exact (BranchEquiv.refl _).append hbeL))
        have hcomm : BranchEquiv ((planBranches plan_ev ++ planBranches plan_q2 ++ itL.branches) ++ B_odd')
            ((planBranches plan_ev ++ planBranches plan_q2 ++ B_odd') ++ itL.branches) := by
          have ha1 : (planBranches plan_ev ++ planBranches plan_q2 ++ itL.branches) ++ B_odd' =
              (planBranches plan_ev ++ planBranches plan_q2) ++ (itL.branches ++ B_odd') := by simp [List.append_assoc]
          have ha2 : (planBranches plan_ev ++ planBranches plan_q2 ++ B_odd') ++ itL.branches =
              (planBranches plan_ev ++ planBranches plan_q2) ++ (B_odd' ++ itL.branches) := by simp [List.append_assoc]
          rw [ha1, ha2]
          exact (BranchEquiv.refl _).append (.perm (LPerm.appendComm itL.branches B_odd'))
        exact .trans (.perm hlp_part) (.trans (hmid.append hbe_odd) hcomm)
      have hv_all : ∀ it ∈ plan, it.Valid := by
        intro it hit; dsimp [plan] at hit
        rcases List.mem_append.mp hit with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hv_pev it h1
            · exact hv_pq2 it h2
          · exact hod_v it h3
        · simp at h4; subst h4; exact hitL_v
      have hatt_all : Attainable (planParWord plan) := by
        dsimp [plan]
        have h1 : planParWord [itL] = w8L := by simp [planParWord, hpwL]
        rw [planParWord_append, planParWord_append, planParWord_append, hod_pw, hpf_odd', h1]
        have hwL_split : List.replicate r StarParity.e ++ w8L = wL := by
          dsimp [w8L]; rw [← hwL_take]; exact List.take_append_drop r wL
        have hassoc : ((planParWord plan_ev ++ planParWord plan_q2) ++ (P_odd ++ List.replicate r .e)) ++ w8L =
            (planParWord plan_ev ++ planParWord plan_q2 ++ P_odd) ++ (List.replicate r .e ++ w8L) := by
          simp [List.append_assoc]
        rw [hassoc, hwL_split]
        exact ((hnc_pev.append hnc_pq2).append hnc_odd).append_att hatt_wL
      exact executeStage1Plan hB₀ plan hbe_all hB₀_odd hv_all hatt_all

/-! ## 4. Complete-Tree Case of Superdock Conjecture 6.2 (`superdock_conjecture_6_2_zeroCentered`) -/

def classifyEven8 (s : List Nat) : EvenFam8 × Nat × Nat :=
  let a := countO s
  let b := countE s
  if b = 0 then
    if a = 2 then (.F_20, 0, 0) else (.P_40, (a - 4) / 2, 0)
  else if b % 4 = 0 then
    if a = 0 then (.P_04, 0, (b - 4) / 4) else (.P_24, (a - 2) / 2, (b - 4) / 4)
  else if b % 4 = 1 then
    (.P_11, (a - 1) / 2, (b - 1) / 4)
  else if b % 4 = 2 then
    if a = 0 then (.P_02, 0, (b - 2) / 4) else (.P_22, (a - 2) / 2, (b - 2) / 4)
  else
    (.P_13, (a - 1) / 2, (b - 3) / 4)

theorem classifyEven8_spec (s : List Nat) (hne : s ≠ []) (heven : s.length % 2 = 0) :
    let (fam, α, β) := classifyEven8 s
    fam.code < 8 ∧
    countO s = fam.baseO + (if fam.hasO then 2 * α else 0) ∧
    countE s = fam.baseE + (if fam.hasE then 4 * β else 0) := by
  have hpos : 1 ≤ s.length := List.length_pos_iff.mpr hne
  have hsum : countO s + countE s = s.length := countO_add_countE s
  unfold classifyEven8
  dsimp only
  by_cases hb0 : countE s = 0
  · rw [ite_true_s62 hb0]
    by_cases ha2 : countO s = 2
    · rw [ite_true_s62 ha2]; exact ⟨by dsimp; decide, by simp [EvenFam8.baseO, EvenFam8.hasO, ha2], by simp [EvenFam8.baseE, EvenFam8.hasE, hb0]⟩
    · rw [ite_false_s62 ha2]; refine ⟨by dsimp; decide, ?_, by simp [EvenFam8.baseE, EvenFam8.hasE, hb0]⟩
      simp [EvenFam8.baseO, EvenFam8.hasO]; omega
  · rw [ite_false_s62 hb0]
    by_cases hbm0 : countE s % 4 = 0
    · rw [ite_true_s62 hbm0]
      by_cases ha0 : countO s = 0
      · rw [ite_true_s62 ha0]; refine ⟨by dsimp; decide, by simp [EvenFam8.baseO, EvenFam8.hasO, ha0], ?_⟩
        simp [EvenFam8.baseE, EvenFam8.hasE]; omega
      · rw [ite_false_s62 ha0]; refine ⟨by dsimp; decide, ?_, ?_⟩
        · simp [EvenFam8.baseO, EvenFam8.hasO]; omega
        · simp [EvenFam8.baseE, EvenFam8.hasE]; omega
    · rw [ite_false_s62 hbm0]
      by_cases hbm1 : countE s % 4 = 1
      · rw [ite_true_s62 hbm1]; refine ⟨by dsimp; decide, ?_, ?_⟩
        · simp [EvenFam8.baseO, EvenFam8.hasO]; omega
        · simp [EvenFam8.baseE, EvenFam8.hasE]; omega
      · rw [ite_false_s62 hbm1]
        by_cases hbm2 : countE s % 4 = 2
        · rw [ite_true_s62 hbm2]
          by_cases ha0 : countO s = 0
          · rw [ite_true_s62 ha0]; refine ⟨by dsimp; decide, by simp [EvenFam8.baseO, EvenFam8.hasO, ha0], ?_⟩
            simp [EvenFam8.baseE, EvenFam8.hasE]; omega
          · rw [ite_false_s62 ha0]; refine ⟨by dsimp; decide, ?_, ?_⟩
            · simp [EvenFam8.baseO, EvenFam8.hasO]; omega
            · simp [EvenFam8.baseE, EvenFam8.hasE]; omega
        · rw [ite_false_s62 hbm2]; refine ⟨by dsimp; decide, ?_, ?_⟩
          · simp [EvenFam8.baseO, EvenFam8.hasO]; omega
          · simp [EvenFam8.baseE, EvenFam8.hasE]; omega

private theorem evenFam8_code_inj {f g : EvenFam8} (h : f.code = g.code) : f = g := by
  cases f <;> cases g <;> first | rfl | (dsimp [EvenFam8.code] at h; omega)

private theorem sort2Nat_rel (x y : Nat) :
    let p := sort2Nat x y
    (p.1 = x ∧ p.2 = y ∧ x ≤ y) ∨ (p.1 = y ∧ p.2 = x ∧ y < x) := by
  dsimp only [sort2Nat]
  by_cases h : x ≤ y
  · rw [ite_true_s62 h]; exact Or.inl ⟨rfl, rfl, h⟩
  · rw [ite_false_s62 h]; exact Or.inr ⟨rfl, rfl, by omega⟩

private theorem sort4Codes_ordered (c0 c1 c2 c3 : Nat)
    (h0 : c0 < 8) (h1 : c1 < 8) (h2 : c2 < 8) (h3 : c3 < 8) :
    let (t1, t2, t3, t4) := sort4Codes c0 c1 c2 c3
    t1 ≤ t2 ∧ t2 ≤ t3 ∧ t3 ≤ t4 ∧ t4 < 8 := by
  unfold sort4Codes
  have s1 := sort2Nat_rel c0 c1; rcases hp1 : sort2Nat c0 c1 with ⟨a1, b1⟩; rw [hp1] at s1; dsimp only at s1 ⊢
  have s2 := sort2Nat_rel c2 c3; rcases hp2 : sort2Nat c2 c3 with ⟨c1, d1⟩; rw [hp2] at s2; dsimp only at s2 ⊢
  have s3 := sort2Nat_rel a1 c1; rcases hp3 : sort2Nat a1 c1 with ⟨a2, c2⟩; rw [hp3] at s3; dsimp only at s3 ⊢
  have s4 := sort2Nat_rel b1 d1; rcases hp4 : sort2Nat b1 d1 with ⟨b2, d2⟩; rw [hp4] at s4; dsimp only at s4 ⊢
  have s5 := sort2Nat_rel b2 c2; rcases hp5 : sort2Nat b2 c2 with ⟨b3, c3⟩; rw [hp5] at s5; dsimp only at s5 ⊢
  omega

private theorem mem_profKeysHalf {t1 t2 t3 t4 : Nat}
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h34 : t3 ≤ t4) (h4 : t4 < 8) :
    (t1, t2, t3, t4) ∈ profKeysHalf t1 (decide (2 ≤ t2)) := by
  unfold profKeysHalf
  rw [List.mem_flatMap]
  refine ⟨t2, List.mem_range.mpr (by omega), ?_⟩
  have hc1 : (t1 ≤ t2 && (if decide (2 ≤ t2) then decide (2 ≤ t2) else decide (t2 < 2))) = true := by
    by_cases h2 : 2 ≤ t2 <;> simp [h12, h2] <;> omega
  rw [ite_true_s62 hc1, List.mem_flatMap]
  refine ⟨t3, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_true_s62 h23, List.mem_flatMap]
  refine ⟨t4, List.mem_range.mpr h4, ?_⟩
  rw [ite_true_s62 h34]; simp

private theorem lookup_c62_witness (t1 t2 t3 t4 r : Nat)
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h34 : t3 ≤ t4) (h4 : t4 < 8) (hr : r < 4) :
    ∃ wopt : Option (Nat × Nat), checkWitnessOpt t1 t2 t3 t4 r wopt = true := by
  have ht1 : t1 < 8 := by omega
  let hi := decide (2 ≤ t2)
  have hmem_k : (t1, t2, t3, t4) ∈ (getC62ProfWitness t1 hi).map Prod.fst := by
    rw [getC62ProfWitness_keys t1 ht1 hi]
    exact mem_profKeysHalf h12 h23 h34 h4
  rcases List.mem_map.mp hmem_k with ⟨⟨p, w4⟩, hmem_pw, hp_eq⟩
  dsimp at hp_eq; subst hp_eq
  have hw4_ok := List.all_eq_true.mp (getC62ProfWitness_valid t1 ht1 hi) ((t1, t2, t3, t4), w4) hmem_pw
  unfold checkProfileWitness4 at hw4_ok
  simp only [Bool.and_eq_true] at hw4_ok
  rcases hw4_ok with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · exact ⟨w4.1, hr0⟩
  · exact ⟨w4.2.1, hr1⟩
  · exact ⟨w4.2.2.1, hr2⟩
  · exact ⟨w4.2.2.2, hr3⟩

private def fin4_0 : Fin 4 := ⟨0, by decide⟩
private def fin4_1 : Fin 4 := ⟨1, by decide⟩
private def fin4_2 : Fin 4 := ⟨2, by decide⟩
private def fin4_3 : Fin 4 := ⟨3, by decide⟩

private theorem getFam4_0 (g : Tuple4 EvenFam8) : getFam4 g fin4_0 = g.1 := rfl
private theorem getFam4_1 (g : Tuple4 EvenFam8) : getFam4 g fin4_1 = g.2.1 := rfl
private theorem getFam4_2 (g : Tuple4 EvenFam8) : getFam4 g fin4_2 = g.2.2.1 := rfl
private theorem getFam4_3 (g : Tuple4 EvenFam8) : getFam4 g fin4_3 = g.2.2.2 := rfl

private theorem alignEven4ToFams (s₀ s₁ s₂ s₃ : List Nat)
    (hvb : ValidBranches [s₀, s₁, s₂, s₃])
    (hev : s₀.length % 2 = 0 ∧ s₁.length % 2 = 0 ∧ s₂.length % 2 = 0 ∧ s₃.length % 2 = 0)
    (g : Tuple4 EvenFam8)
    (hsort : sortFam4 (classifyEven8 s₀).1 (classifyEven8 s₁).1 (classifyEven8 s₂).1 (classifyEven8 s₃).1 =
             sortFam4 g.1 g.2.1 g.2.2.1 g.2.2.2) :
    ∃ (b : Tuple4 (List Nat)) (aVec bVec : Fin 4 → Nat),
      BranchEquiv [s₀, s₁, s₂, s₃] (listOf4 b) ∧
      ValidBranches (listOf4 b) ∧
      (countO b.1 = (getFam4 g fin4_0).baseO + (if (getFam4 g fin4_0).hasO then 2 * aVec fin4_0 else 0) ∧
       countE b.1 = (getFam4 g fin4_0).baseE + (if (getFam4 g fin4_0).hasE then 4 * bVec fin4_0 else 0)) ∧
      (countO b.2.1 = (getFam4 g fin4_1).baseO + (if (getFam4 g fin4_1).hasO then 2 * aVec fin4_1 else 0) ∧
       countE b.2.1 = (getFam4 g fin4_1).baseE + (if (getFam4 g fin4_1).hasE then 4 * bVec fin4_1 else 0)) ∧
      (countO b.2.2.1 = (getFam4 g fin4_2).baseO + (if (getFam4 g fin4_2).hasO then 2 * aVec fin4_2 else 0) ∧
       countE b.2.2.1 = (getFam4 g fin4_2).baseE + (if (getFam4 g fin4_2).hasE then 4 * bVec fin4_2 else 0)) ∧
      (countO b.2.2.2 = (getFam4 g fin4_3).baseO + (if (getFam4 g fin4_3).hasO then 2 * aVec fin4_3 else 0) ∧
       countE b.2.2.2 = (getFam4 g fin4_3).baseE + (if (getFam4 g fin4_3).hasE then 4 * bVec fin4_3 else 0)) := by
  obtain ⟨b_tup, ⟨hlp⟩, hcodes⟩ :=
    alignTuple4ByKey (fun x => (classifyEven8 x).1.code) EvenFam8.code (s₀, s₁, s₂, s₃) g hsort
  have hbe : BranchEquiv [s₀, s₁, s₂, s₃] (listOf4 b_tup) := .perm hlp
  have hvb' : ValidBranches (listOf4 b_tup) := hbe.valid hvb
  have hev' : ∀ x ∈ listOf4 b_tup, x.length % 2 = 0 := by
    intro x hx
    have hx0 := hlp.mem_iff.mpr hx
    simp [listOf4] at hx0
    rcases hx0 with rfl | rfl | rfl | rfl
    · exact hev.1
    · exact hev.2.1
    · exact hev.2.2.1
    · exact hev.2.2.2
  rcases b_tup with ⟨b0, b1, b2, b3⟩
  dsimp [mapTuple4] at hcodes
  injection hcodes with hc0 hr1
  injection hr1 with hc1 hr2
  injection hr2 with hc2 hc3
  have hf0 := evenFam8_code_inj hc0
  have hf1 := evenFam8_code_inj hc1
  have hf2 := evenFam8_code_inj hc2
  have hf3 := evenFam8_code_inj hc3
  let getB := fun k => match k with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
  let aVec : Fin 4 → Nat := fun i => (classifyEven8 (getB i.val)).2.1
  let bVec : Fin 4 → Nat := fun i => (classifyEven8 (getB i.val)).2.2
  refine ⟨(b0, b1, b2, b3), aVec, bVec, hbe, hvb', ?_, ?_, ?_, ?_⟩
  · have hsp := classifyEven8_spec b0 (hvb' b0 (by simp [listOf4])).1 (hev' b0 (by simp [listOf4]))
    rw [getFam4_0, ← hf0]; exact hsp.2
  · have hsp := classifyEven8_spec b1 (hvb' b1 (by simp [listOf4])).1 (hev' b1 (by simp [listOf4]))
    rw [getFam4_1, ← hf1]; exact hsp.2
  · have hsp := classifyEven8_spec b2 (hvb' b2 (by simp [listOf4])).1 (hev' b2 (by simp [listOf4]))
    rw [getFam4_2, ← hf2]; exact hsp.2
  · have hsp := classifyEven8_spec b3 (hvb' b3 (by simp [listOf4])).1 (hev' b3 (by simp [listOf4]))
    rw [getFam4_3, ← hf3]; exact hsp.2

private theorem gw_nonempty_of_valid : {steps : List (Nat × Nat)} →
    validGSteps steps = true → 2 ≤ (gadgetWord steps).length
  | [], h => by simp [validGSteps, validGStepsAux] at h
  | [(v, extra)], h => by
      simp only [validGSteps, validGStepsAux, decide_eq_true_eq] at h
      rcases h with ⟨_, _, _, h14, _, _⟩
      cases h14
  | (v, extra) :: next :: rest, h => by
      obtain ⟨_, h2qr, _⟩ := gadgetWord_props h
      simp only [validGSteps, validGStepsAux, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨_, _, hv1, hv4, _, hv_ne, hdep⟩, _⟩
      have hv24 : v = 2 ∨ v = 4 := by omega
      have hqr : 1 ≤ (qrOwners 0 1 ((v, extra) :: next :: rest)).length := by
        rcases hv24 with rfl | rfl <;> (dsimp [qrOwners, stepQr, gHigher, natDist]; simp; omega)
      omega

/-- Soundness of a single verified `C62Row` (`FIRST` or `LAST`) on any 4 classified even branches
    and reduced odd branches `(B_odd', P_odd, r)`. -/
private theorem c62Row_execute {B₀ : List (List Nat)} (hB₀ : ValidBranches B₀)
    (hB₀_odd : B₀.length % 2 = 1)
    (s₀ s₁ s₂ s₃ : List Nat)
    (hvb4 : ValidBranches [s₀, s₁, s₂, s₃])
    (hev4 : s₀.length % 2 = 0 ∧ s₁.length % 2 = 0 ∧ s₂.length % 2 = 0 ∧ s₃.length % 2 = 0)
    (B_odd' : List (List Nat)) (P_odd : List StarParity) (r : Nat)
    (hvb_odd' : ValidBranches B_odd')
    (hodd_odd' : ∀ s ∈ B_odd', s.length % 2 = 1)
    (hpf_odd' : parFlat B_odd' = P_odd ++ List.replicate r .e)
    (hnc_odd : NiceChain P_odd)
    (hr_lt4 : r < 4)
    (hbe_part : BranchEquiv B₀ ([s₀, s₁, s₂, s₃] ++ B_odd'))
    (row : C62Row)
    (hrow_ok : checkC62Row row = true)
    (hsort_eq : sortFam4 (classifyEven8 s₀).1 (classifyEven8 s₁).1 (classifyEven8 s₂).1 (classifyEven8 s₃).1 =
                sortFam4 row.fams.1 row.fams.2.1 row.fams.2.2.1 row.fams.2.2.2)
    (hcov_r : rowCoversR row r = true) :
    HasZeroCenteredGraceful (treeOfBranches B₀ hB₀).numEdges (treeOfBranches B₀ hB₀).toGraph .center := by
  obtain ⟨b_tup, aVec, bVec, hbe4, hvb_btup, hb0, hb1, hb2, hb3⟩ :=
    alignEven4ToFams s₀ s₁ s₂ s₃ hvb4 hev4 row.fams hsort_eq
  unfold checkC62Row at hrow_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow_ok
  rcases hrow_ok with ⟨⟨⟨⟨⟨⟨⟨hvg0, hlen0⟩, hmode_ok⟩, hbase_cnt⟩, hv_sites⟩, hv_vars⟩, hsym_val⟩, hsym_eq⟩
  obtain ⟨hpar_ops, hextra_cnt⟩ := checkPumpVarsMatchFams_sound aVec bVec row.fams row.pumpOps hv_vars
  let sites := row.pumpOps.map Prod.fst
  let deltas := row.pumpOps.map (fun (_, vk) => vk.evalDelta aVec bVec)
  have hzip_eq : List.zip sites deltas = evalPumpOps aVec bVec row.pumpOps := by
    dsimp [sites, deltas, evalPumpOps]
    induction row.pumpOps with
    | nil => rfl
    | cons x xs ih => simp [ih]
  obtain ⟨hvg', hlen', _, hcnt_pumped⟩ :=
    pumpGOps_sound hvg0 hlen0 sites deltas (by simp [sites, deltas]) hv_sites
  rw [hzip_eq] at hvg' hlen' hcnt_pumped
  let steps' := applyPumpSteps row.steps (evalPumpOps aVec bVec row.pumpOps)
  let cw' := applyPumpCW row.cw0 (evalPumpOps aVec bVec row.pumpOps)
  have hcw'_eval : evalSymWord aVec bVec (applyPumpSym (row.cw0.map litOfPar) row.pumpOps) = cw' :=
    evalSymWord_applyPumpSym aVec bVec row.cw0 row.pumpOps hlen0 hv_sites hpar_ops
  have hcw'_ge2 : 2 ≤ cw'.length := by rw [← hlen']; exact gw_nonempty_of_valid hvg'
  -- Verify `Stage1Item.block4` validity for `b_tup`!
  have hit4_valid : (Stage1Item.block4 steps' b_tup.1 b_tup.2.1 b_tup.2.2.1 b_tup.2.2.2 cw').Valid := by
    have hbase0 := hbase_cnt fin4_0 (by decide); have hbase1 := hbase_cnt fin4_1 (by decide)
    have hbase2 := hbase_cnt fin4_2 (by decide); have hbase3 := hbase_cnt fin4_3 (by decide)
    have hex0 := hextra_cnt fin4_0; have hex1 := hextra_cnt fin4_1
    have hex2 := hextra_cnt fin4_2; have hex3 := hextra_cnt fin4_3
    have hi0 : fin4_0.val + 1 = 1 := rfl; have hi1 : fin4_1.val + 1 = 2 := rfl
    have hi2 : fin4_2.val + 1 = 3 := rfl; have hi3 : fin4_3.val + 1 = 4 := rfl
    rw [hi0] at hbase0 hex0; rw [hi1] at hbase1 hex1
    rw [hi2] at hbase2 hex2; rw [hi3] at hbase3 hex3
    have hp0 := hcnt_pumped 1; have hp1 := hcnt_pumped 2
    have hp2 := hcnt_pumped 3; have hp3 := hcnt_pumped 4
    dsimp only [Stage1Item.Valid, listOf4, steps', cw'] at hvb_btup ⊢
    exact ⟨hvg', hvb_btup, hlen',
      by rw [hb0.1, hp0.1, hbase0.1, hex0.1], by rw [hb0.2, hp0.2, hbase0.2, hex0.2],
      by rw [hb1.1, hp1.1, hbase1.1, hex1.1], by rw [hb1.2, hp1.2, hbase1.2, hex1.2],
      by rw [hb2.1, hp2.1, hbase2.1, hex2.1], by rw [hb2.2, hp2.2, hbase2.2, hex2.2],
      by rw [hb3.1, hp3.1, hbase3.1, hex3.1], by rw [hb3.2, hp3.2, hbase3.2, hex3.2]⟩
  obtain ⟨hod_br, hod_pw, hod_v⟩ := oddItems_props B_odd' hvb_odd' hodd_odd'
  let it4 := Stage1Item.block4 steps' b_tup.1 b_tup.2.1 b_tup.2.2.1 b_tup.2.2.2 cw'
  cases hfirst : row.isFirst with
  | true =>
      -- FIRST mode: `shift = 0`, `row.termAtom = none`, `NiceChain cw'`!
      rw [hfirst] at hmode_ok hsym_eq
      simp only [ite_true, decide_eq_true_eq, List.replicate_zero, List.nil_append] at hmode_ok hsym_eq
      have hnc_cw' : NiceChain cw' := by
        rw [← hcw'_eval, ← hsym_eq]
        dsimp [symAtomsWord]; rw [hmode_ok, List.append_nil]
        unfold symAtomsValid at hsym_val; simp only [Bool.and_eq_true] at hsym_val
        exact symNiceList_niceChain aVec bVec row.niceAtoms hsym_val.1
      let plan := it4 :: B_odd'.map Stage1Item.odd
      have hbe_all : BranchEquiv B₀ (planBranches plan) := by
        dsimp [plan]; rw [planBranches_cons, hod_br]
        have h1 : it4.branches = listOf4 b_tup := rfl
        rw [h1]; exact .trans hbe_part (hbe4.append (.refl B_odd'))
      have hv_all : ∀ it ∈ plan, it.Valid := by
        intro it hit; rcases List.mem_cons.mp hit with rfl | h2
        · exact hit4_valid
        · exact hod_v it h2
      have hpw_eq : planParWord plan = (cw' ++ P_odd) ++ List.replicate r .e := by
        dsimp [plan]; rw [planParWord_cons, hod_pw, hpf_odd']
        have h1 : it4.parWord = cw' := rfl
        rw [h1, List.append_assoc]
      have hatt_all : Attainable (planParWord plan) := by
        rw [hpw_eq]
        by_cases hr0 : r = 0
        · subst hr0; simp only [List.replicate_zero, List.append_nil]
          exact (hnc_cw'.append hnc_odd).2 (by
            intro hnil; have hl := congrArg List.length hnil
            simp only [List.length_append, List.length_nil] at hl
            dsimp only [cw'] at hcw'_ge2 hl; omega)
        · exact (hnc_cw'.append hnc_odd).append_att (att_e_rem r (by omega) hr_lt4)
      exact executeStage1Plan hB₀ plan hbe_all hB₀_odd hv_all hatt_all
  | false =>
      -- LAST mode: `row.rOpt = some r`, `shift = r`, `Attainable (replicate r .e ++ cw')`!
      rw [hfirst] at hmode_ok hsym_eq
      simp only [Bool.false_eq_true, ite_false] at hsym_eq
      unfold rowCoversR at hcov_r
      have hrOpt_eq : row.rOpt = some r := by
        cases hro : row.rOpt with
        | none => rw [hro, hfirst] at hcov_r; cases hcov_r
        | some r0 => rw [hro] at hcov_r; simp only [decide_eq_true_eq] at hcov_r; subst hcov_r; rfl
      rw [hrOpt_eq] at hsym_eq
      dsimp only [Option.getD] at hsym_eq
      have hsym_eval : evalSymWord aVec bVec (symAtomsWord row.niceAtoms row.termAtom) =
          List.replicate r .e ++ cw' := by
        rw [hsym_eq, evalSymWord_append, evalSymWord_replicate_litE, hcw'_eval]
      have hatt_tail : Attainable (List.replicate r .e ++ cw') := by
        rw [← hsym_eval]
        exact symAtoms_attainable aVec bVec row.niceAtoms row.termAtom hsym_val (by
          rw [hsym_eval]; intro hnil; have hl := congrArg List.length hnil
          simp only [List.length_append, List.length_nil] at hl
          dsimp only [cw'] at hcw'_ge2 hl; omega)
      let plan := B_odd'.map Stage1Item.odd ++ [it4]
      have hbe_all : BranchEquiv B₀ (planBranches plan) := by
        dsimp [plan]; rw [planBranches_append, hod_br]
        have h1 : planBranches [it4] = listOf4 b_tup := by simp [planBranches, it4, Stage1Item.branches, listOf4]
        rw [h1]
        exact .trans hbe_part (.trans (hbe4.append (.refl B_odd'))
          (.perm (LPerm.appendComm (listOf4 b_tup) B_odd')))
      have hv_all : ∀ it ∈ plan, it.Valid := by
        intro it hit; rcases List.mem_append.mp hit with h1 | h2
        · exact hod_v it h1
        · simp at h2; subst h2; exact hit4_valid
      have hatt_all : Attainable (planParWord plan) := by
        dsimp [plan]; rw [planParWord_append, hod_pw, hpf_odd']
        have h1 : planParWord [it4] = cw' := by simp [planParWord, it4, Stage1Item.parWord]
        rw [h1, List.append_assoc]
        exact hnc_odd.append_att hatt_tail
      exact executeStage1Plan hB₀ plan hbe_all hB₀_odd hv_all hatt_all

/-! ### 70th Base State / 330th Profile `(P_40, P_40, P_02, P_04)` at Even `r ∈ {0, 2}` -/

private def steps330 : List (Nat × Nat) :=
  [(2, 0), (1, 1), (2, 1), (1, 1), (4, 0), (3, 0), (4, 1), (5, 1)]

private def cw330 : List StarParity :=
  [.o, .e, .e, .o, .o, .e, .e, .o, .o, .e, .e, .o, .o, .o]

private def pumpOps330 : List (PumpSite × PumpVarKind) := [
  (⟨0, 0, 0, 1, .o⟩, .oo (0 : Fin 4)),
  (⟨1, 1, 1, 2, .e⟩, .e4 (1 : Fin 4)),
  (⟨5, 9, 9, 4, .o⟩, .oo (3 : Fin 4)),
  (⟨6, 9, 9, 3, .e⟩, .e4 (2 : Fin 4))
]

private def nicePrefix330 : List SymNiceAtom := [
  .varOO (0 : Fin 4),
  .litO,
  .varE4 (1 : Fin 4),
  .eeBlocksEE [] [] [.litO, .litO] [] [],
  .litO,
  .litO,
  .varOO (3 : Fin 4),
  .varE4 (2 : Fin 4)
]

private def fams330 : Tuple4 EvenFam8 := (.P_40, .P_04, .P_02, .P_40)

private def check330Cert : Bool :=
  let gw := gadgetWord steps330
  validGSteps steps330 &&
  decide (gw.length = cw330.length) &&
  [(0 : Fin 4), 1, 2, 3].all (fun i =>
    let f := getFam4 fams330 i
    decide (
      countPar .o (demandOf (i.val + 1) gw cw330) = f.baseO ∧
      countPar .e (demandOf (i.val + 1) gw cw330) = f.baseE)) &&
  validPumpSites steps330 gw (pumpOps330.map Prod.fst) &&
  checkPumpVarsMatchFams fams330 pumpOps330 &&
  nicePrefix330.all SymNiceAtom.valid &&
  decide (applyPumpSym (cw330.map litOfPar) pumpOps330 =
    symNiceListWord nicePrefix330 ++ [.litE, .litE, .litO, .litO, .litO])

private theorem check330Cert_true : check330Cert = true := by decide

private theorem c62Special330_execute {B₀ : List (List Nat)} (hB₀ : ValidBranches B₀)
    (hB₀_odd : B₀.length % 2 = 1)
    (s₀ s₁ s₂ s₃ : List Nat)
    (hvb4 : ValidBranches [s₀, s₁, s₂, s₃])
    (hev4 : s₀.length % 2 = 0 ∧ s₁.length % 2 = 0 ∧ s₂.length % 2 = 0 ∧ s₃.length % 2 = 0)
    (B_odd : List (List Nat))
    (hvb_odd : ValidBranches B_odd)
    (hodd_odd : ∀ s ∈ B_odd, s.length % 2 = 1)
    (hM_odd : B_odd.length % 2 = 1)
    (hE_even : (countPar .e (parFlat B_odd)) % 2 = 0)
    (hbe_part : BranchEquiv B₀ ([s₀, s₁, s₂, s₃] ++ B_odd))
    (hsort330 : sortFam4 (classifyEven8 s₀).1 (classifyEven8 s₁).1 (classifyEven8 s₂).1 (classifyEven8 s₃).1 =
                (1, 1, 3, 6)) :
    HasZeroCenteredGraceful (treeOfBranches B₀ hB₀).numEdges (treeOfBranches B₀ hB₀).toGraph .center := by
  have hfams330_sort : sortFam4 fams330.1 fams330.2.1 fams330.2.2.1 fams330.2.2.2 = (1, 1, 3, 6) := rfl
  obtain ⟨b_tup, aVec, bVec, hbe4, hvb_btup, hb0, hb1, hb2, hb3⟩ :=
    alignEven4ToFams s₀ s₁ s₂ s₃ hvb4 hev4 fams330 (hsort330.trans hfams330_sort.symm)
  obtain ⟨B_pre, B_post, P_pre, hbe_split, hodd_pre, hodd_post, hpf_pre, hnc_pre, hatt_post⟩ :=
    oddBranches_split_330_even_E B_odd hodd_odd hM_odd hE_even
  have hvb_prepost : ValidBranches (B_pre ++ B_post) := hbe_split.valid hvb_odd
  have hvb_pre : ValidBranches B_pre := fun s hs => hvb_prepost s (List.mem_append_left _ hs)
  have hvb_post : ValidBranches B_post := fun s hs => hvb_prepost s (List.mem_append_right _ hs)
  have hc := check330Cert_true
  unfold check330Cert at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hvg0, hlen0⟩, hbase_cnt⟩, hv_sites⟩, hv_vars⟩, hns_val⟩, hsym_eq⟩
  obtain ⟨hpar_ops, hextra_cnt⟩ := checkPumpVarsMatchFams_sound aVec bVec fams330 pumpOps330 hv_vars
  let sites := pumpOps330.map Prod.fst
  let deltas := pumpOps330.map (fun (_, vk) => vk.evalDelta aVec bVec)
  have hzip_eq : List.zip sites deltas = evalPumpOps aVec bVec pumpOps330 := by
    dsimp [sites, deltas, evalPumpOps]
    induction pumpOps330 with
    | nil => rfl
    | cons x xs ih => simp [ih]
  obtain ⟨hvg', hlen', _, hcnt_pumped⟩ :=
    pumpGOps_sound hvg0 hlen0 sites deltas (by simp [sites, deltas]) hv_sites
  rw [hzip_eq] at hvg' hlen' hcnt_pumped
  let steps' := applyPumpSteps steps330 (evalPumpOps aVec bVec pumpOps330)
  let cw' := applyPumpCW cw330 (evalPumpOps aVec bVec pumpOps330)
  have hcw'_eval : evalSymWord aVec bVec (applyPumpSym (cw330.map litOfPar) pumpOps330) = cw' :=
    evalSymWord_applyPumpSym aVec bVec cw330 pumpOps330 hlen0 hv_sites hpar_ops
  have hcw'_split : cw' = evalSymWord aVec bVec (symNiceListWord nicePrefix330) ++ [.e, .e, .o, .o, .o] := by
    rw [← hcw'_eval, hsym_eq, evalSymWord_append]; rfl
  have hnc_pref330 : NiceChain (evalSymWord aVec bVec (symNiceListWord nicePrefix330)) :=
    symNiceList_niceChain aVec bVec nicePrefix330 (List.all_eq_true.mpr hns_val)
  let it4 := Stage1Item.block4 steps' b_tup.1 b_tup.2.1 b_tup.2.2.1 b_tup.2.2.2 cw'
  have hit4_valid : it4.Valid := by
    have hbase0 := hbase_cnt fin4_0 (by decide); have hbase1 := hbase_cnt fin4_1 (by decide)
    have hbase2 := hbase_cnt fin4_2 (by decide); have hbase3 := hbase_cnt fin4_3 (by decide)
    have hex0 := hextra_cnt fin4_0; have hex1 := hextra_cnt fin4_1
    have hex2 := hextra_cnt fin4_2; have hex3 := hextra_cnt fin4_3
    have hi0 : fin4_0.val + 1 = 1 := rfl; have hi1 : fin4_1.val + 1 = 2 := rfl
    have hi2 : fin4_2.val + 1 = 3 := rfl; have hi3 : fin4_3.val + 1 = 4 := rfl
    rw [hi0] at hbase0 hex0; rw [hi1] at hbase1 hex1
    rw [hi2] at hbase2 hex2; rw [hi3] at hbase3 hex3
    have hp0 := hcnt_pumped 1; have hp1 := hcnt_pumped 2
    have hp2 := hcnt_pumped 3; have hp3 := hcnt_pumped 4
    dsimp only [it4, Stage1Item.Valid, listOf4, steps', cw'] at hvb_btup ⊢
    exact ⟨hvg', hvb_btup, hlen',
      by rw [hb0.1, hp0.1, hbase0.1, hex0.1], by rw [hb0.2, hp0.2, hbase0.2, hex0.2],
      by rw [hb1.1, hp1.1, hbase1.1, hex1.1], by rw [hb1.2, hp1.2, hbase1.2, hex1.2],
      by rw [hb2.1, hp2.1, hbase2.1, hex2.1], by rw [hb2.2, hp2.2, hbase2.2, hex2.2],
      by rw [hb3.1, hp3.1, hbase3.1, hex3.1], by rw [hb3.2, hp3.2, hbase3.2, hex3.2]⟩
  obtain ⟨hpre_br, hpre_pw, hpre_v⟩ := oddItems_props B_pre hvb_pre hodd_pre
  obtain ⟨hpost_br, hpost_pw, hpost_v⟩ := oddItems_props B_post hvb_post hodd_post
  let plan := B_pre.map Stage1Item.odd ++ [it4] ++ B_post.map Stage1Item.odd
  have hbe_all : BranchEquiv B₀ (planBranches plan) := by
    dsimp [plan]
    have h1 : planBranches [it4] = listOf4 b_tup := by simp [planBranches, it4, Stage1Item.branches, listOf4]
    rw [planBranches_append, planBranches_append, hpre_br, h1, hpost_br]
    have hstep1 : BranchEquiv ([s₀, s₁, s₂, s₃] ++ B_odd) (listOf4 b_tup ++ (B_pre ++ B_post)) :=
      hbe4.append hbe_split
    have hstep2 : BranchEquiv (listOf4 b_tup ++ (B_pre ++ B_post)) ((B_pre ++ listOf4 b_tup) ++ B_post) := by
      have ha : listOf4 b_tup ++ (B_pre ++ B_post) = (listOf4 b_tup ++ B_pre) ++ B_post := by
        simp [List.append_assoc]
      rw [ha]
      exact (BranchEquiv.perm (LPerm.appendComm (listOf4 b_tup) B_pre)).append (.refl B_post)
    exact .trans hbe_part (.trans hstep1 hstep2)
  have hv_all : ∀ it ∈ plan, it.Valid := by
    intro it hit; dsimp [plan] at hit
    rcases List.mem_append.mp hit with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hpre_v it h1
      · simp at h2; subst h2; exact hit4_valid
    · exact hpost_v it h3
  have hatt_all : Attainable (planParWord plan) := by
    dsimp [plan]
    have h1 : planParWord [it4] = cw' := by simp [planParWord, it4, Stage1Item.parWord]
    rw [planParWord_append, planParWord_append, hpre_pw, hpf_pre, h1, hcw'_split, hpost_pw]
    have hassoc : (P_pre ++ (evalSymWord aVec bVec (symNiceListWord nicePrefix330) ++
        [.e, .e, .o, .o, .o])) ++ parFlat B_post =
        (P_pre ++ evalSymWord aVec bVec (symNiceListWord nicePrefix330)) ++
        ([.e, .e, .o, .o, .o] ++ parFlat B_post) := by simp [List.append_assoc]
    rw [hassoc]
    exact (hnc_pre.append hnc_pref330).append_att hatt_post
  exact executeStage1Plan hB₀ plan hbe_all hB₀_odd hv_all hatt_all

private theorem list_eq_four_of_len {α : Type} : (xs : List α) → xs.length = 4 →
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3]
  | [x0, x1, x2, x3], _ => ⟨x0, x1, x2, x3, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h => by
      simp at h

/-- **Complete-Tree Case of Superdock Conjecture 6.2 (`superdock_conjecture_6_2_zeroCentered`)**
    (complete-tree + `r ≥ 0` case of Superdock 2013 Conjecture 6.2, `arXiv:1403.1564`, p. 80):
    Every complete diameter-6 tree (`starsB = []`, `∀ b ∈ branchesA, b.p = 0`, arbitrary
    `centerLeaves ≥ 0`) with odd height-3 center degree `D = 4 + (2u + 1)` (`u ≥ 0`),
    where **exactly 4** branches have **arbitrary positive even** child counts
    `2k_1, 2k_2, 2k_3, 2k_4 ≥ 2` and the remaining `2u + 1` branches have arbitrary positive
    odd child counts, has diameter 6 and admits a 0-centered graceful labeling.
    Literal Conjecture 6.2 omits the complete-tree hypothesis (`starsB = []`, `p_i = 0`) and
    does not exclude counting 0-child depth-1 root leaves toward the 4 even-child vertices. -/
theorem superdock_conjecture_6_2_zeroCentered (T : Diam6Tree)
    (hB : T.toRootedH3Tree.starsB = [])
    (hp : ∀ b ∈ T.toRootedH3Tree.branchesA, b.p = 0)
    (hD_odd : T.toRootedH3Tree.branchesA.length % 2 = 1)
    (heven_four : (T.toRootedH3Tree.branchesA.filter (fun b => b.stars.length % 2 = 0)).length = 4) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  apply lemma2_free_leaf_peeling
  rw [strip_eq_treeOfBranches T.toRootedH3Tree hB hp]
  let A := T.toRootedH3Tree.branchesA
  let B₀ := A.map BranchA.stars
  have hB₀ : ValidBranches B₀ := validBranches_of_complete A
  have hB₀_odd : B₀.length % 2 = 1 := by dsimp [B₀]; rw [List.length_map]; exact hD_odd
  let pEv := fun s : List Nat => decide (s.length % 2 = 0)
  let B_even := B₀.filter pEv
  let B_odd := B₀.filter (fun s => !pEv s)
  have hlp_part : LPerm B₀ (B_even ++ B_odd) := LPerm.filterPartition pEv B₀
  have hvb_ev : ValidBranches B_even := fun s hs => hB₀ s (List.mem_filter.mp hs).1
  have hvb_od : ValidBranches B_odd := fun s hs => hB₀ s (List.mem_filter.mp hs).1
  have hev_len : B_even.length = 4 := by
    dsimp [B_even, B₀, pEv]; rw [filter_even_map_stars]; exact heven_four
  have hev_mod : ∀ s ∈ B_even, s.length % 2 = 0 :=
    fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have hod_1 : ∀ s ∈ B_odd, s.length % 2 = 1 := by
    intro s hs
    have hnot : (!pEv s) = true := (List.mem_filter.mp hs).2
    dsimp [pEv] at hnot
    by_cases he : s.length % 2 = 0
    · simp [he] at hnot
    · omega
  have hM_odd : B_odd.length % 2 = 1 := by
    have hpart_len : B₀.length = B_even.length + B_odd.length := by
      rw [hlp_part.length_eq, List.length_append]
    omega
  obtain ⟨s₀, s₁, s₂, s₃, hBe4⟩ := list_eq_four_of_len B_even hev_len
  have hvb4 : ValidBranches [s₀, s₁, s₂, s₃] := by rw [← hBe4]; exact hvb_ev
  have hev4 : s₀.length % 2 = 0 ∧ s₁.length % 2 = 0 ∧ s₂.length % 2 = 0 ∧ s₃.length % 2 = 0 :=
    ⟨hev_mod s₀ (by rw [hBe4]; simp), hev_mod s₁ (by rw [hBe4]; simp),
     hev_mod s₂ (by rw [hBe4]; simp), hev_mod s₃ (by rw [hBe4]; simp)⟩
  have hbe_part : BranchEquiv B₀ ([s₀, s₁, s₂, s₃] ++ B_odd) := by
    rw [← hBe4]; exact .perm hlp_part
  obtain ⟨B_odd', P_odd, r, hbe_odd, hodd_odd', hpf_odd', hnc_odd, hr_lt4, hPe_even⟩ :=
    oddBranches_lemma21 B_odd hod_1
  have hvb_odd' : ValidBranches B_odd' := hbe_odd.valid hvb_od
  have hc0 := (classifyEven8_spec s₀ (hvb4 s₀ (by simp)).1 hev4.1).1
  have hc1 := (classifyEven8_spec s₁ (hvb4 s₁ (by simp)).1 hev4.2.1).1
  have hc2 := (classifyEven8_spec s₂ (hvb4 s₂ (by simp)).1 hev4.2.2.1).1
  have hc3 := (classifyEven8_spec s₃ (hvb4 s₃ (by simp)).1 hev4.2.2.2).1
  let sf := sortFam4 (classifyEven8 s₀).1 (classifyEven8 s₁).1 (classifyEven8 s₂).1 (classifyEven8 s₃).1
  have hsf_ord : sf.1 ≤ sf.2.1 ∧ sf.2.1 ≤ sf.2.2.1 ∧ sf.2.2.1 ≤ sf.2.2.2 ∧ sf.2.2.2 < 8 :=
    sort4Codes_ordered _ _ _ _ hc0 hc1 hc2 hc3
  obtain ⟨wopt, hw_ok⟩ :=
    lookup_c62_witness sf.1 sf.2.1 sf.2.2.1 sf.2.2.2 r hsf_ord.1 hsf_ord.2.1 hsf_ord.2.2.1 hsf_ord.2.2.2 hr_lt4
  cases wopt with
  | some loc =>
      rcases loc with ⟨cid, idx⟩
      unfold checkWitnessOpt at hw_ok
      dsimp only at hw_ok
      cases hrow : getC62RowOpt cid idx with
      | none => rw [hrow] at hw_ok; cases hw_ok
      | some row =>
          rw [hrow] at hw_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw_ok
          rcases hw_ok with ⟨hrow_sort, hcov_r⟩
          have hrow_valid : checkC62Row row = true := getC62RowOpt_valid hrow
          have hbe_part' : BranchEquiv B₀ ([s₀, s₁, s₂, s₃] ++ B_odd') :=
            .trans hbe_part ((BranchEquiv.refl [s₀, s₁, s₂, s₃]).append hbe_odd)
          have hsf_eta : sf = (sf.1, sf.2.1, sf.2.2.1, sf.2.2.2) := rfl
          exact c62Row_execute hB₀ hB₀_odd s₀ s₁ s₂ s₃ hvb4 hev4
            B_odd' P_odd r hvb_odd' hodd_odd' hpf_odd' hnc_odd hr_lt4
            hbe_part' row hrow_valid (hsf_eta.trans hrow_sort.symm) hcov_r
  | none =>
      unfold checkWitnessOpt at hw_ok
      dsimp only at hw_ok
      simp only [decide_eq_true_eq] at hw_ok
      rcases hw_ok with ⟨ht1, ht2, ht3, ht4, hr_even⟩
      have hE_odd_even : (countPar .e (parFlat B_odd)) % 2 = 0 := by
        rw [hbe_odd.countPar_eq .e, hpf_odd', countPar_append, countPar_replicate]
        dsimp [countPar]
        rcases hr_even with rfl | rfl <;> omega
      have hsf_330 : sf = (1, 1, 3, 6) := by
        have hsf_eta : sf = (sf.1, sf.2.1, sf.2.2.1, sf.2.2.2) := rfl
        rw [hsf_eta, ht1, ht2, ht3, ht4]
      exact c62Special330_execute hB₀ hB₀_odd s₀ s₁ s₂ s₃ hvb4 hev4
        B_odd hvb_od hod_1 hM_odd hE_odd_even hbe_part hsf_330

end GracefulDiam6
