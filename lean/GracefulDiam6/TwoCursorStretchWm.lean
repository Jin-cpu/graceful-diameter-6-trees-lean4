import GracefulDiam6.TwoCursorStretch

/-!
# Extended 4-Symbol Two-Cursor Automaton — Theorem T6b (W_{2k}, k ≥ 2)

Leaf module split from GracefulDiam6.TwoCursorStretch for bounded per-module
compile memory. Formalizes evenPair_R_parity, evenPair_L_parity, and
twocursor_stretch_Wm_graceful (proving W_{2k} is 0-centered graceful for
every k ≥ 2, i.e., all even m ≥ 4).
-/

namespace GracefulDiam6
namespace TwoCursor

open KCutClosure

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

/-! ## 5. Theorem `T6b` — Even-Pair Parity & Unconditional `W_{2k}` (`k ≥ 2`) -/

/-- Alternating `[2, 1]` repeated `i` times (length `2 * i`, sum `3 * i`). -/
def rep21 : Nat → List Nat
  | 0 => []
  | i + 1 => 2 :: 1 :: rep21 i

private theorem rep21_length (i : Nat) : (rep21 i).length = 2 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [rep21, ih]; omega

private theorem rep21_sum (i : Nat) : (rep21 i).sum = 3 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [rep21, ih]; omega

private theorem rep21_pos : (i : Nat) → ∀ x ∈ rep21 i, 1 ≤ x
  | 0, _, h => by cases h
  | i + 1, x, h => by
      simp only [rep21, List.mem_cons] at h
      rcases h with rfl | rfl | hr
      · omega
      · omega
      · exact rep21_pos i x hr

private theorem rep21_getElem : (i j : Nat) → (hj : j < (rep21 i).length) →
    (rep21 i)[j]'hj = if j % 2 = 0 then 2 else 1
  | 0, _, hj => by simp [rep21] at hj
  | _ + 1, 0, _ => rfl
  | _ + 1, 1, _ => rfl
  | i + 1, j + 2, hj => by
      have h1 := rep21_getElem i j (by simp [rep21] at hj; omega)
      have hmod : (j + 2) % 2 = j % 2 := by omega
      simpa [rep21, hmod] using h1

/-- The singleton `(1, 1)` arm of `W_m`. -/
def wmBranch11 : BranchA := ⟨0, [1, 1], by decide, by decide⟩

/-- The `i`-th balanced alternating arm `[2, 1]^i` (`i ≥ 1`) of `W_m`. -/
def wmBranch (i : Nat) (hi : 1 ≤ i) : BranchA :=
  ⟨0, rep21 i, (by cases i with | zero => omega | succ _ => intro h; cases h), rep21_pos i⟩

/-- Contiguous range of balanced arms `wmBranch start, ..., wmBranch (start + count - 1)`. -/
def wmBalRange (start : Nat) : (count : Nat) → (1 ≤ start) → List BranchA
  | 0, _ => []
  | c + 1, hs => wmBranch start hs :: wmBalRange (start + 1) c (by omega)

private theorem wmBalRange_length (s c : Nat) (hs : 1 ≤ s) :
    (wmBalRange s c hs).length = c := by
  induction c generalizing s with
  | zero => rfl
  | succ c ih => simp [wmBalRange, ih]

/-- Canonical frontier witness tree `W_{2k}` (`k ≥ 2`, `m = 2k` arms, `r = 0`):
    one `(1, 1)` arm plus `[2, 1]^i` for `i = 1, ..., 2k - 1`. -/
def wmTree (k : Nat) (hk : 2 ≤ k) : Diam6Tree where
  branchesA := wmBranch11 :: wmBalRange 1 (2 * k - 1) (by omega)
  starsB := []
  starsB_pos := by decide
  centerLeaves := 0
  m_ge_two := by simp only [List.length_cons, wmBalRange_length]; omega

/-! ### 5.1 Base Cases `W_4` (`k = 2, n = 38`) and `W_6` (`k = 3, n = 85`) -/

private inductive BTab
  | e : BTab
  | l : Nat → BTab
  | n : BTab → BTab → BTab

private def bget : Nat → Nat → BTab → Nat
  | _, _, .e => 0
  | _, _, .l v => v
  | 0, _, .n _ _ => 0
  | d + 1, k, .n a b => if k % 2 == 0 then bget d (k / 2) a else bget d (k / 2) b

private def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

private theorem nodupNat_spec : {xs : List Nat} → nodupNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, nodupNat_spec h.2⟩

private def checkStaticWm (n depth : Nat) (parT rkT invT : BTab) (l1 : List Nat)
    (l2 : List (List Nat)) (l3 : List (List (List Nat))) (stars : List (List Nat)) : Bool :=
  let p := fun x => bget depth x parT
  let r := fun x => bget depth x rkT
  let v := fun d => bget depth d invT
  (p 0 == 0) && (r 0 == 0) &&
  (List.range' 1 n).all (fun x => p x ≤ n && r (p x) < r x) &&
  (List.range' 1 n).all (fun d => let x := v d; 1 ≤ x && x ≤ n && natDist x (p x) == d) &&
  (l1.length == stars.length) && (l2.length == stars.length) && (l3.length == stars.length) &&
  nodupNat l1 &&
  (List.range stars.length).all (fun i =>
    let a := l1.getD i 0
    let ys := l2.getD i []
    let zss := l3.getD i []
    let ss := stars.getD i []
    1 ≤ a && a ≤ n && p a == 0 && ys.length == ss.length && zss.length == ss.length && nodupNat ys &&
    (List.range ss.length).all (fun j =>
      let y := ys.getD j 0
      let zs := zss.getD j []
      1 ≤ y && y ≤ n && p y == a && zs.length == ss.getD j 0 && nodupNat zs &&
      zs.all (fun z => 1 ≤ z && z ≤ n && p z == y)))

private theorem zeroCentered_of_staticWm (n depth : Nat) (parT rkT invT : BTab) (l1 : List Nat)
    (l2 : List (List Nat)) (l3 : List (List (List Nat))) (T : RootedH3Tree)
    (hnum : T.numEdges = n) (hB : T.starsB = []) (hR : T.centerLeaves = 0)
    (hp0 : ∀ i : Fin T.branchesA.length, (T.branchesA[i]).p = 0)
    (hc : checkStaticWm n depth parT rkT invT l1 l2 l3 (T.branchesA.map (·.stars)) = true) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let p := fun x => bget depth x parT
  let r := fun x => bget depth x rkT
  let v := fun d => bget depth d invT
  unfold checkStaticWm at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range', List.mem_range, Nat.one_mul, List.length_map] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hpx⟩, hdx⟩, hl1_len⟩, _⟩, _⟩, hl1_nd⟩, harms⟩
  have hpx' : ∀ x, 1 ≤ x → x ≤ n → p x ≤ n ∧ r (p x) < r x := fun x h1 h2 =>
    hpx x ⟨x - 1, by omega, by omega⟩
  have hdx' : ∀ d, 1 ≤ d → d ≤ n → 1 ≤ v d ∧ v d ≤ n ∧ natDist (v d) (p (v d)) = d :=
    fun d h1 h2 => by
      have ⟨⟨a, b⟩, c⟩ := hdx d ⟨d - 1, by omega, by omega⟩
      exact ⟨a, b, c⟩
  have hdiff_pos : ∀ x, 1 ≤ x → x ≤ n → 1 ≤ natDist x (p x) ∧ natDist x (p x) ≤ n := by
    intro x h1 h2
    have ⟨hpl, hrl⟩ := hpx' x h1 h2
    have hne : x ≠ p x := fun h => by rw [← h] at hrl; omega
    unfold natDist; split <;> omega
  have hbij_inj : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
      natDist x (p x) = natDist y (p y) → x = y := by
    let f : Fin n → Fin n := fun i =>
      ⟨natDist (i.val + 1) (p (i.val + 1)) - 1, by have := hdiff_pos (i.val + 1) (by omega) (by omega); omega⟩
    let g : Fin n → Fin n := fun d =>
      ⟨v (d.val + 1) - 1, by have := hdx' (d.val + 1) (by omega) (by omega); omega⟩
    have hfg : ∀ d, f (g d) = d := fun d => by
      apply Fin.ext; dsimp [f, g]
      have hd := hdx' (d.val + 1) (by omega) (by omega)
      rw [show v (d.val + 1) - 1 + 1 = v (d.val + 1) by omega, hd.2.2]; omega
    have hginj : Function.Injective g := fun d1 d2 h => by
      have := congrArg f h; rw [hfg, hfg] at this; exact this
    have hgsurj := fin_surjective_of_injective g hginj
    intro x y hx1 hxn hy1 hyn hdeq
    obtain ⟨dx, hdx0⟩ := hgsurj ⟨x - 1, by omega⟩
    obtain ⟨dy, hdy0⟩ := hgsurj ⟨y - 1, by omega⟩
    have hfx : dx = f ⟨x - 1, by omega⟩ := by rw [← hdx0, hfg]
    have hfy : dy = f ⟨y - 1, by omega⟩ := by rw [← hdy0, hfg]
    have hfe : f ⟨x - 1, by omega⟩ = f ⟨y - 1, by omega⟩ := by
      apply Fin.ext; dsimp [f]
      rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega, hdeq]
    have hxy : (⟨x - 1, by omega⟩ : Fin n) = ⟨y - 1, by omega⟩ := by rw [← hdx0, ← hdy0, hfx, hfy, hfe]
    have hv := congrArg Fin.val hxy; dsimp at hv; omega
  let G0 : GracefulParentTree n :=
    { root := ⟨0, Nat.zero_lt_succ n⟩
      par := fun u => if hu : u.val = 0 then ⟨0, Nat.zero_lt_succ n⟩
        else ⟨p u.val, Nat.lt_succ_of_le (hpx' u.val (by omega) (by omega)).1⟩
      par_root := by simp
      rank := fun u => r u.val
      rank_lt := fun u hu => by
        have h0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
        simp only [h0, dite_false]
        exact (hpx' u.val (by omega) (by omega)).2
      edge_diff_bij := fun d hd1 hdn => by
        have hd := hdx' d hd1 hdn
        refine ⟨⟨v d, Nat.lt_succ_of_le hd.2.1⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩
        · simp only [show v d ≠ 0 by omega, dite_false, hd.2.2]
        · intro u hu hdu
          have h0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
          simp only [h0, dite_false] at hdu
          exact Fin.ext (hbij_inj u.val (v d) (by omega) (by omega) hd.1 hd.2.1 (hdu.trans hd.2.2.symm)) }
  have hcast : ∀ (nT : Nat) (hE : nT = n),
      ∃ GN : GracefulParentTree nT,
        GN.root.val = 0 ∧ ∀ u : Fin (nT + 1), u.val ≠ 0 → (GN.par u).val = p u.val := by
    intro nT hE; subst hE
    exact ⟨G0, rfl, fun u hu => by dsimp [G0]; simp only [hu, dite_false]⟩
  obtain ⟨GN, hGN_r, hGN_p⟩ := hcast T.numEdges hnum
  have ha_info : ∀ i : Fin T.branchesA.length,
      1 ≤ l1.getD i.val 0 ∧ l1.getD i.val 0 ≤ n ∧ p (l1.getD i.val 0) = 0 ∧
      (l2.getD i.val []).length = (T.branchesA[i.val]'i.isLt).stars.length ∧
      (l2.getD i.val []).Nodup ∧
      ∀ j : Fin (T.branchesA[i.val]'i.isLt).stars.length,
        let y := (l2.getD i.val []).getD j.val 0
        let zs := (l3.getD i.val []).getD j.val []
        1 ≤ y ∧ y ≤ n ∧ p y = l1.getD i.val 0 ∧
        zs.length = (T.branchesA[i.val]'i.isLt).stars[j.val]'j.isLt ∧ zs.Nodup ∧
        ∀ z ∈ zs, 1 ≤ z ∧ z ≤ n ∧ p z = y := by
    intro i
    have hi := harms i.val i.isLt
    rw [getD_eq_getElem_ts (T.branchesA.map (·.stars)) i.val [] (by rw [List.length_map]; exact i.isLt),
        List.getElem_map] at hi
    rcases hi with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, h5⟩, h6⟩
    refine ⟨h1, h2, h3, h4, nodupNat_spec h5, fun j => ?_⟩
    have hj := h6 j.val j.isLt
    rw [getD_eq_getElem_ts (T.branchesA[i.val]'i.isLt).stars j.val 0 j.isLt] at hj
    rcases hj with ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩
    exact ⟨b1, b2, b3, b4, nodupNat_spec b5, fun z hz => by have ⟨⟨c1, c2⟩, c3⟩ := b6 z hz; exact ⟨c1, c2, c3⟩⟩
  have hB0 : Fin T.starsB.length → False := fun ⟨j, hj⟩ => by rw [hB] at hj; simp at hj
  have hR0 : Fin T.centerLeaves → False := fun ⟨j, hj⟩ => by rw [hR] at hj; simp at hj
  have hL20 : ∀ (i : Fin T.branchesA.length), Fin (T.branchesA[i]).p → False := fun i k => by
    have hk := k.isLt; have hp := hp0 i; omega
  let φVal : H3Vertex T → Nat
    | .center => 0
    | .l1Leaf k => (hR0 k).elim
    | .bRoot j => (hB0 j).elim
    | .bLeaf j _ => (hB0 j).elim
    | .aRoot i => l1.getD i.val 0
    | .aL2Leaf i k => (hL20 i k).elim
    | .aL2Star i j => (l2.getD i.val []).getD j.val 0
    | .aL3Leaf i j k => ((l3.getD i.val []).getD j.val []).getD k.val 0
  have hch : ∀ (i : Fin T.branchesA.length) (j : Fin (T.branchesA[i]).stars.length)
      (k : Fin (T.branchesA[i]).stars[j]),
      let zs := (l3.getD i.val []).getD j.val []
      1 ≤ zs.getD k.val 0 ∧ zs.getD k.val 0 ≤ n ∧ p (zs.getD k.val 0) = (l2.getD i.val []).getD j.val 0 := by
    intro i j k
    have hj := (ha_info i).2.2.2.2.2 j
    let zs := (l3.getD i.val []).getD j.val []
    have hlt : k.val < zs.length := by dsimp [zs]; rw [hj.2.2.2.1]; exact k.isLt
    have hmem : zs.getD k.val 0 ∈ zs := by rw [getD_eq_getElem_ts zs k.val 0 hlt]; exact List.getElem_mem hlt
    exact hj.2.2.2.2.2 _ hmem
  have hφ_rng : ∀ u, u ≠ .center → 1 ≤ φVal u ∧ φVal u ≤ n := by
    intro u hu; cases u with
    | center => exact absurd rfl hu
    | l1Leaf k => exact (hR0 k).elim
    | bRoot j => exact (hB0 j).elim
    | bLeaf j _ => exact (hB0 j).elim
    | aRoot i => exact ⟨(ha_info i).1, (ha_info i).2.1⟩
    | aL2Leaf i k => exact (hL20 i k).elim
    | aL2Star i j => exact ⟨((ha_info i).2.2.2.2.2 j).1, ((ha_info i).2.2.2.2.2 j).2.1⟩
    | aL3Leaf i j k => exact ⟨(hch i j k).1, (hch i j k).2.1⟩
  have hφ_par : ∀ u, u ≠ .center → p (φVal u) = φVal u.parent := by
    intro u hu; cases u with
    | center => exact absurd rfl hu
    | l1Leaf k => exact (hR0 k).elim
    | bRoot j => exact (hB0 j).elim
    | bLeaf j _ => exact (hB0 j).elim
    | aRoot i => exact (ha_info i).2.2.1
    | aL2Leaf i k => exact (hL20 i k).elim
    | aL2Star i j => exact ((ha_info i).2.2.2.2.2 j).2.2.1
    | aL3Leaf i j k => exact (hch i j k).2.2
  refine T.zeroCentered_of_parentTree GN
    (fun u => ⟨φVal u, by
      rw [hnum]; by_cases hu : u = .center
      · subst hu; exact Nat.zero_lt_succ n
      · exact Nat.lt_succ_of_le (hφ_rng u hu).2⟩)
    (Or.inl hGN_r) (Fin.ext (by simp [φVal, hGN_r]))
    (fun u hu heq => by
      have hv0 := congrArg Fin.val heq; dsimp at hv0; rw [hGN_r] at hv0
      have := (hφ_rng u hu).1; omega)
    (fun u hu => Fin.ext (by
      have hpos := (hφ_rng u hu).1
      have hne0 : (⟨φVal u, by rw [hnum]; exact Nat.lt_succ_of_le (hφ_rng u hu).2⟩ : Fin (T.numEdges + 1)).val ≠ 0 := by
        dsimp only; omega
      exact (hGN_p _ hne0).trans (hφ_par u hu)))
    (fun u w hu hw hpeq heq => by
      have hveq : φVal u = φVal w := congrArg Fin.val heq
      cases u with
      | center => exact absurd rfl hu
      | l1Leaf k => exact (hR0 k).elim
      | bRoot j => exact (hB0 j).elim
      | bLeaf j _ => exact (hB0 j).elim
      | aRoot i1 =>
          cases w with
          | center => exact absurd rfl hw
          | aRoot i2 =>
              dsimp [φVal] at hveq
              have hl1 : i1.val < l1.length := by have := i1.isLt; omega
              have hl2 : i2.val < l1.length := by have := i2.isLt; omega
              rw [getD_eq_getElem_ts l1 i1.val 0 hl1, getD_eq_getElem_ts l1 i2.val 0 hl2] at hveq
              exact congrArg _ (Fin.ext (list_nodup_getElem_inj (nodupNat_spec hl1_nd) hl1 hl2 hveq))
          | l1Leaf k => exact (hR0 k).elim
          | bRoot j => exact (hB0 j).elim
          | _ => cases hpeq
      | aL2Leaf i k => exact (hL20 i k).elim
      | aL2Star i1 j1 =>
          cases w with
          | aL2Star i2 j2 =>
              injection hpeq with hi; subst hi
              dsimp [φVal] at hveq
              have hi := ha_info i1
              let ys := l2.getD i1.val []
              have hl1 : j1.val < ys.length := by dsimp [ys]; rw [hi.2.2.2.1]; exact j1.isLt
              have hl2 : j2.val < ys.length := by dsimp [ys]; rw [hi.2.2.2.1]; exact j2.isLt
              change ys.getD j1.val 0 = ys.getD j2.val 0 at hveq
              rw [getD_eq_getElem_ts ys j1.val 0 hl1, getD_eq_getElem_ts ys j2.val 0 hl2] at hveq
              exact congrArg _ (Fin.ext (list_nodup_getElem_inj hi.2.2.2.2.1 hl1 hl2 hveq))
          | aL2Leaf i k => exact (hL20 i k).elim
          | _ => cases hpeq
      | aL3Leaf i1 j1 k1 =>
          cases w with
          | aL3Leaf i2 j2 k2 =>
              injection hpeq with hi hj; subst hi; subst hj
              dsimp [φVal] at hveq
              have hcl := ((ha_info i1).2.2.2.2.2 j1)
              let zs := (l3.getD i1.val []).getD j1.val []
              have hl1 : k1.val < zs.length := by dsimp [zs]; rw [hcl.2.2.2.1]; exact k1.isLt
              have hl2 : k2.val < zs.length := by dsimp [zs]; rw [hcl.2.2.2.1]; exact k2.isLt
              change zs.getD k1.val 0 = zs.getD k2.val 0 at hveq
              rw [getD_eq_getElem_ts zs k1.val 0 hl1, getD_eq_getElem_ts zs k2.val 0 hl2] at hveq
              exact congrArg _ (Fin.ext (list_nodup_getElem_inj hcl.2.2.2.2.1 hl1 hl2 hveq))
          | _ => cases hpeq)

private def wm4ParT : BTab := (.n (.n (.n (.n (.n (.n .e (.l 36)) (.n (.l 33) .e)) (.n (.n (.l 38) .e) (.n (.l 6) .e))) (.n (.n (.n (.l 36) .e) (.n (.l 30) .e)) (.n (.n (.l 35) .e) (.n (.l 2) .e)))) (.n (.n (.n (.n (.l 37) (.l 1)) (.n (.l 31) .e)) (.n (.n (.l 35) .e) (.n (.l 4) .e))) (.n (.n (.n (.l 1) .e) (.n (.l 8) .e)) (.n (.n (.l 5) .e) (.n (.l 1) .e))))) (.n (.n (.n (.n (.n .e (.l 36)) (.n (.l 32) .e)) (.n (.n (.l 37) .e) (.n (.l 4) .e))) (.n (.n (.n (.l 36) .e) (.n (.l 9) .e)) (.n (.n (.l 33) .e) (.n (.l 2) .e)))) (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 30) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e))) (.n (.n (.n (.l 1) .e) (.n (.l 7) .e)) (.n (.n (.l 34) .e) (.n (.l 38) .e))))))
private def wm4RkT : BTab := (.n (.n (.n (.n (.n (.n .e (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 2) .e) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 1)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 1)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 2) .e))))) (.n (.n (.n (.n (.n (.l 1) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 2) .e) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 1)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e))) (.n (.n (.n (.l 2) .e) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 2) .e))))))
private def wm4InvT : BTab := (.n (.n (.n (.n (.n (.n .e (.l 4)) (.n (.l 23) .e)) (.n (.n (.l 11) .e) (.n (.l 27) .e))) (.n (.n (.n (.l 32) (.l 36)) (.n (.l 13) .e)) (.n (.n (.l 21) .e) (.n (.l 9) .e)))) (.n (.n (.n (.n (.l 3) (.l 35)) (.n (.l 24) .e)) (.n (.n (.l 20) .e) (.n (.l 28) .e))) (.n (.n (.n (.l 7) (.l 38)) (.n (.l 26) .e)) (.n (.n (.l 22) .e) (.n (.l 8) .e))))) (.n (.n (.n (.n (.n (.l 1) (.l 34)) (.n (.l 16) .e)) (.n (.n (.l 14) .e) (.n (.l 10) .e))) (.n (.n (.n (.l 6) (.l 37)) (.n (.l 25) .e)) (.n (.n (.l 18) .e) (.n (.l 30) .e)))) (.n (.n (.n (.n (.l 33) (.l 2)) (.n (.l 15) .e)) (.n (.n (.l 19) .e) (.n (.l 29) .e))) (.n (.n (.n (.l 31) .e) (.n (.l 12) .e)) (.n (.n (.l 17) .e) (.n (.l 5) .e))))))
private def wm4L1 : List Nat := [38, 37, 36, 1]
private def wm4L2 : List (List Nat) :=
  [[8, 31], [2, 9], [4, 5, 33, 32], [3, 6, 30, 7, 35, 34]]
private def wm4L3 : List (List (List Nat)) :=
  [[[22], [18]], [[28, 29], [21]], [[25, 26], [14], [13, 16], [17]],
   [[11, 27], [24], [19, 20], [23], [10, 12], [15]]]

private theorem wm4_graceful :
    HasZeroCenteredGraceful (wmTree 2 (by decide)).numEdges (wmTree 2 (by decide)).toGraph .center :=
  zeroCentered_of_staticWm 38 6 wm4ParT wm4RkT wm4InvT wm4L1 wm4L2 wm4L3 (wmTree 2 (by decide)).toRootedH3Tree
    (by decide) rfl rfl (fun ⟨i, hi⟩ => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [wmTree, wmBalRange] at hi; omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl)
    (by decide)

private def wm6ParT : BTab := (.n (.n (.n (.n (.n (.n (.n .e (.l 3)) (.n (.l 74) .e)) (.n (.n (.l 2) (.l 1)) (.n (.l 14) .e))) (.n (.n (.n (.l 1) (.l 2)) (.n (.l 17) .e)) (.n (.n (.l 6) .e) (.n (.l 9) .e)))) (.n (.n (.n (.n (.l 84) (.l 83)) (.n (.l 72) .e)) (.n (.n (.l 80) .e) (.n (.l 12) .e))) (.n (.n (.n (.l 85) (.l 85)) (.n (.l 18) .e)) (.n (.n (.l 76) .e) (.n (.l 7) .e))))) (.n (.n (.n (.n (.n .e (.l 4)) (.n (.l 13) .e)) (.n (.n (.l 82) .e) (.n (.l 15) .e))) (.n (.n (.n (.l 85) (.l 85)) (.n (.l 67) .e)) (.n (.n (.l 78) .e) (.n (.l 9) .e)))) (.n (.n (.n (.n (.l 1) (.l 2)) (.n (.l 70) .e)) (.n (.n (.l 81) .e) (.n (.l 10) .e))) (.n (.n (.n (.l 2) (.l 1)) (.n (.l 16) .e)) (.n (.n (.l 73) .e) (.n (.l 5) .e)))))) (.n (.n (.n (.n (.n (.n .e (.l 81)) (.n (.l 72) .e)) (.n (.n (.l 83) (.l 84)) (.n (.l 71) .e))) (.n (.n (.n (.l 1) (.l 1)) (.n (.l 69) .e)) (.n (.n (.l 80) .e) (.n (.l 76) .e)))) (.n (.n (.n (.n (.l 1) (.l 2)) (.n (.l 70) .e)) (.n (.n (.l 4) .e) (.n (.l 12) .e))) (.n (.n (.n (.l 84) (.l 1)) (.n (.l 18) .e)) (.n (.n (.l 75) .e) (.n (.l 7) .e))))) (.n (.n (.n (.n (.n (.l 84) (.l 2)) (.n (.l 73) .e)) (.n (.n (.l 82) .e) (.n (.l 14) .e))) (.n (.n (.n (.l 85) (.l 85)) (.n (.l 19) .e)) (.n (.n (.l 77) .e) (.n (.l 8) .e)))) (.n (.n (.n (.n (.l 1) (.l 2)) (.n (.l 68) .e)) (.n (.n (.l 79) .e) (.n (.l 10) .e))) (.n (.n (.n (.l 2) (.l 1)) (.n (.l 16) .e)) (.n (.n (.l 11) .e) (.n (.l 5) .e)))))))
private def wm6RkT : BTab := (.n (.n (.n (.n (.n (.n (.n .e (.l 3)) (.n (.l 3) .e)) (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) (.l 1)) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e))))) (.n (.n (.n (.n (.n (.l 1) (.l 3)) (.n (.l 3) .e)) (.n (.n (.l 2) (.l 1)) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))))) (.n (.n (.n (.n (.n (.n (.l 1) (.l 3)) (.n (.l 3) .e)) (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) (.l 1)) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e))))) (.n (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 2) (.l 1)) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 3) .e)) (.n (.n (.l 3) .e) (.n (.l 3) .e)))))))
private def wm6InvT : BTab := (.n (.n (.n (.n (.n (.n (.n .e (.l 18)) (.n (.l 38) .e)) (.n (.n (.l 65) (.l 4)) (.n (.l 28) .e))) (.n (.n (.n (.l 9) (.l 73)) (.n (.l 52) .e)) (.n (.n (.l 43) .e) (.n (.l 23) .e)))) (.n (.n (.n (.n (.l 5) (.l 70)) (.n (.l 36) .e)) (.n (.n (.l 31) (.l 84)) (.n (.l 26) .e))) (.n (.n (.n (.l 14) (.l 77)) (.n (.l 54) .e)) (.n (.n (.l 41) .e) (.n (.l 20) .e))))) (.n (.n (.n (.n (.n (.l 2) (.l 17)) (.n (.l 48) .e)) (.n (.n (.l 24) (.l 82)) (.n (.l 27) .e))) (.n (.n (.n (.l 75) (.l 11)) (.n (.l 32) .e)) (.n (.n (.l 44) .e) (.n (.l 63) .e)))) (.n (.n (.n (.n (.l 7) (.l 72)) (.n (.l 35) .e)) (.n (.n (.l 49) .e) (.n (.l 61) .e))) (.n (.n (.n (.l 16) (.l 79)) (.n (.l 29) .e)) (.n (.n (.l 46) .e) (.n (.l 66) .e)))))) (.n (.n (.n (.n (.n (.n (.l 1) (.l 67)) (.n (.l 37) .e)) (.n (.n (.l 21) (.l 3)) (.n (.l 58) .e))) (.n (.n (.n (.l 76) (.l 12)) (.n (.l 53) .e)) (.n (.n (.l 42) .e) (.n (.l 62) .e)))) (.n (.n (.n (.n (.l 6) (.l 71)) (.n (.l 51) .e)) (.n (.n (.l 34) (.l 85)) (.n (.l 60) .e))) (.n (.n (.n (.l 15) (.l 78)) (.n (.l 55) .e)) (.n (.n (.l 39) .e) (.n (.l 64) .e))))) (.n (.n (.n (.n (.n (.l 81) (.l 69)) (.n (.l 50) .e)) (.n (.n (.l 57) (.l 83)) (.n (.l 59) .e))) (.n (.n (.n (.l 74) (.l 10)) (.n (.l 30) .e)) (.n (.n (.l 45) .e) (.n (.l 22) .e)))) (.n (.n (.n (.n (.l 8) (.l 13)) (.n (.l 33) .e)) (.n (.n (.l 40) .e) (.n (.l 25) .e))) (.n (.n (.n (.l 68) (.l 80)) (.n (.l 56) .e)) (.n (.n (.l 47) .e) (.n (.l 19) .e)))))))
private def wm6L1 : List Nat := [83, 82, 84, 85, 2, 1]
private def wm6L2 : List (List Nat) :=
  [[17, 68], [18, 19], [4, 3, 81, 13], [10, 11, 12, 74, 76, 75],
   [14, 15, 16, 67, 70, 69, 72, 71], [5, 6, 7, 8, 9, 77, 73, 78, 80, 79]]
private def wm6L3 : List (List (List Nat)) :=
  [[[40], [39]], [[44, 45], [43]], [[21, 66], [64], [22, 65], [34]],
   [[54, 55], [31], [52, 53], [32], [28, 57], [29]],
   [[48, 51], [50], [46, 47], [42], [37, 38], [41], [33, 36], [49]],
   [[62, 63], [24], [60, 61], [59], [56, 58], [27], [30, 35], [26], [20, 25], [23]]]

private theorem wm6_graceful :
    HasZeroCenteredGraceful (wmTree 3 (by decide)).numEdges (wmTree 3 (by decide)).toGraph .center :=
  zeroCentered_of_staticWm 85 7 wm6ParT wm6RkT wm6InvT wm6L1 wm6L2 wm6L3 (wmTree 3 (by decide)).toRootedH3Tree
    (by decide) rfl rfl (fun ⟨i, hi⟩ => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [wmTree, wmBalRange] at hi; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by decide)

/-! ### 5.2 Even-Pair Gadgets & Exact Tape-Index Parity -/

/-- Closed-form `R`-side even-pair gadget `R (UD)^{h2} (RL)^{h1 - 1} R` for `e1 = 2 h1, e2 = 2 h2`. -/
def evenPairRPath (h1 h2 : Nat) : List CMove :=
  .R :: repPair .U .D h2 ++ repPair .R .L (h1 - 1) ++ [.R]

/-- Closed-form `L`-side even-pair gadget `U (RL)^{h4} (UD)^{h3 - 1} U` (mirror of `evenPairRPath`). -/
def evenPairLPath (h3 h4 : Nat) : List CMove :=
  .U :: repPair .R .L h4 ++ repPair .U .D (h3 - 1) ++ [.U]

private theorem evenPairRPath_sym (h1 h2 : Nat) :
    (evenPairRPath h1 h2).map CMove.sym = evenPairLPath h1 h2 := by
  have h1m : ∀ r, (repPair .U .D r).map CMove.sym = repPair .R .L r := by
    intro r; induction r with | zero => rfl | succ r ih => simp [repPair, CMove.sym, ih]
  have h2m : ∀ r, (repPair .R .L r).map CMove.sym = repPair .U .D r := by
    intro r; induction r with | zero => rfl | succ r ih => simp [repPair, CMove.sym, ih]
  simp [evenPairRPath, evenPairLPath, CMove.sym, h1m, h2m]

private theorem simWalk_evenPairR (h1 h2 : Nat) (hh1 : 1 ≤ h1) (tL tR : List Nat) :
    simWalk (-1) 0 (2 * h2 :: tL) (2 * h1 :: tR) (evenPairRPath h1 h2) =
      some (1, 0, 0 :: tL, 0 :: tR) := by
  unfold evenPairRPath
  simp only [List.cons_append, simWalk, simStep, ite_true_ts (by omega : (0 : Int) ≤ 0),
    show Int.toNat 0 = 0 from rfl, decAt, ite_true_ts (by omega : 0 < 2 * h1),
    show (-1 : Int) + 1 = 0 by omega, simWalk_append]
  have hu := simWalk_repPair_UD_at h2 0 0 ((2 * h1 - 1) :: tR) [] 0 tL rfl
  simp only [List.nil_append, Nat.zero_add, Int.ofNat_zero] at hu
  rw [hu]; dsimp only
  have hr := simWalk_repPair_RL_at (h1 - 1) 0 0 (0 :: tL) [] 1 tR rfl
  simp only [List.nil_append, Int.ofNat_zero] at hr
  rw [show (2 * h1 - 1) :: tR = (1 + 2 * (h1 - 1)) :: tR by congr 1; omega, hr]
  simp [decAt]

private theorem simWalk_evenPairL (h3 h4 : Nat) (hh3 : 1 ≤ h3) (tL tR : List Nat) :
    simWalk 0 (-1) (2 * h3 :: tL) (2 * h4 :: tR) (evenPairLPath h3 h4) =
      some (0, 1, 0 :: tL, 0 :: tR) := by
  have h := simWalk_sym (evenPairRPath h3 h4) (-1) 0 (2 * h4 :: tR) (2 * h3 :: tL)
  rw [simWalk_evenPairR h3 h4 hh3 tR tL, evenPairRPath_sym] at h
  exact h

private theorem simParWalk_repPair_UD (k : Nat) (s : SimParState) (hrem : 2 * k ≤ s.rem) :
    let s' := simParWalk s (repPair .U .D k)
    s'.A = s.A + k ∧ s'.rem = s.rem - 2 * k ∧ s'.hL = s.hL ∧ s'.hR = s.hR ∧
    ∀ x, s'.par x = if (s.A ≤ x ∧ x < s.A + k) ∨ (s.A + s.rem - k ≤ x ∧ x < s.A + s.rem)
      then s.hL.toNat else s.par x := by
  induction k generalizing s with
  | zero =>
      dsimp [repPair, simParWalk]
      refine ⟨by omega, by omega, rfl, rfl, fun x => ?_⟩
      rw [ite_false_ts (by omega)]
  | succ k ih =>
      dsimp [repPair, simParWalk]
      let s2 := simParStep (simParStep s .U) .D
      have hs2A : s2.A = s.A + 1 := rfl
      have hs2R : s2.rem = s.rem - 2 := by dsimp [s2, simParStep]; omega
      have hs2L : s2.hL = s.hL := rfl
      have hs2Hr : s2.hR = s.hR := by dsimp [s2, simParStep]; omega
      obtain ⟨hA, hR, hL, hHr, hP⟩ := ih s2 (by omega)
      refine ⟨by rw [hA, hs2A]; omega,
              by rw [hR, hs2R]; omega,
              by rw [hL, hs2L],
              by rw [hHr, hs2Hr], fun x => ?_⟩
      rw [hP x, hs2A, hs2R, hs2L]
      dsimp [s2, simParStep]
      have hhi : s.A + 1 + (s.rem - 2) = s.A + s.rem - 1 := by omega
      have hlo : s.A + s.rem - 1 - k = s.A + s.rem - (k + 1) := by omega
      rw [hhi, hlo]
      by_cases h1 : s.A + 1 ≤ x ∧ x < s.A + 1 + k ∨ s.A + s.rem - (k + 1) ≤ x ∧ x < s.A + s.rem - 1
      · rw [ite_true_ts h1, ite_true_ts (h1.elim (fun ⟨_, _⟩ => Or.inl ⟨by omega, by omega⟩) (fun ⟨_, _⟩ => Or.inr ⟨by omega, by omega⟩))]
      · rw [ite_false_ts h1]
        by_cases h2 : x = s.A
        · rw [ite_true_ts h2, ite_true_ts (Or.inl ⟨by omega, by omega⟩)]
        · rw [ite_false_ts h2]
          by_cases h3 : x = s.A + (s.rem - 1)
          · rw [ite_true_ts h3, ite_true_ts (Or.inr ⟨by omega, by omega⟩)]
          · rw [ite_false_ts h3, ite_false_ts (fun h => h.elim
              (fun ⟨_, _⟩ => h1 (Or.inl ⟨by omega, by omega⟩))
              (fun ⟨_, _⟩ => h1 (Or.inr ⟨by omega, by omega⟩)))]

private theorem simParWalk_repPair_RL (k : Nat) (s : SimParState) (hrem : 2 * k ≤ s.rem) :
    let s' := simParWalk s (repPair .R .L k)
    s'.A = s.A + k ∧ s'.rem = s.rem - 2 * k ∧ s'.hL = s.hL ∧ s'.hR = s.hR ∧
    ∀ x, s'.par x = if (s.A ≤ x ∧ x < s.A + k) ∨ (s.A + s.rem - k ≤ x ∧ x < s.A + s.rem)
      then s.hR.toNat else s.par x := by
  induction k generalizing s with
  | zero =>
      dsimp [repPair, simParWalk]
      refine ⟨by omega, by omega, rfl, rfl, fun x => ?_⟩
      rw [ite_false_ts (by omega)]
  | succ k ih =>
      dsimp [repPair, simParWalk]
      let s2 := simParStep (simParStep s .R) .L
      have hs2A : s2.A = s.A + 1 := rfl
      have hs2R : s2.rem = s.rem - 2 := by dsimp [s2, simParStep]; omega
      have hs2L : s2.hL = s.hL := by dsimp [s2, simParStep]; omega
      have hs2Hr : s2.hR = s.hR := rfl
      obtain ⟨hA, hR, hL, hHr, hP⟩ := ih s2 (by omega)
      refine ⟨by rw [hA, hs2A]; omega,
              by rw [hR, hs2R]; omega,
              by rw [hL, hs2L],
              by rw [hHr, hs2Hr], fun x => ?_⟩
      rw [hP x, hs2A, hs2R, hs2Hr]
      dsimp [s2, simParStep]
      have hhi : s.A + 1 + (s.rem - 2) = s.A + s.rem - 1 := by omega
      have hlo : s.A + s.rem - 1 - k = s.A + s.rem - (k + 1) := by omega
      have htop : s.A + 1 + (s.rem - 1 - 1) = s.A + s.rem - 1 := by omega
      rw [hhi, hlo, htop]
      by_cases h1 : s.A + 1 ≤ x ∧ x < s.A + 1 + k ∨ s.A + s.rem - (k + 1) ≤ x ∧ x < s.A + s.rem - 1
      · rw [ite_true_ts h1, ite_true_ts (h1.elim (fun ⟨_, _⟩ => Or.inl ⟨by omega, by omega⟩) (fun ⟨_, _⟩ => Or.inr ⟨by omega, by omega⟩))]
      · rw [ite_false_ts h1]
        by_cases h2 : x = s.A + s.rem - 1
        · rw [ite_true_ts h2, ite_true_ts (Or.inr ⟨by omega, by omega⟩)]
        · rw [ite_false_ts h2]
          by_cases h3 : x = s.A
          · rw [ite_true_ts h3, ite_true_ts (Or.inl ⟨by omega, by omega⟩)]
          · rw [ite_false_ts h3, ite_false_ts (fun h => h.elim
              (fun ⟨_, _⟩ => h1 (Or.inl ⟨by omega, by omega⟩))
              (fun ⟨_, _⟩ => h1 (Or.inr ⟨by omega, by omega⟩)))]

/-- An injective slot assignment realizing `b.stars` inside the outer tape window
    `[a2, a2 + hiL) ∪ (b2 - hiR, b2]`. -/
def ArmOkIn (hiL hiR a2 b2 : Nat) (par qbx : Nat → Nat) (host : Nat) (b : BranchA) : Prop :=
  ∃ f : Fin b.stars.length → Nat,
    Function.Injective f ∧
    ∀ j, ((a2 ≤ f j ∧ f j < a2 + hiL) ∨ (b2 + 1 - hiR ≤ f j ∧ f j ≤ b2)) ∧
         par (f j) = host ∧ qbx (f j) = b.stars[j]

private theorem armOkIn_mono {hiL hiR hiL' hiR' a2 b2 : Nat} {par par' qbx : Nat → Nat}
    {host : Nat} {b : BranchA}
    (hL : hiL ≤ hiL') (hR : hiR ≤ hiR')
    (hpar : ∀ x, x < a2 + hiL ∨ b2 + 1 - hiR ≤ x → par' x = par x)
    (h : ArmOkIn hiL hiR a2 b2 par qbx host b) :
    ArmOkIn hiL' hiR' a2 b2 par' qbx host b := by
  obtain ⟨f, hinj, hsp⟩ := h
  refine ⟨f, hinj, fun j => ?_⟩
  have ⟨hr, hp, hq⟩ := hsp j
  refine ⟨?_, ?_, hq⟩
  · rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, h2⟩
  · rw [hpar (f j) (hr.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1)), hp]

private theorem armOkIn_repPair_band {hiL hiR a2 b2 pL0 pR0 k : Nat} {par qbx : Nat → Nat}
    {host : Nat} (hk : 1 ≤ k) (hsep : a2 + (pL0 + k) ≤ b2 + 1 - (pR0 + k))
    (hhiL : pL0 + k ≤ hiL) (hhiR : pR0 + k ≤ hiR)
    (hpar_odd : (pL0 + pR0) % 2 = 1) (hb : pR0 + k ≤ b2 + 1)
    (hparL : ∀ t < k, par (a2 + (pL0 + t)) = host)
    (hparR : ∀ t < k, par (b2 - (pR0 + t)) = host)
    (hqL : ∀ t < k, qbx (a2 + (pL0 + t)) = if (pL0 + t) % 2 = 0 then 2 else 1)
    (hqR : ∀ t < k, qbx (b2 - (pR0 + t)) = if (pR0 + t) % 2 = 0 then 2 else 1) :
    ArmOkIn hiL hiR a2 b2 par qbx host (wmBranch k hk) := by
  let f : Fin (wmBranch k hk).stars.length → Nat := fun j =>
    let t := j.val / 2
    if j.val % 2 = (pL0 + t) % 2 then a2 + (pL0 + t) else b2 - (pR0 + t)
  refine ⟨f, ?_, ?_⟩
  · intro j1 j2 heq
    have hj1 : j1.val / 2 < k := by have := j1.isLt; simp [wmBranch, rep21_length] at this; omega
    have hj2 : j2.val / 2 < k := by have := j2.isLt; simp [wmBranch, rep21_length] at this; omega
    dsimp [f] at heq
    split at heq <;> split at heq
    · apply Fin.ext; omega
    · omega
    · omega
    · apply Fin.ext; omega
  · intro j
    have hlt : j.val / 2 < k := by have := j.isLt; simp [wmBranch, rep21_length] at this; omega
    have hge : (wmBranch k hk).stars[j] = if j.val % 2 = 0 then 2 else 1 := rep21_getElem k j.val j.isLt
    rw [hge]; dsimp [f]
    split
    · refine ⟨Or.inl ⟨by omega, by omega⟩, hparL _ hlt, ?_⟩
      rw [hqL _ hlt]; by_cases h : j.val % 2 = 0
      · rw [ite_true_ts (by omega), ite_true_ts h]
      · rw [ite_false_ts (by omega), ite_false_ts h]
    · refine ⟨Or.inr ⟨by omega, by omega⟩, hparR _ hlt, ?_⟩
      rw [hqR _ hlt]; by_cases h : j.val % 2 = 0
      · rw [ite_true_ts (by omega), ite_true_ts h]
      · rw [ite_false_ts (by omega), ite_false_ts h]

private theorem nat_eq_of_div2_mod2_true {a b r : Nat} (hd : a / 2 = b / 2)
    (ha : a % 2 = r) (hb : b % 2 = r) : a = b := by omega

private theorem nat_eq_of_div2_mod2_false {a b r : Nat} (hr : r < 2) (hd : a / 2 = b / 2)
    (ha : a % 2 ≠ r) (hb : b % 2 ≠ r) : a = b := by omega

private theorem nat_eq_of_add_eq {a p t1 t2 : Nat} (h : a + (p + t1) = a + (p + t2)) : t1 = t2 := by omega

private theorem nat_eq_of_sub_eq {b p t1 t2 : Nat} (h1 : p + t1 ≤ b) (h2 : p + t2 ≤ b)
    (h : b - (p + t1) = b - (p + t2)) : t1 = t2 := by omega

private theorem nat_ne_add_sub {a b pL pR t1 t2 k : Nat}
    (hsep : a + (pL + k) ≤ b + 1 - (pR + k)) (h1 : t1 < k) (h2 : t2 < k)
    (h : a + (pL + t1) = b - (pR + t2)) : False := by omega

private theorem nat_sub_mem_hiR {b hi p t n : Nat}
    (hhi : p + n ≤ hi) (hb : p + n ≤ b + 1) (ht : t < n) :
    b + 1 - hi ≤ b - (p + t) ∧ b - (p + t) ≤ b := by omega

private theorem mod2_flip_eq0 {j pL pR t : Nat}
    (hodd : (pL + pR) % 2 = 1) (hne : j % 2 ≠ (pL + t) % 2) (h0 : j % 2 = 0) :
    (pR + t) % 2 = 0 := by omega

private theorem mod2_flip_ne0 {j pL pR t : Nat}
    (hodd : (pL + pR) % 2 = 1) (hne : j % 2 ≠ (pL + t) % 2) (h0 : j % 2 ≠ 0) :
    (pR + t) % 2 ≠ 0 := by omega

private theorem armOkIn_repPair_plus2 {hiL hiR a2 b2 pL0 pR0 k xEv xOd : Nat} {par qbx : Nat → Nat}
    {host : Nat} (hk : 2 ≤ k)
    (hsep : a2 + (pL0 + (k - 1)) ≤ b2 + 1 - (pR0 + (k - 1)))
    (hhiL : pL0 + (k - 1) ≤ hiL) (hhiR : pR0 + (k - 1) ≤ hiR)
    (hpar_odd : (pL0 + pR0) % 2 = 1) (hb : pR0 + (k - 1) ≤ b2 + 1)
    (hEv_rng : (a2 ≤ xEv ∧ xEv < a2 + hiL) ∨ (b2 + 1 - hiR ≤ xEv ∧ xEv ≤ b2))
    (hOd_rng : (a2 ≤ xOd ∧ xOd < a2 + hiL) ∨ (b2 + 1 - hiR ≤ xOd ∧ xOd ≤ b2))
    (hne0 : xEv ≠ xOd)
    (hEv_disjL : ∀ t < k - 1, xEv ≠ a2 + (pL0 + t))
    (hEv_disjR : ∀ t < k - 1, xEv ≠ b2 - (pR0 + t))
    (hOd_disjL : ∀ t < k - 1, xOd ≠ a2 + (pL0 + t))
    (hOd_disjR : ∀ t < k - 1, xOd ≠ b2 - (pR0 + t))
    (hparEv : par xEv = host) (hparOd : par xOd = host)
    (hqEv : qbx xEv = 2) (hqOd : qbx xOd = 1)
    (hparL : ∀ t < k - 1, par (a2 + (pL0 + t)) = host)
    (hparR : ∀ t < k - 1, par (b2 - (pR0 + t)) = host)
    (hqL : ∀ t < k - 1, qbx (a2 + (pL0 + t)) = if (pL0 + t) % 2 = 0 then 2 else 1)
    (hqR : ∀ t < k - 1, qbx (b2 - (pR0 + t)) = if (pR0 + t) % 2 = 0 then 2 else 1) :
    ArmOkIn hiL hiR a2 b2 par qbx host (wmBranch k (by omega)) := by
  let f : Fin (wmBranch k (by omega)).stars.length → Nat := fun j =>
    match j.val / 2 with
    | 0 => if j.val % 2 = 0 then xEv else xOd
    | t + 1 => if j.val % 2 = (pL0 + t) % 2 then a2 + (pL0 + t) else b2 - (pR0 + t)
  have hdisj : ∀ (t : Nat) (ht : t < k - 1) (m : Nat) (e : Nat),
      (e = xEv ∨ e = xOd) →
      e ≠ (if m = (pL0 + t) % 2 then a2 + (pL0 + t) else b2 - (pR0 + t)) := by
    intro t ht m e he
    split
    · rcases he with rfl | rfl
      · exact hEv_disjL t ht
      · exact hOd_disjL t ht
    · rcases he with rfl | rfl
      · exact hEv_disjR t ht
      · exact hOd_disjR t ht
  refine ⟨f, ?_, ?_⟩
  · intro j1 j2 heq
    have hj1 : j1.val / 2 < k := by have := j1.isLt; simp [wmBranch, rep21_length] at this; omega
    have hj2 : j2.val / 2 < k := by have := j2.isLt; simp [wmBranch, rep21_length] at this; omega
    dsimp [f] at heq
    cases h1d : j1.val / 2 with
    | zero =>
        cases h2d : j2.val / 2 with
        | zero =>
            rw [h1d, h2d] at heq
            dsimp only at heq
            by_cases m1 : j1.val % 2 = 0 <;> by_cases m2 : j2.val % 2 = 0
            · exact Fin.ext (nat_eq_of_div2_mod2_true (h1d.trans h2d.symm) m1 m2)
            · rw [ite_true_ts m1, ite_false_ts m2] at heq; exact absurd heq hne0
            · rw [ite_false_ts m1, ite_true_ts m2] at heq; exact absurd heq.symm hne0
            · exact Fin.ext (nat_eq_of_div2_mod2_false (by decide) (h1d.trans h2d.symm) m1 m2)
        | succ t2 =>
            rw [h1d, h2d] at heq
            dsimp only at heq
            by_cases m1 : j1.val % 2 = 0
            · rw [ite_true_ts m1] at heq; exact absurd heq (hdisj t2 (Nat.lt_sub_of_add_lt (h2d ▸ hj2)) _ xEv (Or.inl rfl))
            · rw [ite_false_ts m1] at heq; exact absurd heq (hdisj t2 (Nat.lt_sub_of_add_lt (h2d ▸ hj2)) _ xOd (Or.inr rfl))
    | succ t1 =>
        cases h2d : j2.val / 2 with
        | zero =>
            rw [h1d, h2d] at heq
            dsimp only at heq
            by_cases m2 : j2.val % 2 = 0
            · rw [ite_true_ts m2] at heq; exact absurd heq.symm (hdisj t1 (Nat.lt_sub_of_add_lt (h1d ▸ hj1)) _ xEv (Or.inl rfl))
            · rw [ite_false_ts m2] at heq; exact absurd heq.symm (hdisj t1 (Nat.lt_sub_of_add_lt (h1d ▸ hj1)) _ xOd (Or.inr rfl))
        | succ t2 =>
            have ht1 : t1 < k - 1 := Nat.lt_sub_of_add_lt (h1d ▸ hj1)
            have ht2 : t2 < k - 1 := Nat.lt_sub_of_add_lt (h2d ▸ hj2)
            rw [h1d, h2d] at heq
            dsimp only at heq
            by_cases m1 : j1.val % 2 = (pL0 + t1) % 2 <;> by_cases m2 : j2.val % 2 = (pL0 + t2) % 2
            · rw [ite_true_ts m1, ite_true_ts m2] at heq
              have ht := nat_eq_of_add_eq heq; subst ht
              exact Fin.ext (nat_eq_of_div2_mod2_true (h1d.trans h2d.symm) m1 m2)
            · rw [ite_true_ts m1, ite_false_ts m2] at heq
              exact (nat_ne_add_sub hsep ht1 ht2 heq).elim
            · rw [ite_false_ts m1, ite_true_ts m2] at heq
              exact (nat_ne_add_sub hsep ht2 ht1 heq.symm).elim
            · rw [ite_false_ts m1, ite_false_ts m2] at heq
              have ht := nat_eq_of_sub_eq
                (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht1 _) hb))
                (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht2 _) hb)) heq
              subst ht
              exact Fin.ext (nat_eq_of_div2_mod2_false (Nat.mod_lt _ (by decide)) (h1d.trans h2d.symm) m1 m2)
  · intro j
    have hlt : j.val / 2 < k := by have := j.isLt; simp [wmBranch, rep21_length] at this; omega
    have hge : (wmBranch k (by omega)).stars[j] = if j.val % 2 = 0 then 2 else 1 := rep21_getElem k j.val j.isLt
    rw [hge]; dsimp [f]
    cases hd : j.val / 2 with
    | zero =>
        dsimp only
        by_cases h : j.val % 2 = 0
        · rw [ite_true_ts h, ite_true_ts h]; exact ⟨hEv_rng, hparEv, hqEv⟩
        · rw [ite_false_ts h, ite_false_ts h]; exact ⟨hOd_rng, hparOd, hqOd⟩
    | succ t =>
        dsimp only
        have ht : t < k - 1 := Nat.lt_sub_of_add_lt (hd ▸ hlt)
        by_cases hc : j.val % 2 = (pL0 + t) % 2
        · rw [ite_true_ts hc]
          refine ⟨Or.inl ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left ht _) _) (Nat.add_le_add_left hhiL _)⟩, hparL t ht, ?_⟩
          rw [hqL t ht]
          by_cases h : j.val % 2 = 0
          · rw [ite_true_ts (hc.symm.trans h), ite_true_ts h]
          · rw [ite_false_ts (fun h' => h (hc.trans h')), ite_false_ts h]
        · rw [ite_false_ts hc]
          refine ⟨Or.inr (nat_sub_mem_hiR hhiR hb ht), hparR t ht, ?_⟩
          rw [hqR t ht]
          by_cases h : j.val % 2 = 0
          · rw [ite_true_ts (mod2_flip_eq0 hpar_odd hc h), ite_true_ts h]
          · rw [ite_false_ts (mod2_flip_ne0 hpar_odd hc h), ite_false_ts h]

private theorem parR4_eval {L0 L1 L2 L3 R3 R2 R1 u v : Nat} {base : Nat → Nat}
    (h01 : L0 < L1) (h12 : L1 ≤ L2) (h23 : L2 ≤ L3) (h33 : L3 < R3) (h32 : R3 ≤ R2) (h21 : R2 ≤ R1) :
    let f (x : Nat) :=
      if x = L3 then v
      else if (L2 ≤ x ∧ x < L3) ∨ (R3 ≤ x ∧ x < R2) then v
      else if (L1 ≤ x ∧ x < L2) ∨ (R2 ≤ x ∧ x < R1) then u
      else if x = L0 then v else base x
    (∀ x, x < L0 ∨ R1 ≤ x → f x = base x) ∧
    f L0 = v ∧ f L3 = v ∧
    (∀ x, L1 ≤ x → x < L2 → f x = u) ∧ (∀ x, R2 ≤ x → x < R1 → f x = u) ∧
    (∀ x, L2 ≤ x → x < L3 → f x = v) ∧ (∀ x, R3 ≤ x → x < R2 → f x = v) := by
  have hn : ∀ {P Q : Prop}, ¬P → ¬Q → ¬(P ∨ Q) := fun np nq h => h.elim np nq
  refine ⟨fun x hx => hx.elim
      (fun hx => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (by omega)])
      (fun hx => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (by omega)]),
    by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (hn (by omega) (by omega)), ite_true_ts rfl],
    by dsimp only; rw [ite_true_ts rfl],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_true_ts (Or.inl ⟨h1, h2⟩)],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_true_ts (Or.inr ⟨h1, h2⟩)],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_true_ts (Or.inl ⟨h1, h2⟩)],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_true_ts (Or.inr ⟨h1, h2⟩)]⟩

private theorem parL4_eval {L1 L2 L3 R4 R3 R2 R1 R0 u v : Nat} {base : Nat → Nat}
    (h12 : L1 ≤ L2) (h23 : L2 ≤ L3) (h34 : L3 ≤ R4) (h43 : R4 < R3) (h32 : R3 ≤ R2) (h21 : R2 ≤ R1) (h10 : R1 < R0) :
    let f (x : Nat) :=
      if x = R4 then u
      else if (L2 ≤ x ∧ x < L3) ∨ (R3 ≤ x ∧ x < R2) then u
      else if (L1 ≤ x ∧ x < L2) ∨ (R2 ≤ x ∧ x < R1) then v
      else if x = R1 then u else base x
    (∀ x, x < L1 ∨ R0 ≤ x → f x = base x) ∧
    f R1 = u ∧ f R4 = u ∧
    (∀ x, L1 ≤ x → x < L2 → f x = v) ∧ (∀ x, R2 ≤ x → x < R1 → f x = v) ∧
    (∀ x, L2 ≤ x → x < L3 → f x = u) ∧ (∀ x, R3 ≤ x → x < R2 → f x = u) := by
  have hn : ∀ {P Q : Prop}, ¬P → ¬Q → ¬(P ∨ Q) := fun np nq h => h.elim np nq
  refine ⟨fun x hx => hx.elim
      (fun hx => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (by omega)])
      (fun hx => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (by omega)]),
    by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_false_ts (hn (by omega) (by omega)), ite_true_ts rfl],
    by dsimp only; rw [ite_true_ts rfl],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_true_ts (Or.inl ⟨h1, h2⟩)],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_false_ts (hn (by omega) (by omega)), ite_true_ts (Or.inr ⟨h1, h2⟩)],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_true_ts (Or.inl ⟨h1, h2⟩)],
    fun x h1 h2 => by dsimp only; rw [ite_false_ts (by omega), ite_true_ts (Or.inr ⟨h1, h2⟩)]⟩

private theorem add_mem_ivl (a p d t : Nat) (ht : t < d) :
    a + p ≤ a + (p + t) ∧ a + (p + t) < a + (p + d) := by omega

private theorem sub_mem_ivl (b p d t : Nat) (ht : t < d) (hb : p + d ≤ b + 1) :
    b + 1 - (p + d) ≤ b - (p + t) ∧ b - (p + t) < b + 1 - p := by omega

private theorem epR_arith {a2 b2 i0 h1 h2 r0 : Nat} (hh1 : 2 ≤ h1)
    (hB : a2 + i0 + (2 * (h1 + h2) + r0) = b2 + 1 - i0) :
    2 * h2 ≤ 2 * (h1 + h2) + r0 - 1 ∧
    (2 * (h1 + h2) + r0 - 1) - 2 * h2 = 2 * h1 + r0 - 1 ∧
    2 * (h1 - 1) ≤ 2 * h1 + r0 - 1 ∧
    (2 * h1 + r0 - 1) - 2 * (h1 - 1) = r0 + 1 ∧
    i0 + 1 + h2 + (h1 - 1) = i0 + h1 + h2 ∧
    i0 + h2 + (h1 - 1) = i0 + h1 + h2 - 1 ∧
    a2 + (i0 + 1) + (2 * (h1 + h2) + r0 - 1) = b2 + 1 - i0 ∧
    a2 + (i0 + 1 + h2) + (2 * h1 + r0 - 1) = b2 + 1 - (i0 + h2) ∧
    a2 + (i0 + h1 + h2) + 1 + (r0 + 1 - 1) = b2 + 1 - (i0 + h1 + h2 - 1) ∧
    a2 + i0 < a2 + (i0 + 1) ∧
    a2 + (i0 + 1) ≤ a2 + (i0 + 1 + h2) ∧
    a2 + (i0 + 1 + h2) ≤ a2 + (i0 + h1 + h2) ∧
    a2 + (i0 + h1 + h2) < b2 + 1 - (i0 + h1 + h2 - 1) ∧
    b2 + 1 - (i0 + h1 + h2 - 1) ≤ b2 + 1 - (i0 + h2) ∧
    b2 + 1 - (i0 + h2) ≤ b2 + 1 - i0 ∧
    i0 + h2 + (h1 - 1) ≤ b2 + 1 ∧ i0 + h2 ≤ b2 + 1 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
   by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem evenPairR_par_spec (a2 b2 i0 h1 h2 uL vR : Nat) (s0 : SimParState)
    (hh1 : 2 ≤ h1) (hA : s0.A = a2 + i0) (hB : s0.A + s0.rem = b2 + 1 - i0)
    (hrem : 2 * (h1 + h2) ≤ s0.rem) (hL0 : s0.hL = (uL : Int) - 1) (hR0 : s0.hR = (vR : Int)) :
    let s1 := simParWalk s0 (evenPairRPath h1 h2)
    s1.A = a2 + (i0 + h1 + h2 + 1) ∧
    s1.A + s1.rem = b2 + 1 - (i0 + h1 + h2 - 1) ∧
    s1.hL = (uL : Int) + 1 ∧ s1.hR = (vR : Int) ∧
    (∀ x, x < a2 + i0 ∨ b2 + 1 - i0 ≤ x → s1.par x = s0.par x) ∧
    s1.par (a2 + i0) = vR ∧ s1.par (a2 + (i0 + h1 + h2)) = vR ∧
    (∀ t < h2, s1.par (a2 + (i0 + 1 + t)) = uL ∧ s1.par (b2 - (i0 + t)) = uL) ∧
    (∀ t < h1 - 1, s1.par (a2 + (i0 + 1 + h2 + t)) = vR ∧ s1.par (b2 - (i0 + h2 + t)) = vR) := by
  dsimp only [evenPairRPath]
  rw [show CMove.R :: repPair .U .D h2 ++ repPair .R .L (h1 - 1) ++ [.R] =
    [.R] ++ repPair .U .D h2 ++ repPair .R .L (h1 - 1) ++ [.R] from rfl]
  rw [simParWalk_append, simParWalk_append, simParWalk_append]
  obtain ⟨r0, hr0⟩ : ∃ r0, s0.rem = 2 * (h1 + h2) + r0 :=
    ⟨s0.rem - 2 * (h1 + h2), (Nat.add_sub_of_le hrem).symm⟩
  obtain ⟨a_r1, a_s1, a_r2, a_s2, heqL, heqR, a_saB, a_sbB, a_sdB,
          b01, b12, b23, b33, b32, b21, bh1, bh2⟩ := epR_arith hh1 (hr0 ▸ hA ▸ hB)
  let sa := simParStep s0 .R
  let sb := simParWalk sa (repPair .U .D h2)
  let sc := simParWalk sb (repPair .R .L (h1 - 1))
  have hsaA : sa.A = a2 + (i0 + 1) := by change s0.A + 1 = _; rw [hA, Nat.add_assoc]
  have hsaR : sa.rem = 2 * (h1 + h2) + r0 - 1 := by change s0.rem - 1 = _; rw [hr0]
  have hsaL : sa.hL = (uL : Int) := by change s0.hL + 1 = _; rw [hL0]; exact Int.sub_add_cancel ..
  have h1s := simParWalk_repPair_UD h2 sa (hsaR ▸ a_r1)
  have hsbA : sb.A = a2 + (i0 + 1 + h2) := (h1s.1 : sb.A = sa.A + h2).trans (by rw [hsaA, Nat.add_assoc])
  have hsbR : sb.rem = 2 * h1 + r0 - 1 := (h1s.2.1 : sb.rem = sa.rem - 2 * h2).trans (hsaR ▸ a_s1)
  have hsbL : sb.hL = (uL : Int) := (h1s.2.2.1 : sb.hL = sa.hL).trans hsaL
  have hsbHr : sb.hR = (vR : Int) := (h1s.2.2.2.1 : sb.hR = sa.hR).trans hR0
  have h2s := simParWalk_repPair_RL (h1 - 1) sb (hsbR ▸ a_r2)
  have hscA : sc.A = a2 + (i0 + h1 + h2) :=
    (h2s.1 : sc.A = sb.A + (h1 - 1)).trans (by rw [hsbA, Nat.add_assoc, heqL])
  have hscR : sc.rem = r0 + 1 := (h2s.2.1 : sc.rem = sb.rem - 2 * (h1 - 1)).trans (hsbR ▸ a_s2)
  have hscL : sc.hL = (uL : Int) := (h2s.2.2.1 : sc.hL = sb.hL).trans hsbL
  have hscHr : sc.hR = (vR : Int) := (h2s.2.2.2.1 : sc.hR = sb.hR).trans hsbHr
  have hpar : ∀ x, (simParStep sc .R).par x =
      if x = a2 + (i0 + h1 + h2) then vR
      else if (a2 + (i0 + 1 + h2) ≤ x ∧ x < a2 + (i0 + h1 + h2)) ∨
              (b2 + 1 - (i0 + h1 + h2 - 1) ≤ x ∧ x < b2 + 1 - (i0 + h2)) then vR
      else if (a2 + (i0 + 1) ≤ x ∧ x < a2 + (i0 + 1 + h2)) ∨
              (b2 + 1 - (i0 + h2) ≤ x ∧ x < b2 + 1 - i0) then uL
      else if x = a2 + i0 then vR else s0.par x := by
    intro x
    change (if x = sc.A then sc.hR.toNat else sc.par x) = _
    rw [hscA, show sc.hR.toNat = vR by rw [hscHr]; rfl,
        (h2s.2.2.2.2 : ∀ y, sc.par y = _) x, (h1s.2.2.2.2 : ∀ y, sb.par y = _) x,
        show sb.hR.toNat = vR by rw [hsbHr]; rfl, show sa.hL.toNat = uL by rw [hsaL]; rfl,
        hsbA, hsbR, hsaA, hsaR, a_sbB, a_saB,
        show sa.par x = if x = a2 + i0 then vR else s0.par x by
          change (if x = s0.A then s0.hR.toNat else s0.par x) = _; rw [hA, hR0]; rfl,
        Nat.add_assoc a2, Nat.sub_sub, Nat.add_assoc a2, Nat.sub_sub, heqL, heqR]
  obtain ⟨hOut, hP0, hP3, hUL, hUR, hVL, hVR⟩ :=
    parR4_eval (u := uL) (v := vR) (base := s0.par) b01 b12 b23 b33 b32 b21
  change (simParStep sc .R).A = _ ∧ _
  refine ⟨by change sc.A + 1 = _; rw [hscA, Nat.add_assoc],
          by change sc.A + 1 + (sc.rem - 1) = _; rw [hscA, hscR]; exact a_sdB,
          by change sc.hL + 1 = _; rw [hscL],
          hscHr, fun x hx => (hpar x).trans (hOut x hx),
          (hpar _).trans hP0, (hpar _).trans hP3,
          fun t ht => ?_, fun t ht => ?_⟩
  · have h1i := add_mem_ivl a2 (i0 + 1) h2 t ht
    have h2i := sub_mem_ivl b2 i0 h2 t ht bh2
    exact ⟨(hpar _).trans (hUL _ h1i.1 h1i.2), (hpar _).trans (hUR _ h2i.1 h2i.2)⟩
  · have h1i := add_mem_ivl a2 (i0 + 1 + h2) (h1 - 1) t ht
    have h2i := sub_mem_ivl b2 (i0 + h2) (h1 - 1) t ht bh1
    rw [heqL] at h1i; rw [heqR] at h2i
    exact ⟨(hpar _).trans (hVL _ h1i.1 h1i.2), (hpar _).trans (hVR _ h2i.1 h2i.2)⟩

/-- **Theorem `T6b` (Even-Pair `R`-Gadget Parity Lemma)**:
    On `e1 = 2 h1` (`h1` even `≥ 2`, on `R`) and `e2 = 2 h2` (`h2` odd, on `L`),
    starting at equal odd tape offset `i0`, `evenPairRPath h1 h2` assigns both arms
    exact half-even / half-odd tape indices while advancing `(iL, iR)` to the odd pair
    `(i0 + h1 + h2 + 1, i0 + h1 + h2 - 1)`. -/
theorem evenPair_R_parity (a2 b2 i0 h1 h2 uL vR : Nat) (s0 : SimParState) (qbx : Nat → Nat)
    (hi0 : i0 % 2 = 1) (hh1 : 2 ≤ h1 ∧ h1 % 2 = 0) (hh2 : h2 % 2 = 1)
    (hA : s0.A = a2 + i0) (hB : s0.A + s0.rem = b2 + 1 - i0)
    (hrem : 2 * (h1 + h2) ≤ s0.rem) (hb2 : i0 + h1 + h2 ≤ b2)
    (hL0 : s0.hL = (uL : Int) - 1) (hR0 : s0.hR = (vR : Int))
    (hqL : ∀ t, i0 ≤ t → t < i0 + h1 + h2 + 1 → qbx (a2 + t) = if t % 2 = 0 then 2 else 1)
    (hqR : ∀ t, i0 ≤ t → t < i0 + h1 + h2 - 1 → qbx (b2 - t) = if t % 2 = 0 then 2 else 1) :
    let s1 := simParWalk s0 (evenPairRPath h1 h2)
    s1.A = a2 + (i0 + h1 + h2 + 1) ∧
    s1.A + s1.rem = b2 + 1 - (i0 + h1 + h2 - 1) ∧
    s1.hL = (uL : Int) + 1 ∧ s1.hR = (vR : Int) ∧
    (∀ x, x < a2 + i0 ∨ b2 + 1 - i0 ≤ x → s1.par x = s0.par x) ∧
    ArmOkIn (i0 + h1 + h2 + 1) (i0 + h1 + h2 - 1) a2 b2 s1.par qbx uL (wmBranch h2 (by omega)) ∧
    ArmOkIn (i0 + h1 + h2 + 1) (i0 + h1 + h2 - 1) a2 b2 s1.par qbx vR (wmBranch h1 (by omega)) := by
  obtain ⟨rA, rB, rL, rR, rOut, rP0, rP1, rPU, rPV⟩ :=
    evenPairR_par_spec a2 b2 i0 h1 h2 uL vR s0 hh1.1 hA hB hrem hL0 hR0
  have hsep : a2 + (i0 + h1 + h2 + 1) ≤ b2 + 1 - (i0 + h1 + h2 - 1) := by omega
  clear hA hB hrem hL0 hR0
  refine ⟨rA, rB, rL, rR, rOut, ?_, ?_⟩
  · exact armOkIn_repPair_band (pL0 := i0 + 1) (pR0 := i0) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => (rPU t ht).1) (fun t ht => (rPU t ht).2)
      (fun t ht => hqL _ (by omega) (by omega)) (fun t ht => hqR _ (by omega) (by omega))
  · exact armOkIn_repPair_plus2 (pL0 := i0 + 1 + h2) (pR0 := i0 + h2)
      (xEv := a2 + (i0 + h1 + h2)) (xOd := a2 + i0) hh1.1
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      rP1 rP0
      (by rw [hqL _ (by omega) (by omega), ite_true_ts (by omega)])
      (by rw [hqL _ (by omega) (by omega), ite_false_ts (by omega)])
      (fun t ht => (rPV t ht).1) (fun t ht => (rPV t ht).2)
      (fun t ht => hqL _ (by omega) (by omega)) (fun t ht => hqR _ (by omega) (by omega))

private theorem epL_arith {a2 b2 iL1 iR1 h3 h4 r0 : Nat} (hh3 : 2 ≤ h3)
    (hB : a2 + iL1 + (2 * (h3 + h4) + r0) = b2 + 1 - iR1) :
    2 * h4 ≤ 2 * (h3 + h4) + r0 - 1 ∧
    (2 * (h3 + h4) + r0 - 1) - 2 * h4 = 2 * h3 + r0 - 1 ∧
    2 * (h3 - 1) ≤ 2 * h3 + r0 - 1 ∧
    (2 * h3 + r0 - 1) - 2 * (h3 - 1) = r0 + 1 ∧
    iL1 + h4 + (h3 - 1) = iL1 + h3 + h4 - 1 ∧
    iR1 + 1 + h4 + (h3 - 1) = iR1 + h3 + h4 ∧
    a2 + iL1 + (2 * (h3 + h4) + r0 - 1) = b2 + 1 - (iR1 + 1) ∧
    a2 + (iL1 + h4) + (2 * h3 + r0 - 1) = b2 + 1 - (iR1 + 1 + h4) ∧
    a2 + (iL1 + h3 + h4 - 1) + (r0 + 1 - 1) = b2 - (iR1 + h3 + h4) ∧
    a2 + iL1 + (2 * (h3 + h4) + r0 - 1) = b2 - iR1 ∧
    b2 - (iR1 + h3 + h4) = b2 + 1 - (iR1 + h3 + h4 + 1) ∧
    b2 + 1 - (iR1 + 1) = b2 - iR1 ∧
    a2 + iL1 ≤ a2 + (iL1 + h4) ∧
    a2 + (iL1 + h4) ≤ a2 + (iL1 + h3 + h4 - 1) ∧
    a2 + (iL1 + h3 + h4 - 1) ≤ b2 - (iR1 + h3 + h4) ∧
    b2 - (iR1 + h3 + h4) < b2 + 1 - (iR1 + h3 + h4) ∧
    b2 + 1 - (iR1 + h3 + h4) ≤ b2 + 1 - (iR1 + 1 + h4) ∧
    b2 + 1 - (iR1 + 1 + h4) ≤ b2 - iR1 ∧
    b2 - iR1 < b2 + 1 - iR1 ∧
    iR1 + 1 + h4 + (h3 - 1) ≤ b2 + 1 ∧ iR1 + 1 + h4 ≤ b2 + 1 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
   by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
   by omega, by omega, by omega, by omega, by omega⟩

private theorem evenPairL_par_spec (a2 b2 iL1 iR1 h3 h4 uL vR : Nat) (s0 : SimParState)
    (hh3 : 2 ≤ h3) (hA : s0.A = a2 + iL1) (hB : s0.A + s0.rem = b2 + 1 - iR1)
    (hrem : 2 * (h3 + h4) ≤ s0.rem) (_hvR1 : 1 ≤ vR)
    (hL0 : s0.hL = (uL : Int)) (hR0 : s0.hR = (vR : Int) + 1) :
    let s1 := simParWalk s0 (evenPairLPath h3 h4)
    s1.A = a2 + (iL1 + h3 + h4 - 1) ∧
    s1.A + s1.rem = b2 + 1 - (iR1 + h3 + h4 + 1) ∧
    s1.hL = (uL : Int) ∧ s1.hR = (vR : Int) - 1 ∧
    (∀ x, x < a2 + iL1 ∨ b2 + 1 - iR1 ≤ x → s1.par x = s0.par x) ∧
    s1.par (b2 - iR1) = uL ∧ s1.par (b2 - (iR1 + h3 + h4)) = uL ∧
    (∀ t < h4, s1.par (a2 + (iL1 + t)) = vR ∧ s1.par (b2 - (iR1 + 1 + t)) = vR) ∧
    (∀ t < h3 - 1, s1.par (a2 + (iL1 + h4 + t)) = uL ∧ s1.par (b2 - (iR1 + 1 + h4 + t)) = uL) := by
  dsimp only [evenPairLPath]
  rw [show CMove.U :: repPair .R .L h4 ++ repPair .U .D (h3 - 1) ++ [.U] =
    [.U] ++ repPair .R .L h4 ++ repPair .U .D (h3 - 1) ++ [.U] from rfl]
  rw [simParWalk_append, simParWalk_append, simParWalk_append]
  obtain ⟨r0, hr0⟩ : ∃ r0, s0.rem = 2 * (h3 + h4) + r0 :=
    ⟨s0.rem - 2 * (h3 + h4), (Nat.add_sub_of_le hrem).symm⟩
  obtain ⟨a_r1, a_s1, a_r2, a_s2, heqL, heqR, a_saB, a_sbB, a_scTop, a_s0Top, a_sdB, hri,
          b12, b23, b34, b43, b32, b21, b10, bh3, bh4⟩ := epL_arith hh3 (hr0 ▸ hA ▸ hB)
  let sa := simParStep s0 .U
  let sb := simParWalk sa (repPair .R .L h4)
  let sc := simParWalk sb (repPair .U .D (h3 - 1))
  have hsaA : sa.A = a2 + iL1 := hA
  have hsaR : sa.rem = 2 * (h3 + h4) + r0 - 1 := by change s0.rem - 1 = _; rw [hr0]
  have hsaHr : sa.hR = (vR : Int) := by change s0.hR - 1 = _; rw [hR0]; exact Int.add_sub_cancel ..
  have h1s := simParWalk_repPair_RL h4 sa (hsaR ▸ a_r1)
  have hsbA : sb.A = a2 + (iL1 + h4) := (h1s.1 : sb.A = sa.A + h4).trans (by rw [hsaA, Nat.add_assoc])
  have hsbR : sb.rem = 2 * h3 + r0 - 1 := (h1s.2.1 : sb.rem = sa.rem - 2 * h4).trans (hsaR ▸ a_s1)
  have hsbL : sb.hL = (uL : Int) := (h1s.2.2.1 : sb.hL = sa.hL).trans hL0
  have hsbHr : sb.hR = (vR : Int) := (h1s.2.2.2.1 : sb.hR = sa.hR).trans hsaHr
  have h2s := simParWalk_repPair_UD (h3 - 1) sb (hsbR ▸ a_r2)
  have hscA : sc.A = a2 + (iL1 + h3 + h4 - 1) :=
    (h2s.1 : sc.A = sb.A + (h3 - 1)).trans (by rw [hsbA, Nat.add_assoc, heqL])
  have hscR : sc.rem = r0 + 1 := (h2s.2.1 : sc.rem = sb.rem - 2 * (h3 - 1)).trans (hsbR ▸ a_s2)
  have hscL : sc.hL = (uL : Int) := (h2s.2.2.1 : sc.hL = sb.hL).trans hsbL
  have hscHr : sc.hR = (vR : Int) := (h2s.2.2.2.1 : sc.hR = sb.hR).trans hsbHr
  have hscTop : sc.A + (sc.rem - 1) = b2 - (iR1 + h3 + h4) := by rw [hscA, hscR]; exact a_scTop
  have hpar : ∀ x, (simParStep sc .U).par x =
      if x = b2 - (iR1 + h3 + h4) then uL
      else if (a2 + (iL1 + h4) ≤ x ∧ x < a2 + (iL1 + h3 + h4 - 1)) ∨
              (b2 + 1 - (iR1 + h3 + h4) ≤ x ∧ x < b2 + 1 - (iR1 + 1 + h4)) then uL
      else if (a2 + iL1 ≤ x ∧ x < a2 + (iL1 + h4)) ∨
              (b2 + 1 - (iR1 + 1 + h4) ≤ x ∧ x < b2 - iR1) then vR
      else if x = b2 - iR1 then uL else s0.par x := by
    intro x
    change (if x = sc.A + (sc.rem - 1) then sc.hL.toNat else sc.par x) = _
    rw [hscTop, show sc.hL.toNat = uL by rw [hscL]; rfl,
        (h2s.2.2.2.2 : ∀ y, sc.par y = _) x, (h1s.2.2.2.2 : ∀ y, sb.par y = _) x,
        show sb.hL.toNat = uL by rw [hsbL]; rfl, show sa.hR.toNat = vR by rw [hsaHr]; rfl,
        hsbA, hsbR, hsaA, hsaR, a_sbB, a_saB,
        show sa.par x = if x = b2 - iR1 then uL else s0.par x by
          change (if x = s0.A + (s0.rem - 1) then s0.hL.toNat else s0.par x) = _
          rw [hA, hr0, a_s0Top, hL0]; rfl,
        Nat.add_assoc a2, Nat.sub_sub, Nat.add_assoc a2, Nat.sub_sub, hri, heqL, heqR]
  obtain ⟨hOut, hP0, hP4, hVL, hVR, hUL, hUR⟩ :=
    parL4_eval (u := uL) (v := vR) (base := s0.par) b12 b23 b34 b43 b32 b21 b10
  change (simParStep sc .U).A = _ ∧ _
  refine ⟨hscA, by change sc.A + (sc.rem - 1) = _; exact hscTop.trans a_sdB,
          hscL, by change sc.hR - 1 = _; rw [hscHr],
          fun x hx => (hpar x).trans (hOut x hx),
          (hpar _).trans hP0, (hpar _).trans hP4,
          fun t ht => ?_, fun t ht => ?_⟩
  · have h1i := add_mem_ivl a2 iL1 h4 t ht
    have h2i := sub_mem_ivl b2 (iR1 + 1) h4 t ht bh4
    rw [hri] at h2i
    exact ⟨(hpar _).trans (hVL _ h1i.1 h1i.2), (hpar _).trans (hVR _ h2i.1 h2i.2)⟩
  · have h1i := add_mem_ivl a2 (iL1 + h4) (h3 - 1) t ht
    have h2i := sub_mem_ivl b2 (iR1 + 1 + h4) (h3 - 1) t ht bh3
    rw [heqL] at h1i; rw [heqR] at h2i
    exact ⟨(hpar _).trans (hUL _ h1i.1 h1i.2), (hpar _).trans (hUR _ h2i.1 h2i.2)⟩

/-- **Theorem `T6b` (Even-Pair `L`-Gadget Parity Lemma)**:
    Symmetric counterpart on `e3 = 2 h3` (`h3` even `≥ 2`, on `L`) and `e4 = 2 h4` (`h4` odd, on `R`),
    starting from odd `(iL1, iR1)`. -/
theorem evenPair_L_parity (a2 b2 iL1 iR1 h3 h4 uL vR : Nat) (s0 : SimParState) (qbx : Nat → Nat)
    (hiL : iL1 % 2 = 1) (hiR : iR1 % 2 = 1) (hh3 : 2 ≤ h3 ∧ h3 % 2 = 0) (hh4 : h4 % 2 = 1)
    (hA : s0.A = a2 + iL1) (hB : s0.A + s0.rem = b2 + 1 - iR1)
    (hrem : 2 * (h3 + h4) ≤ s0.rem) (hb2 : iR1 + h3 + h4 + 1 ≤ b2) (hvR1 : 1 ≤ vR)
    (hL0 : s0.hL = (uL : Int)) (hR0 : s0.hR = (vR : Int) + 1)
    (hqL : ∀ t, iL1 ≤ t → t < iL1 + h3 + h4 - 1 → qbx (a2 + t) = if t % 2 = 0 then 2 else 1)
    (hqR : ∀ t, iR1 ≤ t → t < iR1 + h3 + h4 + 1 → qbx (b2 - t) = if t % 2 = 0 then 2 else 1) :
    let s1 := simParWalk s0 (evenPairLPath h3 h4)
    s1.A = a2 + (iL1 + h3 + h4 - 1) ∧
    s1.A + s1.rem = b2 + 1 - (iR1 + h3 + h4 + 1) ∧
    s1.hL = (uL : Int) ∧ s1.hR = (vR : Int) - 1 ∧
    (∀ x, x < a2 + iL1 ∨ b2 + 1 - iR1 ≤ x → s1.par x = s0.par x) ∧
    ArmOkIn (iL1 + h3 + h4 - 1) (iR1 + h3 + h4 + 1) a2 b2 s1.par qbx uL (wmBranch h3 (by omega)) ∧
    ArmOkIn (iL1 + h3 + h4 - 1) (iR1 + h3 + h4 + 1) a2 b2 s1.par qbx vR (wmBranch h4 (by omega)) := by
  obtain ⟨rA, rB, rL, rR, rOut, rP0, rP1, rPV, rPU⟩ :=
    evenPairL_par_spec a2 b2 iL1 iR1 h3 h4 uL vR s0 hh3.1 hA hB hrem hvR1 hL0 hR0
  have hsep : a2 + (iL1 + h3 + h4 - 1) ≤ b2 + 1 - (iR1 + h3 + h4 + 1) := by omega
  clear hA hB hrem hvR1 hL0 hR0
  refine ⟨rA, rB, rL, rR, rOut, ?_, ?_⟩
  · exact armOkIn_repPair_plus2 (pL0 := iL1 + h4) (pR0 := iR1 + 1 + h4)
      (xEv := b2 - (iR1 + h3 + h4)) (xOd := b2 - iR1) hh3.1
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩) (by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      (fun t ht => by omega) (fun t ht => by omega)
      rP1 rP0
      (by rw [hqR _ (by omega) (by omega), ite_true_ts (by omega)])
      (by rw [hqR _ (by omega) (by omega), ite_false_ts (by omega)])
      (fun t ht => (rPU t ht).1) (fun t ht => (rPU t ht).2)
      (fun t ht => hqL _ (by omega) (by omega)) (fun t ht => hqR _ (by omega) (by omega))
  · exact armOkIn_repPair_band (pL0 := iL1) (pR0 := iR1 + 1) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => (rPV t ht).1) (fun t ht => (rPV t ht).2)
      (fun t ht => hqL _ (by omega) (by omega)) (fun t ht => hqR _ (by omega) (by omega))

/-! ### 5.3 Middle 4-Arm Blocks, Permutation Algebra & Concrete Offset Gadgets -/

private def wmMidL (s : Nat) (hs : 1 ≤ s) : Nat → List BranchA
  | 0 => []
  | q + 1 => wmBranch (s + 1) (by omega) :: wmBranch (s + 2) (by omega) :: wmMidL (s + 4) (by omega) q

private def wmMidR (s : Nat) (hs : 1 ≤ s) : Nat → List BranchA
  | 0 => []
  | q + 1 => wmBranch s hs :: wmBranch (s + 3) (by omega) :: wmMidR (s + 4) (by omega) q

private def wmMidBlocks (s : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => (2 * s + 3) + wmMidBlocks (s + 4) q

private def wmMidPath (s : Nat) : Nat → List CMove
  | 0 => []
  | q + 1 => evenPairRPath s (s + 1) ++ evenPairLPath (s + 2) (s + 3) ++ wmMidPath (s + 4) q

private theorem wmMid_lengths (s q : Nat) (hs : 1 ≤ s) :
    (wmMidL s hs q).length = 2 * q ∧ (wmMidR s hs q).length = 2 * q := by
  induction q generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ q ih =>
      have ⟨h1, h2⟩ := ih (s + 4) (by omega)
      simp only [wmMidL, wmMidR, List.length_cons, h1, h2]; omega

private theorem wmMid_sums (s q : Nat) (hs : 1 ≤ s) :
    ((wmMidL s hs q).map (·.stars.length)).sum + ((wmMidR s hs q).map (·.stars.length)).sum =
      4 * wmMidBlocks s q ∧
    ((wmMidL s hs q).map BranchA.numEdges).sum + ((wmMidR s hs q).map BranchA.numEdges).sum =
      4 * q + 10 * wmMidBlocks s q := by
  induction q generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ q ih =>
      have ⟨h1, h2⟩ := ih (s + 4) (by omega)
      simp only [wmMidL, wmMidR, wmMidBlocks, List.map_cons, List.sum_cons,
        wmBranch, BranchA.numEdges, BranchA.numL2, BranchA.numL3, rep21_length, rep21_sum] at h1 h2 ⊢
      omega

private theorem lp_pull {α : Type} (pre : List α) (x : α) (suf : List α) :
    ListPerm (x :: (pre ++ suf)) (pre ++ x :: suf) := by
  induction pre with
  | nil => exact ListPerm.refl _
  | cons y ys ih =>
      exact (ListPerm.swap x y (ys ++ suf)).trans (ListPerm.cons y ih)

private theorem wmMid_perm (s q : Nat) (hs : 1 ≤ s) :
    ListPerm (wmBalRange s (4 * q) hs) (wmMidL s hs q ++ wmMidR s hs q) := by
  induction q generalizing s with
  | zero => exact ListPerm.refl []
  | succ q ih =>
      have hbal : wmBalRange s (4 * (q + 1)) hs =
          wmBranch s hs :: wmBranch (s + 1) (by omega) :: wmBranch (s + 2) (by omega) ::
            wmBranch (s + 3) (by omega) :: wmBalRange (s + 4) (4 * q) (by omega) := by
        rw [show 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 by omega]; rfl
      rw [hbal]
      simp only [wmMidL, wmMidR, List.cons_append]
      have hrest := ih (s + 4) (by omega)
      let mL := wmMidL (s + 4) (by omega) q
      let mR := wmMidR (s + 4) (by omega) q
      have h1 : ListPerm
          (wmBranch s hs :: wmBranch (s + 1) (by omega) :: wmBranch (s + 2) (by omega) ::
            wmBranch (s + 3) (by omega) :: wmBalRange (s + 4) (4 * q) (by omega))
          (wmBranch s hs :: wmBranch (s + 1) (by omega) :: wmBranch (s + 2) (by omega) ::
            wmBranch (s + 3) (by omega) :: (mL ++ mR)) :=
        ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ hrest)))
      have h2 := lp_pull (wmBranch (s + 1) (by omega) :: wmBranch (s + 2) (by omega) :: mL)
        (wmBranch s hs) (wmBranch (s + 3) (by omega) :: mR)
      simp only [List.cons_append] at h2
      have h3 := lp_pull mL (wmBranch (s + 3) (by omega)) mR
      have h6 := ListPerm.cons (wmBranch (s + 1) (by omega)) (ListPerm.cons (wmBranch (s + 2) (by omega)) h3)
      exact h1.trans ((ListPerm.cons _ h6).trans h2)

private theorem simWalk_wmMid (s q : Nat) (hs : 2 ≤ s) (tL tR : List Nat) :
    simWalk (-1) 0
      ((wmMidL s (by omega) q).map (·.stars.length) ++ tL)
      ((wmMidR s (by omega) q).map (·.stars.length) ++ tR)
      (wmMidPath s q) =
      some ((2 * q : Int) - 1, (2 * q : Int),
        List.replicate (2 * q) 0 ++ tL, List.replicate (2 * q) 0 ++ tR) := by
  induction q generalizing s with
  | zero => simp [wmMidL, wmMidR, wmMidPath, simWalk]
  | succ q ih =>
      simp only [wmMidL, wmMidR, wmMidPath, List.map_cons, List.cons_append,
        wmBranch, rep21_length, simWalk_append]
      rw [simWalk_evenPairR s (s + 1) (by omega)]
      dsimp only
      have hL1 := simWalk_prepend_zeros 1 1 (evenPairLPath (s + 2) (s + 3)) 0 (-1)
        (2 * (s + 2) :: ((wmMidL (s + 4) (by omega) q).map (·.stars.length) ++ tL))
        (2 * (s + 3) :: ((wmMidR (s + 4) (by omega) q).map (·.stars.length) ++ tR))
      rw [simWalk_evenPairL (s + 2) (s + 3) (by omega)] at hL1
      have hL1' : simWalk 1 0
          (0 :: 2 * (s + 2) :: ((wmMidL (s + 4) (by omega) q).map (·.stars.length) ++ tL))
          (0 :: 2 * (s + 3) :: ((wmMidR (s + 4) (by omega) q).map (·.stars.length) ++ tR))
          (evenPairLPath (s + 2) (s + 3)) =
          some (1, 2,
            0 :: 0 :: ((wmMidL (s + 4) (by omega) q).map (·.stars.length) ++ tL),
            0 :: 0 :: ((wmMidR (s + 4) (by omega) q).map (·.stars.length) ++ tR)) := by
        simpa using hL1
      rw [hL1']; dsimp only
      have hsh := simWalk_prepend_zeros 2 2 (wmMidPath (s + 4) q) (-1) 0
        ((wmMidL (s + 4) (by omega) q).map (·.stars.length) ++ tL)
        ((wmMidR (s + 4) (by omega) q).map (·.stars.length) ++ tR)
      rw [ih (s + 4) (by omega)] at hsh
      have hsh' : simWalk 1 2
          (0 :: 0 :: ((wmMidL (s + 4) (by omega) q).map (·.stars.length) ++ tL))
          (0 :: 0 :: ((wmMidR (s + 4) (by omega) q).map (·.stars.length) ++ tR))
          (wmMidPath (s + 4) q) =
          some ((2 * (q + 1) : Int) - 1, (2 * (q + 1) : Int),
            0 :: 0 :: (List.replicate (2 * q) 0 ++ tL),
            0 :: 0 :: (List.replicate (2 * q) 0 ++ tR)) := by
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append] at hsh
        rw [show (-1 : Int) + (2 : Nat) = 1 by omega, show (0 : Int) + (2 : Nat) = 2 by omega,
            show (2 * q : Int) - 1 + (2 : Nat) = (2 * (q + 1) : Int) - 1 by omega,
            show (2 * q : Int) + (2 : Nat) = (2 * (q + 1) : Int) by omega] at hsh
        exact hsh
      rw [hsh', show 2 * (q + 1) = 2 * q + 1 + 1 by omega]
      simp [List.replicate_succ]

private theorem simParWalk_wmMid (a2 b2 s q i0 u0 v0 : Nat) (s0 : SimParState) (qbx : Nat → Nat)
    (hs : 2 ≤ s ∧ s % 2 = 0) (hi0 : i0 % 2 = 1)
    (hA : s0.A = a2 + i0) (hB : s0.A + s0.rem = b2 + 1 - i0)
    (hrem : 4 * wmMidBlocks s q ≤ s0.rem) (hb2 : i0 + 2 * wmMidBlocks s q ≤ b2) (hv0 : 2 * q ≤ v0)
    (hL0 : s0.hL = (u0 : Int) - 1) (hR0 : s0.hR = (v0 : Int))
    (hqL : ∀ t, i0 ≤ t → t < i0 + 2 * wmMidBlocks s q → qbx (a2 + t) = if t % 2 = 0 then 2 else 1)
    (hqR : ∀ t, i0 ≤ t → t < i0 + 2 * wmMidBlocks s q → qbx (b2 - t) = if t % 2 = 0 then 2 else 1) :
    let s' := simParWalk s0 (wmMidPath s q)
    let hi := i0 + 2 * wmMidBlocks s q
    s'.A = a2 + hi ∧ s'.A + s'.rem = b2 + 1 - hi ∧
    s'.hL = ((u0 + 2 * q : Nat) : Int) - 1 ∧ s'.hR = ((v0 - 2 * q : Nat) : Int) ∧
    (∀ x, x < a2 + i0 ∨ b2 + 1 - i0 ≤ x → s'.par x = s0.par x) ∧
    (∀ (j : Nat) (hj : j < (wmMidL s (by omega) q).length),
      ArmOkIn hi hi a2 b2 s'.par qbx (u0 + j) ((wmMidL s (by omega) q)[j]'hj)) ∧
    (∀ (j : Nat) (hj : j < (wmMidR s (by omega) q).length),
      ArmOkIn hi hi a2 b2 s'.par qbx (v0 - j) ((wmMidR s (by omega) q)[j]'hj)) := by
  induction q generalizing s i0 u0 v0 s0 with
  | zero =>
      dsimp [wmMidPath, wmMidBlocks, simParWalk]
      refine ⟨hA, hB, by simpa using hL0, by simpa using hR0, fun _ _ => rfl,
        fun _ hj => by simp [wmMidL] at hj, fun _ hj => by simp [wmMidR] at hj⟩
  | succ q ih =>
      dsimp [wmMidPath]
      rw [simParWalk_append, simParWalk_append]
      have hbl : wmMidBlocks s (q + 1) = (2 * s + 3) + wmMidBlocks (s + 4) q := rfl
      let s1 := simParWalk s0 (evenPairRPath s (s + 1))
      obtain ⟨s1A, s1B, s1L, s1R, s1Out, armL0, armR0⟩ :=
        evenPair_R_parity a2 b2 i0 s (s + 1) u0 v0 s0 qbx hi0 hs (by omega)
          hA hB (by omega) (by omega) hL0 hR0
          (fun t h1 h2 => hqL t h1 (by omega)) (fun t h1 h2 => hqR t h1 (by omega))
      change s1.A = _ at s1A; change s1.A + s1.rem = _ at s1B
      change s1.hL = _ at s1L; change s1.hR = _ at s1R
      let s2 := simParWalk s1 (evenPairLPath (s + 2) (s + 3))
      obtain ⟨s2A, s2B, s2L, s2R, s2Out, armL1, armR1⟩ :=
        evenPair_L_parity a2 b2 (i0 + s + (s + 1) + 1) (i0 + s + (s + 1) - 1) (s + 2) (s + 3)
          (u0 + 1) (v0 - 1) s1 qbx (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
          s1A s1B (by omega) (by omega) (by omega) s1L (by omega)
          (fun t h1 h2 => hqL t (by omega) (by omega)) (fun t h1 h2 => hqR t (by omega) (by omega))
      change s2.A = _ at s2A; change s2.A + s2.rem = _ at s2B
      change s2.hL = _ at s2L; change s2.hR = _ at s2R
      have s2A' : s2.A = a2 + (i0 + 2 * (2 * s + 3)) := by omega
      have s2B' : s2.A + s2.rem = b2 + 1 - (i0 + 2 * (2 * s + 3)) := by omega
      let s3 := simParWalk s2 (wmMidPath (s + 4) q)
      obtain ⟨s3A, s3B, s3L, s3R, s3Out, armsL, armsR⟩ :=
        ih (s + 4) (i0 + 2 * (2 * s + 3)) (u0 + 2) (v0 - 2) s2
          ⟨by omega, by omega⟩ (by omega) s2A' s2B' (by omega) (by omega) (by omega)
          (by omega) (by omega)
          (fun t h1 h2 => hqL t (by omega) (by omega)) (fun t h1 h2 => hqR t (by omega) (by omega))
      change s3.A = _ at s3A; change s3.A + s3.rem = _ at s3B
      change s3.hL = _ at s3L; change s3.hR = _ at s3R
      change ∀ x, _ → s3.par x = s2.par x at s3Out
      change ∀ x, _ → s2.par x = s1.par x at s2Out
      change ∀ x, _ → s1.par x = s0.par x at s1Out
      have hhi : i0 + 2 * (2 * s + 3) + 2 * wmMidBlocks (s + 4) q = i0 + 2 * wmMidBlocks s (q + 1) := by omega
      refine ⟨by change s3.A = _; rw [← hhi]; exact s3A,
              by change s3.A + s3.rem = _; rw [← hhi]; exact s3B,
              by change s3.hL = _; rw [s3L]; omega,
              by change s3.hR = _; rw [s3R]; omega,
              fun x hx => by
                change s3.par x = s0.par x
                rw [s3Out x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
                    s2Out x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
                    s1Out x hx],
              ?_, ?_⟩
      · intro j hj
        match j with
        | 0 =>
            simpa [wmMidL] using armOkIn_mono (by omega) (by omega)
              (fun x hx => (s3Out x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))).trans (s2Out x hx)) armL0
        | 1 =>
            simpa [wmMidL] using armOkIn_mono (by omega) (by omega)
              (fun x hx => s3Out x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))) armL1
        | j + 2 =>
            simpa [wmMidL, show u0 + (j + 2) = u0 + 2 + j by omega, hhi] using armsL j (by simp [wmMidL] at hj; omega)
      · intro j hj
        match j with
        | 0 =>
            simpa [wmMidR] using armOkIn_mono (by omega) (by omega)
              (fun x hx => (s3Out x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))).trans (s2Out x hx)) armR0
        | 1 =>
            simpa [wmMidR] using armOkIn_mono (by omega) (by omega)
              (fun x hx => s3Out x (hx.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))) armR1
        | j + 2 =>
            simpa [wmMidR, show v0 - (j + 2) = v0 - 2 - j by omega, hhi] using armsR j (by simp [wmMidR] at hj; omega)

/-! ### 5.4 Concrete Offset Simulator for Fixed Stage-2 Prefix/Tail Gadgets -/

private structure OffSt where
  iL : Nat
  iR : Nat
  u : Int
  v : Int
  ok : Bool
  oL : List (Nat × Sum Nat Nat)
  oR : List (Nat × Sum Nat Nat)
deriving DecidableEq

private def offStep (st : OffSt) (mv : CMove) : OffSt :=
  match mv with
  | .U => { st with iR := st.iR + 1, v := st.v + 1, ok := st.ok && decide (0 ≤ st.u),
                    oR := (st.iR, .inl st.u.toNat) :: st.oR }
  | .D => { st with iL := st.iL + 1, v := st.v - 1, ok := st.ok && decide (0 ≤ st.u),
                    oL := (st.iL, .inl st.u.toNat) :: st.oL }
  | .R => { st with iL := st.iL + 1, u := st.u + 1, ok := st.ok && decide (0 ≤ st.v),
                    oL := (st.iL, .inr st.v.toNat) :: st.oL }
  | .L => { st with iR := st.iR + 1, u := st.u - 1, ok := st.ok && decide (0 ≤ st.v),
                    oR := (st.iR, .inr st.v.toNat) :: st.oR }

private def offWalk : OffSt → List CMove → OffSt
  | st, [] => st
  | st, m :: ms => offWalk (offStep st m) ms

private def hostOf (u0 v0 : Nat) : Sum Nat Nat → Nat
  | .inl i => u0 + i
  | .inr j => v0 - j

private theorem offWalk_spec (a2 b2 u0 v0 : Nat) :
    (path : List CMove) → (st : OffSt) → (s : SimParState) →
    s.A = a2 + st.iL → s.A + s.rem = b2 + 1 - st.iR →
    path.length ≤ s.rem → st.iR + path.length ≤ b2 + 1 →
    s.hL = (u0 : Int) + st.u → s.hR = (v0 : Int) - st.v →
    (∀ p ∈ st.oL, p.1 < st.iL ∧ s.par (a2 + p.1) = hostOf u0 v0 p.2) →
    (∀ p ∈ st.oR, p.1 < st.iR ∧ s.par (b2 - p.1) = hostOf u0 v0 p.2) →
    let st' := offWalk st path
    let s' := simParWalk s path
    (st'.ok = true →
      s'.A = a2 + st'.iL ∧ s'.A + s'.rem = b2 + 1 - st'.iR ∧
      s'.hL = (u0 : Int) + st'.u ∧ s'.hR = (v0 : Int) - st'.v ∧
      (∀ x, x < a2 + st.iL ∨ b2 + 1 - st.iR ≤ x → s'.par x = s.par x) ∧
      (∀ p ∈ st'.oL, p.1 < st'.iL ∧ s'.par (a2 + p.1) = hostOf u0 v0 p.2) ∧
      (∀ p ∈ st'.oR, p.1 < st'.iR ∧ s'.par (b2 - p.1) = hostOf u0 v0 p.2))
  | [], st, s, hA, hB, _, _, hL, hR, hoL, hoR, _ =>
      ⟨hA, hB, hL, hR, fun _ _ => rfl, hoL, hoR⟩
  | mv :: ms, st, s, hA, hB, hlen, hb2, hL, hR, hoL, hoR, hok => by
      have hok1 : (offStep st mv).ok = true := by
        have hmono : ∀ (l : List CMove) (x : OffSt), (offWalk x l).ok = true → x.ok = true := by
          intro l; induction l with
          | nil => intro _ h; exact h
          | cons m ls ih =>
              intro x h; have := ih _ h
              cases m <;> dsimp [offStep] at this <;> exact ((Bool.and_eq_true _ _).mp this).1
        exact hmono ms (offStep st mv) hok
      cases mv with
      | U =>
          have hu : 0 ≤ st.u := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hok1).2
          have hr := offWalk_spec a2 b2 u0 v0 ms (offStep st .U) (simParStep s .U)
            hA (by dsimp [offStep, simParStep]; simp at hlen; omega)
            (by dsimp [simParStep]; simp at hlen; omega) (by dsimp [offStep]; simp at hb2; omega)
            hL (by dsimp [offStep, simParStep]; omega)
            (fun p hp => by
              have ⟨h1, h2⟩ := hoL p hp
              refine ⟨h1, ?_⟩
              dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega), h2])
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hrest
              · refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep, hostOf]; rw [ite_true_ts (by simp at hlen; omega)]; omega
              · have ⟨h1, h2⟩ := hoR p hrest
                refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega), h2]) hok
          refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun x hx => ?_, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
          dsimp only [simParWalk]
          rw [hr.2.2.2.2.1 x (hx.elim (fun h => Or.inl h) (fun h => Or.inr (by dsimp [offStep]; omega)))]
          dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega)]
      | D =>
          have hu : 0 ≤ st.u := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hok1).2
          have hr := offWalk_spec a2 b2 u0 v0 ms (offStep st .D) (simParStep s .D)
            (by dsimp [offStep, simParStep]; omega) (by dsimp [offStep, simParStep]; simp at hlen; omega)
            (by dsimp [simParStep]; simp at hlen; omega) (by dsimp [offStep]; simp at hb2; omega)
            hL (by dsimp [offStep, simParStep]; omega)
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hrest
              · refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep, hostOf]; rw [ite_true_ts (by omega)]; omega
              · have ⟨h1, h2⟩ := hoL p hrest
                refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep]; rw [ite_false_ts (by omega), h2])
            (fun p hp => by
              have ⟨h1, h2⟩ := hoR p hp
              refine ⟨h1, ?_⟩
              dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega), h2]) hok
          refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun x hx => ?_, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
          dsimp only [simParWalk]
          rw [hr.2.2.2.2.1 x (hx.elim (fun h => Or.inl (by dsimp [offStep]; omega)) (fun h => Or.inr h))]
          dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega)]
      | R =>
          have hv : 0 ≤ st.v := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hok1).2
          have hr := offWalk_spec a2 b2 u0 v0 ms (offStep st .R) (simParStep s .R)
            (by dsimp [offStep, simParStep]; omega) (by dsimp [offStep, simParStep]; simp at hlen; omega)
            (by dsimp [simParStep]; simp at hlen; omega) (by dsimp [offStep]; simp at hb2; omega)
            (by dsimp [offStep, simParStep]; omega) hR
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hrest
              · refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep, hostOf]; rw [ite_true_ts (by omega)]; omega
              · have ⟨h1, h2⟩ := hoL p hrest
                refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep]; rw [ite_false_ts (by omega), h2])
            (fun p hp => by
              have ⟨h1, h2⟩ := hoR p hp
              refine ⟨h1, ?_⟩
              dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega), h2]) hok
          refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun x hx => ?_, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
          dsimp only [simParWalk]
          rw [hr.2.2.2.2.1 x (hx.elim (fun h => Or.inl (by dsimp [offStep]; omega)) (fun h => Or.inr h))]
          dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega)]
      | L =>
          have hv : 0 ≤ st.v := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hok1).2
          have hr := offWalk_spec a2 b2 u0 v0 ms (offStep st .L) (simParStep s .L)
            hA (by dsimp [offStep, simParStep]; simp at hlen; omega)
            (by dsimp [simParStep]; simp at hlen; omega) (by dsimp [offStep]; simp at hb2; omega)
            (by dsimp [offStep, simParStep]; omega) hR
            (fun p hp => by
              have ⟨h1, h2⟩ := hoL p hp
              refine ⟨h1, ?_⟩
              dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega), h2])
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hrest
              · refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep, hostOf]; rw [ite_true_ts (by simp at hlen; omega)]; omega
              · have ⟨h1, h2⟩ := hoR p hrest
                refine ⟨by dsimp [offStep]; omega, ?_⟩
                dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega), h2]) hok
          refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun x hx => ?_, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
          dsimp only [simParWalk]
          rw [hr.2.2.2.2.1 x (hx.elim (fun h => Or.inl h) (fun h => Or.inr (by dsimp [offStep]; omega)))]
          dsimp [simParStep]; rw [ite_false_ts (by simp at hlen; omega)]

private def interleave {α : Type} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

private def nodupSum : List (Sum Nat Nat) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupSum xs

private theorem nodupSum_spec : {xs : List (Sum Nat Nat)} → nodupSum xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [nodupSum, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, nodupSum_spec h.2⟩

private def checkOffArm (st : OffSt) (ow : Sum Nat Nat) (qL qR tgt : List Nat) : Bool :=
  let ls := (st.oL.filter (fun p => p.2 == ow)).map (fun p => Sum.inl p.1)
  let rs := (st.oR.filter (fun p => p.2 == ow)).map (fun p => Sum.inr p.1)
  let all := ls ++ rs
  let qOf : Sum Nat Nat → Nat
    | .inl t => qL.getD t 0
    | .inr t => qR.getD t 0
  let hi := all.filter (fun p => qOf p == 2)
  let lo := all.filter (fun p => qOf p == 1)
  let ord := interleave hi lo
  (ord.length == tgt.length) && nodupSum ord &&
  (List.range tgt.length).all (fun j =>
    match ord.getD j (.inl 0) with
    | .inl t => st.oL.contains (t, ow) && (qL.getD t 0 == tgt.getD j 0)
    | .inr t => st.oR.contains (t, ow) && (qR.getD t 0 == tgt.getD j 0))

private theorem armOkIn_of_checkOffArm {a2 b2 u0 v0 : Nat} {st : OffSt} {ow : Sum Nat Nat}
    {qL qR : List Nat} {par qbx : Nat → Nat} {b : BranchA}
    (hsep : a2 + st.iL ≤ b2 + 1 - st.iR) (hbR : st.iR ≤ b2 + 1)
    (hoL : ∀ p ∈ st.oL, p.1 < st.iL ∧ par (a2 + p.1) = hostOf u0 v0 p.2)
    (hoR : ∀ p ∈ st.oR, p.1 < st.iR ∧ par (b2 - p.1) = hostOf u0 v0 p.2)
    (hqL : ∀ t < st.iL, qbx (a2 + t) = qL.getD t 0)
    (hqR : ∀ t < st.iR, qbx (b2 - t) = qR.getD t 0)
    (hc : checkOffArm st ow qL qR b.stars = true) :
    ArmOkIn st.iL st.iR a2 b2 par qbx (hostOf u0 v0 ow) b := by
  unfold checkOffArm at hc
  dsimp only at hc
  generalize hord : interleave _ _ = ord at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
  rcases hc with ⟨⟨hlen, hnd⟩, hall⟩
  have hnd' := nodupSum_spec hnd
  let slotOf : Sum Nat Nat → Nat
    | .inl t => a2 + t
    | .inr t => b2 - t
  refine ⟨fun j => slotOf (ord.getD j.val (.inl 0)), ?_, ?_⟩
  · intro j1 j2 heq
    dsimp only at heq
    have h1 := hall j1.val j1.isLt
    have h2 := hall j2.val j2.isLt
    cases e1 : ord.getD j1.val (.inl 0) with
    | inl t1 =>
        rw [e1] at h1
        have hm1 : (t1, ow) ∈ st.oL := by
          have := ((Bool.and_eq_true _ _).mp h1).1
          exact List.mem_of_elem_eq_true (by unfold List.contains at this; exact this)
        have ht1 := (hoL _ hm1).1
        cases e2 : ord.getD j2.val (.inl 0) with
        | inl t2 =>
            rw [e1, e2] at heq; dsimp only [slotOf] at heq
            have hte : t1 = t2 := by omega
            subst hte
            have hoe : ord.getD j1.val (.inl 0) = ord.getD j2.val (.inl 0) := e1.trans e2.symm
            have h1l : j1.val < ord.length := by have := j1.isLt; omega
            have h2l : j2.val < ord.length := by have := j2.isLt; omega
            rw [getD_eq_getElem_ts ord j1.val _ h1l, getD_eq_getElem_ts ord j2.val _ h2l] at hoe
            exact Fin.ext (list_nodup_getElem_inj hnd' h1l h2l hoe)
        | inr t2 =>
            rw [e2] at h2
            have hm2 : (t2, ow) ∈ st.oR := List.mem_of_elem_eq_true (by unfold List.contains at h2; exact ((Bool.and_eq_true _ _).mp h2).1)
            have ht2 := (hoR _ hm2).1
            rw [e1, e2] at heq; dsimp only [slotOf] at heq; omega
    | inr t1 =>
        rw [e1] at h1
        have hm1 : (t1, ow) ∈ st.oR := List.mem_of_elem_eq_true (by unfold List.contains at h1; exact ((Bool.and_eq_true _ _).mp h1).1)
        have ht1 := (hoR _ hm1).1
        cases e2 : ord.getD j2.val (.inl 0) with
        | inl t2 =>
            rw [e2] at h2
            have hm2 : (t2, ow) ∈ st.oL := List.mem_of_elem_eq_true (by unfold List.contains at h2; exact ((Bool.and_eq_true _ _).mp h2).1)
            have ht2 := (hoL _ hm2).1
            rw [e1, e2] at heq; dsimp only [slotOf] at heq; omega
        | inr t2 =>
            rw [e2] at h2
            have hm2 : (t2, ow) ∈ st.oR := List.mem_of_elem_eq_true (by unfold List.contains at h2; exact ((Bool.and_eq_true _ _).mp h2).1)
            have ht2 := (hoR _ hm2).1
            rw [e1, e2] at heq; dsimp only [slotOf] at heq
            have hte : t1 = t2 := by omega
            subst hte
            have hoe : ord.getD j1.val (.inl 0) = ord.getD j2.val (.inl 0) := e1.trans e2.symm
            have h1l : j1.val < ord.length := by have := j1.isLt; omega
            have h2l : j2.val < ord.length := by have := j2.isLt; omega
            rw [getD_eq_getElem_ts ord j1.val _ h1l, getD_eq_getElem_ts ord j2.val _ h2l] at hoe
            exact Fin.ext (list_nodup_getElem_inj hnd' h1l h2l hoe)
  · intro j
    have hj := hall j.val j.isLt
    cases e : ord.getD j.val (.inl 0) with
    | inl t =>
        rw [e] at hj
        simp only [Bool.and_eq_true, beq_iff_eq] at hj
        have hm : (t, ow) ∈ st.oL := List.mem_of_elem_eq_true (by unfold List.contains at hj; exact hj.1)
        have ⟨ht, hp⟩ := hoL _ hm
        exact ⟨Or.inl ⟨by simp only [e, slotOf]; omega, by simp only [e, slotOf]; omega⟩,
          by simpa only [e, slotOf] using hp,
          by simp only [e, slotOf]; rw [hqL t ht, hj.2, getD_eq_getElem_ts _ _ _ j.isLt]; rfl⟩
    | inr t =>
        rw [e] at hj
        simp only [Bool.and_eq_true, beq_iff_eq] at hj
        have hm : (t, ow) ∈ st.oR := List.mem_of_elem_eq_true (by unfold List.contains at hj; exact hj.1)
        have ⟨ht, hp⟩ := hoR _ hm
        exact ⟨Or.inr ⟨by simp only [e, slotOf]; omega, by simp only [e, slotOf]; omega⟩,
          by simpa only [e, slotOf] using hp,
          by simp only [e, slotOf]; rw [hqR t ht, hj.2, getD_eq_getElem_ts _ _ _ j.isLt]; rfl⟩

/-! ### 5.5 Stage-3 `rep12` Loops & Tape Indexing Helpers -/

private def rep12 : Nat → List Nat
  | 0 => []
  | r + 1 => 1 :: 2 :: rep12 r

private theorem rep12_length (r : Nat) : (rep12 r).length = 2 * r := by
  induction r with | zero => rfl | succ r ih => simp [rep12, ih]; omega

private theorem rep12_sum (r : Nat) : (rep12 r).sum = 3 * r := by
  induction r with | zero => rfl | succ r ih => simp [rep12, ih]; omega

private theorem rep12_append_one (r : Nat) : rep12 r ++ [1, 2] = rep12 (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [rep12, List.cons_append, ih]

private theorem rep12_getD : (r k : Nat) → k < 2 * r →
    (rep12 r).getD k 0 = if k % 2 = 0 then 1 else 2
  | 0, _, hk => by omega
  | _ + 1, 0, _ => rfl
  | _ + 1, 1, _ => rfl
  | r + 1, k + 2, hk => by
      have h := rep12_getD r k (by omega)
      simpa [rep12, show (k + 2) % 2 = k % 2 by omega] using h

private theorem getD_append_left_ts {α : Type} {xs ys : List α} {i : Nat} {d : α}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [getD_eq_getElem_ts _ _ _ (by simp; omega), getD_eq_getElem_ts _ _ _ hi, List.getElem_append_left hi]

private theorem getD_append_right_ts {α : Type} {xs ys : List α} {i : Nat} {d : α}
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  by_cases hlt : i < xs.length + ys.length
  · rw [getD_eq_getElem_ts _ _ _ (by simp; omega), getD_eq_getElem_ts _ _ _ (by omega),
        List.getElem_append_right hi]
  · rw [getD_eq_default_ts _ _ _ (by simp; omega), getD_eq_default_ts _ _ _ (by omega)]

private theorem map_sym4_rep12_eq (r : Nat) : (rep12 r).map sym4 = rep12 r := by
  induction r with | zero => rfl | succ r ih => simp [rep12, sym4, ih]

private theorem wmA_s3_loop : (t : Nat) →
    SolvesState16 (if t % 2 = 0 then 5 else 7) (rep12 t ++ [1, 2, 2, 1]) (rep12 t ++ [1, 2])
  | 0 => by
      dsimp [rep12]
      exact solvesState16_of_checkStretchEnd (by simpa [sym4] using wmA_suf_valid)
  | t + 1 => by
      have ih := wmA_s3_loop t
      by_cases hp : t % 2 = 0
      · rw [ite_false_ts (by omega)]
        rw [ite_true_ts hp] at ih
        exact (step_of_checkStretchTrans (du := 2) (dv := 2) (by simp [rep12]) (by simp [rep12])
          (by simpa [rep12, sym4] using wmA_loopB_valid)).2.2.2 ih
      · rw [ite_true_ts (by omega)]
        rw [ite_false_ts hp] at ih
        exact (step_of_checkStretchTrans (du := 2) (dv := 2) (by simp [rep12]) (by simp [rep12])
          (by simpa [rep12, sym4] using wmA_loopA_valid)).2.2.2 ih

private theorem wmB_s3_loop : (t : Nat) →
    SolvesState16 (if t % 2 = 0 then 1 else 3) (rep12 t ++ [2, 1, 1, 1, 1]) (rep12 t ++ [2, 2, 1])
  | 0 => by
      dsimp [rep12]
      exact solvesState16_of_checkStretchEnd (by simpa [sym4] using wmB_suf_valid)
  | t + 1 => by
      have ih := wmB_s3_loop t
      by_cases hp : t % 2 = 0
      · rw [ite_false_ts (by omega)]
        rw [ite_true_ts hp] at ih
        exact (step_of_checkStretchTrans (du := 2) (dv := 2) (by simp [rep12]) (by simp [rep12])
          (by simpa [rep12, sym4] using wmB_loopB_valid)).2.2.2 ih
      · rw [ite_true_ts (by omega)]
        rw [ite_false_ts hp] at ih
        exact (step_of_checkStretchTrans (du := 2) (dv := 2) (by simp [rep12]) (by simp [rep12])
          (by simpa [rep12, sym4] using wmB_loopA_valid)).2.2.2 ih

/-! ### 5.6 Fixed Stage-2 Gadget Constants & Case A / Case B Proofs -/

private def wmA_s2_pre : List CMove := decodeMoves 30 269014780766775022
private def wmB_s2_pre : List CMove := decodeMoves 50 295785139030095139189755408110
private def wmA_s2_tail : List CMove := [.R, .R]
private def wmB_s2_tail : List CMove := decodeMoves 8 40466

private def wmA_offPre : OffSt := offWalk ⟨0, 0, -1, 1, true, [], []⟩ wmA_s2_pre
private def wmB_offPre : OffSt := offWalk ⟨0, 0, -1, 1, true, [], []⟩ wmB_s2_pre
private def wmA_offTail : OffSt := offWalk ⟨0, 0, -1, 0, true, [], []⟩ wmA_s2_tail
private def wmB_offTail : OffSt := offWalk ⟨0, 0, -1, 0, true, [], []⟩ wmB_s2_tail

private theorem wmA_gadgets_ok :
    wmA_s2_pre.length = 30 ∧
    simWalk (-1) 1 [2, 4] [8, 6, 10] wmA_s2_pre = some (1, 3, [0, 0], [0, 0, 0]) ∧
    wmA_offPre.ok = true ∧ wmA_offPre.iL = 15 ∧ wmA_offPre.iR = 15 ∧
    wmA_offPre.u = 1 ∧ wmA_offPre.v = 3 ∧
    wmA_offTail.ok = true ∧ wmA_offTail.iL = 2 ∧ wmA_offTail.iR = 0 ∧
    wmA_offTail.u = 1 ∧ wmA_offTail.v = 0 ∧
    simWalk (-1) 0 [] [2] wmA_s2_tail = some (1, 0, [], [0]) ∧
    wmA_qLpA.length = 15 ∧ wmA_qRpA.length = 15 ∧
    wmA_qLpB.length = 15 ∧ wmA_qRpB.length = 15 ∧
    wmA_qLpA.sum + wmA_qRpA.sum = 44 ∧ wmA_qLpB.sum + wmA_qRpB.sum = 44 ∧
    wmA_qLpA.map sym4 = wmA_qLpA ∧ wmA_qRpA.map sym4 = wmA_qRpA ∧
    wmA_qLpB.map sym4 = wmA_qLpB ∧ wmA_qRpB.map sym4 = wmA_qRpB ∧
    [(Sum.inl 0, [1, 1]), (.inl 1, rep21 2), (.inr 0, rep21 4), (.inr 1, rep21 3), (.inr 2, rep21 5)].all
      (fun p => checkOffArm wmA_offPre p.1 wmA_qLpA wmA_qRpA p.2 &&
                checkOffArm wmA_offPre p.1 wmA_qLpB wmA_qRpB p.2) = true ∧
    checkOffArm wmA_offTail (.inr 0) [2, 1] [] (rep21 1) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

private theorem wmB_gadgets_ok :
    wmB_s2_pre.length = 50 ∧ wmB_s2_tail.length = 8 ∧
    simWalk (-1) 1 [6, 8] [10, 12, 14] wmB_s2_pre = some (1, 3, [0, 0], [0, 0, 0]) ∧
    wmB_offPre.ok = true ∧ wmB_offPre.iL = 25 ∧ wmB_offPre.iR = 25 ∧
    wmB_offPre.u = 1 ∧ wmB_offPre.v = 3 ∧
    wmB_offTail.ok = true ∧ wmB_offTail.iL = 5 ∧ wmB_offTail.iR = 3 ∧
    wmB_offTail.u = 1 ∧ wmB_offTail.v = 0 ∧
    simWalk (-1) 0 [4] [2, 2] wmB_s2_tail = some (1, 0, [0], [0, 0]) ∧
    wmB_qLpA.length = 25 ∧ wmB_qRpA.length = 25 ∧
    wmB_qLpB.length = 25 ∧ wmB_qRpB.length = 25 ∧
    wmB_qLpA.sum + wmB_qRpA.sum = 75 ∧ wmB_qLpB.sum + wmB_qRpB.sum = 75 ∧
    wmB_qLpA.map sym4 = wmB_qLpA ∧ wmB_qRpA.map sym4 = wmB_qRpA ∧
    wmB_qLpB.map sym4 = wmB_qLpB ∧ wmB_qRpB.map sym4 = wmB_qRpB ∧
    [(Sum.inl 0, rep21 3), (.inl 1, rep21 4), (.inr 0, rep21 5), (.inr 1, rep21 6), (.inr 2, rep21 7)].all
      (fun p => checkOffArm wmB_offPre p.1 wmB_qLpA wmB_qRpA p.2 &&
                checkOffArm wmB_offPre p.1 wmB_qLpB wmB_qRpB p.2) = true ∧
    [(Sum.inl 0, rep21 2), (.inr 0, rep21 1), (.inr 1, [1, 1])].all
      (fun p => checkOffArm wmB_offTail p.1 [2, 1, 1, 1, 1] [2, 2, 1] p.2) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem wm_assemble_core (brL brR : List BranchA) (path_s2 path_s3 : List CMove)
    (qL qR zL2 zR2 zL3 zR3 : List Nat) (cu cv u3 v3 : Int)
    (hshape : brR.length = brL.length + 2)
    (hp0 : ∀ B ∈ brL ++ brR, B.p = 0)
    (hw_s2 : simWalk (-1) 1 (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
      some ((brL.length : Int) + cu, (brR.length : Int) + cv, zL2, zR2))
    (hzL2 : allZeroList zL2 = true) (hzR2 : allZeroList zR2 = true)
    (hw_s3 : simWalk cu cv qL qR path_s3 = some (u3, v3, zL3, zR3))
    (hzL3 : allZeroList zL3 = true) (hzR3 : allZeroList zR3 = true)
    (let_s_fin : let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
                 let s_s2 := simParWalk (PartialGPT.initStarBag brL.length brR.length M).toSimPar path_s2
                 let m := brL.length + M + brR.length
                 let a2 := brL.length + 1
                 let b2 := m - brR.length
                 let qbx := fun z => if z < s_s2.A then qL.getD (z - a2) 0 else qR.getD (b2 - z) 0
                 qL.length = s_s2.A - a2 ∧ qR.length = b2 + 1 - s_s2.A ∧
                 (∀ (i : Nat) (hi : i < brL.length),
                   ∃ f : Fin (brL[i]'hi).stars.length → Nat, Function.Injective f ∧
                     ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ s_s2.par (f j) = 1 + i ∧ qbx (f j) = (brL[i]'hi).stars[j]) ∧
                 (∀ (i : Nat) (hi : i < brR.length),
                   ∃ f : Fin (brR[i]'hi).stars.length → Nat, Function.Injective f ∧
                     ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ s_s2.par (f j) = m - i ∧ qbx (f j) = (brR[i]'hi).stars[j]))
    (hnum : ((brL ++ brR).map BranchA.numEdges).sum =
      (brL.length + ((brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum) + brR.length) +
        (qL.sum + qR.sum)) :
    let T_core : RootedH3Tree :=
      { branchesA := brL ++ brR, starsB := [], starsB_pos := by decide, centerLeaves := 0 }
    HasZeroCenteredGraceful T_core.numEdges T_core.toGraph .center := by
  intro T_core
  let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
  let m := brL.length + M + brR.length
  let a2 := brL.length + 1
  let b2 := m - brR.length
  let P0 := PartialGPT.initStarBag brL.length brR.length M
  obtain ⟨P, hsim, hrem_raw, hA1, hA2, hhL, hhR, hout, _⟩ :=
    PartialGPT.execWalk path_s2 P0 1 m hw_s2 rfl (by omega)
      (by dsimp [P0, PartialGPT.initStarBag]; simp; omega)
      (by dsimp [m]; rw [List.length_map]; omega)
      (by dsimp [P0, PartialGPT.initStarBag, m]; simp; omega)
      (by omega) (by dsimp [P0, PartialGPT.initStarBag])
      (by dsimp [P0, PartialGPT.initStarBag, m]; omega)
  have hrem0 : P.rem = 0 := by rw [hrem_raw, allZeroList_sum_zero hzL2, allZeroList_sum_zero hzR2]
  let s_s2 := simParWalk P0.toSimPar path_s2
  have hPA : P.A = s_s2.A := congrArg SimParState.A hsim
  have hPpar : P.par = s_s2.par := congrArg SimParState.par hsim
  obtain ⟨hqL_len, hqR_len, hexL, hexR⟩ := let_s_fin
  let qbx : Nat → Nat := fun z => if z < s_s2.A then qL.getD (z - a2) 0 else qR.getD (b2 - z) 0
  let aLbl : Fin T_core.branchesA.length → Nat := fun i =>
    if i.val < brL.length then 1 + i.val else m - (i.val - brL.length)
  have hex : ∀ i : Fin T_core.branchesA.length,
      ∃ f : Fin (T_core.branchesA[i]).stars.length → Nat, Function.Injective f ∧
        ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ P.par (f j) = aLbl i ∧ qbx (f j) = (T_core.branchesA[i]).stars[j] := by
    intro ⟨iv, hiv⟩
    by_cases hlt : iv < brL.length
    · obtain ⟨f, hinj, hsp⟩ := hexL iv hlt
      have heqB : (T_core.branchesA[iv]'hiv) = brL[iv]'hlt := by simp [T_core, List.getElem_append_left hlt]
      refine ⟨fun j => f ⟨j.val, by rw [← heqB]; exact j.isLt⟩, ?_, fun j => ?_⟩
      · intro j1 j2 h
        have h' : (⟨j1.val, by rw [← heqB]; exact j1.isLt⟩ : Fin (brL[iv]'hlt).stars.length) =
            ⟨j2.val, by rw [← heqB]; exact j2.isLt⟩ := hinj h
        exact Fin.ext (Fin.mk.inj h')
      · have hs := hsp ⟨j.val, by rw [← heqB]; exact j.isLt⟩
        refine ⟨hs.1, hs.2.1, ?_, ?_⟩
        · rw [hPpar, hs.2.2.1]; dsimp [aLbl]; rw [ite_true_ts hlt]
        · exact hs.2.2.2.trans (by simp [heqB])
    · have hrt : iv - brL.length < brR.length := by simp [T_core] at hiv; omega
      have hgeL : brL.length ≤ iv := by omega
      obtain ⟨f, hinj, hsp⟩ := hexR (iv - brL.length) hrt
      have heqB : (T_core.branchesA[iv]'hiv) = brR[iv - brL.length]'hrt := by
        simp [T_core, List.getElem_append_right hgeL]
      refine ⟨fun j => f ⟨j.val, by rw [← heqB]; exact j.isLt⟩, ?_, fun j => ?_⟩
      · intro j1 j2 h
        have h' : (⟨j1.val, by rw [← heqB]; exact j1.isLt⟩ : Fin (brR[iv - brL.length]'hrt).stars.length) =
            ⟨j2.val, by rw [← heqB]; exact j2.isLt⟩ := hinj h
        exact Fin.ext (Fin.mk.inj h')
      · have hs := hsp ⟨j.val, by rw [← heqB]; exact j.isLt⟩
        refine ⟨hs.1, hs.2.1, ?_, ?_⟩
        · rw [hPpar, hs.2.2.1]; dsimp [aLbl]; rw [ite_false_ts hlt]
        · exact hs.2.2.2.trans (by simp [heqB])
  have hp0' : ∀ i : Fin T_core.branchesA.length, (T_core.branchesA[i]).p = 0 := fun i =>
    hp0 _ (List.getElem_mem i.isLt)
  have hL20 : ∀ (i : Fin T_core.branchesA.length), Fin (T_core.branchesA[i]).p → False := fun i k => by
    have hk := k.isLt; have hp := hp0' i; omega
  exact twocursor_stretch_L2_bridge m a2 b2 P hrem0 qbx cu cv u3 v3 qL qR zL3 zR3 path_s3
    (by dsimp [a2]; omega) (by dsimp [a2]; exact hA1)
    (by dsimp [b2, m, P0, PartialGPT.initStarBag] at hA2 ⊢; omega) (by dsimp [b2, m]; omega)
    (by rw [hhL]; dsimp [a2]; omega) (by rw [hhR]; dsimp [b2, m]; omega)
    (by rw [hPA]; exact hqL_len) (by rw [hPA]; exact hqR_len)
    (fun z _ hz => by dsimp [qbx]; rw [ite_true_ts (by omega)])
    (fun z hz _ => by dsimp [qbx]; rw [ite_false_ts (by omega)])
    hw_s3 hzL3 hzR3 T_core (by simpa [T_core, RootedH3Tree.numEdges] using hnum)
    aLbl (fun j => j.elim0) (fun k => k.elim0)
    (fun i => by
      dsimp [aLbl]; split
      · refine ⟨by omega, by dsimp [m]; omega, hout _ (Or.inl (by dsimp [P0, PartialGPT.initStarBag]; omega))⟩
      · have hiv := i.isLt; simp [T_core] at hiv
        refine ⟨by dsimp [m]; omega, by omega, hout _ (Or.inr (by dsimp [P0, PartialGPT.initStarBag, m]; omega))⟩)
    (fun j => j.elim0) (fun k => k.elim0)
    (fun i1 i2 heq => by
      have h1 := i1.isLt; have h2 := i2.isLt; simp [T_core] at h1 h2
      dsimp [aLbl] at heq; split at heq <;> split at heq <;> (try dsimp [m] at heq; omega)
      all_goals (apply Fin.ext; omega))
    (fun j => j.elim0) (fun k => k.elim0)
    (fun _ j => j.elim0) (fun _ k => k.elim0) (fun j _ => j.elim0)
    (fun i k => (hL20 i k).elim)
    (fun i => Classical.choose (hex i))
    (fun i k => (hL20 i k).elim)
    (fun i => (Classical.choose_spec (hex i)).2)
    (fun i k => (hL20 i k).elim)
    (fun i => (Classical.choose_spec (hex i)).1)
    (fun i k => (hL20 i k).elim)

private theorem wmMidL_p_zero (s n : Nat) (hs : 1 ≤ s) : ∀ B ∈ wmMidL s hs n, B.p = 0 := by
  induction n generalizing s with
  | zero => intro _ h; cases h
  | succ n ih =>
      intro _ h; simp only [wmMidL, List.mem_cons] at h
      rcases h with rfl | rfl | hr
      · rfl
      · rfl
      · exact ih _ _ _ hr

private theorem wmMidR_p_zero (s n : Nat) (hs : 1 ≤ s) : ∀ B ∈ wmMidR s hs n, B.p = 0 := by
  induction n generalizing s with
  | zero => intro _ h; cases h
  | succ n ih =>
      intro _ h; simp only [wmMidR, List.mem_cons] at h
      rcases h with rfl | rfl | hr
      · rfl
      · rfl
      · exact ih _ _ _ hr

private theorem armOkIn_to_range {hiL hiR a2 b2 : Nat} {par qbx : Nat → Nat}
    {host : Nat} {b : BranchA} (hsep : a2 + hiL ≤ b2 + 1) (hsepR : a2 + hiR ≤ b2 + 1)
    (h : ArmOkIn hiL hiR a2 b2 par qbx host b) :
    ∃ f : Fin b.stars.length → Nat, Function.Injective f ∧
      ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ par (f j) = host ∧ qbx (f j) = b.stars[j] := by
  obtain ⟨f, hinj, hsp⟩ := h
  refine ⟨f, hinj, fun j => ?_⟩
  have ⟨hr, hp, hq⟩ := hsp j
  exact ⟨by rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega,
         by rcases hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega, hp, hq⟩

private theorem armOkIn_shift {hiL hiR a2 b2 d : Nat} {par qbx : Nat → Nat}
    {host : Nat} {b : BranchA} (hd : d ≤ b2)
    (h : ArmOkIn hiL hiR (a2 + d) (b2 - d) par qbx host b) :
    ArmOkIn (d + hiL) (d + hiR) a2 b2 par qbx host b := by
  obtain ⟨f, hinj, hsp⟩ := h
  refine ⟨f, hinj, fun j => ?_⟩
  have ⟨hr, hp, hq⟩ := hsp j
  refine ⟨?_, hp, hq⟩
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem nat_sub_add1_sub {b d t : Nat} (hd : d ≤ b) :
    (b - d) + 1 - t = b + 1 - (d + t) := by omega

private theorem wm_s2_arith {L R M nPre c tL tR : Nat}
    (hM : M = 2 * nPre + 4 * c + tL + tR) :
    let m := L + M + R
    let a2 := L + 1
    let b2 := m - R
    let d := nPre + 2 * c
    (a2 + (d + tL) ≤ b2 + 1 - (d + tR) ∧
     (a2 + d + tL) - a2 = d + tL ∧
     b2 + 1 - (a2 + d + tL) = d + tR ∧
     d + tR ≤ b2 ∧
     a2 + nPre ≤ b2 + 1 - nPre ∧
     nPre ≤ b2 + 1 ∧
     tR ≤ (b2 - d) + 1 ∧
     (a2 + d) + tL ≤ (b2 - d) + 1 - tR) ∧
    (a2 + nPre ≤ b2 + 1 ∧
     a2 + d ≤ b2 + 1 ∧
     a2 + (d + tL) ≤ b2 + 1 ∧
     a2 + (d + tR) ≤ b2 + 1 ∧
     a2 + d ≤ b2 + 1 - d ∧
     d ≤ b2 ∧
     tL + tR ≤ b2 - d ∧
     2 * nPre ≤ M ∧
     2 * nPre ≤ b2 ∧
     a2 + M = b2 + 1) ∧
    ((∀ r, (a2 + nPre) + r = b2 + 1 - nPre → 4 * c ≤ r) ∧
     (∀ r, (a2 + d) + r = b2 + 1 - d → tL + tR ≤ r)) := by
  refine ⟨by omega, by omega, ⟨fun r hr => by omega, fun r hr => by omega⟩⟩

private theorem wm_qDum_lemmas {a2 b2 nPre c : Nat}
    (hsep : a2 + (nPre + 2 * c) ≤ b2 + 1 - (nPre + 2 * c))
    (hb : nPre + 2 * c ≤ b2) :
    let qDum := fun z =>
      if z < a2 + (nPre + 2 * c) then (if (z - a2) % 2 = 0 then 2 else 1)
      else (if (b2 - z) % 2 = 0 then 2 else 1)
    (∀ t, nPre ≤ t → t < nPre + 2 * c → qDum (a2 + t) = if t % 2 = 0 then 2 else 1) ∧
    (∀ t, nPre ≤ t → t < nPre + 2 * c → qDum (b2 - t) = if t % 2 = 0 then 2 else 1) := by
  refine ⟨fun t _ ht => ?_, fun t _ ht => ?_⟩
  · dsimp only; rw [ite_true_ts (by omega), show a2 + t - a2 = t by omega]
  · dsimp only; rw [ite_false_ts (by omega), show b2 - (b2 - t) = t by omega]

private theorem list_append3_dispatch {α : Type} (xs ys zs : List α) (P : Nat → α → Prop)
    (hxs : ∀ (i : Nat) (hi : i < xs.length), P i (xs[i]'hi))
    (hys : ∀ (j : Nat) (hj : j < ys.length), P (xs.length + j) (ys[j]'hj))
    (hzs : ∀ (k : Nat) (hk : k < zs.length), P (xs.length + ys.length + k) (zs[k]'hk)) :
    ∀ (i : Nat) (hi : i < (xs ++ ys ++ zs).length), P i ((xs ++ ys ++ zs)[i]'hi) := by
  intro i hi
  by_cases h1 : i < xs.length
  · have h12 : i < (xs ++ ys).length := by simp; omega
    rw [List.getElem_append_left h12, List.getElem_append_left h1]
    exact hxs i h1
  · by_cases h2 : i < (xs ++ ys).length
    · rw [List.getElem_append_left h2, List.getElem_append_right (Nat.le_of_not_lt h1)]
      have hidx : xs.length + (i - xs.length) = i := by omega
      exact Eq.mp (congrArg (fun x => P x _) hidx) (hys (i - xs.length) (by simp at h2; omega))
    · rw [List.getElem_append_right (Nat.le_of_not_lt h2)]
      have hk : i - (xs ++ ys).length < zs.length := by simp at hi h2 ⊢; omega
      have hidx : xs.length + ys.length + (i - (xs ++ ys).length) = i := by simp at h2 ⊢; omega
      exact Eq.mp (congrArg (fun x => P x _) hidx) (hzs (i - (xs ++ ys).length) hk)

private theorem wm_s2_qbx_lemmas {a2 b2 sA nPre c tL tR : Nat}
    {qPreL qPreR qTailL qTailR : List Nat}
    (hsA : sA = a2 + (nPre + 2 * c) + tL)
    (hsep : a2 + (nPre + 2 * c + tL) ≤ b2 + 1 - (nPre + 2 * c + tR))
    (hb : nPre + 2 * c + tR ≤ b2)
    (hnPre_odd : nPre % 2 = 1)
    (hqPL : qPreL.length = nPre) (hqPR : qPreR.length = nPre) :
    let d := nPre + 2 * c
    let qL := qPreL ++ rep12 c ++ qTailL
    let qR := qPreR ++ rep12 c ++ qTailR
    let qbx := fun z => if z < sA then qL.getD (z - a2) 0 else qR.getD (b2 - z) 0
    (∀ t < nPre, qbx (a2 + t) = qPreL.getD t 0) ∧
    (∀ t < nPre, qbx (b2 - t) = qPreR.getD t 0) ∧
    (∀ t, nPre ≤ t → t < d → qbx (a2 + t) = if t % 2 = 0 then 2 else 1) ∧
    (∀ t, nPre ≤ t → t < d → qbx (b2 - t) = if t % 2 = 0 then 2 else 1) ∧
    (∀ t < tL, qbx ((a2 + d) + t) = qTailL.getD t 0) ∧
    (∀ t < tR, qbx ((b2 - d) - t) = qTailR.getD t 0) := by
  intro d qL qR qbx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; dsimp [qbx]; rw [ite_true_ts (by omega), show a2 + t - a2 = t by omega]
    dsimp [qL]; rw [List.append_assoc, getD_append_left_ts (by omega)]
  · intro t ht; dsimp [qbx]; rw [ite_false_ts (by omega), show b2 - (b2 - t) = t by omega]
    dsimp [qR]; rw [List.append_assoc, getD_append_left_ts (by omega)]
  · intro t h1 h2; dsimp [qbx]; rw [ite_true_ts (by omega), show a2 + t - a2 = t by omega]
    dsimp [qL]; rw [List.append_assoc, getD_append_right_ts (by omega),
      getD_append_left_ts (by rw [rep12_length]; omega), rep12_getD c _ (by omega)]
    split <;> split <;> first | rfl | omega
  · intro t h1 h2; dsimp [qbx]; rw [ite_false_ts (by omega), show b2 - (b2 - t) = t by omega]
    dsimp [qR]; rw [List.append_assoc, getD_append_right_ts (by omega),
      getD_append_left_ts (by rw [rep12_length]; omega), rep12_getD c _ (by omega)]
    split <;> split <;> first | rfl | omega
  · intro t ht; dsimp [qbx]; rw [ite_true_ts (by omega), show a2 + d + t - a2 = d + t by omega]
    dsimp [qL]; rw [getD_append_right_ts (by simp [hqPL, rep12_length, d]),
      show d + t - (qPreL ++ rep12 c).length = t by simp [hqPL, rep12_length, d]]
  · intro t ht; dsimp [qbx]; rw [ite_false_ts (by omega), show b2 - (b2 - d - t) = d + t by omega]
    dsimp [qR]; rw [getD_append_right_ts (by simp [hqPR, rep12_length, d]),
      show d + t - (qPreR ++ rep12 c).length = t by simp [hqPR, rep12_length, d]]

private theorem wm_s2_par_spec
    (s q nPre tL tR : Nat) (hs : 2 ≤ s ∧ s % 2 = 0) (hnPre_odd : nPre % 2 = 1)
    (preL preR tailL tailR : List BranchA) (prePath tailPath : List CMove)
    (qPreL qPreR qTailL qTailR : List Nat)
    (hpreL : preL.length = 2) (hpreR : preR.length = 3)
    (hqPL : qPreL.length = nPre) (hqPR : qPreR.length = nPre)
    (hqTL : qTailL.length = tL) (hqTR : qTailR.length = tR)
    (hprePath_len : prePath.length = 2 * nPre)
    (htailPath_len : tailPath.length = tL + tR)
    (hshape : preR.length + 2 * q + tailR.length = preL.length + 2 * q + tailL.length + 2)
    (hpreOff : let st := offWalk ⟨0, 0, -1, 1, true, [], []⟩ prePath
      st.ok = true ∧ st.iL = nPre ∧ st.iR = nPre ∧ st.u = 1 ∧ st.v = 3 ∧
      (∀ (i : Nat) (hi : i < 2), checkOffArm st (.inl i) qPreL qPreR (preL[i]'(by omega)).stars = true) ∧
      (∀ (i : Nat) (hi : i < 3), checkOffArm st (.inr i) qPreL qPreR (preR[i]'(by omega)).stars = true))
    (htailOff : let st := offWalk ⟨0, 0, -1, 0, true, [], []⟩ tailPath
      st.ok = true ∧ st.iL = tL ∧ st.iR = tR ∧
      (∀ (i : Nat) (hi : i < tailL.length), checkOffArm st (.inl i) qTailL qTailR (tailL[i]'hi).stars = true) ∧
      (∀ (i : Nat) (hi : i < tailR.length), checkOffArm st (.inr i) qTailL qTailR (tailR[i]'hi).stars = true)) :
    let mL := wmMidL s (by omega) q
    let mR := wmMidR s (by omega) q
    let c := wmMidBlocks s q
    let brL := preL ++ mL ++ tailL
    let brR := preR ++ mR ++ tailR
    let qL := qPreL ++ rep12 c ++ qTailL
    let qR := qPreR ++ rep12 c ++ qTailR
    let path_s2 := prePath ++ wmMidPath s q ++ tailPath
    let M := (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum
    M = 2 * nPre + 4 * c + tL + tR →
    let s_s2 := simParWalk (PartialGPT.initStarBag brL.length brR.length M).toSimPar path_s2
    let m := brL.length + M + brR.length
    let a2 := brL.length + 1
    let b2 := m - brR.length
    let qbx := fun z => if z < s_s2.A then qL.getD (z - a2) 0 else qR.getD (b2 - z) 0
    qL.length = s_s2.A - a2 ∧ qR.length = b2 + 1 - s_s2.A ∧
    (∀ (i : Nat) (hi : i < brL.length),
      ∃ f : Fin (brL[i]'hi).stars.length → Nat, Function.Injective f ∧
        ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ s_s2.par (f j) = 1 + i ∧ qbx (f j) = (brL[i]'hi).stars[j]) ∧
    (∀ (i : Nat) (hi : i < brR.length),
      ∃ f : Fin (brR[i]'hi).stars.length → Nat, Function.Injective f ∧
        ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ s_s2.par (f j) = m - i ∧ qbx (f j) = (brR[i]'hi).stars[j]) := by
  intro mL mR c brL brR qL qR path_s2 M hM s_s2 m a2 b2 qbx
  let d := nPre + 2 * c
  obtain ⟨⟨hsep_all, hsubL_eq, hsubR_eq, hdtR_le_b2, hsep_pre, hnPre_le_b2, htR_le_bd, hsep_tail⟩,
          ⟨ha2_nPre, ha2_d, ha2_dtL, ha2_dtR, hsep_mid, hd_le_b2, htLR_le_bd, h2n_le_M, h2n_le_b2, hinit_B⟩,
          ⟨hrem_mid_fn, hrem_tail_fn⟩⟩ :=
    wm_s2_arith (L := brL.length) (R := brR.length) hM
  obtain ⟨hmL_len, hmR_len⟩ := wmMid_lengths s q (Nat.le_of_succ_le hs.1)
  have hbrL_len : brL.length = 2 + 2 * q + tailL.length := by simp [brL, mL, hpreL, hmL_len, Nat.add_assoc]
  have hbrR_len : brR.length = 3 + 2 * q + tailR.length := by simp [brR, mR, hpreR, hmR_len, Nat.add_assoc]
  have hv0_mid : 2 * q ≤ m - 3 := by dsimp [m]; omega
  let s0 := (PartialGPT.initStarBag brL.length brR.length M).toSimPar
  let s1 := simParWalk s0 prePath
  let s2 := simParWalk s1 (wmMidPath s q)
  let s3 := simParWalk s2 tailPath
  have hs_eq : s_s2 = s3 := by simp [s_s2, path_s2, simParWalk_append, s0, s1, s2, s3]
  have hpar_eq : s_s2.par = s3.par := congrArg SimParState.par hs_eq
  obtain ⟨pok, piL, piR, pu, pv, pchkL, pchkR⟩ := hpreOff
  obtain ⟨tok, tiL, tiR, tchkL, tchkR⟩ := htailOff
  obtain ⟨s1A, s1B, s1L, s1R, _, hoL1, hoR1⟩ :=
    offWalk_spec a2 b2 1 m prePath ⟨0, 0, -1, 1, true, [], []⟩ s0
      (by dsimp [s0, PartialGPT.initStarBag, PartialGPT.toSimPar, a2])
      (by dsimp [s0, PartialGPT.initStarBag, PartialGPT.toSimPar]; exact hinit_B)
      (by dsimp [s0, PartialGPT.initStarBag, PartialGPT.toSimPar]; exact hprePath_len ▸ h2n_le_M)
      (by dsimp only; rw [hprePath_len, Nat.zero_add]; exact Nat.le_succ_of_le h2n_le_b2)
      (by dsimp [s0, PartialGPT.initStarBag, PartialGPT.toSimPar])
      (by dsimp [s0, PartialGPT.initStarBag, PartialGPT.toSimPar, m]; omega)
      (fun _ h => by cases h) (fun _ h => by cases h) pok
  have s1A' : s1.A = a2 + nPre := s1A.trans (congrArg (a2 + ·) piL)
  have s1B' : s1.A + s1.rem = b2 + 1 - nPre := s1B.trans (congrArg (b2 + 1 - ·) piR)
  have s1L' : s1.hL = ((3 : Nat) : Int) - 1 := by change (simParWalk s0 prePath).hL = _; rw [s1L, pu]; rfl
  have s1R' : s1.hR = ((m - 3 : Nat) : Int) := by
    change (simParWalk s0 prePath).hR = _; rw [s1R, pv]
    exact (Int.ofNat_sub (by dsimp [m]; omega)).symm
  have hrem_mid : 4 * c ≤ s1.rem := hrem_mid_fn s1.rem (s1A' ▸ s1B')
  let qDum : Nat → Nat := fun z =>
    if z < a2 + d then (if (z - a2) % 2 = 0 then 2 else 1)
    else (if (b2 - z) % 2 = 0 then 2 else 1)
  obtain ⟨hqDL, hqDR⟩ := wm_qDum_lemmas hsep_mid hd_le_b2
  obtain ⟨s2A, s2B, s2L, s2R, s2Out, _, _⟩ :=
    simParWalk_wmMid a2 b2 s q nPre 3 (m - 3) s1 qDum hs hnPre_odd s1A' s1B'
      hrem_mid hd_le_b2 hv0_mid s1L' s1R' hqDL hqDR
  have hrem_tail : tailPath.length ≤ s2.rem :=
    htailPath_len ▸ hrem_tail_fn s2.rem ((s2A : s2.A = a2 + d) ▸ s2B)
  have hb2_d_eq : b2 + 1 - d = (b2 - d) + 1 := by
    have h := (nat_sub_add1_sub (t := 0) hd_le_b2).symm
    simp only [Nat.sub_zero, Nat.add_zero] at h; exact h
  obtain ⟨s3A, _, _, _, s3Out, hoL3, hoR3⟩ :=
    offWalk_spec (a2 + d) (b2 - d) (3 + 2 * q) (m - (3 + 2 * q)) tailPath
      ⟨0, 0, -1, 0, true, [], []⟩ s2
      (by dsimp only; exact (s2A : s2.A = a2 + d).trans (Nat.add_zero _).symm)
      (by dsimp only; exact (s2B : s2.A + s2.rem = b2 + 1 - d).trans (hb2_d_eq.trans (Nat.sub_zero _).symm))
      hrem_tail (by dsimp only; rw [htailPath_len, Nat.zero_add]; exact Nat.le_succ_of_le htLR_le_bd)
      (by dsimp only; exact (s2L : s2.hL = _))
      (by dsimp only; exact (s2R : s2.hR = _).trans (by
            rw [Nat.sub_sub, Int.sub_zero]))
      (fun _ h => by cases h) (fun _ h => by cases h) tok
  have s3A' : s_s2.A = a2 + d + tL := (congrArg SimParState.A hs_eq).trans (s3A.trans (congrArg (a2 + d + ·) tiL))
  have hqL_len : qL.length = d + tL := by simp only [qL, List.length_append, hqPL, rep12_length, hqTL, d]
  have hqR_len : qR.length = d + tR := by simp only [qR, List.length_append, hqPR, rep12_length, hqTR, d]
  obtain ⟨hqL_at_pre, hqR_at_pre, hqL_at_mid, hqR_at_mid, hqL_at_tail, hqR_at_tail⟩ :=
    wm_s2_qbx_lemmas (a2 := a2) (b2 := b2) (sA := s_s2.A) (nPre := nPre) (c := c) (tL := tL) (tR := tR)
      (qPreL := qPreL) (qPreR := qPreR) (qTailL := qTailL) (qTailR := qTailR)
      s3A' hsep_all hdtR_le_b2 hnPre_odd hqPL hqPR
  obtain ⟨_, _, _, _, _, armsL_mid, armsR_mid⟩ :=
    simParWalk_wmMid a2 b2 s q nPre 3 (m - 3) s1 qbx hs hnPre_odd s1A' s1B'
      hrem_mid hd_le_b2 hv0_mid s1L' s1R' hqL_at_mid hqR_at_mid
  have hpar_32 : ∀ x, x < a2 + d ∨ b2 + 1 - d ≤ x → s3.par x = s2.par x := fun x hx =>
    s3Out x (hx.elim (fun h => Or.inl (by dsimp only; exact Nat.add_zero (a2 + d) ▸ h))
      (fun h => Or.inr (by dsimp only; rw [Nat.sub_zero, ← hb2_d_eq]; exact h)))
  have hpar_31 : ∀ x, x < a2 + nPre ∨ b2 + 1 - nPre ≤ x → s3.par x = s1.par x := fun x hx =>
    (hpar_32 x (hx.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.le_add_right _ _) _)))
      (fun h => Or.inr (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) h)))).trans (s2Out x hx)
  refine ⟨hqL_len.trans (by rw [s3A']; exact hsubL_eq.symm),
          hqR_len.trans (by rw [s3A']; exact hsubR_eq.symm), ?_, ?_⟩
  · exact list_append3_dispatch preL mL tailL
      (fun i B => ∃ f : Fin B.stars.length → Nat, Function.Injective f ∧
        ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ s_s2.par (f j) = 1 + i ∧ qbx (f j) = B.stars[j])
      (fun i hi => hpar_eq ▸ armOkIn_to_range ha2_nPre ha2_nPre
        (armOkIn_mono (Nat.le_of_eq piL) (Nat.le_of_eq piR) (fun x hx => hpar_31 x (by rw [piL, piR] at hx; exact hx))
          (armOkIn_of_checkOffArm (a2 := a2) (b2 := b2) (u0 := 1) (v0 := m)
            (by rw [piL, piR]; exact hsep_pre) (by rw [piR]; exact hnPre_le_b2) hoL1 hoR1
            (by rw [piL]; exact hqL_at_pre) (by rw [piR]; exact hqR_at_pre)
            (pchkL i (hpreL ▸ hi)))))
      (fun j hj => hpar_eq ▸ armOkIn_to_range ha2_d ha2_d
        (armOkIn_mono (Nat.le_refl _) (Nat.le_refl _) hpar_32
          (show ArmOkIn d d a2 b2 s2.par qbx (1 + (preL.length + j)) (mL[j]'hj) from
            (by rw [hpreL, ← Nat.add_assoc, show 1 + 2 = 3 from rfl] : 1 + (preL.length + j) = 3 + j) ▸ armsL_mid j hj)))
      (fun k hk => hpar_eq ▸ armOkIn_to_range (tiL ▸ ha2_dtL) (tiR ▸ ha2_dtR)
        (armOkIn_shift hd_le_b2
          (show ArmOkIn _ _ (a2 + d) (b2 - d) s3.par qbx (1 + (preL.length + mL.length + k)) (tailL[k]'hk) from
            (by rw [hpreL, hmL_len, show 1 + (2 + 2 * q + k) = 3 + 2 * q + k by omega]; rfl :
              1 + (preL.length + mL.length + k) = hostOf (3 + 2 * q) (m - (3 + 2 * q)) (.inl k)) ▸
            armOkIn_of_checkOffArm (a2 := a2 + d) (b2 := b2 - d)
              (u0 := 3 + 2 * q) (v0 := m - (3 + 2 * q))
              (by rw [tiL, tiR]; exact hsep_tail) (by rw [tiR]; exact htR_le_bd) hoL3 hoR3
              (by rw [tiL]; exact hqL_at_tail) (by rw [tiR]; exact hqR_at_tail) (tchkL k hk))))
  · exact list_append3_dispatch preR mR tailR
      (fun i B => ∃ f : Fin B.stars.length → Nat, Function.Injective f ∧
        ∀ j, a2 ≤ f j ∧ f j ≤ b2 ∧ s_s2.par (f j) = m - i ∧ qbx (f j) = B.stars[j])
      (fun i hi => hpar_eq ▸ armOkIn_to_range ha2_nPre ha2_nPre
        (armOkIn_mono (Nat.le_of_eq piL) (Nat.le_of_eq piR) (fun x hx => hpar_31 x (by rw [piL, piR] at hx; exact hx))
          (armOkIn_of_checkOffArm (a2 := a2) (b2 := b2) (u0 := 1) (v0 := m)
            (by rw [piL, piR]; exact hsep_pre) (by rw [piR]; exact hnPre_le_b2) hoL1 hoR1
            (by rw [piL]; exact hqL_at_pre) (by rw [piR]; exact hqR_at_pre)
            (pchkR i (hpreR ▸ hi)))))
      (fun j hj => hpar_eq ▸ armOkIn_to_range ha2_d ha2_d
        (armOkIn_mono (Nat.le_refl _) (Nat.le_refl _) hpar_32
          (show ArmOkIn d d a2 b2 s2.par qbx (m - (preR.length + j)) (mR[j]'hj) from
            (by rw [hpreR, Nat.sub_sub] : m - (preR.length + j) = m - 3 - j) ▸ armsR_mid j hj)))
      (fun k hk => hpar_eq ▸ armOkIn_to_range (tiL ▸ ha2_dtL) (tiR ▸ ha2_dtR)
        (armOkIn_shift hd_le_b2
          (show ArmOkIn _ _ (a2 + d) (b2 - d) s3.par qbx (m - (preR.length + mR.length + k)) (tailR[k]'hk) from
            (by rw [hpreR, hmR_len]; dsimp only [hostOf]; rw [Nat.sub_sub] :
              m - (preR.length + mR.length + k) = hostOf (3 + 2 * q) (m - (3 + 2 * q)) (.inr k)) ▸
            armOkIn_of_checkOffArm (a2 := a2 + d) (b2 := b2 - d)
              (u0 := 3 + 2 * q) (v0 := m - (3 + 2 * q))
              (by rw [tiL, tiR]; exact hsep_tail) (by rw [tiR]; exact htR_le_bd) hoL3 hoR3
              (by rw [tiL]; exact hqL_at_tail) (by rw [tiR]; exact hqR_at_tail) (tchkR k hk))))

private theorem simWalk_congr {u1 v1 u2 v2 u1' v1' u2' v2' : Int}
    {qL1 qR1 qL2 qR2 zL1 zR1 zL2 zR2 : List Nat} {p : List CMove}
    (h : simWalk u1 v1 qL1 qR1 p = some (u1', v1', zL1, zR1))
    (hu : u1 = u2) (hv : v1 = v2) (hL : qL1 = qL2) (hR : qR1 = qR2)
    (hu' : u1' = u2') (hv' : v1' = v2') (hzL : zL1 = zL2) (hzR : zR1 = zR2) :
    simWalk u2 v2 qL2 qR2 p = some (u2', v2', zL2, zR2) := by
  subst hu hv hL hR hu' hv' hzL hzR; exact h

private theorem wmCaseA_graceful (q : Nat) :
    let k := 2 * (q + 2) + 1
    HasZeroCenteredGraceful (wmTree k (by omega)).numEdges (wmTree k (by omega)).toGraph .center := by
  intro k
  let b11 := wmBranch11
  let b1 := wmBranch 1 (by decide)
  let b2 := wmBranch 2 (by decide)
  let b3 := wmBranch 3 (by decide)
  let b4 := wmBranch 4 (by decide)
  let b5 := wmBranch 5 (by decide)
  let mL := wmMidL 6 (by decide) (q + 1)
  let mR := wmMidR 6 (by decide) (q + 1)
  let c := wmMidBlocks 6 (q + 1)
  let rem := c - 1
  have hc_pos : 1 ≤ c := by dsimp [c, wmMidBlocks]; omega
  let brL : List BranchA := [b11, b2] ++ mL ++ []
  let brR : List BranchA := [b4, b3, b5] ++ mR ++ [b1]
  let pL := if rem % 2 = 0 then wmA_qLpA else wmA_qLpB
  let pR := if rem % 2 = 0 then wmA_qRpA else wmA_qRpB
  let qL : List Nat := pL ++ rep12 c ++ [2, 1]
  let qR : List Nat := pR ++ rep12 c ++ []
  let path_s2 := wmA_s2_pre ++ wmMidPath 6 (q + 1) ++ wmA_s2_tail
  obtain ⟨hmL_len, hmR_len⟩ := wmMid_lengths 6 (q + 1) (by decide)
  obtain ⟨hmDeg, hmEdg⟩ := wmMid_sums 6 (q + 1) (by decide)
  obtain ⟨hg_len, hg_swp, hg_pok, hg_piL, hg_piR, hg_pu, hg_pv,
          hg_tok, hg_tiL, hg_tiR, _, _, hg_swt,
          hlA, hrA, hlB, hrB, hsA, hsB, hsyLA, hsyRA, hsyLB, hsyRB, hchkP, hchkT⟩ := wmA_gadgets_ok
  have hpL_len : pL.length = 15 := by dsimp [pL]; split <;> assumption
  have hpR_len : pR.length = 15 := by dsimp [pR]; split <;> assumption
  have hp_sum : pL.sum + pR.sum = 44 := by dsimp [pL, pR]; split <;> assumption
  have hbrL_len : brL.length = 2 * (q + 1) + 2 := by simp [brL, mL, hmL_len]
  have hbrR_len : brR.length = 2 * (q + 1) + 4 := by simp [brR, mR, hmR_len]
  have hM_eq : (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum = 32 + 4 * c := by
    dsimp [brL, brR, mL, mR, c, b11, b1, b2, b3, b4, b5, wmBranch11, wmBranch] at *
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, rep21_length, List.length_cons, List.length_nil] at hmDeg ⊢
    omega
  have hw_s2 : simWalk (-1) 1 (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
      some ((brL.length : Int) + 1, (brR.length : Int) + (-1),
        List.replicate (2 * (q + 1) + 2) 0, List.replicate (2 * (q + 1) + 4) 0) := by
    dsimp [path_s2]
    rw [simWalk_append, simWalk_append]
    have hpre := simWalk_append_quotas wmA_s2_pre (mL.map (·.stars.length)) (mR.map (·.stars.length) ++ [2]) hg_swp
    have hLmap : brL.map (·.stars.length) = [2, 4] ++ mL.map (·.stars.length) := by
      simp [brL, b11, b2, wmBranch11, wmBranch, rep21_length]
    have hRmap : brR.map (·.stars.length) = [8, 6, 10] ++ (mR.map (·.stars.length) ++ [2]) := by
      simp [brR, b4, b3, b5, b1, wmBranch, rep21_length]
    rw [hLmap, hRmap, hpre]; dsimp only
    have hmid := simWalk_prepend_zeros 2 3 (wmMidPath 6 (q + 1)) (-1) 0
      (mL.map (·.stars.length) ++ []) (mR.map (·.stars.length) ++ [2])
    rw [simWalk_wmMid 6 (q + 1) (by decide) [] [2]] at hmid
    simp only [List.append_nil] at hmid
    have hmid' : simWalk 1 3 ([0, 0] ++ mL.map (·.stars.length)) ([0, 0, 0] ++ (mR.map (·.stars.length) ++ [2]))
        (wmMidPath 6 (q + 1)) =
        some ((2 * (q + 1) : Int) + 1, (2 * (q + 1) : Int) + 3,
          List.replicate (2 + 2 * (q + 1)) 0, List.replicate (3 + 2 * (q + 1)) 0 ++ [2]) := by
      have hr2 : [0, 0] ++ List.replicate (2 * (q + 1)) 0 = List.replicate (2 + 2 * (q + 1)) 0 := by
        rw [show 2 + 2 * (q + 1) = 2 * (q + 1) + 1 + 1 by omega]; rfl
      have hr3 : [0, 0, 0] ++ (List.replicate (2 * (q + 1)) 0 ++ [2]) =
          List.replicate (3 + 2 * (q + 1)) 0 ++ [2] := by
        rw [show 3 + 2 * (q + 1) = 2 * (q + 1) + 1 + 1 + 1 by omega]; simp [List.replicate_succ]
      exact simWalk_congr hmid (by omega) (by omega) rfl rfl (by omega) (by omega) hr2 hr3
    rw [hmid']; dsimp only
    have htl := simWalk_prepend_zeros (2 + 2 * (q + 1)) (3 + 2 * (q + 1)) wmA_s2_tail (-1) 0 [] [2]
    rw [hg_swt] at htl
    have hre : List.replicate (3 + 2 * (q + 1)) 0 ++ [0] = List.replicate (2 * (q + 1) + 4) 0 := by
      apply List.ext_getElem (by simp; omega); intro i hi _
      by_cases h : i < 3 + 2 * (q + 1)
      · rw [List.getElem_append_left (by simp [h]), List.getElem_replicate, List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [show i - (3 + 2 * (q + 1)) = 0 by simp at hi; omega]
    exact simWalk_congr htl (by omega) (by omega) (List.append_nil _) rfl (by omega) (by omega)
      (by rw [List.append_nil, show 2 + 2 * (q + 1) = 2 * (q + 1) + 2 by omega]) hre
  have hs3 : SolvesState16 15 qL qR := by
    have hloop := wmA_s3_loop rem
    have hqLe : qL = pL ++ (rep12 rem ++ [1, 2, 2, 1]) := by
      dsimp [qL]; rw [show c = rem + 1 by omega, ← rep12_append_one rem]; simp [List.append_assoc]
    have hqRe : qR = pR ++ (rep12 rem ++ [1, 2]) := by
      dsimp [qR]; rw [List.append_nil, show c = rem + 1 by omega, ← rep12_append_one rem]
    rw [hqLe, hqRe]
    by_cases hp : rem % 2 = 0
    · rw [ite_true_ts hp] at hloop
      rw [show pL = wmA_qLpA from ite_true_ts hp _ _, show pR = wmA_qRpA from ite_true_ts hp _ _]
      exact (step_of_checkStretchTrans (du := 15) (dv := 15) (by simp [hlA]) (by simp [hrA])
        (by simpa [List.take_left' hlA, List.take_left' hrA, hsyLA, hsyRA] using wmA_preA_valid)).2.2.2
        (by simpa [List.drop_left' hlA, List.drop_left' hrA] using hloop)
    · rw [ite_false_ts hp] at hloop
      rw [show pL = wmA_qLpB from ite_false_ts hp _ _, show pR = wmA_qRpB from ite_false_ts hp _ _]
      exact (step_of_checkStretchTrans (du := 15) (dv := 15) (by simp [hlB]) (by simp [hrB])
        (by simpa [List.take_left' hlB, List.take_left' hrB, hsyLB, hsyRB] using wmA_preB_valid)).2.2.2
        (by simpa [List.drop_left' hlB, List.drop_left' hrB] using hloop)
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    unshift_solvesState16 (by decide : (stateOfId16 15).cL = 0) (by decide : (stateOfId16 15).cR = 0) hs3
  have hchkP' := List.all_eq_true.mp hchkP
  have hpArm : ∀ x, x ∈ [(Sum.inl 0, [1, 1]), (.inl 1, rep21 2), (.inr 0, rep21 4), (.inr 1, rep21 3), (.inr 2, rep21 5)] →
      checkOffArm wmA_offPre x.1 pL pR x.2 = true := by
    intro x hx
    have h := (Bool.and_eq_true _ _).mp (hchkP' x hx)
    dsimp [pL, pR]; split
    · exact h.1
    · exact h.2
  have hpar_spec := wm_s2_par_spec 6 (q + 1) 15 2 0 ⟨by decide, by decide⟩ (by decide)
    [b11, b2] [b4, b3, b5] [] [b1] wmA_s2_pre wmA_s2_tail pL pR [2, 1] []
    rfl rfl hpL_len hpR_len rfl rfl hg_len rfl (by simp; omega)
    ⟨hg_pok, hg_piL, hg_piR, hg_pu, hg_pv,
      fun i hi => by
        match i with
        | 0 => exact hpArm (Sum.inl 0, [1, 1]) (by simp)
        | 1 => exact hpArm (Sum.inl 1, rep21 2) (by simp),
      fun i hi => by
        match i with
        | 0 => exact hpArm (Sum.inr 0, rep21 4) (by simp)
        | 1 => exact hpArm (Sum.inr 1, rep21 3) (by simp)
        | 2 => exact hpArm (Sum.inr 2, rep21 5) (by simp)⟩
    ⟨hg_tok, hg_tiL, hg_tiR,
      fun _ hi => by simp at hi,
      fun i hi => by match i with | 0 => exact hchkT⟩
    (hM_eq.trans (by omega))
  have hcore := wm_assemble_core brL brR path_s2 path_s3 qL qR _ _ zL3 zR3 1 (-1) u3 v3
    (by omega)
    (fun B hB => by
      simp only [brL, brR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with ((rfl | rfl) | hm) | (((rfl | rfl | rfl) | hm) | rfl)
      · rfl
      · rfl
      · exact wmMidL_p_zero 6 (q + 1) _ B hm
      · rfl
      · rfl
      · rfl
      · exact wmMidR_p_zero 6 (q + 1) _ B hm
      · rfl)
    hw_s2 (allZeroList_replicate_ts _) (allZeroList_replicate_ts _) hw_s3 hzL3 hzR3
    hpar_spec
    (by
      rw [hbrL_len, hbrR_len, hM_eq]
      dsimp only [brL, brR, qL, qR, mL, mR, c, b11, b1, b2, b3, b4, b5, wmBranch11, wmBranch]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, BranchA.numEdges, BranchA.numL2, BranchA.numL3,
        rep21_length, rep21_sum, rep12_sum, List.length_cons, List.length_nil]
      omega)
  refine twocursor_lift_even_starsB (wmTree k (by omega)).toRootedH3Tree brL brR brL brR [] []
    (by decide) ?_ (BranchesStarPerm.refl _) (ListPerm.refl []) hcore
  dsimp [wmTree]
  have hbal : wmBalRange 1 (2 * k - 1) (by omega) =
      b1 :: b2 :: b3 :: b4 :: b5 :: wmBalRange 6 (4 * (q + 1)) (by decide) := by
    rw [show 2 * k - 1 = 4 * (q + 1) + 1 + 1 + 1 + 1 + 1 by omega]; rfl
  rw [hbal]
  simp only [brL, brR, List.append_nil, List.cons_append, List.append_assoc]
  have hm := wmMid_perm 6 (q + 1) (by decide)
  have h1 : ListPerm (b11 :: b1 :: b2 :: b3 :: b4 :: b5 :: wmBalRange 6 (4 * (q + 1)) (by decide))
      (b11 :: b1 :: b2 :: b3 :: b4 :: b5 :: (mL ++ mR)) :=
    ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ hm)))))
  have p_b4 := lp_pull mL b4 (b3 :: b5 :: (mR ++ [b1]))
  have p_b3 := lp_pull mL b3 (b5 :: (mR ++ [b1]))
  have p_b5 := lp_pull mL b5 (mR ++ [b1])
  have sA : ListPerm (b1 :: (mL ++ mR)) (mL ++ (mR ++ [b1])) := by
    simpa [List.append_assoc] using lp_pull (mL ++ mR) b1 []
  have sB : ListPerm (b4 :: b3 :: b5 :: b1 :: (mL ++ mR)) (mL ++ b4 :: b3 :: b5 :: (mR ++ [b1])) :=
    (ListPerm.cons b4 (ListPerm.cons b3 (ListPerm.cons b5 sA))).trans
      ((ListPerm.cons b4 (ListPerm.cons b3 p_b5)).trans ((ListPerm.cons b4 p_b3).trans p_b4))
  have sC : ListPerm (b1 :: b2 :: b3 :: b4 :: b5 :: (mL ++ mR))
      (b2 :: b4 :: b3 :: b5 :: b1 :: (mL ++ mR)) :=
    (lp_pull [b2, b3, b4, b5] b1 (mL ++ mR)).trans
      (ListPerm.cons b2 (ListPerm.swap b3 b4 (b5 :: b1 :: (mL ++ mR))))
  exact h1.trans (ListPerm.cons b11 (sC.trans (ListPerm.cons b2 sB)))

private theorem wmCaseB_graceful (q : Nat) :
    let k := 2 * (q + 2)
    HasZeroCenteredGraceful (wmTree k (by omega)).numEdges (wmTree k (by omega)).toGraph .center := by
  intro k
  let b11 := wmBranch11
  let b1 := wmBranch 1 (by decide)
  let b2 := wmBranch 2 (by decide)
  let b3 := wmBranch 3 (by decide)
  let b4 := wmBranch 4 (by decide)
  let b5 := wmBranch 5 (by decide)
  let b6 := wmBranch 6 (by decide)
  let b7 := wmBranch 7 (by decide)
  let mL := wmMidL 8 (by decide) q
  let mR := wmMidR 8 (by decide) q
  let c := wmMidBlocks 8 q
  let brL : List BranchA := [b3, b4] ++ mL ++ [b2]
  let brR : List BranchA := [b5, b6, b7] ++ mR ++ [b1, b11]
  let pL := if c % 2 = 0 then wmB_qLpA else wmB_qLpB
  let pR := if c % 2 = 0 then wmB_qRpA else wmB_qRpB
  let qL : List Nat := pL ++ rep12 c ++ [2, 1, 1, 1, 1]
  let qR : List Nat := pR ++ rep12 c ++ [2, 2, 1]
  let path_s2 := wmB_s2_pre ++ wmMidPath 8 q ++ wmB_s2_tail
  obtain ⟨hmL_len, hmR_len⟩ := wmMid_lengths 8 q (by decide)
  obtain ⟨hmDeg, hmEdg⟩ := wmMid_sums 8 q (by decide)
  obtain ⟨hg_len, hg_tlen, hg_swp, hg_pok, hg_piL, hg_piR, hg_pu, hg_pv,
          hg_tok, hg_tiL, hg_tiR, _, _, hg_swt,
          hlA, hrA, hlB, hrB, hsA, hsB, hsyLA, hsyRA, hsyLB, hsyRB, hchkP, hchkT⟩ := wmB_gadgets_ok
  have hpL_len : pL.length = 25 := by dsimp [pL]; split <;> assumption
  have hpR_len : pR.length = 25 := by dsimp [pR]; split <;> assumption
  have hp_sum : pL.sum + pR.sum = 75 := by dsimp [pL, pR]; split <;> assumption
  have hbrL_len : brL.length = 2 * q + 3 := by simp [brL, mL, hmL_len]
  have hbrR_len : brR.length = 2 * q + 5 := by simp [brR, mR, hmR_len]
  have hM_eq : (brL.map (·.stars.length)).sum + (brR.map (·.stars.length)).sum = 58 + 4 * c := by
    dsimp [brL, brR, mL, mR, c, b11, b1, b2, b3, b4, b5, b6, b7, wmBranch11, wmBranch] at *
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, rep21_length, List.length_cons, List.length_nil] at hmDeg ⊢
    omega
  have hw_s2 : simWalk (-1) 1 (brL.map (·.stars.length)) (brR.map (·.stars.length)) path_s2 =
      some ((brL.length : Int) + 0, (brR.length : Int) + (-2),
        List.replicate (2 * q + 3) 0, List.replicate (2 * q + 5) 0) := by
    dsimp [path_s2]
    rw [simWalk_append, simWalk_append]
    have hpre := simWalk_append_quotas wmB_s2_pre
      (mL.map (·.stars.length) ++ [4]) (mR.map (·.stars.length) ++ [2, 2]) hg_swp
    have hLmap : brL.map (·.stars.length) = [6, 8] ++ (mL.map (·.stars.length) ++ [4]) := by
      simp [brL, b3, b4, b2, wmBranch, rep21_length]
    have hRmap : brR.map (·.stars.length) = [10, 12, 14] ++ (mR.map (·.stars.length) ++ [2, 2]) := by
      simp [brR, b5, b6, b7, b1, b11, wmBranch11, wmBranch, rep21_length]
    rw [hLmap, hRmap, hpre]; dsimp only
    have hmid := simWalk_prepend_zeros 2 3 (wmMidPath 8 q) (-1) 0
      (mL.map (·.stars.length) ++ [4]) (mR.map (·.stars.length) ++ [2, 2])
    rw [simWalk_wmMid 8 q (by decide) [4] [2, 2]] at hmid
    have hmid' : simWalk 1 3 ([0, 0] ++ (mL.map (·.stars.length) ++ [4]))
        ([0, 0, 0] ++ (mR.map (·.stars.length) ++ [2, 2])) (wmMidPath 8 q) =
        some ((2 * q : Int) + 1, (2 * q : Int) + 3,
          List.replicate (2 + 2 * q) 0 ++ [4], List.replicate (3 + 2 * q) 0 ++ [2, 2]) := by
      have hr2 : [0, 0] ++ (List.replicate (2 * q) 0 ++ [4]) = List.replicate (2 + 2 * q) 0 ++ [4] := by
        rw [show 2 + 2 * q = 2 * q + 1 + 1 by omega]; simp [List.replicate_succ]
      have hr3 : [0, 0, 0] ++ (List.replicate (2 * q) 0 ++ [2, 2]) =
          List.replicate (3 + 2 * q) 0 ++ [2, 2] := by
        rw [show 3 + 2 * q = 2 * q + 1 + 1 + 1 by omega]; simp [List.replicate_succ]
      exact simWalk_congr hmid (by omega) (by omega) rfl rfl (by omega) (by omega) hr2 hr3
    rw [hmid']; dsimp only
    have htl := simWalk_prepend_zeros (2 + 2 * q) (3 + 2 * q) wmB_s2_tail (-1) 0 [4] [2, 2]
    rw [hg_swt] at htl
    have hreL : List.replicate (2 + 2 * q) 0 ++ [0] = List.replicate (2 * q + 3) 0 := by
      apply List.ext_getElem (by simp; omega); intro i hi _
      by_cases h : i < 2 + 2 * q
      · rw [List.getElem_append_left (by simp [h]), List.getElem_replicate, List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [show i - (2 + 2 * q) = 0 by simp at hi; omega]
    have hreR : List.replicate (3 + 2 * q) 0 ++ [0, 0] = List.replicate (2 * q + 5) 0 := by
      apply List.ext_getElem (by simp; omega); intro i hi _
      by_cases h : i < 3 + 2 * q
      · rw [List.getElem_append_left (by simp [h]), List.getElem_replicate, List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp only [List.length_replicate]
        have : i - (3 + 2 * q) = 0 ∨ i - (3 + 2 * q) = 1 := by simp at hi; omega
        rcases this with e | e <;> simp [e]
    exact simWalk_congr htl (by omega) (by omega) rfl rfl (by omega) (by omega) hreL hreR
  have hs3 : SolvesState16 2 qL qR := by
    have hloop := wmB_s3_loop c
    have hqLe : qL = pL ++ (rep12 c ++ [2, 1, 1, 1, 1]) := by simp [qL, List.append_assoc]
    have hqRe : qR = pR ++ (rep12 c ++ [2, 2, 1]) := by simp [qR, List.append_assoc]
    rw [hqLe, hqRe]
    by_cases hp : c % 2 = 0
    · rw [ite_true_ts hp] at hloop
      rw [show pL = wmB_qLpA from ite_true_ts hp _ _, show pR = wmB_qRpA from ite_true_ts hp _ _]
      exact (step_of_checkStretchTrans (du := 25) (dv := 25) (by simp [hlA]) (by simp [hrA])
        (by simpa [List.take_left' hlA, List.take_left' hrA, hsyLA, hsyRA] using wmB_preA_valid)).2.2.2
        (by simpa [List.drop_left' hlA, List.drop_left' hrA] using hloop)
    · rw [ite_false_ts hp] at hloop
      rw [show pL = wmB_qLpB from ite_false_ts hp _ _, show pR = wmB_qRpB from ite_false_ts hp _ _]
      exact (step_of_checkStretchTrans (du := 25) (dv := 25) (by simp [hlB]) (by simp [hrB])
        (by simpa [List.take_left' hlB, List.take_left' hrB, hsyLB, hsyRB] using wmB_preB_valid)).2.2.2
        (by simpa [List.drop_left' hlB, List.drop_left' hrB] using hloop)
  obtain ⟨u3, v3, zL3, zR3, path_s3, hw_s3, hzL3, hzR3⟩ :=
    unshift_solvesState16 (by decide : (stateOfId16 2).cL = 0) (by decide : (stateOfId16 2).cR = 0) hs3
  have hchkP' := List.all_eq_true.mp hchkP
  have hpArm : ∀ x, x ∈ [(Sum.inl 0, rep21 3), (.inl 1, rep21 4), (.inr 0, rep21 5), (.inr 1, rep21 6), (.inr 2, rep21 7)] →
      checkOffArm wmB_offPre x.1 pL pR x.2 = true := by
    intro x hx
    have h := (Bool.and_eq_true _ _).mp (hchkP' x hx)
    dsimp [pL, pR]; split
    · exact h.1
    · exact h.2
  have hchkT' := List.all_eq_true.mp hchkT
  have hpar_spec := wm_s2_par_spec 8 q 25 5 3 ⟨by decide, by decide⟩ (by decide)
    [b3, b4] [b5, b6, b7] [b2] [b1, b11] wmB_s2_pre wmB_s2_tail pL pR [2, 1, 1, 1, 1] [2, 2, 1]
    rfl rfl hpL_len hpR_len rfl rfl hg_len hg_tlen (by simp; omega)
    ⟨hg_pok, hg_piL, hg_piR, hg_pu, hg_pv,
      fun i hi => by
        match i with
        | 0 => exact hpArm (Sum.inl 0, rep21 3) (by simp)
        | 1 => exact hpArm (Sum.inl 1, rep21 4) (by simp),
      fun i hi => by
        match i with
        | 0 => exact hpArm (Sum.inr 0, rep21 5) (by simp)
        | 1 => exact hpArm (Sum.inr 1, rep21 6) (by simp)
        | 2 => exact hpArm (Sum.inr 2, rep21 7) (by simp)⟩
    ⟨hg_tok, hg_tiL, hg_tiR,
      fun i hi => by match i with | 0 => exact hchkT' (Sum.inl 0, rep21 2) (by simp),
      fun i hi => by
        match i with
        | 0 => exact hchkT' (Sum.inr 0, rep21 1) (by simp)
        | 1 => exact hchkT' (Sum.inr 1, [1, 1]) (by simp)⟩
    (hM_eq.trans (by omega))
  have hcore := wm_assemble_core brL brR path_s2 path_s3 qL qR _ _ zL3 zR3 0 (-2) u3 v3
    (by omega)
    (fun B hB => by
      simp only [brL, brR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with (((rfl | rfl) | hm) | rfl) | (((rfl | rfl | rfl) | hm) | (rfl | rfl))
      · rfl
      · rfl
      · exact wmMidL_p_zero 8 q _ B hm
      · rfl
      · rfl
      · rfl
      · rfl
      · exact wmMidR_p_zero 8 q _ B hm
      · rfl
      · rfl)
    hw_s2 (allZeroList_replicate_ts _) (allZeroList_replicate_ts _) hw_s3 hzL3 hzR3
    hpar_spec
    (by
      rw [hbrL_len, hbrR_len, hM_eq]
      dsimp only [brL, brR, qL, qR, mL, mR, c, b11, b1, b2, b3, b4, b5, b6, b7, wmBranch11, wmBranch]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, BranchA.numEdges, BranchA.numL2, BranchA.numL3,
        rep21_length, rep21_sum, rep12_sum, List.length_cons, List.length_nil]
      omega)
  refine twocursor_lift_even_starsB (wmTree k (by omega)).toRootedH3Tree brL brR brL brR [] []
    (by decide) ?_ (BranchesStarPerm.refl _) (ListPerm.refl []) hcore
  dsimp [wmTree]
  have hbal : wmBalRange 1 (2 * k - 1) (by omega) =
      b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: wmBalRange 8 (4 * q) (by decide) := by
    rw [show 2 * k - 1 = 4 * q + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]; rfl
  rw [hbal]
  simp only [brL, brR, List.cons_append, List.append_assoc]
  have hm := wmMid_perm 8 q (by decide)
  have h1 : ListPerm (b11 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: wmBalRange 8 (4 * q) (by decide))
      (b11 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: (mL ++ mR)) :=
    ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _
      (ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ (ListPerm.cons _ hm)))))))
  have sA : ListPerm (b11 :: (mL ++ mR)) (mL ++ (mR ++ [b11])) := by
    simpa [List.append_assoc] using lp_pull (mL ++ mR) b11 []
  have sB : ListPerm (b1 :: (mL ++ (mR ++ [b11]))) (mL ++ (mR ++ [b1, b11])) := by
    simpa [List.append_assoc] using lp_pull (mL ++ mR) b1 [b11]
  have sC : ListPerm (b2 :: b5 :: b6 :: b7 :: (mL ++ (mR ++ [b1, b11])))
      (mL ++ b2 :: b5 :: b6 :: b7 :: (mR ++ [b1, b11])) :=
    (ListPerm.cons b2 (ListPerm.cons b5 (ListPerm.cons b6 (lp_pull mL b7 _)))).trans
      ((ListPerm.cons b2 (ListPerm.cons b5 (lp_pull mL b6 _))).trans
        ((ListPerm.cons b2 (lp_pull mL b5 _)).trans (lp_pull mL b2 _)))
  have sD : ListPerm (b11 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: (mL ++ mR))
      (b3 :: b4 :: b2 :: b5 :: b6 :: b7 :: b1 :: b11 :: (mL ++ mR)) := by
    have p3 := (lp_pull [b11, b1, b2] b3 (b4 :: b5 :: b6 :: b7 :: (mL ++ mR))).symm
    have p4 := (lp_pull [b11, b1, b2] b4 (b5 :: b6 :: b7 :: (mL ++ mR))).symm
    have p2 := (lp_pull [b11, b1] b2 (b5 :: b6 :: b7 :: (mL ++ mR))).symm
    have p5 := (lp_pull [b11, b1] b5 (b6 :: b7 :: (mL ++ mR))).symm
    have p6 := (lp_pull [b11, b1] b6 (b7 :: (mL ++ mR))).symm
    have p7 := (lp_pull [b11, b1] b7 (mL ++ mR)).symm
    exact p3.trans (ListPerm.cons b3 (p4.trans (ListPerm.cons b4 (p2.trans (ListPerm.cons b2
      (p5.trans (ListPerm.cons b5 (p6.trans (ListPerm.cons b6 (p7.trans (ListPerm.cons b7
        (ListPerm.swap b11 b1 (mL ++ mR)))))))))))))
  have sE : ListPerm (b1 :: b11 :: (mL ++ mR)) (mL ++ (mR ++ [b1, b11])) :=
    (ListPerm.cons b1 sA).trans sB
  have sF : ListPerm (b2 :: b5 :: b6 :: b7 :: b1 :: b11 :: (mL ++ mR))
      (mL ++ b2 :: b5 :: b6 :: b7 :: (mR ++ [b1, b11])) :=
    (ListPerm.cons b2 (ListPerm.cons b5 (ListPerm.cons b6 (ListPerm.cons b7 sE)))).trans sC
  exact h1.trans (sD.trans (ListPerm.cons b3 (ListPerm.cons b4 sF)))

/-- **Theorem `T6b` (Unconditional `W_{2k}` Family)**:
    Every even-`m` frontier witness tree `W_{2k}` (`k ≥ 2`, `m = 2k ≥ 4`) has diameter 6
    and admits a 0-centered graceful labeling. -/
theorem twocursor_stretch_Wm_graceful (k : Nat) (hk : 2 ≤ k) :
    HasDiameter6 (wmTree k hk).toGraph ∧
    HasZeroCenteredGraceful (wmTree k hk).numEdges (wmTree k hk).toGraph .center := by
  refine ⟨(wmTree k hk).hasDiameter6, ?_⟩
  match k, hk with
  | 2, _ => exact wm4_graceful
  | 3, _ => exact wm6_graceful
  | k + 4, _ =>
      by_cases hp : k % 2 = 0
      · have hq : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
        obtain ⟨q, rfl⟩ := hq; exact wmCaseB_graceful q
      · have hq : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
        obtain ⟨q, rfl⟩ := hq; exact wmCaseA_graceful q

end TwoCursor
end GracefulDiam6
