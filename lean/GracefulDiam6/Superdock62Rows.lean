import GracefulDiam6.Superdock62Blocks

/-! Split the roots into an initial walk and a final block of terminal visits. -/
namespace GracefulDiam6.SD62.Ranks
variable {α : Type} {xs : List α} {a z : α → Nat}

def Plan (xs : List α) (a z : α → Nat) : Prop :=
  ∃ early late live dead : List α, (early ++ late).Perm xs ∧
    live.Perm (pay (early ++ late) a) ∧ dead.Perm (pay early z) ∧
    (∀ r, Span r 0 (early ++ late) → Run r 0 early.length (live ++ dead)) ∧
    (∀ n ws, Chain n (early ++ late).length ws → Chain n early.length (late.map z ++ ws))

theorem partition (xs : List α) (a z : α → Nat)
    (odd : ∀ x ∈ xs, (a x + z x) % 2 = 1) :
    ∃ o i j : List α, ((o ++ i) ++ j).Perm xs ∧
      (∀ x ∈ o ++ i, a x % 2 = 1) ∧ (∀ x ∈ o, z x = 0) ∧
      (∀ x ∈ i, 0 < z x ∧ z x % 2 = 0) ∧
      (∀ x ∈ j, a x % 2 = 0 ∧ z x % 2 = 1) ∧ j.Pairwise (fun x y => a y ≤ a x) := by
  let p := fun x => decide (a x % 2 = 1)
  let q := fun x => decide (z x = 0)
  let earlier := xs.filter p
  let o := earlier.filter q
  let i := earlier.filter fun x => !q x
  let le := fun x y => decide (a y ≤ a x)
  let later := xs.filter fun x => !p x
  let j := later.mergeSort le
  have pj : j.Perm later := List.mergeSort_perm _ _
  have sorted : j.Pairwise (fun x y => a y ≤ a x) := by
    have hs := List.pairwise_mergeSort (le := le)
      (by simp [le]; intro x y b h g; omega)
      (by simp [le]; intro x y; omega) later
    simpa [le, j] using hs
  have pi : (o ++ i).Perm earlier := List.filter_append_perm q earlier
  have all := (pi.append pj).trans (List.filter_append_perm p xs)
  have act : ∀ x ∈ o ++ i, a x % 2 = 1 := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (pi.mem_iff.mp hx)).2
  have nozero : ∀ x ∈ o, z x = 0 := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have inner : ∀ x ∈ i, 0 < z x ∧ z x % 2 = 0 := by
    intro x hx
    obtain ⟨he, hz⟩ := List.mem_filter.mp hx
    have ha := act x (List.mem_append.mpr (.inr hx))
    have h := odd x (List.mem_filter.mp he).1
    simp [q] at hz
    omega
  have outer : ∀ x ∈ j, a x % 2 = 0 ∧ z x % 2 = 1 := by
    intro x hx
    obtain ⟨hm, he⟩ := List.mem_filter.mp (pj.mem_iff.mp hx)
    have := odd x hm
    simp [p] at he
    omega
  exact ⟨o, i, j, all, act, nozero, inner, outer, sorted⟩

def Pass (xs : List α) (a : α → Nat) : Prop :=
  ∃ w : List α, w.Perm (pay xs a) ∧ ∀ r k, Span r k xs → Run r k (k+xs.length) w

theorem pass_odd (h : ∀ x ∈ xs, a x % 2 = 1) : Pass xs a :=
  ⟨_, .refl _, fun _ _ s => sweep s h⟩

theorem Pass.join {ys : List α} (p : Pass xs a) (q : Pass ys a) : Pass (xs ++ ys) a := by
  obtain ⟨u, hu, su⟩ := p
  obtain ⟨v, hv, sv⟩ := q
  refine ⟨u ++ v, (hu.append hv).trans (List.Perm.of_eq List.flatMap_append.symm), ?_⟩
  intro r k s
  rw [span_append] at s
  rw [List.length_append, ← Nat.add_assoc]
  exact (su _ _ s.1).join (sv _ _ s.2)

theorem linger {r : α → Nat} {x : α} {k : Nat} (hx : r x = k) (p : Nat) :
    Run r k k (List.replicate (2*p) x) ∧ Run r (k+1) (k+1) (List.replicate (2*p) x) := by
  induction p with
  | zero => exact ⟨.nil _, .nil _⟩
  | succ p ih =>
    rw [show 2*(p+1) = (2*p+1)+1 by omega]
    exact ⟨.forward hx (.back hx ih.1), .back hx (.forward hx ih.2)⟩

/-- All four active counts are positive even. The central pair has owners
    3 and 0 in rank order. It replaces the two ordinary crossings at 1 and 2. -/
theorem pass_four (len : xs.length = 4) (h : ∀ x ∈ xs, 0 < a x ∧ a x % 2 = 0) :
    Pass xs a := by
  match xs with
  | [x,y,z,t] =>
    let q := fun v => a v - 1
    let A := List.replicate (q x) x
    let B := List.replicate (a y) y
    let C := List.replicate (a z) z
    let D := List.replicate (q t) t
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hz := h z (by simp)
    have ht := h t (by simp)
    refine ⟨A ++ (B ++ t :: x :: (C ++ D)), ?_, ?_⟩
    · have ex : List.replicate (a x) x = A ++ [x] := by
        change _ = List.replicate (q x) x ++ List.replicate 1 x
        rw [List.replicate_append_replicate, show q x + 1 = a x by unfold q; omega]
      have et : List.replicate (a t) t = t :: D := by
        change _ = List.replicate (q t + 1) t
        rw [show q t + 1 = a t by unfold q; omega]
      simp only [pay, List.flatMap_cons, List.flatMap_nil, List.append_nil, ex, et,
        List.append_assoc, List.cons_append, List.nil_append]
      have p : (B ++ t :: (C ++ D)).Perm (B ++ (C ++ t :: D)) :=
        List.perm_middle.symm.append_left _
      exact (((List.Perm.swap x t (C ++ D)).append_left B).trans
        (List.perm_middle.trans (p.cons x))).append_left A
    · intro r k s
      simp only [Span] at s
      obtain ⟨rx, ry, rz, rt, _⟩ := s
      have first : Run r k (k+1) A := by
        have e := sweep (r := r) (k := k) (xs := [x]) (w := q) (by exact ⟨rx, trivial⟩)
          (by simp [q]; omega)
        simpa [pay, A] using e
      have last : Run r (k+3) (k+4) D := by
        have e := sweep (r := r) (k := k+3) (xs := [t]) (w := q) (by exact ⟨rt, trivial⟩)
          (by simp [q]; omega)
        simpa [pay, D] using e
      have mid1 : Run r (k+1) (k+1) B := by
        unfold B
        rw [show a y = 2*(a y/2) by omega]
        exact (linger ry _).1
      have mid2 : Run r (k+3) (k+3) C := by
        unfold C
        rw [show a z = 2*(a z/2) by omega]
        exact (linger rz _).2
      exact first.join (mid1.join (.corner rt rx (mid2.join last)))
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

private theorem assemble {o i j late : List α}
    (all : (o ++ i ++ j ++ late).Perm xs)
    (act : Pass (o ++ i) a) (nozero : ∀ x ∈ o, z x = 0)
    (inner : ∀ x ∈ i, 0 < z x ∧ z x % 2 = 0)
    (outer : ∀ x ∈ j, z x % 2 = 1)
    (looping : ∃ word : List α, word.Perm (pay (j ++ late) a) ∧
      ∀ r k, Span r k (j ++ late) → Run r k k word)
    (ending : ∀ n ws k, Chain n (k+late.length) ws → Chain n k (late.map z ++ ws)) :
    Plan xs a z := by
  obtain ⟨first, hf, runFirst⟩ := act
  obtain ⟨word, hw, loop⟩ := looping
  obtain ⟨ret, retRun⟩ := return_spec inner
  refine ⟨o ++ i ++ j, late, first ++ word, returnWord i z ++ pay j z,
    all, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc (o++i)]
    exact (hf.append hw).trans (List.Perm.of_eq List.flatMap_append.symm)
  · have e : pay ((o ++ i) ++ j) z = pay o z ++ pay i z ++ pay j z := by
      simp only [pay, List.flatMap_append]
    have hz : pay o z = [] := (pay_congr (v := fun _ => 0) nozero).trans (pay_zero o)
    rw [e, hz, List.nil_append]
    exact ret.append_right _
  · intro r s
    rw [List.append_assoc (o++i), span_append, Nat.zero_add] at s
    have sa := runFirst _ _ s.1
    rw [Nat.zero_add] at sa
    have si := (span_append.mp s.1).2
    rw [Nat.zero_add] at si
    have sr := retRun r _ si
    rw [← List.length_append] at sr
    have sj := sweep (span_append.mp s.2).1 outer
    rw [List.length_append]
    exact (sa.join (loop r _ s.2)).join (sr.join sj)
  · intro n ws hh
    rw [List.length_append] at hh
    exact ending n ws _ hh

theorem plan_odd (odd : ∀ x ∈ xs, (a x + z x) % 2 = 1) : Plan xs a z := by
  obtain ⟨o, i, j, all, act, none, inner, outer, sorted⟩ := partition xs a z odd
  apply assemble (late := []) (by simpa only [List.append_nil] using all) (pass_odd act) none inner (fun x hx => (outer x hx).2)
  · rw [List.append_nil]
    exact layers_spec (fun x hx => (outer x hx).1) sorted
  · exact fun _ _ _ h => h

/-- Pay all even active counts on a positive prefix, in any specified order. -/
private theorem out_back {us vs : List α}
    (pos : ∀ x ∈ us, 0 < a x ∧ a x % 2 = 0) (zero : ∀ x ∈ vs, a x = 0) :
    ∃ word : List α, word.Perm (pay (us ++ vs) a) ∧
      ∀ r k, Span r k (us ++ vs) → Run r k k word := by
  let w := fun x => a x - 1
  refine ⟨pay us w ++ us.reverse, ?_, ?_⟩
  · have hz := (pay_congr (v := fun _ => 0) zero).trans (pay_zero vs)
    have e : pay (us ++ vs) a = pay us a ++ pay vs a := List.flatMap_append
    rw [e, hz, List.append_nil]
    have eq := pay_add us w (fun _ => 1)
    rw [pay_one, pay_congr (w := fun x => w x + 1) (v := a)
      (by intro x hx; have := pos x hx; unfold w; omega)] at eq
    exact ((List.reverse_perm us).append_left _).trans eq
  · intro r k s
    have h := (span_append.mp s).1
    exact (sweep h (w := w) (by intro x hx; have := pos x hx; unfold w; omega)).join
      (backtrack h)

/-- Four nonempty even rows, each with a positive even number of terminal slots. -/
theorem plan_four {ordinary core : List α}
    (split : (ordinary ++ core).Perm xs)
    (odd : ∀ x ∈ ordinary, (a x + z x) % 2 = 1)
    (len : core.length = 4)
    (even : ∀ x ∈ core, a x % 2 = 0 ∧ 0 < z x ∧ z x % 2 = 0) :
    Plan xs a z := by
  obtain ⟨o, i, folded, all, act, none, inner, outer, _⟩ := partition ordinary a z odd
  let p := fun x => decide (0 < a x)
  let j := folded.filter p
  let shallow := folded.filter fun x => !p x
  let frontRows := core.filter p
  let backRows := core.filter fun x => !p x
  let block := frontRows ++ backRows
  have pc : block.Perm core := List.filter_append_perm p core
  have pf : (j ++ shallow).Perm folded := List.filter_append_perm p folded
  have arranged : (o ++ i ++ j ++ (block ++ shallow)).Perm xs := by
    have h := (((pf.append_left (o ++ i)).trans all).append pc).trans split
    simp only [List.append_assoc] at h ⊢
    exact ((List.perm_append_comm.append_left j).append_left i |>.append_left o).trans h
  apply assemble arranged (pass_odd act) none inner (fun x hx => (outer x (List.mem_filter.mp hx).1).2)
  · unfold block
    rw [List.append_assoc frontRows, ← List.append_assoc j frontRows]
    apply out_back
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨hm, hp⟩ := List.mem_filter.mp h
        exact ⟨of_decide_eq_true hp, (outer x hm).1⟩
      · obtain ⟨hm, hp⟩ := List.mem_filter.mp h
        exact ⟨of_decide_eq_true hp, (even x hm).1⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h <;>
        have e := (List.mem_filter.mp h).2 <;> simpa [p] using e
  · intro n ws k h
    have hlen := pc.length_eq.trans len
    rw [List.map_append, List.append_assoc]
    apply Chain.prepend_four _ (by simpa) (by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact (even _ (pc.mem_iff.mp hx)).2)
    apply Chain.prepend_odds
    · rw [List.length_map, show k+4+shallow.length = k+(block ++ shallow).length by
        rw [List.length_append]; omega]
      exact h
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact (outer x (List.mem_filter.mp hx).1).2

/-- The four even rows each have a positive even number of active slots.
    Their zero counts can vanish independently. -/
theorem plan_four_active {ordinary core : List α}
    (split : (ordinary ++ core).Perm xs)
    (odd : ∀ x ∈ ordinary, (a x + z x) % 2 = 1)
    (len : core.length = 4)
    (even : ∀ x ∈ core, 0 < a x ∧ a x % 2 = 0 ∧ z x % 2 = 0) :
    Plan xs a z := by
  obtain ⟨o, i, j, all, act, none, inner, outer, sorted⟩ := partition ordinary a z odd
  let p := fun x => decide (z x = 0)
  let u := core.filter p
  let v := core.filter fun x => !p x
  have pc : (u ++ v).Perm core := List.filter_append_perm p _
  have arranged : ((o ++ u) ++ (v ++ i) ++ j ++ []).Perm xs := by
    have h := (all.append pc).trans split
    simp only [List.append_nil, List.append_assoc] at h ⊢
    have t : ((u ++ v) ++ (i ++ j)).Perm ((i ++ j) ++ (u ++ v)) := List.perm_append_comm
    rw [List.append_assoc u, List.append_assoc i] at t
    exact (t.append_left o).trans h
  have mid : Pass (u ++ v) a := pass_four (pc.length_eq.trans len)
    (fun x hx => ⟨(even x (pc.mem_iff.mp hx)).1, (even x (pc.mem_iff.mp hx)).2.1⟩)
  have left := pass_odd (xs := o) (a := a)
    (fun x hx => act x (List.mem_append.mpr (.inl hx)))
  have right := pass_odd (xs := i) (a := a)
    (fun x hx => act x (List.mem_append.mpr (.inr hx)))
  refine assemble arranged ?_ ?_ ?_ (fun x hx => (outer x hx).2) ?_ ?_
  · simpa only [List.append_assoc] using left.join (mid.join right)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact none x h
    · exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨hp, hz⟩ := List.mem_filter.mp h
      simp [p] at hz
      exact ⟨by omega, (even _ hp).2.2⟩
    · exact inner x h
  · rw [List.append_nil]
    exact layers_spec (fun x hx => (outer x hx).1) sorted
  · exact fun _ _ _ h => h

end GracefulDiam6.SD62.Ranks
