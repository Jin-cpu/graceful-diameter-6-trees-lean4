import GracefulDiam6.Superdock62Rows

/-! Four even rows with odd active and odd terminal counts.
    A count at least three pays for a corner and a return on the same side. -/
namespace GracefulDiam6.SD62.Ranks
variable {α : Type} {xs : List α} {a z : α → Nat}

private def Left (xs : List α) (w : α → Nat) : Prop :=
  ∃ u : List α, u.Perm (pay xs w) ∧ ∀ r k, Span r k xs → Run r k k u

private def Right (xs : List α) (w : α → Nat) : Prop :=
  ∃ u : List α, u.Perm (pay xs w) ∧ ∀ r k, Span r k xs →
    Run r (k+xs.length) (k+xs.length) u

private theorem waitEven {r : α → Nat} {x : α} {k m : Nat} (hx : r x = k)
    (e : m % 2 = 0) :
    Run r k k (List.replicate m x) ∧ Run r (k+1) (k+1) (List.replicate m x) := by
  rw [show m = 2*(m/2) by omega]
  exact linger hx _

private theorem left_four {x : α} {ys : List α} (len : ys.length = 3)
    (h : ∀ v ∈ x :: ys, a v % 2 = 1) (big : 3 ≤ a x) : Left (x :: ys) a := by
  match ys with
  | [y,b,t] =>
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hb := h b (by simp)
    have ht := h t (by simp)
    let X := List.replicate (a x - 3) x
    let Y := List.replicate (a y - 1) y
    let B := List.replicate (a b - 1) b
    let T := List.replicate (a t - 1) t
    refine ⟨X ++ x :: t :: x :: (T ++ b :: (B ++ y :: (Y ++ [x]))), ?_, ?_⟩
    · classical
      have ex : List.replicate (a x) x = x :: x :: x :: X := by
        change _ = List.replicate (a x - 3 + 3) x
        rw [show a x - 3 + 3 = a x by omega]
      have one (v : α) (p : a v % 2 = 1) :
          List.replicate (a v) v = v :: List.replicate (a v - 1) v := by
        change _ = List.replicate (a v - 1 + 1) v
        rw [show a v - 1 + 1 = a v by omega]
      apply List.perm_iff_count.mpr
      intro v
      simp only [pay, List.flatMap_cons, List.flatMap_nil, ex, one y hy, one b hb, one t ht,
        List.count_append, List.count_cons, List.count_nil, X, Y, B, T]
      omega
    · intro r k s
      simp only [Span] at s
      obtain ⟨rx, ry, rb, rt, _⟩ := s
      have wx : Run r k k X := (waitEven rx (by omega)).1
      have wy : Run r (k+1) (k+1) Y := (waitEven ry (by omega)).1
      have wb : Run r (k+2) (k+2) B := (waitEven rb (by omega)).1
      have wt : Run r (k+3) (k+3) T := (waitEven rt (by omega)).1
      exact wx.join (.forward rx (.corner rt rx (wt.join
        (.back rb (wb.join (.back ry (wy.join (.back rx (.nil _)))))))))
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

private theorem right_four {t : α} {ys : List α} (len : ys.length = 3)
    (h : ∀ v ∈ ys ++ [t], a v % 2 = 1) (big : 3 ≤ a t) : Right (ys ++ [t]) a := by
  match ys with
  | [x,y,b] =>
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hb := h b (by simp)
    have ht := h t (by simp)
    let X := List.replicate (a x - 1) x
    let Y := List.replicate (a y - 1) y
    let B := List.replicate (a b - 1) b
    let T := List.replicate (a t - 3) t
    refine ⟨T ++ t :: (B ++ b :: (Y ++ y :: (X ++ [t,x,t]))), ?_, ?_⟩
    · classical
      have et : List.replicate (a t) t = t :: t :: t :: T := by
        change _ = List.replicate (a t - 3 + 3) t
        rw [show a t - 3 + 3 = a t by omega]
      have one (v : α) (p : a v % 2 = 1) :
          List.replicate (a v) v = v :: List.replicate (a v - 1) v := by
        change _ = List.replicate (a v - 1 + 1) v
        rw [show a v - 1 + 1 = a v by omega]
      apply List.perm_iff_count.mpr
      intro v
      simp only [List.cons_append, List.nil_append, pay, List.flatMap_cons, List.flatMap_nil,
        et, one x hx, one y hy, one b hb, List.count_append, List.count_cons,
        List.count_nil, X, Y, B, T]
      omega
    · intro r k s
      simp only [List.cons_append, List.nil_append, Span] at s
      obtain ⟨rx, ry, rb, rt, _⟩ := s
      have wx : Run r (k+1) (k+1) X := (waitEven rx (by omega)).2
      have wy : Run r (k+2) (k+2) Y := (waitEven ry (by omega)).2
      have wb : Run r (k+3) (k+3) B := (waitEven rb (by omega)).2
      have wt : Run r (k+4) (k+4) T := (waitEven rt (by omega)).2
      exact wt.join (.back rt (wb.join (.back rb (wy.join (.back ry
        (wx.join (.corner rt rx (.forward rt (.nil _)))))))))
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

private theorem right_wrap {o c i : List α} (nozero : ∀ x ∈ o, z x = 0)
    (mid : Right c z) (inner : ∀ x ∈ i, 0 < z x ∧ z x % 2 = 0) :
    Right (o ++ c ++ i) z := by
  obtain ⟨word, hp, run⟩ := mid
  obtain ⟨hr, _⟩ := return_spec inner
  refine ⟨i.reverse ++ word ++ pay i (fun x => z x - 1), ?_, ?_⟩
  · have hz := (pay_congr (v := fun _ => 0) nozero).trans (pay_zero o)
    have eq : pay (o ++ c ++ i) z = pay o z ++ pay c z ++ pay i z := by
      simp only [pay, List.flatMap_append]
    rw [eq, hz, List.nil_append]
    exact (List.perm_append_comm.append_right _).trans
      (by rw [List.append_assoc]; exact hp.append hr)
  · intro r k s
    rw [span_append, span_append] at s
    have h := run r _ s.1.2
    rw [Nat.add_assoc, ← List.length_append] at h
    rw [List.length_append, ← Nat.add_assoc]
    exact ((backtrack s.2).join h).join (sweep s.2 (w := fun x => z x-1)
      (by intro x hx; have := inner x hx; omega))

private theorem left_wrap {j c s : List α}
    (pos : ∀ x ∈ j, 0 < a x ∧ a x % 2 = 0)
    (mid : Left c a) (zero : ∀ x ∈ s, a x = 0) :
    Left (j ++ c ++ s) a := by
  obtain ⟨word, hp, run⟩ := mid
  let w := fun x => a x - 1
  refine ⟨pay j w ++ (word ++ j.reverse), ?_, ?_⟩
  · have hz := (pay_congr (v := fun _ => 0) zero).trans (pay_zero s)
    have eq : pay (j ++ c ++ s) a = pay j a ++ pay c a ++ pay s a := by
      simp only [pay, List.flatMap_append]
    rw [eq, hz, List.append_nil]
    have e := pay_add j w (fun _ => 1)
    rw [pay_one, pay_congr (w := fun x => w x + 1) (v := a)
      (by intro x hx; have := pos x hx; unfold w; omega)] at e
    exact (List.perm_append_comm.append_left _).trans (by
      rw [← List.append_assoc]
      exact (((List.reverse_perm j).append_left _).trans e).append hp)
  · intro r k h
    rw [span_append, span_append] at h
    have f := sweep h.1.1 (w := w) (by intro x hx; have := pos x hx; unfold w; omega)
    exact f.join ((run _ _ h.1.2).join (backtrack h.1.1))

private theorem meet_loops {u v : List α} (order : (u ++ v).Perm xs)
    (first : ∀ x ∈ u, a x % 2 = 1) (last : ∀ x ∈ v, z x % 2 = 1)
    (l : Left v a) (g : Right u z) : Plan xs a z := by
  obtain ⟨f, pf, rf⟩ := l
  obtain ⟨b, pb, rb⟩ := g
  refine ⟨u ++ v, [], pay u a ++ f, b ++ pay v z, by simpa, ?_, ?_, ?_, ?_⟩
  · rw [List.append_nil]
    exact (pf.append_left _).trans (List.Perm.of_eq List.flatMap_append.symm)
  · exact (pb.append_right _).trans (List.Perm.of_eq List.flatMap_append.symm)
  · intro r s
    rw [List.append_nil, span_append] at s
    rw [List.length_append, ← Nat.zero_add (u.length + v.length), ← Nat.add_assoc]
    exact ((sweep s.1 first).join (rf _ _ s.2)).join
      ((rb _ _ s.1).join (sweep s.2 last))
  · simp

/-- With an odd number of each kind of slot on the four even rows, a single
    extra pair of either kind suffices, independently of all ordinary rows. -/
theorem plan_odd_odd {ordinary core : List α}
    (split : (ordinary ++ core).Perm xs)
    (odd : ∀ x ∈ ordinary, (a x + z x) % 2 = 1) (len : core.length = 4)
    (both : ∀ x ∈ core, a x % 2 = 1 ∧ z x % 2 = 1)
    (large : ∃ x ∈ core, 3 ≤ a x ∨ 3 ≤ z x) : Plan xs a z := by
  obtain ⟨o, i, folded, all, act, none, inner, outer, sorted⟩ := partition ordinary a z odd
  obtain ⟨v, hv, big⟩ := large
  obtain ⟨l, r, e⟩ := List.append_of_mem hv
  let ys := l ++ r
  have pc : (v :: ys).Perm core := by rw [e]; exact List.perm_middle.symm
  have size : ys.length = 3 := by
    have := pc.length_eq.trans len
    rw [List.length_cons] at this
    omega
  rcases big with ha | hz
  · let p := fun x => decide (0 < a x)
    let j := folded.filter p
    let s := folded.filter fun x => !p x
    let c := v :: ys
    have pf : (j ++ s).Perm folded := List.filter_append_perm p _
    have order : (o ++ i ++ (j ++ c ++ s)).Perm xs := by
      have h := (((pf.append_left (o ++ i)).trans all).append pc).trans split
      simp only [List.append_assoc] at h ⊢
      exact ((List.perm_append_comm.append_left j).append_left i |>.append_left o).trans h
    apply meet_loops order act
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact (outer _ (List.mem_filter.mp h).1).2
        · exact (both _ (pc.mem_iff.mp h)).2
      · exact (outer _ (List.mem_filter.mp h).1).2
    · refine left_wrap ?_ (left_four size (fun x hx => (both x (pc.mem_iff.mp hx)).1) ha) ?_
      · intro x hx
        obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
        exact ⟨of_decide_eq_true hp, (outer _ hm).1⟩
      · intro x hx
        have := (List.mem_filter.mp hx).2
        simpa [p] using this
    · have h : Right [] z := ⟨[], .refl _, fun _ _ _ => .nil _⟩
      simpa using right_wrap none h inner
  · have pq : (ys ++ [v]).Perm core := List.perm_append_comm.trans pc
    have order : (o ++ (ys ++ [v]) ++ i ++ folded).Perm xs := by
      have h := (all.append pq).trans split
      have t : ((ys ++ [v]) ++ (i ++ folded)).Perm ((i ++ folded) ++ (ys ++ [v])) :=
        List.perm_append_comm
      simp only [List.append_assoc] at t h ⊢
      exact (t.append_left o).trans h
    refine meet_loops order ?_ (fun x hx => (outer x hx).2)
      (layers_spec (fun x hx => (outer x hx).1) sorted) (right_wrap none
        (right_four size (fun x hx => (both x (pq.mem_iff.mp hx)).2) hz) inner)
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · exact act _ (List.mem_append.mpr (.inl h))
      · exact (both _ (pq.mem_iff.mp h)).1
    · exact act _ (List.mem_append.mpr (.inr h))

end GracefulDiam6.SD62.Ranks
