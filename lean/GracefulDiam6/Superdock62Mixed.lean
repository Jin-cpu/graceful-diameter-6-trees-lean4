import GracefulDiam6.Superdock62Uniform

/-! A mixed-parity terminal word, without any bound on its length or quotas.
    Two positive even stars can precede any even number of odd stars. -/
namespace GracefulDiam6.SD62.Ranks
open List

namespace Reach

private theorem gather_pair (p x : Nat) (mid rest : List Nat) :
    (replicate p x ++ (x :: (mid ++ x :: rest))).Perm
      (replicate (p+2) x ++ (mid ++ rest)) := by
  have e : replicate (p+2) x = replicate p x ++ [x,x] :=
    (replicate_append_replicate (a := x) (n := p) (m := 2)).symm
  rw [e, List.append_assoc]
  exact (List.perm_middle.cons x).append_left _

theorem firstTwoHigh {n x y : Nat} {ps : List Nat}
    (h : Reach n (x+2) y ps) (a b : Nat) :
    Reach n x y (replicate (2*a+2) (n-y) ++
      (replicate (2*b) (x+1) ++ ps)) :=
  ((h.r.low b).r.high a).reorder (gather_pair _ _ _ _)

/-- Transpose the terminal three-host word. -/
theorem threeHigh (n x y a b c : Nat) :
    Reach n x y (replicate (2*a+2) (n-y) ++
      (replicate (2*b+2) (x+1) ++ (replicate (2*c) (n-(y+1)) ++ []))) := by
  have h := (stop (n := n) (x := x+2) (y := y)).r
  have t := ((h.d.high c).u.low b).reorder (gather_pair _ _ _ _)
  have g := t.r.high a
  rw [← List.append_assoc (replicate (2*b+2) _) _ [n-y]] at g
  simpa only [List.append_nil] using g.reorder (gather_pair _ _ _ [])

end Reach

theorem even_charges_high (n k : Nat) (ws : List Nat)
    (he : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    Reach n k k (charges n (2*k) ws) := by
  match ws with
  | [] => exact .stop
  | [a] =>
    have ha := he a (by simp)
    rw [charges, charges, show label n (2*k) = n-k by unfold label; split <;> omega,
      show a = 2*(a/2-1)+2 by omega]
    exact Reach.firstTwoHigh .stop (a/2-1) 0
  | [a,b] =>
    have ha := he a (by simp)
    have hb := he b (by simp)
    rw [charges, charges, charges,
      show label n (2*k) = n-k by unfold label; split <;> omega,
      show label n (2*k+1) = k+1 by unfold label; split <;> omega,
      show a = 2*(a/2-1)+2 by omega, show b = 2*(b/2) by omega]
    exact Reach.firstTwoHigh .stop (a/2-1) (b/2)
  | [a,b,c] =>
    have ha := he a (by simp)
    have hb := he b (by simp)
    have hc := he c (by simp)
    rw [charges, charges, charges, charges,
      show label n (2*k) = n-k by unfold label; split <;> omega,
      show label n (2*k+1) = k+1 by unfold label; split <;> omega,
      show label n (2*k+1+1) = n-(k+1) by unfold label; split <;> omega,
      show a = 2*(a/2-1)+2 by omega, show b = 2*(b/2-1)+2 by omega,
      show c = 2*(c/2) by omega]
    exact Reach.threeHigh n k k (a/2-1) (b/2-1) (c/2)
  | a :: b :: c :: d :: rest =>
    have h := even_charges_high n (k+2) rest (by
      intro v hv
      exact he v (by simp [hv]))
    have ha := he a (by simp)
    have hb := he b (by simp)
    have hc := he c (by simp)
    have hd := he d (by simp)
    rw [charges, charges, charges, charges,
      show label n (2*k) = n-k by unfold label; split <;> omega,
      show label n (2*k+1) = k+1 by unfold label; split <;> omega,
      show label n (2*k+1+1) = n-(k+1) by unfold label; split <;> omega,
      show label n (2*k+1+1+1) = k+2 by unfold label; split <;> omega,
      show 2*k+1+1+1+1 = 2*(k+2) by omega,
      show a = 2*(a/2-1)+2 by omega, show b = 2*(b/2) by omega,
      show c = 2*(c/2) by omega, show d = 2*(d/2-1)+2 by omega]
    exact h.fourHigh (a/2-1) (b/2) (c/2) (d/2-1)

theorem Chain.evens (n k : Nat) (ws : List Nat)
    (he : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) : Chain n k ws := by
  unfold Chain
  by_cases parity : k % 2 = 0
  · have h := even_charges_high n (k/2) ws he
    simpa only [show 2*(k/2) = k by omega, show (k+1)/2 = k/2 by omega] using h
  · have h := even_charges n (k/2) ws he
    simpa only [show 2*(k/2)+1 = k by omega, show (k+1)/2 = k/2+1 by omega] using h

/-- After the two low-host steps, pay odd stars in reversed adjacent pairs. -/
theorem offset_odds_low (n k : Nat) (ws : List Nat)
    (length_even : ws.length % 2 = 0) (odd : ∀ a ∈ ws, a % 2 = 1) :
    Reach n (k+1) (k+2) (charges n (2*k+3) ws) := by
  match ws with
  | [] => exact .stop
  | [a] => simp at length_even
  | a :: b :: tail =>
    have h := offset_odds_low n (k+1) tail (by simp_all; omega) (by simp_all)
    have ha := odd a (by simp)
    have hb := odd b (by simp)
    have t := (h.oddU ha).oddR hb
    have e : label n (2*k+3) = k+2 := by unfold label; split <;> omega
    have f : label n (2*k+3+1) = n-(k+2) := by unfold label; split <;> omega
    rw [charges, charges, e, f, show 2*k+3+1+1 = 2*(k+1)+3 by omega]
    exact t.reorder (List.perm_append_comm_assoc _ _ _)

/-- The transposed version starts after two high-host steps. -/
theorem offset_odds_high (n k : Nat) (ws : List Nat)
    (length_even : ws.length % 2 = 0) (odd : ∀ a ∈ ws, a % 2 = 1) :
    Reach n (k+2) k (charges n (2*k+2) ws) := by
  match ws with
  | [] => exact .stop
  | [a] => simp at length_even
  | a :: b :: tail =>
    have h := offset_odds_high n (k+1) tail (by simp_all; omega) (by simp_all)
    have ha := odd a (by simp)
    have hb := odd b (by simp)
    have t := (h.oddR ha).oddU hb
    have e : label n (2*k+2) = n-(k+1) := by unfold label; split <;> omega
    have f : label n (2*k+2+1) = k+2 := by unfold label; split <;> omega
    rw [charges, charges, e, f, show 2*k+2+1+1 = 2*(k+1)+2 by omega]
    exact t.reorder (List.perm_append_comm_assoc _ _ _)

theorem even_pair_odds_low (n k a b : Nat) (ws : List Nat)
    (ha : 0 < a ∧ a % 2 = 0) (hb : 0 < b ∧ b % 2 = 0)
    (length_even : ws.length % 2 = 0) (odd : ∀ w ∈ ws, w % 2 = 1) :
    Reach n (k+1) k (charges n (2*k+1) (a :: b :: ws)) := by
  have h := (offset_odds_low n k ws length_even odd).firstTwo (a/2-1) (b/2)
  have e : label n (2*k+1) = k+1 := by unfold label; split <;> omega
  have f : label n (2*k+1+1) = n-(k+1) := by unfold label; split <;> omega
  rw [charges, charges, e, f, show 2*k+1+1+1 = 2*k+3 by omega,
    show a = 2*(a/2-1)+2 by omega, show b = 2*(b/2) by omega]
  exact h

theorem even_pair_odds_high (n k a b : Nat) (ws : List Nat)
    (ha : 0 < a ∧ a % 2 = 0) (hb : 0 < b ∧ b % 2 = 0)
    (length_even : ws.length % 2 = 0) (odd : ∀ w ∈ ws, w % 2 = 1) :
    Reach n k k (charges n (2*k) (a :: b :: ws)) := by
  have h := (offset_odds_high n k ws length_even odd).firstTwoHigh (a/2-1) (b/2)
  have e : label n (2*k) = n-k := by unfold label; split <;> omega
  have f : label n (2*k+1) = k+1 := by unfold label; split <;> omega
  rw [charges, charges, e, f, show 2*k+1+1 = 2*k+2 by omega,
    show a = 2*(a/2-1)+2 by omega, show b = 2*(b/2) by omega]
  exact h

theorem Chain.even_pair_odds (n k a b : Nat) (ws : List Nat)
    (ha : 0 < a ∧ a % 2 = 0) (hb : 0 < b ∧ b % 2 = 0)
    (length_even : ws.length % 2 = 0) (odd : ∀ w ∈ ws, w % 2 = 1) :
    Chain n k (a :: b :: ws) := by
  unfold Chain
  by_cases parity : k % 2 = 0
  · have h := even_pair_odds_high n (k/2) a b ws ha hb length_even odd
    simpa only [show 2*(k/2) = k by omega, show (k+1)/2 = k/2 by omega] using h
  · have h := even_pair_odds_low n (k/2) a b ws ha hb length_even odd
    simpa only [show 2*(k/2)+1 = k by omega, show (k+1)/2 = k/2+1 by omega] using h

/-- A zero slot in each of two mixed rows. The strict word is URRUUR,
    or its coordinate transpose when the starting rank is even. -/
theorem Chain.prepend_mixed_pair {n k a b c d : Nat} {ws : List Nat}
    (h : Chain n (k+6) ws) (ha : a % 2 = 1) (hd : d % 2 = 1)
    (hb : 0 < b ∧ b % 2 = 0) (hc : 0 < c ∧ c % 2 = 0) :
    Chain n k ([a,b,0,0,c,d] ++ ws) := by
  unfold Chain at *
  have eb : b = 2*(b/2-1)+2 := by omega
  have ec : c = 2*(c/2-1)+2 := by omega
  have hx : (k+6+1)/2 = (k+1)/2+3 := by omega
  have hy : (k+6)/2 = k/2+3 := by omega
  rw [hx, hy] at h
  simp only [List.cons_append, List.nil_append, charges, List.replicate_zero,
    List.nil_append]
  rw [show k+1+1+1+1+1+1 = k+6 by omega]
  by_cases hk : k % 2 = 0
  · have xy : (k+1)/2 = k/2 := by omega
    rw [xy] at h ⊢
    rw [show label n k = n-k/2 by simp [label, hk],
      show label n (k+1) = k/2+1 by unfold label; split <;> omega,
      show label n (k+1+1+1+1) = n-(k/2+2) by unfold label; split <;> omega,
      show label n (k+1+1+1+1+1) = k/2+3 by unfold label; split <;> omega,
      eb, ec]
    have last := h.oddU hd
    have middle := last.firstTwoHigh (c/2-1) 0
    have first := middle.firstTwo (b/2-1) 0
    simpa only [Nat.mul_zero, List.replicate_zero, List.nil_append] using first.oddR ha
  · rw [show (k+1)/2 = k/2+1 by omega] at h ⊢
    rw [show label n k = k/2+1 by unfold label; split <;> omega,
      show label n (k+1) = n-(k/2+1) by unfold label; split <;> omega,
      show label n (k+1+1+1+1) = k/2+3 by unfold label; split <;> omega,
      show label n (k+1+1+1+1+1) = n-(k/2+3) by unfold label; split <;> omega,
      eb, ec]
    have last := h.oddR hd
    have middle := last.firstTwo (c/2-1) 0
    have first := middle.firstTwoHigh (b/2-1) 0
    simpa only [Nat.mul_zero, List.replicate_zero, List.nil_append, Nat.add_assoc] using first.oddU ha

/-- A final mixed row has no need to return to the balanced staircase. -/
theorem Chain.mixed_single (n k a b : Nat) (ha : a % 2 = 1)
    (hb : 0 < b ∧ b % 2 = 0) : Chain n k [a,b,0] := by
  unfold Chain
  simp only [charges, List.replicate_zero, List.nil_append]
  have eb : b = 2*(b/2-1)+2 := by omega
  by_cases hk : k % 2 = 0
  · rw [show (k+1)/2 = k/2 by omega,
      show label n k = n-k/2 by simp [label, hk],
      show label n (k+1) = k/2+1 by unfold label; split <;> omega, eb]
    have h := Reach.firstTwo (Reach.stop (n := n) (x := k/2+1) (y := k/2+2))
      (b/2-1) 0
    simpa only [Nat.mul_zero, List.replicate_zero, List.nil_append] using h.oddR ha
  · rw [show (k+1)/2 = k/2+1 by omega,
      show label n k = k/2+1 by unfold label; split <;> omega,
      show label n (k+1) = n-(k/2+1) by unfold label; split <;> omega, eb]
    have h := Reach.firstTwoHigh (Reach.stop (n := n) (x := k/2+3) (y := k/2+1))
      (b/2-1) 0
    simpa only [Nat.mul_zero, List.replicate_zero, List.nil_append] using h.oddU ha

private theorem active_parent (x : V T) (y : V T) (hy : y ∈ active x) : y.parent = x := by
  cases x <;> simp [active] at hy
  obtain ⟨i, _, rfl⟩ := hy
  rfl

private theorem terminal_parent (x : V T) (y : V T) (hy : y ∈ terminal x) : y.parent = x := by
  cases x <;> simp [terminal] at hy <;>
    obtain ⟨i, _, rfl⟩ := hy <;> rfl

private theorem third_parent (x : V T) (y : V T) (hy : y ∈ third x) : y.parent = x := by
  cases x <;> simp [third] at hy
  obtain ⟨i, _, rfl⟩ := hy
  rfl

private theorem charges_append (n k : Nat) (us vs : List Nat) :
    charges n k (us ++ vs) = charges n k us ++ charges n (k+us.length) vs := by
  induction us generalizing k with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append, charges, charges, ih, List.length_cons,
      show k+1+us.length = k+(us.length+1) by omega, List.append_assoc]

theorem Run.end_le {α : Type} {r : α → Nat} {k t : Nat} {xs : List α}
    (h : Run r k t xs) : t ≤ k+xs.length := by
  induction h with
  | nil => simp
  | forward _ _ ih => simp only [List.length_cons]; omega
  | back _ _ ih => simp only [List.length_cons]; omega
  | corner _ _ _ ih => simp only [List.length_cons]; omega

/-- A rank walk can precede any prescribed remaining host visits. Reordering
    the corner payments does not change their multiplicities. -/
theorem Run.reach {α : Type} {r : α → Nat} {k t : Nat} {xs : List α}
    (h : Run r k t xs) (n : Nat) {ps : List Nat}
    (last : Reach n ((t+1)/2) (t/2) ps) :
    Reach n ((k+1)/2) (k/2) (xs.map (label n ∘ r) ++ ps) := by
  induction h with
  | nil => exact last
  | @forward k t x xs e h ih =>
    have tail := ih last
    simp only [List.map_cons, List.cons_append, Function.comp_apply, e]
    by_cases hk : k % 2 = 0
    · rw [show (k+1+1)/2 = k/2+1 by omega,
        show (k+1)/2 = k/2 by omega] at tail
      rw [show (k+1)/2 = k/2 by omega,
        show label n k = n-k/2 by simp [label, hk]]
      exact tail.r
    · rw [show (k+1+1)/2 = k/2+1 by omega,
        show (k+1)/2 = k/2+1 by omega] at tail
      rw [show (k+1)/2 = k/2+1 by omega,
        show label n k = k/2+1 by unfold label; split <;> omega]
      exact tail.u
  | @back k t x xs e h ih =>
    have tail := ih last
    simp only [List.map_cons, List.cons_append, Function.comp_apply, e]
    by_cases hk : k % 2 = 0
    · rw [show (k+1)/2 = k/2 by omega] at tail
      rw [show (k+1+1)/2 = k/2+1 by omega,
        show (k+1)/2 = k/2 by omega,
        show label n k = n-k/2 by simp [label, hk]]
      exact tail.l
    · rw [show (k+1)/2 = k/2+1 by omega] at tail
      rw [show (k+1+1)/2 = k/2+1 by omega,
        show (k+1)/2 = k/2+1 by omega,
        show label n k = k/2+1 by unfold label; split <;> omega]
      exact tail.d
  | @corner j t x y xs ex ey h ih =>
    have tail := ih last
    simp only [List.map_cons, List.cons_append, Function.comp_apply, ex, ey]
    by_cases hj : j % 2 = 0
    · rw [show (j+3+1)/2 = j/2+2 by omega,
        show (j+3)/2 = j/2+1 by omega] at tail
      rw [show (j+1+1)/2 = j/2+1 by omega,
        show (j+1)/2 = j/2 by omega,
        show label n j = n-j/2 by simp [label, hj],
        show label n (j+3) = j/2+2 by unfold label; split <;> omega]
      exact tail.u.r.reorder (List.Perm.swap _ _ _)
    · rw [show (j+3+1)/2 = j/2+2 by omega,
        show (j+3)/2 = j/2+2 by omega] at tail
      rw [show (j+1+1)/2 = j/2+1 by omega,
        show (j+1)/2 = j/2+1 by omega,
        show label n j = j/2+1 by unfold label; split <;> omega,
        show label n (j+3) = n-(j/2+2) by unfold label; split <;> omega]
      exact tail.r.u.reorder (List.Perm.swap _ _ _)

/-- A prefix with its actual vertices and parents can be completed by any
    reachable multiset of remaining parent labels. -/
theorem realize_remaining {T : RootedH3Tree} {rs slots rest : List (V T)} {t : Nat}
    (full : (rs ++ slots ++ rest).Perm T.nonRootVertices)
    (hp : ∀ x ∈ rs, x.parent = .center) (hd : rs.length % 2 = 1)
    (hs : ∀ x ∈ slots, x.parent ∈ rs)
    (hr : ∀ x ∈ rest, x.parent ∈ rs ++ slots)
    (walk : ∀ r, Span r 0 rs → Run r 0 t (slots.map H3Vertex.parent))
    (finish : ∀ n r, Span r 0 (rs ++ slots) →
      Reach n ((t+1)/2) (t/2) (rest.map (label n ∘ r ∘ H3Vertex.parent))) : Zero T := by
  have nd := List.nodup_append.mp (full.symm.nodup T.nonRootVertices_nodup)
  have size : T.numEdges = rs.length + (slots.length+rest.length) := by
    simpa only [T.nonRootVertices_length, List.length_append, Nat.add_assoc] using full.length_eq.symm
  apply sound (roots := rs) (vs := slots) nd.1 size hp hd
    (fun r s => walk r (span_append.mp s).1)
  intro r s
  let n := T.numEdges
  let f := fun x : V T => if x = .center then 0 else label n (r x)
  have known : ∀ x ∈ rs ++ slots, f x = label n (r x) := by
    intro x hx
    have hm := full.mem_iff.mp (List.mem_append.mpr (.inl hx))
    exact ite_eq_right ((T.mem_nonRootVertices_iff x).mp hm)
  have external : ∀ x ∈ rest, x.parent ∉ rest :=
    fun x hx he => nd.2.2 _ (hr x hx) _ he rfl
  have eq : rest.map (fun x => f x.parent) = rest.map (label n ∘ r ∘ H3Vertex.parent) :=
    List.map_congr_left (fun x hx => known _ (hr x hx))
  have last := finish n r s
  rw [← eq] at last
  have parity := (walk r (span_append.mp s).1).parity
  rw [List.length_map, Nat.zero_add] at parity
  have bound : t ≤ slots.length := by
    simpa only [List.length_map, Nat.zero_add] using
      (walk r (span_append.mp s).1).end_le
  obtain ⟨g, same, filled⟩ := Reach.fill nd.2.1 external last
    (a := (rs.length+slots.length)/2+1) (c := (rs.length+slots.length-t)/2+1)
    (by omega) (by unfold n; omega)
  have kept : ∀ x ∈ rs ++ slots, g x = label n (r x) := by
    intro x hx
    exact (same x (fun he => nd.2.2 _ hx _ he rfl)).trans (known x hx)
  have center : H3Vertex.center ∉ rest := by
    intro hm
    have he := full.mem_iff.mp (List.mem_append.mpr (.inr hm))
    exact (T.mem_nonRootVertices_iff _).mp he rfl
  refine ⟨g, by rw [same _ center]; simp [f],
    fun x hx => kept x (List.mem_append.mpr (.inl hx)), ?_, filled⟩
  intro x hx
  exact ⟨kept x (List.mem_append.mpr (.inr hx)), kept x.parent (List.mem_append.mpr (.inl (hs x hx)))⟩

/-- All second-level vertices, including the slots that remain leaves. -/
def children (x : V T) := active x ++ terminal x

theorem children_parent (x : V T) (y : V T) (hy : y ∈ children x) : y.parent = x := by
  rcases List.mem_append.mp hy with h | h
  · exact active_parent x y h
  · exact terminal_parent x y h

theorem children_third (x : V T) :
    (children x).flatMap third = (active x).flatMap third := by
  have ht : (terminal x).flatMap third = [] := by
    cases x <;> simp [terminal, third, List.flatMap_map]
  simp [children, List.flatMap_append, ht]

theorem children_group (xs : List (V T)) :
    (xs ++ xs.flatMap children ++ (xs.flatMap children).flatMap third).Perm
      (xs.flatMap row) := by
  have eq : (xs.flatMap children).flatMap third = (xs.flatMap active).flatMap third := by
    rw [List.flatMap_assoc, List.flatMap_assoc]
    have e : (fun x : V T => (children x).flatMap third) =
        (fun x : V T => (active x).flatMap third) := funext children_third
    exact congrArg (fun f => xs.flatMap f) e
  rw [eq]
  unfold children
  have pc := distribute (@active T) terminal xs
  have p := ((pc.symm.append_right ((xs.flatMap active).flatMap third)).append_left xs).trans
    (by simpa only [List.append_assoc] using group xs)
  simpa only [children, List.append_assoc] using p

/-- Assign all second-level slots before filling third-level leaves. Zero
    quotas are permitted and retain their actual second-level vertices. -/
theorem realize_children {T : RootedH3Tree} {rs slots : List (V T)}
    (hc : T.centerLeaves = 0) (pr : rs.Perm (roots T))
    (ps : slots.Perm (rs.flatMap children)) (hd : rs.length % 2 = 1)
    (walk : ∀ r, Span r 0 rs → Run r 0 rs.length (slots.map H3Vertex.parent))
    (bill : ∀ n, Chain n rs.length (slots.map fun x => (third x).length)) : Zero T := by
  let leaves := slots.flatMap third
  have full : (rs ++ slots ++ leaves).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    have p : (rs ++ slots ++ leaves).Perm
        (rs ++ rs.flatMap children ++ (rs.flatMap children).flatMap third) := by
      simpa only [leaves, List.append_assoc] using
        ((ps.append (ps.flatMap_right third)).append_left rs)
    exact p.trans ((children_group rs).trans (pr.flatMap_right row))
  have nd := List.nodup_append.mp (full.symm.nodup T.nonRootVertices_nodup)
  have size : T.numEdges = rs.length + (slots.length+leaves.length) := by
    simpa only [T.nonRootVertices_length, List.length_append, Nat.add_assoc] using full.length_eq.symm
  apply sound (roots := rs) (vs := slots) nd.1 size
    (fun x hx => roots_parent x (pr.mem_iff.mp hx)) hd
    (fun r s => walk r (span_append.mp s).1)
  intro r s
  have sr := (span_append.mp s).1
  have ss := (span_append.mp s).2
  rw [Nat.zero_add] at ss
  let n := T.numEdges
  let f := fun x : V T => if x = .center then 0 else label n (r x)
  have known : ∀ x ∈ rs ++ slots, f x = label n (r x) := by
    intro x hx
    have hm := full.mem_iff.mp (List.mem_append.mpr (.inl hx))
    exact ite_eq_right ((T.mem_nonRootVertices_iff x).mp hm)
  have parent : ∀ x ∈ leaves, x.parent ∈ rs ++ slots := by
    intro x hx
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp hx
    rw [third_parent v x he]
    exact List.mem_append.mpr (.inr hv)
  have external : ∀ x ∈ leaves, x.parent ∉ leaves :=
    fun x hx he => nd.2.2 _ (parent x hx) _ he rfl
  have eq : leaves.map (fun x => f x.parent) =
      charges n rs.length (slots.map fun x => (third x).length) := by
    calc
      _ = (leaves.map H3Vertex.parent).map (label n ∘ r) := by
        rw [List.map_map]
        exact List.map_congr_left (fun x hx => known _ (parent x hx))
      _ = _ := by
        unfold leaves
        rw [parents third_parent, charges_eq ss n (fun x => (third x).length)]
  have last := bill n
  unfold Chain at last
  rw [← eq] at last
  have parity := (walk r sr).parity
  rw [List.length_map, Nat.zero_add] at parity
  obtain ⟨g, same, filled⟩ := Reach.fill nd.2.1 external last
    (a := (rs.length+slots.length)/2+1) (c := slots.length/2+1)
    (by omega) (by unfold n; omega)
  have kept : ∀ x ∈ rs ++ slots, g x = label n (r x) := by
    intro x hx
    exact (same x (fun he => nd.2.2 _ hx _ he rfl)).trans (known x hx)
  have center : H3Vertex.center ∉ leaves := by
    intro hm
    have he := full.mem_iff.mp (List.mem_append.mpr (.inr hm))
    exact (T.mem_nonRootVertices_iff _).mp he rfl
  refine ⟨g, by rw [same _ center]; simp [f],
    fun x hx => kept x (List.mem_append.mpr (.inl hx)), ?_, ?_⟩
  · intro x hx
    refine ⟨kept x (List.mem_append.mpr (.inr hx)), kept x.parent ?_⟩
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp (ps.mem_iff.mp hx)
    rw [children_parent v x he]
    exact List.mem_append.mpr (.inl hv)
  · simpa only [Nat.add_sub_cancel_left] using filled

/-- Realize a specified order of active stars. Terminal slots of the first
    group vanish, and the later roots have odd terminal quotas. -/
theorem realize_ordered {T : RootedH3Tree} {early late stars : List (V T)}
    (hc : T.centerLeaves = 0)
    (pr : (early ++ late).Perm (roots T))
    (ps : stars.Perm ((early ++ late).flatMap active))
    (hd : (early ++ late).length % 2 = 1)
    (hz : ∀ x ∈ early, (terminal x).length = 0)
    (hl : ∀ x ∈ late, (terminal x).length % 2 = 1)
    (walk : ∀ r, Span r 0 (early ++ late) →
      Run r 0 early.length (stars.map H3Vertex.parent))
    (bill : ∀ n, Chain n (early ++ late).length (stars.map fun x => (third x).length)) :
    Zero T := by
  let rs := early ++ late
  let leaves := late.flatMap terminal ++ stars.flatMap third
  have none : early.flatMap terminal = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp hy
    have e := List.eq_nil_of_length_eq_zero (hz x hx)
    rw [e] at he
    simp at he
  have full : (rs ++ stars ++ leaves).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    have ep : late.flatMap terminal = rs.flatMap terminal := by
      simp [rs, List.flatMap_append, none]
    unfold leaves
    rw [ep]
    simpa only [List.append_assoc] using
      ((ps.append ((List.Perm.refl _).append (ps.flatMap_right third))).append_left rs).trans
        ((group rs).trans (pr.flatMap_right row))
  have nd := List.nodup_append.mp (full.symm.nodup T.nonRootVertices_nodup)
  have size : T.numEdges = rs.length + (stars.length + leaves.length) := by
    simpa only [T.nonRootVertices_length, List.length_append, Nat.add_assoc] using full.length_eq.symm
  apply sound (roots := rs) (vs := stars) nd.1 size
    (fun x hx => roots_parent x (pr.mem_iff.mp hx)) hd
    (fun r s => walk r (span_append.mp s).1)
  intro r s
  have sr := (span_append.mp s).1
  have ss := (span_append.mp s).2
  have sl := (span_append.mp sr).2
  rw [Nat.zero_add] at ss sl
  let n := T.numEdges
  let f := fun x : V T => if x = .center then 0 else label n (r x)
  have known : ∀ x ∈ rs ++ stars, f x = label n (r x) := by
    intro x hx
    have h := full.mem_iff.mp (List.mem_append.mpr (.inl hx))
    exact ite_eq_right ((T.mem_nonRootVertices_iff x).mp h)
  have parent : ∀ x ∈ leaves, x.parent ∈ rs ++ stars := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp h
      rw [terminal_parent v x he]
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hv)))
    · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp h
      rw [third_parent v x he]
      exact List.mem_append.mpr (.inr hv)
  have external : ∀ x ∈ leaves, x.parent ∉ leaves :=
    fun x hx he => nd.2.2 _ (parent x hx) _ he rfl
  have last : Chain n early.length
      (late.map (fun x => (terminal x).length) ++ stars.map (fun x => (third x).length)) := by
    apply Chain.prepend_odds
    · simpa [rs] using bill n
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact hl x hx
  have eq : leaves.map (fun x => f x.parent) =
      charges n early.length
        (late.map (fun x => (terminal x).length) ++ stars.map (fun x => (third x).length)) := by
    calc
      _ = (leaves.map H3Vertex.parent).map (label n ∘ r) := by
        rw [List.map_map]
        exact List.map_congr_left (fun x hx => known _ (parent x hx))
      _ = _ := by
        unfold leaves
        rw [List.map_append, parents terminal_parent, parents third_parent, List.map_append,
          charges_eq sl n (fun x => (terminal x).length),
          charges_eq ss n (fun x => (third x).length), charges_append, List.length_map]
        simp [rs]
  unfold Chain at last
  rw [← eq] at last
  have parity := (walk r sr).parity
  rw [List.length_map, Nat.zero_add] at parity
  have odd_roots : rs.length % 2 = 1 := hd
  have early_le : early.length ≤ rs.length := by simp [rs]
  obtain ⟨g, same, filled⟩ := Reach.fill nd.2.1 external last
    (a := (rs.length+stars.length)/2+1)
    (c := (rs.length+stars.length-early.length)/2+1)
    (by omega) (by unfold n; omega)
  have kept : ∀ x ∈ rs ++ stars, g x = label n (r x) := by
    intro x hx
    exact (same x (fun he => nd.2.2 _ hx _ he rfl)).trans (known x hx)
  have center : H3Vertex.center ∉ leaves := by
    intro h
    have h' := full.mem_iff.mp (List.mem_append.mpr (.inr h))
    exact (T.mem_nonRootVertices_iff _).mp h' rfl
  refine ⟨g, by rw [same _ center]; simp [f],
    fun x hx => kept x (List.mem_append.mpr (.inl hx)), ?_, filled⟩
  intro x hx
  refine ⟨kept x (List.mem_append.mpr (.inr hx)), kept x.parent ?_⟩
  obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp (ps.mem_iff.mp hx)
  rw [active_parent v x he]
  exact List.mem_append.mpr (.inl hv)

private theorem active_length_even {T : RootedH3Tree} (xs : List (V T))
    (he : ∀ x ∈ xs, (active x).length % 2 = 0) :
    (xs.flatMap active).length % 2 = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := he x (by simp)
    have t := ih (by intro y hy; exact he y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append]
    omega

/-- A layered return may choose any order of children with the prescribed
    parents. A leaf-walk proof valid under all such permutations suffices. -/
theorem realize_layers {T : RootedH3Tree} {early late : List (V T)}
    (hc : T.centerLeaves = 0)
    (pr : (early ++ late).Perm (roots T))
    (hd : (early ++ late).length % 2 = 1)
    (ha : ∀ x ∈ early, (active x).length % 2 = 1)
    (hz : ∀ x ∈ early, (terminal x).length = 0)
    (hl : ∀ x ∈ late, (active x).length % 2 = 0 ∧
      (terminal x).length % 2 = 1)
    (ordered : late.Pairwise (fun x y => (active y).length ≤ (active x).length))
    (bill : ∀ n ys, ys.Perm (late.flatMap active) →
      Chain n (early ++ late).length
        (((early.flatMap active) ++ ys).map fun x => (third x).length)) :
    Zero T := by
  obtain ⟨word, pw, run⟩ := layers_spec (fun x hx => (hl x hx).1) ordered
  have pp : word.Perm ((late.flatMap active).map H3Vertex.parent) := by
    rw [parents active_parent]
    exact pw
  obtain ⟨ys, py, ey⟩ := route pp
  apply realize_ordered (early := early) (late := late)
    (stars := early.flatMap active ++ ys) hc pr
  · simpa only [List.flatMap_append] using (List.Perm.refl (early.flatMap active)).append py
  · exact hd
  · exact hz
  · exact fun x hx => (hl x hx).2
  · intro r sr
    rw [List.map_append, parents active_parent, ey]
    obtain ⟨se, sl⟩ := span_append.mp sr
    rw [Nat.zero_add] at sl
    have first := sweep se ha
    rw [Nat.zero_add] at first
    exact first.join (run r early.length sl)
  · exact fun n => bill n ys py

/-- An odd prefix and an arbitrary positive even suffix can be followed by
    any number of positive even stars deposited by the later rows. -/
theorem even_layers_zero {T : RootedH3Tree} {early late : List (V T)}
    {qs es : List Nat}
    (hc : T.centerLeaves = 0)
    (pr : (early ++ late).Perm (roots T))
    (hd : (early ++ late).length % 2 = 1)
    (ha : ∀ x ∈ early, (active x).length % 2 = 1)
    (hz : ∀ x ∈ early, (terminal x).length = 0)
    (hl : ∀ x ∈ late, (active x).length % 2 = 0 ∧
      (terminal x).length % 2 = 1)
    (ordered : late.Pairwise (fun x y => (active y).length ≤ (active x).length))
    (head : (early.flatMap active).map (fun x => (third x).length) = qs ++ es)
    (odd_head : ∀ v ∈ qs, v % 2 = 1)
    (even_head : ∀ v ∈ es, 0 < v ∧ v % 2 = 0)
    (even_late : ∀ x ∈ late.flatMap active,
      0 < (third x).length ∧ (third x).length % 2 = 0) : Zero T := by
  apply realize_layers hc pr hd ha hz hl ordered
  intro n ys py
  rw [List.map_append, head, List.append_assoc]
  apply Chain.prepend_odds qs
  · apply Chain.evens
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact even_head v h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact even_late x (py.mem_iff.mp hx)
  · exact odd_head

/-- Complete odd rows end in two positive even stars. All earlier stars and
    all stars of the later even-active rows are odd. Later rows have odd
    terminal quotas, including shallow rows. There is no size bound. -/
theorem mixed_layers_zero {T : RootedH3Tree} {early late : List (V T)}
    {qs : List Nat} {a b : Nat}
    (hc : T.centerLeaves = 0)
    (pr : (early ++ late).Perm (roots T))
    (hd : (early ++ late).length % 2 = 1)
    (ha : ∀ x ∈ early, (active x).length % 2 = 1)
    (hz : ∀ x ∈ early, (terminal x).length = 0)
    (hl : ∀ x ∈ late, (active x).length % 2 = 0 ∧
      (terminal x).length % 2 = 1)
    (ordered : late.Pairwise (fun x y => (active y).length ≤ (active x).length))
    (head : (early.flatMap active).map (fun x => (third x).length) = qs ++ [a,b])
    (odd_head : ∀ v ∈ qs, v % 2 = 1)
    (even_a : 0 < a ∧ a % 2 = 0) (even_b : 0 < b ∧ b % 2 = 0)
    (odd_late : ∀ x ∈ late.flatMap active, (third x).length % 2 = 1) :
    Zero T := by
  obtain ⟨word, pw, run⟩ := layers_spec (fun x hx => (hl x hx).1) ordered
  have pp : word.Perm ((late.flatMap active).map H3Vertex.parent) := by
    rw [parents active_parent]
    exact pw
  obtain ⟨ys, py, ey⟩ := route pp
  have even_length := active_length_even late (fun x hx => (hl x hx).1)
  have length_ys : ys.length % 2 = 0 := py.length_eq ▸ even_length
  have odd_ys : ∀ v ∈ ys.map (fun x => (third x).length), v % 2 = 1 := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact odd_late x (py.mem_iff.mp hx)
  apply realize_ordered (early := early) (late := late)
    (stars := early.flatMap active ++ ys) hc pr
  · simpa only [List.flatMap_append] using (List.Perm.refl (early.flatMap active)).append py
  · exact hd
  · exact hz
  · exact fun x hx => (hl x hx).2
  · intro r sr
    rw [List.map_append, parents active_parent, ey]
    obtain ⟨se, sl⟩ := span_append.mp sr
    rw [Nat.zero_add] at sl
    have first := sweep se ha
    rw [Nat.zero_add] at first
    exact first.join (run r early.length sl)
  · intro n
    rw [List.map_append, head, List.append_assoc]
    apply Chain.prepend_odds qs
    · simpa only [List.cons_append, List.nil_append] using
        Chain.even_pair_odds n ((early ++ late).length+qs.length) a b
          (ys.map fun x => (third x).length) even_a even_b
          (by simpa only [List.length_map] using length_ys) odd_ys
    · exact odd_head

/-- Extra direct leaves preserve this mixed-parity construction. -/
theorem mixed_layers_add_leaves {T : RootedH3Tree} {early late : List (V T)}
    {qs : List Nat} {a b : Nat}
    (hc : T.centerLeaves = 0)
    (pr : (early ++ late).Perm (roots T))
    (hd : (early ++ late).length % 2 = 1)
    (ha : ∀ x ∈ early, (active x).length % 2 = 1)
    (hz : ∀ x ∈ early, (terminal x).length = 0)
    (hl : ∀ x ∈ late, (active x).length % 2 = 0 ∧
      (terminal x).length % 2 = 1)
    (ordered : late.Pairwise (fun x y => (active y).length ≤ (active x).length))
    (head : (early.flatMap active).map (fun x => (third x).length) = qs ++ [a,b])
    (odd_head : ∀ v ∈ qs, v % 2 = 1)
    (even_a : 0 < a ∧ a % 2 = 0) (even_b : 0 < b ∧ b % 2 = 0)
    (odd_late : ∀ x ∈ late.flatMap active, (third x).length % 2 = 1) (r : Nat) :
    Zero (KCutClosure.addCenterLeaves T r) :=
  add_leaves T r (mixed_layers_zero hc pr hd ha hz hl ordered head odd_head even_a even_b odd_late)

end GracefulDiam6.SD62.Ranks

namespace GracefulDiam6.SD62
open Ranks

/-- Structural data for the proved mixed-star family. These conditions mention
    row lengths, star parities and a row order, with no labeling certificate. -/
def MixedLayers (T : RootedH3Tree) : Prop :=
  ∃ early late : List (V T), ∃ qs : List Nat, ∃ a b : Nat,
    (early ++ late).Perm (roots T) ∧
    (early ++ late).length % 2 = 1 ∧
    (∀ x ∈ early, (active x).length % 2 = 1) ∧
    (∀ x ∈ early, (terminal x).length = 0) ∧
    (∀ x ∈ late, (active x).length % 2 = 0 ∧ (terminal x).length % 2 = 1) ∧
    late.Pairwise (fun x y => (active y).length ≤ (active x).length) ∧
    (early.flatMap active).map (fun x => (third x).length) = qs ++ [a,b] ∧
    (∀ v ∈ qs, v % 2 = 1) ∧
    (0 < a ∧ a % 2 = 0) ∧ (0 < b ∧ b % 2 = 0) ∧
    (∀ x ∈ late.flatMap active, (third x).length % 2 = 1)

theorem MixedLayers.zero {T : RootedH3Tree} (p : MixedLayers T)
    (hc : T.centerLeaves = 0) : Zero T := by
  obtain ⟨early, late, qs, a, b, pr, hd, ha, hz, hl, ordered,
    head, odd_head, even_a, even_b, odd_late⟩ := p
  exact mixed_layers_zero hc pr hd ha hz hl ordered head odd_head even_a even_b odd_late

/-- The even-suffix version of the structural row data. -/
def EvenLayers (T : RootedH3Tree) : Prop :=
  ∃ early late : List (V T), ∃ qs es : List Nat,
    (early ++ late).Perm (roots T) ∧
    (early ++ late).length % 2 = 1 ∧
    (∀ x ∈ early, (active x).length % 2 = 1) ∧
    (∀ x ∈ early, (terminal x).length = 0) ∧
    (∀ x ∈ late, (active x).length % 2 = 0 ∧ (terminal x).length % 2 = 1) ∧
    late.Pairwise (fun x y => (active y).length ≤ (active x).length) ∧
    (early.flatMap active).map (fun x => (third x).length) = qs ++ es ∧
    (∀ v ∈ qs, v % 2 = 1) ∧
    (∀ v ∈ es, 0 < v ∧ v % 2 = 0) ∧
    (∀ x ∈ late.flatMap active, 0 < (third x).length ∧ (third x).length % 2 = 0)

theorem EvenLayers.zero {T : RootedH3Tree} (p : EvenLayers T)
    (hc : T.centerLeaves = 0) : Zero T := by
  obtain ⟨early, late, qs, es, pr, hd, ha, hz, hl, ordered,
    head, odd_head, even_head, even_late⟩ := p
  exact even_layers_zero hc pr hd ha hz hl ordered head odd_head even_head even_late

/-- Restore the original center leaves after applying the mixed-star theorem. -/
theorem mixed_layers (T : Diam6Tree)
    (p : MixedLayers {T.toRootedH3Tree with centerLeaves := 0}) : Result T := by
  let S : RootedH3Tree := {T.toRootedH3Tree with centerLeaves := 0}
  have h : Zero S := p.zero rfl
  have eq : KCutClosure.addCenterLeaves S T.centerLeaves = T.toRootedH3Tree := by
    simp [S, KCutClosure.addCenterLeaves]
  exact ⟨T.hasDiameter6, eq ▸ add_leaves S T.centerLeaves h⟩

theorem even_layers (T : Diam6Tree)
    (p : EvenLayers {T.toRootedH3Tree with centerLeaves := 0}) : Result T := by
  let S : RootedH3Tree := {T.toRootedH3Tree with centerLeaves := 0}
  have h : Zero S := p.zero rfl
  have eq : KCutClosure.addCenterLeaves S T.centerLeaves = T.toRootedH3Tree := by
    simp [S, KCutClosure.addCenterLeaves]
  exact ⟨T.hasDiameter6, eq ▸ add_leaves S T.centerLeaves h⟩

end GracefulDiam6.SD62
