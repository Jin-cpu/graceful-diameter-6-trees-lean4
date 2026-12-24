import GracefulDiam6.Superdock62Travel

/-! The final positive stars. Pairs pay surplus without moving either coordinate. -/
namespace GracefulDiam6.SD62.Ranks
open List

namespace Reach
variable {n x y : Nat} {ps qs : List Nat}

theorem stop : Reach n x y [] := ⟨[], .nil, .stop⟩

theorem reorder (h : Reach n x y ps) (p : ps.Perm qs) : Reach n x y qs := by
  obtain ⟨w, pw, step⟩ := h
  exact ⟨w, pw.trans p, step⟩

theorem u (h : Reach n x (y+1) ps) : Reach n x y (x :: ps) := by
  obtain ⟨w, pw, step⟩ := h
  exact ⟨_, pw.cons x, .up step⟩

theorem d (h : Reach n x y ps) : Reach n x (y+1) (x :: ps) := by
  obtain ⟨w, pw, step⟩ := h
  exact ⟨_, pw.cons x, .down step⟩

theorem r (h : Reach n (x+1) y ps) : Reach n x y ((n-y) :: ps) := by
  obtain ⟨w, pw, step⟩ := h
  exact ⟨_, pw.cons _, .right step⟩

theorem l (h : Reach n x y ps) : Reach n (x+1) y ((n-y) :: ps) := by
  obtain ⟨w, pw, step⟩ := h
  exact ⟨_, pw.cons _, .left step⟩

theorem low (h : Reach n x y ps) (p : Nat) :
    Reach n x y (replicate (2*p) x ++ ps) := by
  induction p with
  | zero => exact h
  | succ p ih => rw [show 2*(p+1) = (2*p+1)+1 by omega]; exact ih.d.u

theorem high (h : Reach n x y ps) (p : Nat) :
    Reach n x y (replicate (2*p) (n-y) ++ ps) := by
  induction p with
  | zero => exact h
  | succ p ih => rw [show 2*(p+1) = (2*p+1)+1 by omega]; exact ih.l.r

private theorem gather (p x : Nat) (mid rest : List Nat) :
    (replicate p x ++ (x :: (mid ++ x :: rest))).Perm
      (replicate (p+2) x ++ (mid ++ rest)) := by
  have e : replicate (p+2) x = replicate p x ++ [x,x] :=
    (replicate_append_replicate (a := x) (n := p) (m := 2)).symm
  rw [e, List.append_assoc]
  exact (List.perm_middle.cons x).append_left _

/-- Two U steps with every second-slot pair paid at the intermediate line. -/
theorem firstTwo (h : Reach n x (y+2) ps) (a b : Nat) :
    Reach n x y (replicate (2*a+2) x ++ (replicate (2*b) (n-(y+1)) ++ ps)) :=
  ((h.u.high b).u.low a).reorder (gather _ _ _ _)

/-- Strict four-star block UURR, with the same two intermediate lines available. -/
theorem four (h : Reach n (x+2) (y+2) ps) (a b c d : Nat) :
    Reach n x y (replicate (2*a+2) x ++ (replicate (2*b) (n-(y+1)) ++
      (replicate (2*c) (x+1) ++ (replicate (2*d+2) (n-(y+2)) ++ ps)))) := by
  have t := ((h.r.low c).r.high d).reorder (gather _ _ _ _)
  exact (t.reorder (List.perm_append_comm_assoc _ _ _)).firstTwo a b

/-- Terminal URUDLU, with no use of a fourth host. -/
theorem three (n x y a b c : Nat) :
    Reach n x y (replicate (2*a+2) x ++ (replicate (2*b+2) (n-(y+1)) ++
      (replicate (2*c) (x+1) ++ []))) := by
  have h := (stop (n := n) (x := x) (y := y+2)).u
  have t := ((h.l.low c).r.high b).reorder (gather _ _ _ _)
  have g := t.u.low a
  rw [← List.append_assoc (replicate (2*b+2) _) _ [x]] at g
  simpa only [List.append_nil] using g.reorder (gather _ _ _ [])

theorem oddU (h : Reach n x (y+1) ps) {a : Nat} (odd : a % 2 = 1) :
    Reach n x y (replicate a x ++ ps) := by
  have hh := h.u.low (a/2)
  rw [show a = 2*(a/2)+1 by omega]
  have e := (replicate_append_replicate (a := x) (n := 2*(a/2)) (m := 1)).symm
  rw [e, List.append_assoc]
  exact hh

theorem oddR (h : Reach n (x+1) y ps) {a : Nat} (odd : a % 2 = 1) :
    Reach n x y (replicate a (n-y) ++ ps) := by
  have hh := h.r.high (a/2)
  rw [show a = 2*(a/2)+1 by omega]
  have e := (replicate_append_replicate (a := n-y) (n := 2*(a/2)) (m := 1)).symm
  rw [e, List.append_assoc]
  exact hh

/-- The transposed four-star block starts at an even rank. -/
theorem fourHigh (h : Reach n (x+2) (y+2) ps) (a b c d : Nat) :
    Reach n x y (replicate (2*a+2) (n-y) ++ (replicate (2*b) (x+1) ++
      (replicate (2*c) (n-(y+1)) ++ (replicate (2*d+2) (x+2) ++ ps)))) := by
  have t := (h.firstTwo d c).reorder (List.perm_append_comm_assoc _ _ _)
  exact ((t.r.low b).r.high a).reorder (gather _ _ _ _)

end Reach

def charges (n k : Nat) : List Nat → List Nat
  | [] => []
  | a :: ws => replicate a (label n k) ++ charges n (k+1) ws

theorem charges_eq {α : Type} {r : α → Nat} {k : Nat} {xs : List α}
    (s : Span r k xs) (n : Nat) (w : α → Nat) :
    (pay xs w).map (label n ∘ r) = charges n k (xs.map w) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [Span] at s
    have e : pay (x::xs) w = replicate (w x) x ++ pay xs w := List.flatMap_cons
    rw [e, List.map_append, List.map_replicate, Function.comp_apply, s.1,
      ih s.2, List.map_cons, charges]

private theorem labels (n k : Nat) :
    label n (2*k+1) = k+1 ∧ label n (2*k+1+1) = n-(k+1) ∧
    label n (2*k+1+1+1) = k+1+1 ∧ label n (2*k+1+1+1+1) = n-(k+2) := by
  unfold label
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega

theorem odd_charges (n k : Nat) (ws : List Nat) (h : ∀ a ∈ ws, a % 2 = 1) :
    Reach n (k+1) k (charges n (2*k+1) ws) := by
  obtain ⟨e, f, _, _⟩ := labels n k
  match ws with
  | [] => exact .stop
  | [a] =>
    rw [charges, charges, e]
    exact Reach.oddU .stop (h a (by simp))
  | a :: b :: tail =>
    rw [charges, charges, e, f, show 2*k+1+1+1 = 2*(k+1)+1 by omega]
    exact ((odd_charges n (k+1) tail (by simp_all)).oddR (h b (by simp))).oddU (h a (by simp))

private theorem parts {x : Nat} (h : 0 < x ∧ x % 2 = 0) :
    ∃ b, x = 2*b+2 := ⟨x/2-1, by omega⟩

theorem even_charges (n k : Nat) (ws : List Nat)
    (h : ∀ a ∈ ws, 0 < a ∧ a % 2 = 0) :
    Reach n (k+1) k (charges n (2*k+1) ws) := by
  obtain ⟨e, f, g, j⟩ := labels n k
  match ws with
  | [] => exact .stop
  | [a] =>
    obtain ⟨p, rfl⟩ := parts (h a (by simp))
    rw [charges, charges, e]
    exact Reach.firstTwo .stop p 0
  | [a,b] =>
    obtain ⟨p, rfl⟩ := parts (h a (by simp))
    have hb := h b (by simp)
    rw [charges, charges, charges, e, f, show b = 2*(b/2) by omega]
    exact Reach.firstTwo .stop p (b/2)
  | [a,b,c] =>
    obtain ⟨p, rfl⟩ := parts (h a (by simp))
    obtain ⟨q, rfl⟩ := parts (h b (by simp))
    have hc := h c (by simp)
    rw [charges, charges, charges, charges, e, f, g, show c = 2*(c/2) by omega]
    exact Reach.three n (k+1) k p q (c/2)
  | a :: b :: c :: d :: tail =>
    have rest := even_charges n (k+2) tail (by simp_all)
    obtain ⟨p, rfl⟩ := parts (h a (by simp))
    obtain ⟨q, rfl⟩ := parts (h d (by simp))
    have hb := h b (by simp)
    have hc := h c (by simp)
    rw [charges, charges, charges, charges, e, f, g, j,
      show 2*k+1+1+1+1+1 = 2*(k+2)+1 by omega,
      show b = 2*(b/2) by omega, show c = 2*(c/2) by omega]
    exact rest.four p (b/2) (c/2) q

/-- The next rank k specifies the current corner of the two-dimensional walk. -/
def Chain (n k : Nat) (ws : List Nat) :=
  Reach n ((k+1)/2) (k/2) (charges n k ws)

theorem Chain.prepend_odd {n k a : Nat} {ws : List Nat} (h : Chain n (k+1) ws)
    (ha : a % 2 = 1) : Chain n k (a :: ws) := by
  unfold Chain at *
  rw [charges]
  by_cases hk : k % 2 = 0
  · rw [show (k+1+1)/2 = (k+1)/2+1 by omega, show (k+1)/2 = k/2 by omega] at h
    rw [show (k+1)/2 = k/2 by omega, show label n k = n-k/2 by simp [label, hk]]
    exact h.oddR ha
  · rw [show (k+1+1)/2 = (k+1)/2 by omega] at h
    rw [show label n k = (k+1)/2 by unfold label; split <;> omega]
    apply Reach.oddU _ ha
    rwa [show k/2+1 = (k+1)/2 by omega]

theorem Chain.prepend_odds {n k : Nat} {ws : List Nat} (qs : List Nat)
    (h : Chain n (k+qs.length) ws) (odd : ∀ a ∈ qs, a % 2 = 1) :
    Chain n k (qs ++ ws) := by
  induction qs generalizing k with
  | nil => exact h
  | cons a qs ih =>
    rw [length_cons, show k+(qs.length+1) = k+1+qs.length by omega] at h
    exact (ih h (by simp_all)).prepend_odd (odd a (by simp))

theorem Chain.prepend_four {n k : Nat} {ws qs : List Nat} (h : Chain n (k+4) ws)
    (len : qs.length = 4) (even : ∀ a ∈ qs, 0 < a ∧ a % 2 = 0) :
    Chain n k (qs ++ ws) := by
  match qs with
  | [a,b,c,d] =>
    obtain ⟨p, rfl⟩ := parts (even a (by simp))
    obtain ⟨q, rfl⟩ := parts (even d (by simp))
    have hb := even b (by simp)
    have hc := even c (by simp)
    unfold Chain at *
    simp only [cons_append, nil_append, charges]
    rw [show (k+4+1)/2 = (k+1)/2+2 by omega, show (k+4)/2 = k/2+2 by omega] at h
    rw [show b = 2*(b/2) by omega, show c = 2*(c/2) by omega]
    by_cases hk : k % 2 = 0
    · rw [show label n k = n-k/2 by simp [label, hk],
          show label n (k+1) = (k+1)/2+1 by unfold label; split <;> omega,
          show label n (k+1+1) = n-(k/2+1) by unfold label; split <;> omega,
          show label n (k+1+1+1) = (k+1)/2+2 by unfold label; split <;> omega]
      exact h.fourHigh p (b/2) (c/2) q
    · rw [show label n k = (k+1)/2 by unfold label; split <;> omega,
          show label n (k+1) = n-(k/2+1) by unfold label; split <;> omega,
          show label n (k+1+1) = (k+1)/2+1 by unfold label; split <;> omega,
          show label n (k+1+1+1) = n-(k/2+2) by unfold label; split <;> omega]
      exact h.four p (b/2) (c/2) q
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

end GracefulDiam6.SD62.Ranks
