import GracefulDiam6.Superdock62Mixed

/-! Two possible corners for the next rank. Equal-parity pairs preserve
    the rank convention even when the next row starts off the diagonal. -/
namespace GracefulDiam6.SD62.Ranks
open List

/-- At a positive rank, the displaced corner exchanges which of the next
    two hosts can be charged first. No condition is imposed at the end. -/
def Phase (n k : Nat) (off : Bool) (ws : List Nat) : Prop :=
  if off then
    Reach n (if k % 2 = 0 then k / 2 + 1 else k / 2)
      (if k % 2 = 0 then k / 2 - 1 else k / 2 + 1) (charges n k ws)
  else Chain n k ws

namespace Phase
variable {n k a b : Nat} {off : Bool} {ws : List Nat}

private theorem split_rank (hk : 0 < k) :
    (∃ t, k = 2*t+1) ∨ (∃ t, k = 2*t+2) := by
  by_cases h : k % 2 = 0
  · exact .inr ⟨k/2-1, by omega⟩
  · exact .inl ⟨k/2, by omega⟩

private theorem low_corner (t : Nat) :
    Phase n (2*t+1) off ws ↔
      Reach n (if off then t else t+1) (if off then t+1 else t)
        (charges n (2*t+1) ws) := by
  cases off <;> simp [Phase, Chain, show (2*t+1)%2 = 1 by omega,
    show (2*t+1)/2 = t by omega, show (2*t+1+1)/2 = t+1 by omega]

private theorem high_corner (t : Nat) :
    Phase n (2*t+2) off ws ↔
      Reach n (if off then t+2 else t+1) (if off then t else t+1)
        (charges n (2*t+2) ws) := by
  cases off <;> simp [Phase, Chain, show (2*t+2)%2 = 0 by omega,
    show (2*t+2)/2 = t+1 by omega, show (2*t+2+1)/2 = t+1 by omega]

private theorem low_label (n t : Nat) : label n (2*t+1) = t+1 := by
  unfold label
  split <;> omega

private theorem high_label (n t : Nat) : label n (2*t+2) = n-(t+1) := by
  unfold label
  split <;> omega

theorem stop (n k : Nat) (off : Bool) : Phase n k off [] := by
  cases off <;> exact Reach.stop

/-- Two odd hosts keep the corner. In the displaced state pay the second first. -/
theorem odd_pair (hk : 0 < k) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : Phase n (k+2) off ws) : Phase n k off (a :: b :: ws) := by
  rcases split_rank hk with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show 2*t+1+2 = 2*(t+1)+1 by omega, low_corner,
      ← show 2*t+1+2 = 2*(t+1)+1 by omega] at h
    rw [low_corner, charges, charges, low_label, high_label n t]
    cases off
    · exact (h.oddR hb).oddU ha
    · exact ((h.oddU ha).oddR hb).reorder (perm_append_comm_assoc _ _ _)
  · rw [show 2*t+2+2 = 2*(t+1)+2 by omega, high_corner,
      ← show 2*t+2+2 = 2*(t+1)+2 by omega] at h
    rw [high_corner, charges, charges, high_label,
      show 2*t+2+1 = 2*(t+1)+1 by omega, low_label,
      ← show 2*t+2+1 = 2*(t+1)+1 by omega]
    cases off
    · exact (h.oddU hb).oddR ha
    · exact ((h.oddR ha).oddU hb).reorder (perm_append_comm_assoc _ _ _)

/-- Two even hosts change the corner. Only the host paying the two forward
    steps must be positive. The other can be a terminal second-level leaf. -/
theorem even_pair (hk : 0 < k) (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hp : 0 < if off then b else a)
    (h : Phase n (k+2) (!off) ws) : Phase n k off (a :: b :: ws) := by
  rcases split_rank hk with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show 2*t+1+2 = 2*(t+1)+1 by omega, low_corner,
      ← show 2*t+1+2 = 2*(t+1)+1 by omega] at h
    rw [low_corner, charges, charges, low_label, high_label n t]
    cases off <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false] at h hp ⊢
    · rw [show a = 2*(a/2-1)+2 by omega, show b = 2*(b/2) by omega]
      exact h.firstTwo _ _
    · rw [show b = 2*(b/2-1)+2 by omega, show a = 2*(a/2) by omega]
      exact (h.firstTwoHigh (b/2-1) (a/2)).reorder (perm_append_comm_assoc _ _ _)
  · rw [show 2*t+2+2 = 2*(t+1)+2 by omega, high_corner,
      ← show 2*t+2+2 = 2*(t+1)+2 by omega] at h
    rw [high_corner, charges, charges, high_label,
      show 2*t+2+1 = 2*(t+1)+1 by omega, low_label,
      ← show 2*t+2+1 = 2*(t+1)+1 by omega]
    cases off <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false] at h hp ⊢
    · rw [show a = 2*(a/2-1)+2 by omega, show b = 2*(b/2) by omega]
      exact h.firstTwoHigh _ _
    · rw [show b = 2*(b/2-1)+2 by omega, show a = 2*(a/2) by omega]
      exact (h.firstTwo (b/2-1) (a/2)).reorder (perm_append_comm_assoc _ _ _)

end Phase

/-- A block can be permuted once the incoming state is known. Its
    permutation works simultaneously for every starting rank and suffix. -/
def Flexible {α : Type} (f : α → Nat) (xs : List α) : Prop :=
  ∀ off : Bool, ∃ ys : List α, ∃ out : Bool, ys.Perm xs ∧
    ∀ n k ws, 0 < k → Phase n (k+xs.length) out ws →
      Phase n k off (ys.map f ++ ws)

namespace Flexible
variable {α : Type} {f : α → Nat} {xs ys : List α}

theorem append (p : Flexible f xs) (q : Flexible f ys) : Flexible f (xs ++ ys) := by
  intro off
  obtain ⟨us, mid, pu, hu⟩ := p off
  obtain ⟨vs, out, pv, hv⟩ := q mid
  refine ⟨us ++ vs, out, pu.append pv, ?_⟩
  intro n k ws hk h
  rw [length_append, ← Nat.add_assoc] at h
  rw [map_append, List.append_assoc]
  exact hu _ _ _ hk (hv _ _ _ (by omega) h)

/-- An even number of positive stars of the same parity, of arbitrary sizes. -/
theorem pairs (xs : List α) {c : Nat} (len : xs.length % 2 = 0)
    (sizes : ∀ x ∈ xs, 0 < f x ∧ f x % 2 = c) : Flexible f xs := by
  match xs with
  | [] => exact fun off => ⟨[], off, .nil, fun _ _ _ _ h => h⟩
  | [_] => simp at len
  | x :: y :: rest =>
    have hx := sizes x (by simp)
    have hy := sizes y (by simp)
    have front : Flexible f [x,y] := by
      intro off
      by_cases hc : c = 0
      · refine ⟨[x,y], !off, .refl _, ?_⟩
        intro n k ws hk h
        exact Phase.even_pair hk (hx.2.trans hc) (hy.2.trans hc) (by split <;> omega) h
      · refine ⟨[x,y], off, .refl _, ?_⟩
        intro n k ws hk h
        exact Phase.odd_pair (a := f x) (b := f y) hk (by omega) (by omega) h
    exact front.append (pairs rest (c := c) (by simp only [length_cons] at len; omega)
      (by intro u hu; exact sizes u (by simp [hu])))

/-- Reserve the positive host for the two forward steps. Its partner
    may be a second positive even star or a terminal leaf. -/
theorem partner {e u : α} (he : 0 < f e ∧ f e % 2 = 0) (hu : f u % 2 = 0) :
    Flexible f [e,u] := by
  intro off
  cases off
  · refine ⟨[e,u], true, .refl _, ?_⟩
    intro n k ws hk h
    exact Phase.even_pair (off := false) hk he.2 hu he.1 h
  · refine ⟨[u,e], false, .swap _ _ _, ?_⟩
    intro n k ws hk h
    exact Phase.even_pair (off := true) hk hu he.2 he.1 h

end Flexible
end GracefulDiam6.SD62.Ranks
