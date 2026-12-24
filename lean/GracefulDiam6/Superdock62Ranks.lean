import GracefulDiam6.Superdock62Grid
import GracefulDiam6.Obstructions

/-! Adjacent ranks give a one-dimensional form of the four grid rules. -/
namespace GracefulDiam6.SD62.Ranks
open IntervalCover
variable {α : Type} {r : α → Nat} {k j t : Nat} {xs ys : List α}

/-- Every vertex in this list has its position as rank, starting at k. -/
def Span (r : α → Nat) (k : Nat) : List α → Prop
  | [] => True
  | x :: xs => r x = k ∧ Span r (k+1) xs

theorem span_append : Span r k (xs ++ ys) ↔ Span r k xs ∧ Span r (k+xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [Span]
  | cons x xs ih =>
    simp only [List.cons_append, Span, ih, List.length_cons, and_assoc]
    rw [show k + 1 + xs.length = k + (xs.length + 1) by omega]

theorem Span.at_index (h : Span r k xs) (i : Nat) (hi : i < xs.length) :
    r xs[i] = k+i := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [Span] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getElem_cons_succ, ih h.2 i (by simpa using hi)]
      omega

/-- A crossing of the edge k ↔ k+1 spends a child of the vertex of rank k. -/
inductive Run (r : α → Nat) : Nat → Nat → List α → Prop where
  | nil (k : Nat) : Run r k k []
  | forward {k t : Nat} {x : α} {xs : List α} : r x = k → Run r (k+1) t xs → Run r k t (x :: xs)
  | back {k t : Nat} {x : α} {xs : List α} : r x = k → Run r k t xs → Run r (k+1) t (x :: xs)

  /-- Take two perpendicular steps off the staircase and back onto it.
      The second child is listed first to retain alternating vertex labels. -/
  | corner {j t : Nat} {x y : α} {xs : List α} : r x = j+3 → r y = j →
      Run r (j+3) t xs → Run r (j+1) t (x :: y :: xs)

theorem Run.join (h : Run r k j xs) (g : Run r j t ys) : Run r k t (xs ++ ys) := by
  induction h with
  | nil => exact g
  | forward e _ ih => exact .forward e (ih g)
  | back e _ ih => exact .back e (ih g)
  | corner u v _ ih => exact .corner u v (ih g)

theorem backtrack (s : Span r k xs) : Run r (k+xs.length) k xs.reverse := by
  induction xs generalizing k with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [Span] at s
    rw [List.reverse_cons, List.length_cons, show k+(xs.length+1) = k+1+xs.length by omega]
    exact (ih s.2).join (.back s.1 (.nil _))

private theorem relocate {T : RootedH3Tree} {f : H3Vertex T → Nat} {a b c d m : Nat}
    (h : Filled f a c m) (e : a = b) (g : c = d) : Filled f b d m := by
  rwa [← e, ← g]

def label (n i : Nat) := if i % 2 = 0 then n - i/2 else 1 + i/2

variable {T : RootedH3Tree} {rank : H3Vertex T → Nat}

/-- At the next child rank i, the lower ends of the two intervals are
    i/2+1 and (i-k)/2+1. The last m labels may be filled by a separate walk. -/
theorem run_filled {k i n m : Nat} {f : H3Vertex T → Nat} {vs : List (H3Vertex T)}
    (h : Run rank k t (vs.map H3Vertex.parent)) (s : Span rank i vs)
    (size : n = i + (vs.length + m)) (lt : k < i) (par : i % 2 ≠ k % 2)
    (assigned : ∀ v ∈ vs, f v = label n (rank v) ∧ f v.parent = label n (rank v.parent))
    (tail : Filled f ((i+vs.length)/2+1) ((i+vs.length-t)/2+1) m) :
    Filled f (i/2+1) ((i-k)/2+1) (vs.length+m) := by
  generalize hm : vs.length = len
  induction len using Nat.strongRecOn generalizing vs k i with
  | ind len ih =>
   subst len
   cases vs with
   | nil => cases h; simpa using tail
   | cons v vs =>
    simp only [List.map_cons] at h
    rw [Span] at s
    rw [List.length_cons, Nat.succ_add] at size ⊢
    rw [List.length_cons, show i+(vs.length+1) = i+1+vs.length by omega] at tail
    have em := assigned v (by simp)
    have slot : At f (label n (rank v.parent)) (label n i) :=
      ⟨v, s.1 ▸ em.1, em.2⟩
    have stay := fun w (hw : w ∈ vs) => assigned w (List.mem_cons_of_mem _ hw)
    generalize hvs : vs.map H3Vertex.parent = parents at h
    cases h with
    | forward e rest =>
      subst parents
      have next := ih vs.length (by simp) rest s.2 (by omega) (by omega) (by omega) stay tail rfl
      rw [e] at slot
      by_cases hk : k % 2 = 0
      · rw [show label n i = i/2+1 by unfold label; split <;> omega] at slot
        apply right slot (by unfold label; split <;> omega)
        exact relocate next (by omega) (by omega)
      · rw [show label n i = i/2+1+(vs.length+m) by unfold label; split <;> omega] at slot
        apply up slot (by unfold label; split <;> omega)
        exact relocate next (by omega) (by omega)
    | @back j _ _ _ e rest =>
      subst parents
      have next := ih vs.length (by simp) rest s.2 (by omega) (by omega) (by omega) stay tail rfl
      rw [e] at slot
      by_cases hj : j % 2 = 0
      · rw [show label n i = i/2+1+(vs.length+m) by unfold label; split <;> omega] at slot
        apply left slot (by unfold label; split <;> omega)
        exact relocate next (by omega) (by omega)
      · rw [show label n i = i/2+1 by unfold label; split <;> omega] at slot
        apply down slot (by unfold label; split <;> omega)
        exact relocate next (by omega) (by omega)

    | @corner j _ _ u us er el rest =>
      cases vs with
      | nil => simp at hvs
      | cons w ws =>
        rw [List.map_cons] at hvs
        obtain ⟨rfl, rfl⟩ := List.cons.inj hvs
        rw [Span] at s
        have ew := stay w (by simp)
        have slot2 : At f (label n j) (label n (i+1)) :=
          ⟨w, s.2.1 ▸ ew.1, by rw [ew.2, el]⟩
        rw [er] at slot
        rw [List.length_cons, Nat.succ_add] at size ⊢
        rw [List.length_cons, show i+1+(ws.length+1) = i+2+ws.length by omega] at tail
        have next := ih ws.length (by simp; omega) rest s.2.2 (by omega) (by omega) (by omega)
          (fun z hz => stay z (List.mem_cons_of_mem w hz)) tail rfl
        by_cases hj : j % 2 = 0
        · rw [show label n (i+1) = i/2+1 by unfold label; split <;> omega] at slot2
          rw [show label n i = i/2+1+1+(ws.length+m) by unfold label; split <;> omega] at slot
          apply right slot2 (by unfold label; split <;> omega)
          apply up slot (by unfold label; split <;> omega)
          exact relocate next (by omega) (by omega)
        · rw [show label n (i+1) = i/2+1+((ws.length+m)+1) by unfold label; split <;> omega] at slot2
          rw [show label n i = i/2+1 by unfold label; split <;> omega] at slot
          apply up slot2 (by unfold label; split <;> omega)
          apply right slot (by unfold label; split <;> omega)
          exact relocate next (by omega) (by omega)

private theorem span_of_index (h : ∀ i, ∀ hi : i < xs.length, r xs[i] = k+i) :
    Span r k xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    rw [Span]
    refine ⟨h 0 (by simp), ih ?_⟩
    intro i hi
    rw [show k+1+i = k+(i+1) by omega]
    exact h (i+1) (by simpa)

/-- A certificate can arrange vertices before choosing the rank function. -/
theorem sound {roots vs : List (H3Vertex T)} {m : Nat}
    (nd : (roots ++ vs).Nodup)
    (size : T.numEdges = roots.length + (vs.length + m))
    (hroot : ∀ x ∈ roots, x.parent = .center)
    (odd : roots.length % 2 = 1)
    (walk : ∀ r, Span r 0 (roots ++ vs) → Run r 0 t (vs.map H3Vertex.parent))
    (finish : ∀ r, Span r 0 (roots ++ vs) → ∃ f : H3Vertex T → Nat, f .center = 0 ∧
      (∀ v ∈ roots, f v = label T.numEdges (r v)) ∧
      (∀ v ∈ vs, f v = label T.numEdges (r v) ∧ f v.parent = label T.numEdges (r v.parent)) ∧
      Filled f ((roots.length+vs.length)/2+1) ((roots.length+vs.length-t)/2+1) m) :
    Zero T := by
  let r := fun x : H3Vertex T => (roots ++ vs).idxOf x
  have sp : Span r 0 (roots ++ vs) := by
    apply span_of_index
    intro i hi
    exact (nd.idxOf_getElem i hi).trans (Nat.zero_add _).symm
  have run := walk r sp
  obtain ⟨f, hc, first, assigned, tail⟩ := finish r sp
  rw [span_append, Nat.zero_add] at sp
  have hmid := run_filled run sp.2 size (by omega) (by omega) assigned tail
  rw [Nat.sub_zero] at hmid
  have outer : ∀ j, j ≤ T.numEdges → j < roots.length/2+1 ∨
      roots.length/2+1+(vs.length+m) ≤ j → Hit f j ∧ Hit (weight f) j := by
    intro j hj out
    by_cases hz : j = 0
    · subst j
      exact ⟨⟨.center, hc⟩, ⟨.center, by simp [weight, H3Vertex.parent, natDist]⟩⟩
    have pos : ∃ i, i < roots.length ∧ label T.numEdges i = j := by
      rcases out with h | h
      · exact ⟨2*j-1, by omega, by unfold label; split <;> omega⟩
      · exact ⟨2*(T.numEdges-j), by omega, by unfold label; split <;> omega⟩
    obtain ⟨i, hi, e⟩ := pos
    have eq : f roots[i] = j := by
      rw [first _ (List.getElem_mem hi), sp.1.at_index i hi, Nat.zero_add, e]
    refine ⟨⟨_, eq⟩, ⟨roots[i], ?_⟩⟩
    simp [weight, hroot _ (List.getElem_mem hi), eq, hc, natDist, hz]
  exact close_grid hc (fun j hj ho => (outer j hj ho).1)
    (fun j hj ho => (outer j hj ho).2) hmid

end GracefulDiam6.SD62.Ranks
