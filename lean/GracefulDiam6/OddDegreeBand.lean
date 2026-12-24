import GracefulDiam6.OddDegreeCover

/-! A local interval certificate. Each supplied coordinate needs only one
witness on one side. The low and high hits may come in any permutation. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
open Ranks IntervalCover

variable {b : Bool} {x y u v r n t : Nat}

theorem Span.pause (h : r = 2*y ∨ r+1 = 2*x) (even : n%2 = 0) :
    Span b x y x y (replicate n r) := by
  suffices ∀ m, n = 2*m → Span b x y x y (replicate n r) from this (n/2) (by omega)
  intro m
  clear even
  induction m generalizing n with
  | zero =>
    intro e
    subst n
    exact fun _ => Walk.nil.cover
  | succ m ih =>
    intro e
    have pair : Span b x y x y [r,r] := by
      intro k
      have same : sides b k [r,r] = ⟨[2*k+r],[2*k+r]⟩ := by cases b <;> rfl
      rw [same]
      apply Walk.cover
      rcases h with h|h
      · rw [show 2*k+r = 2*(k+y) by omega]
        exact .right (.left .nil)
      · obtain ⟨a,eq⟩ : ∃ a, k+x = a+1 := ⟨k+x-1,by omega⟩
        rw [eq,show 2*k+r = 2*a+1 by omega]
        exact .up (.down .nil)
    rw [show n = 2 + 2*m by omega,← replicate_append_replicate]
    apply Span.append (s := [r,r]) pair
    rw [show after b [r,r].length = b by simp [after]]
    exact ih rfl

variable {T : RootedH3Tree} {f : H3Vertex T → Nat}

def Band (g : H3Vertex T → Nat) (start width : Nat) :=
  ∀ z, start ≤ z → z < start + width → Hit g z

theorem Band.empty {a : Nat} : Band f a 0 := fun _ _ h => by omega

theorem Band.step {a : Nat} (h : Hit f a) (tail : Band f (a+1) n) : Band f a (n+1) := by
  intro z l u
  by_cases e : z = a
  · rwa [e]
  exact tail z (by omega) (by omega)

theorem Band.consAt {a label root : Nat} (h : At f root label)
    (e : natDist label root = a) (tail : Band (weight f) (a+1) n) :
    Band (weight f) a (n+1) :=
  Band.step (e ▸ (at_hits h).2) tail

theorem low_band {a : Nat} {s : List Nat} (h : Side f t true a s) : Band f a s.length := by
  induction s generalizing a with
  | nil => exact .empty
  | cons r s ih =>
    rw [Side] at h
    exact Band.step (at_hits h.1).1 (ih h.2)

theorem high_band {a : Nat} {s : List Nat} (h : Side f t false a s)
    (bound : a+s.length ≤ t+1) : Band f (t+1-a-s.length) s.length := by
  induction s generalizing a with
  | nil => exact .empty
  | cons r s ih =>
    rw [Side] at h
    rw [length_cons] at bound ⊢
    intro z l u
    by_cases e : z = t-a
    · rw [e]
      exact (at_hits h.1).1
    exact ih h.2 (by omega) z (by omega) (by omega)

/-- The displacement d of the lower edge-difference boundary is supplied
explicitly for each short segment. -/
theorem cover_band {s : Trace} (d : Nat)
    (loBound : u+d = x+s.low.length)
    (hiBound : v+d = y+s.high.length)
    (size : d ≤ s.low.length+s.high.length)
    (localHits : ∀ {T : RootedH3Tree} {f : H3Vertex T → Nat} {total lower floor count : Nat},
      lower = floor+x → total+1 = y+lower+floor+(s.low.length+s.high.length+count) →
      Side f total true lower s.low → Side f total false (y+floor) s.high →
      Band (weight f) floor d ∧
        Band (weight f) (floor+d+count) (s.low.length+s.high.length-d)) :
    Cover x y u v s := by
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro T f total lower floor count lo hi low high tail
  obtain ⟨left,right⟩ := localHits lo hi low high
  have middle := tail (lower+s.low.length) (floor+d) rfl (by omega) (by omega)
  constructor
  · intro z l h
    by_cases a : z < lower+s.low.length
    · exact low_band low z l a
    by_cases a' : z < lower+s.low.length+count
    · exact middle.1 z (by omega) a'
    exact high_band high (by omega) z (by omega) (by omega)
  · intro z l h
    by_cases a : z < floor+d
    · exact left z l a
    by_cases a' : z < floor+d+count
    · exact middle.2 z (by omega) a'
    exact right z (by omega) (by omega)

end GracefulDiam6.SD62.TwoLane.OddDegree

