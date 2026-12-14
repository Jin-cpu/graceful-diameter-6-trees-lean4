import GracefulDiam6.OpenCut

/-! A certificate of interval deposits. A step names only the next holder
    and the number of *pairs* above the minimum. We derive the cut, the
    payment, and reflection coverage in the kernel. The separate finite
    classification in audit/check_lobster.py supplies the combinatorics. -/

namespace GracefulDiam6.BatchWalk
open IntervalCover

structure Move where
  next : Nat
  extra : Nat

structure State where
  holder : Nat
  lo : Nat
  hi : Nat

def cost (s : State) (p : Move) :=
  natDist (s.holder + p.next) (s.lo + s.hi) + 2 * p.extra

def takeLow (s : State) (p : Move) :=
  (s.holder + p.next - (s.lo + s.hi)) + p.extra

def takeHigh (s : State) (p : Move) :=
  (s.lo + s.hi - (s.holder + p.next)) + p.extra

def advance (s : State) (p : Move) : State :=
  ⟨p.next, s.lo + takeLow s p, s.hi - takeHigh s p⟩

theorem total (s : State) (p : Move) :
    takeLow s p + takeHigh s p = cost s p := by
  unfold takeLow takeHigh cost natDist
  split <;> omega

theorem legal (s : State) (p : Move)
    (fits : s.lo + cost s p ≤ s.hi + 1) (positive : 0 < s.lo) :
    (advance s p).lo + (advance s p).hi = s.holder + p.next ∧
    (advance s p).lo ≤ (advance s p).hi + 1 ∧
    (advance s p).hi + 1 - (advance s p).lo + cost s p = s.hi + 1 - s.lo := by
  rw [← total] at fits ⊢
  simp only [advance, takeLow, takeHigh] at *
  omega

/-- An affine increase on either endpoint of a crossing has no effect on cost. -/
theorem commonShift (a b m : Nat) :
    natDist (a+m) (b+m) = natDist a b := by
  unfold natDist
  split <;> split <;> omega

/-- A repeated visit with predecessor x has minimum charge |x-y|. -/
theorem revisit (s : State) (p : Move) (x : Nat)
    (enter : s.lo+s.hi = s.holder+x) :
    cost s p = natDist x p.next + 2 * p.extra := by
  unfold cost
  rw [enter]
  unfold natDist
  split <;> split <;> omega

variable {T : RootedH3Tree}

/-- Check only the actual parent of each deposited label. There are no
    injectivity, edge-weight coverage, or graceful-labeling assumptions. -/
def Deposits (f : H3Vertex T → Nat) (s : State) : List Move → Prop
  | [] => ∀ x, s.lo ≤ x → x ≤ s.hi → At f s.holder x
  | p :: ps =>
    s.lo + cost s p ≤ s.hi + 1 ∧
    (∀ x, s.lo ≤ x → x ≤ s.hi →
      (x < (advance s p).lo ∨ (advance s p).hi < x) → At f s.holder x) ∧
    Deposits f (advance s p) ps

theorem covers {f : H3Vertex T → Nat} (s : State) (ps : List Move)
    (positive : 0 < s.lo) (h : Deposits f s ps) :
    Covers f s.holder s.lo s.hi := by
  induction ps generalizing s with
  | nil =>
    rw [Deposits] at h
    exact fun x hx hy => at_hits (h x hx hy)
  | cons p ps ih =>
    rw [Deposits] at h
    have e := (legal s p h.1 positive).1
    have good : 0 < (advance s p).lo := by simp only [advance]; omega
    exact shrink e h.2.1 (ih _ good h.2.2)

/-- A cut with any certified list of deposits realizes the original graph. -/
theorem graceful_of_deposits (F : OpenCut.Frame) (gap : Nat)
    (f : H3Vertex T → Nat) (ps : List Move)
    (size : T.numEdges = F.edges + gap)
    (real : OpenCut.Realized F gap f)
    (h : Deposits f ⟨OpenCut.widen F gap F.first, F.cut, F.cut+gap-1⟩ ps) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  exact OpenCut.graceful_of_open_cut F gap f size real (covers _ ps F.cut_pos h)

end GracefulDiam6.BatchWalk
