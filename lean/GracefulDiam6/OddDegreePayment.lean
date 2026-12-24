import GracefulDiam6.OddDegreeSymbols

/-! A direct payment obligation. The slot sizes need only satisfy the parity
conditions. Every tile has a geometric proof valid under translation. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

def Works (i : Bool) (xs : List Nat) : Prop :=
  ∀ total vertical col level, Valid (phase i) xs total vertical col level

def PaidFor (i : Bool) (w : List Nat) : Prop := ∀ xs, Expand w xs → Works i xs

theorem PaidFor.nil {i} : PaidFor i [] := by
  intro xs h
  cases h
  exact Accept.sound .stop

theorem even_sub_odd {a : Nat} (h : Even a) : Odd (a-1) := by
  unfold Even at h
  unfold Odd
  omega

theorem split_even_bill {a : Nat} (h : Even a) (x : Nat) :
    replicate a x = replicate (a-1) x ++ replicate 1 x := by
  rw [replicate_append_replicate, Nat.sub_add_cancel h.1]

end GracefulDiam6.SD62.TwoLane.OddDegree

