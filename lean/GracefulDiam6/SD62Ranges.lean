import GracefulDiam6.SD62Twin

/-! Exact intervals of edge weights on consecutive strips. Coordinates
on the high side are counted backwards from the final label n. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover

variable {n d a k : Nat} {xs : List Nat}

theorem weightLL (h : a ≤ k) :
    Weighed (strip a n true k xs) d ↔ k ≤ a+d ∧ a+d < k+xs.length := by
  rw [weight_strip]
  simp only [inside,ite_true]
  omega

theorem weightLH (h : k+xs.length+a ≤ n+1) :
    Weighed (strip a n false k xs) d ↔ k+d+a ≤ n ∧ n < k+d+a+xs.length := by
  rw [weight_strip]
  simp only [inside,Bool.false_eq_true,ite_false]
  omega

theorem weightHL (h : k+xs.length+a ≤ n+1) (u : a ≤ n) :
    Weighed (strip (n-a) n true k xs) d ↔ k+d+a ≤ n ∧ n < k+d+a+xs.length := by
  rw [weight_strip]
  simp only [inside,ite_true]
  omega

theorem weightHH (h : a ≤ k) (u : a ≤ n) (v : k+xs.length ≤ n+1) :
    Weighed (strip (n-a) n false k xs) d ↔ k ≤ a+d ∧ a+d < k+xs.length := by
  rw [weight_strip]
  simp only [inside,Bool.false_eq_true,ite_false]
  omega

theorem weightNL (h : k+xs.length ≤ n+1) :
    Weighed (strip n n true k xs) d ↔ k+d ≤ n ∧ n < k+d+xs.length :=
  weightHL (a := 0) h (Nat.zero_le _)

theorem weightNH (v : k+xs.length ≤ n+1) :
    Weighed (strip n n false k xs) d ↔ k ≤ d ∧ d < k+xs.length := by
  simpa only [Nat.zero_add,Nat.sub_zero] using weightHH (xs := xs) (d := d) (a := 0) (Nat.zero_le k) (Nat.zero_le n) v

theorem weight_root (a d : Nat) : natDist a 0 = d ↔ a = d := by
  rw [dist_iff]
  omega

end GracefulDiam6.SD62.Flex

