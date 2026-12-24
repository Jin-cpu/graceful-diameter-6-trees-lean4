import GracefulDiam6.SD62Fan

/-! Interchange adjacent indices in the weight sequence while keeping
the slots consecutive. The roots omit 2 and the last odd label. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Relay

def cross (i : Nat) := if i%2 = 0 then i+4 else i
def used (q t : Nat) :=
  (1 ≤ t ∧ t < q ∧ t%2 = 1) ∨ (4 ≤ t ∧ t ≤ q+2 ∧ t%2 = 0)

variable {n t d q k : Nat} {xs : List Nat}

theorem has_cross (h : q%2 = 0) :
    (∃ i, i < q ∧ t = cross i) ↔ used q t := by
  unfold used cross
  constructor
  · rintro ⟨i,b,rfl⟩
    split <;> omega
  · rintro (r|r)
    · exact ⟨t,by omega,by split <;> omega⟩
    · exact ⟨t-4,by omega,by split <;> omega⟩

theorem has_weights (h : q%2 = 0) :
    (∃ i, i < q ∧ d+k+i+cross i = n) ↔ stripe n (k+2) q d := by
  unfold stripe cross
  constructor
  · rintro ⟨i,l,w⟩
    split at w <;> omega
  · intro r
    let i := (n-k-d-2)/2
    have l : i < q := by unfold i; omega
    have w : d+k+2+2*i = n := by unfold i; omega
    by_cases even : i%2 = 0
    · exact ⟨i+1,by omega,by split <;> omega⟩
    · exact ⟨i-1,by omega,by split <;> omega⟩

theorem mark_cross (h : xs.length%2 = 0) (l : k+xs.length ≤ n+1) :
    Marked (fan n false k cross xs) t ↔
      used xs.length t ∨ inside n false k xs.length t := by
  rw [mark_fan]
  simp only [host,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  rw [← has_cross h]
  constructor
  · rintro ⟨u,r,s|s⟩
    · exact .inl ⟨u,r,s⟩
    · right; simp only [inside,Bool.false_eq_true,ite_false]; omega
  · rintro (⟨u,r,s⟩|s)
    · exact ⟨u,r,.inl s⟩
    · simp only [inside,Bool.false_eq_true,ite_false] at s
      exact ⟨n-t-k,by omega,.inr (by omega)⟩

theorem weight_cross (h : xs.length%2 = 0) (l : k+2*xs.length ≤ n) :
    Weighed (fan n false k cross xs) d ↔
      used xs.length d ∨ stripe n (k+2) xs.length d := by
  rw [weight_fan (by intro u hu; unfold cross; split <;> omega)]
  simp only [host,Bool.not_false,ite_true]
  rw [← has_cross h,← has_weights h]
  constructor
  · rintro ⟨u,r,s|s⟩
    · exact .inl ⟨u,r,s⟩
    · exact .inr ⟨u,r,s⟩
  · rintro (⟨u,r,s⟩|⟨u,r,s⟩)
    · exact ⟨u,r,.inl s⟩
    · exact ⟨u,r,.inr s⟩

theorem stripes :
    stripe n k q d ∨ stripe n (k+1) q d ↔ k+d ≤ n ∧ n < k+d+2*q := by
  unfold stripe
  omega

end Relay
end GracefulDiam6.SD62.Flex
