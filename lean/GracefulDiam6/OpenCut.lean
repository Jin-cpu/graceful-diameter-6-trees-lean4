import GracefulDiam6.IntervalCover

/-! Conditional soundness of the cut used in the symbolic pendant construction.
    The parent map on the skeleton uses its own ranks. The independent finite
    classification and the association of branches with ranks are separate. -/

namespace GracefulDiam6.OpenCut
open IntervalCover

structure Frame where
  edges : Nat
  cut : Nat
  small : Nat
  parent : Nat → Nat
  first : Nat
  cut_pos : 0 < cut
  cut_le : cut ≤ edges
  first_le : first ≤ edges
  first_ok : first + small + 1 = cut ∨ first = cut + small
  dist : ∀ d, d ≤ edges → ∃ x, x ≤ edges ∧
    natDist x (parent x) = d ∧ ((x < cut ↔ parent x < cut) ↔ d ≤ small)

variable (F : Frame) (m : Nat)

def widen (x : Nat) := if x < F.cut then x else x + m

theorem weight_change (x y : Nat) :
    natDist (widen F m x) (widen F m y) =
      if (x < F.cut ↔ y < F.cut) then natDist x y else natDist x y + m := by
  unfold widen natDist
  repeat' first | omega | split

theorem cross_sum {x y : Nat} (h : ¬ (x < F.cut ↔ y < F.cut)) :
    widen F m x + widen F m y = x+y+m := by
  unfold widen
  split <;> split <;> omega

variable {T : RootedH3Tree} (f : H3Vertex T → Nat)

/-- Each rank and the edge to its ranked parent appear on the target tree.
    Rank zero need not be the center. Include the center's zero weight. -/
def Realized : Prop :=
  ∀ x, x ≤ F.edges → At f (widen F m (F.parent x)) (widen F m x)

theorem old_weights (real : Realized F m f) (d : Nat) (hd : d ≤ F.edges) :
    Hit (weight f) (if d ≤ F.small then d else d+m) := by
  obtain ⟨x,hx,he,hc⟩ := F.dist d hd
  have h := (at_hits (real x hx)).2
  rw [weight_change, he] at h
  simp only [hc] at h
  exact h

theorem new_weight
    (fill : Covers f (widen F m F.first) F.cut (F.cut+m-1))
    (d : Nat) (lo : F.small < d) (hi : d ≤ F.small+m) : Hit (weight f) d := by
  rcases F.first_ok with h|h
  · have he : widen F m F.first = F.first := ite_eq_left (by omega)
    rw [he] at fill
    have hw := (fill (F.first+d) (by omega) (by omega)).2
    rw [natDist_symm, natDist_of_lt (by omega),Nat.add_sub_cancel_left] at hw
    exact hw
  · have he : widen F m F.first = F.first+m := ite_eq_right (by omega)
    rw [he] at fill
    have hw := (fill (F.first+m-d) (by omega) (by omega)).2
    have eq : natDist (F.first+m-d) (F.first+m) = d := by
      unfold natDist
      split <;> omega
    rwa [eq] at hw

theorem hits_of_open_cut
    (size : T.numEdges = F.edges+m)
    (real : Realized F m f)
    (fill : Covers f (widen F m F.first) F.cut (F.cut+m-1)) :
    (∀ j, j ≤ T.numEdges → Hit f j) ∧
    (∀ j, j ≤ T.numEdges → Hit (weight f) j) := by
  have hc := F.cut_le
  constructor
  · intro j hj
    by_cases h : j < F.cut
    · have hh := (at_hits (real j (by omega))).1
      rwa [widen, ite_eq_left h] at hh
    by_cases ht : j < F.cut + m
    · exact (fill j (by omega) (by omega)).1
    have hh := (at_hits (real (j-m) (by omega))).1
    rwa [widen,ite_eq_right (by omega),Nat.sub_add_cancel (by omega)] at hh
  · intro d hd
    by_cases h : d ≤ F.small
    · have hs := F.first_le
      have hstart := F.first_ok
      simpa only [ite_eq_left h] using old_weights F m f real d (by omega)
    by_cases ht : d ≤ F.small+m
    · exact new_weight F m f fill d (by omega) ht
    have hw := old_weights F m f real (d-m) (by omega)
    rwa [ite_eq_right (by omega),Nat.sub_add_cancel (by omega)] at hw

theorem graceful_of_open_cut
    (size : T.numEdges = F.edges+m)
    (real : Realized F m f)
    (fill : Covers f (widen F m F.first) F.cut (F.cut+m-1)) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  obtain ⟨hv, hw⟩ := hits_of_open_cut F m f size real fill
  exact graceful hv hw

end GracefulDiam6.OpenCut
