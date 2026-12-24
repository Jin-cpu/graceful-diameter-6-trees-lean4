import GracefulDiam6.OddDegreeFull
import GracefulDiam6.Superdock62Ext
import GracefulDiam6.Superdock62Terminal

/-! Combine the three disjoint even-row cases. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

theorem length_evenPart (D : Diam6Tree) :
    (evenPart D).length =
      (D.branchesA.filter fun b => decide (b.stars.length%2 = 0)).length := by
  rw [evenPart,deep,filter_map,length_map]
  apply congrArg List.length
  apply filter_congr
  intro b _
  apply Bool.eq_iff_iff.mpr
  simp

theorem no_even (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (hd : D.branchesA.length%2 = 1) (he : (evenPart D).length = 0) : Result D := by
  refine ⟨D.hasDiameter6,?_⟩
  unfold Zero
  apply lemma2_free_leaf_peeling
  rw [strip_eq_treeOfBranches D.toRootedH3Tree hb hp]
  apply odd_core
  · rw [length_map]
    exact hd
  · intro s m
    have h := filter_eq_nil_iff.mp (length_eq_zero_iff.mp he) s m
    simp only [beq_iff_eq] at h
    omega

/-- The zero-centered conclusion for an even number of even rows, allowing
any number of direct leaves and sizes of either parity at every star. -/
theorem even_rows (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (hd : D.branchesA.length%2 = 1) (size : 5 ≤ D.branchesA.length)
    (he : (evenPart D).length%2 = 0) : Result D := by
  by_cases z : (evenPart D).length = 0
  · exact no_even D hb hp hd z
  by_cases p : (evenPart D).length%4 = 2
  · exact full_4t2 D hb hp hd size p
  apply theorem_Q3_superdock_4t_zeroCentered D ((evenPart D).length/4) (by omega) hb hp hd
  rw [← length_evenPart]
  omega

theorem sd62_two_leaves (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 2)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0) (size : 5 ≤ D.branchesA.length) :
    Result D := by
  have hg := h.1
  have he := h.2
  simp only [degree,evenRows,hb,hc,filter_nil,length_nil,Nat.add_zero] at hg he
  have eq : (D.branchesA.filter fun b => b.numL2 % 2 == 0) =
      (D.branchesA.filter fun b => decide (b.stars.length%2 = 0)) := by
    apply filter_congr
    intro b m
    apply Bool.eq_iff_iff.mpr
    simp [BranchA.numL2,hp b m]
  rw [eq,← length_evenPart] at he
  exact full_4t2 D hb hp (by omega) size (by omega)

end GracefulDiam6.SD62.TwoLane.OddDegree

