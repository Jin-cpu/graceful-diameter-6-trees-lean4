import GracefulDiam6.Superdock62Duo
import GracefulDiam6.SDRecallComplete

/-! The last outstanding positive case. There is one nonempty even row
and any odd number of odd rows. Empty rows count in the hypothesis. -/

namespace GracefulDiam6.SD62
open List TwoLane TwoLane.OddDegree Flex

theorem three_leaves (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 3)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0) : Result D := by
  by_cases size : D.branchesA.length = 2
  · exact three_short h hc hb hp size
  let T := D.toRootedH3Tree
  obtain ⟨_,le,lo⟩ := Partition.part_iff.mpr (show Hyp D ∧ D.centerLeaves = 3 from ⟨h,hc⟩)
  have m := Partition.size T
  simp only [T,degree,hb,length_nil] at m
  have pos := (Partition.positive_iff (T := T)).mpr ⟨hb,hp⟩
  obtain ⟨x,eq⟩ := length_eq_one_iff.mp (show (Partition.even T).length = 1 by unfold T; omega)
  have hx : x ∈ Partition.even T := eq.symm ▸ mem_cons_self
  have good : EvenRow x := ⟨pos _ (mem_filter.mp hx).1,Partition.even_length hx⟩
  have odd : ∀ z ∈ Partition.odd T, OddRow z :=
    fun _ w => ⟨pos _ (mem_filter.mp w).1,Partition.odd_length w⟩
  have len : (Partition.odd T).length = 2*((Partition.odd T).length/2-1)+3 := by
    unfold T
    omega
  have sol := Recall.conclude Recall.complete good odd len
  have p := Partition.profile_perm T
  rw [eq,show T.centerLeaves = 3 from hc] at p
  exact ⟨D.hasDiameter6,sol p⟩

theorem one_even_positive (D : Diam6Tree) (hc : 3 ≤ D.centerLeaves)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (count : (evenPart D).length = 1) (par : D.branchesA.length % 2 = 0) :
    Result D := by
  let S := { D with centerLeaves := 3 }
  have h : Hyp S := by
    have eq : Partition.nonemptyRows S.toRootedH3Tree = deep D := by
      simp only [Partition.nonemptyRows,S,hb,map_nil,nil_append,deep]
      apply map_congr_left
      intro b m
      simp only [hp b m,replicate_zero,append_nil]
    have len : (Partition.even S.toRootedH3Tree).length = 1 := by
      rw [Partition.even,eq]
      exact count
    have q : degree S.toRootedH3Tree % 2 = 1 := by
      simp only [degree,S,hb,length_nil]
      omega
    exact ⟨q,by rw [← Partition.count_even,len]; rfl⟩
  have zero := (three_leaves S h rfl hb hp).2
  apply TwoLane.restore (tree := S.toRootedH3Tree) (count := D.centerLeaves-3) _ zero
  simp only [KCutClosure.addCenterLeaves,S,Nat.add_sub_of_le hc]

end GracefulDiam6.SD62
