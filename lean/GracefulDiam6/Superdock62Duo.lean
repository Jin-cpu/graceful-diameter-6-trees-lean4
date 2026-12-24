import GracefulDiam6.Superdock62Four
import GracefulDiam6.SDDuoComplete

/-! With three direct center leaves, two positive nonempty rows suffice
when one is even and the other odd, with no restriction on star parities. -/

namespace GracefulDiam6.SD62
open List TwoLane TwoLane.OddDegree Flex

theorem three_short {D : Diam6Tree} (h : Hyp D) (hc : D.centerLeaves = 3)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (size : D.branchesA.length = 2) : Result D :=
  Partition.end_positive OddDegree.Duo.full (Partition.part_iff.mpr ⟨h,hc⟩) rfl hb hp size

theorem two_rows (D : Diam6Tree) (hc : 3 ≤ D.centerLeaves)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (count : (evenPart D).length = 1) (size : D.branchesA.length = 2) :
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
    exact ⟨by simp [degree,S,hb,size],by rw [← Partition.count_even,len]; rfl⟩
  have zero := (three_short h rfl hb hp size).2
  apply TwoLane.restore (tree := S.toRootedH3Tree) (count := D.centerLeaves-3) _ zero
  simp only [KCutClosure.addCenterLeaves,S,Nat.add_sub_of_le hc]

end GracefulDiam6.SD62

