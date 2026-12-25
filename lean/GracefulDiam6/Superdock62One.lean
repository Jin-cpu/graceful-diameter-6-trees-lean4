import GracefulDiam6.SDOneComplete0
import GracefulDiam6.SDOneComplete1

/-! One direct leaf, three positive even rows, at least three positive
odd rows. The number of odd rows is odd. Star sizes are unrestricted. -/

namespace GracefulDiam6.SD62
open TwoLane TwoLane.OddDegree List

theorem one_last : Partition.Last 1 3 3 := by
  apply One.conclude
  intro i
  cases i
  · exact One.all_0
  · exact One.all_1

theorem sd62_one_leaf (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 1)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (size : 6 ≤ D.branchesA.length) : Result D :=
  Partition.one_of_last one_last h hc hb hp size

/-- Restore extra direct leaves above a proved base count `r` for all-positive trees,
    even when the resulting tree no longer satisfies the four-even-row hypothesis. -/
theorem restore_positive {D : Diam6Tree} {r : Nat} (hc : r ≤ D.centerLeaves)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (count : (evenPart D).length + r = 4) (par : (D.branchesA.length + r) % 2 = 1)
    (base : Hyp { D with centerLeaves := r } → Result { D with centerLeaves := r }) : Result D := by
  let S := { D with centerLeaves := r }
  have h : Hyp S := by
    have eq : Partition.nonemptyRows S.toRootedH3Tree = deep D := by
      simp only [Partition.nonemptyRows, S, hb, map_nil, nil_append, deep]
      apply map_congr_left
      intro b m
      simp only [hp b m, replicate_zero, append_nil]
    have len : (Partition.even S.toRootedH3Tree).length = (evenPart D).length := by
      rw [Partition.even, eq, evenPart]
    have q : degree S.toRootedH3Tree % 2 = 1 := by
      simp only [degree, S, hb, length_nil]
      omega
    exact ⟨q, by rw [← Partition.count_even, len]; exact count⟩
  have zero := (base h).2
  apply TwoLane.restore (tree := S.toRootedH3Tree) (count := D.centerLeaves - r) _ zero
  simp only [KCutClosure.addCenterLeaves, S, Nat.add_sub_of_le hc]

/-- Extra direct leaves can be restored even when the result no longer
satisfies the four-even-row hypothesis. -/
theorem three_even_rows (D : Diam6Tree) (hc : 0 < D.centerLeaves)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (count : (evenPart D).length = 3) (par : D.branchesA.length % 2 = 0)
    (size : 6 ≤ D.branchesA.length) : Result D :=
  restore_positive (r := 1) hc hb hp (by omega) (by omega)
    (fun h => sd62_one_leaf _ h rfl hb hp size)

end GracefulDiam6.SD62

