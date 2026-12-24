import GracefulDiam6.SDFourComplete
import GracefulDiam6.Superdock62One

/-! One or more direct center leaves. Three positive even rows and any
odd number of positive odd rows now suffice, including one. -/

namespace GracefulDiam6.SD62
open List TwoLane TwoLane.OddDegree Flex

theorem Partition.end_positive {D : Diam6Tree} {r a b : Nat}
    (all : Comb a One.alphabet (fun es =>
      Comb b oddAlphabet (fun os => Routes r (es ++ os))))
    (g : Partition.Part D r) (num : a+r = 4)
    (hb : D.starsB = []) (hp : ∀ v ∈ D.branchesA, v.p = 0)
    (size : D.branchesA.length = a+b) : Result D := by
  let T := D.toRootedH3Tree
  have ⟨hc,le,_⟩ := g
  have m := Partition.size T
  simp only [T,degree,hb,length_nil] at m
  have pos := (Partition.positive_iff (T := T)).mpr ⟨hb,hp⟩
  have ae : ∀ x ∈ Partition.even T, EvenRow x :=
    fun _ t => ⟨pos _ (mem_filter.mp t).1,Partition.even_length t⟩
  have bo : ∀ x ∈ Partition.odd T, OddRow x :=
    fun _ t => ⟨pos _ (mem_filter.mp t).1,Partition.odd_length t⟩
  obtain ⟨e,ge,he⟩ := classify One.kind ae
  obtain ⟨o,go,ho⟩ := classify odd_kind bo
  have la : (Partition.even T).length = a := by unfold T; omega
  have lb : (Partition.odd T).length = b := by unfold T; omega
  obtain ⟨u,pu,f⟩ := all e (ge.length.symm.trans la) he
  obtain ⟨v,pv,route⟩ := f o (go.length.symm.trans lb) ho
  obtain ⟨xs,px,x⟩ := ge.perm pu
  obtain ⟨ys,py,y⟩ := go.perm pv
  have p := Partition.profile_perm T
  change T.centerLeaves = r at hc
  rw [hc] at p
  exact ⟨D.hasDiameter6,route (x.append y) (((px.append py).append_left _).trans p)⟩

theorem one_short {D : Diam6Tree} (h : Hyp D) (hc : D.centerLeaves = 1)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (size : D.branchesA.length = 4) : Result D :=
  Partition.end_positive OddDegree.Four.full (Partition.part_iff.mpr ⟨h,hc⟩) rfl hb hp size

theorem one_leaf (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 1)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0) : Result D := by
  have ⟨_,le,lo⟩ := Partition.part_iff.mpr (show Hyp D ∧ D.centerLeaves = 1 from ⟨h,hc⟩)
  have m := Partition.size D.toRootedH3Tree
  simp only [degree,hb,length_nil] at m
  by_cases size : D.branchesA.length = 4
  · exact one_short h hc hb hp size
  · exact sd62_one_leaf D h hc hb hp (by omega)

theorem three_even_positive (D : Diam6Tree) (hc : 0 < D.centerLeaves)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (count : (evenPart D).length = 3) (par : D.branchesA.length % 2 = 0) :
    Result D := by
  let S := { D with centerLeaves := 1 }
  have h : Hyp S := by
    have eq : Partition.nonemptyRows S.toRootedH3Tree = deep D := by
      simp only [Partition.nonemptyRows,S,hb,map_nil,nil_append,deep]
      apply map_congr_left
      intro b m
      simp only [hp b m,replicate_zero,append_nil]
    have len : (Partition.even S.toRootedH3Tree).length = 3 := by
      rw [Partition.even,eq]
      exact count
    have q : degree S.toRootedH3Tree % 2 = 1 := by
      simp only [degree,S,hb,length_nil]
      omega
    exact ⟨q, by rw [← Partition.count_even,len]; rfl⟩
  have zero := (one_leaf S h rfl hb hp).2
  apply TwoLane.restore (tree := S.toRootedH3Tree) (count := D.centerLeaves-1) _ zero
  simp only [KCutClosure.addCenterLeaves,S,Nat.add_sub_of_le hc]

end GracefulDiam6.SD62

