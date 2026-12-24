import GracefulDiam6.SDTwoComplete
import GracefulDiam6.OddDegreeEven
import GracefulDiam6.Superdock62Reduce

/-! With exactly two center leaves and no other leaves above level three,
the literal hypothesis suffices, even for just three deep branches. -/

namespace GracefulDiam6.SD62
open List TwoLane TwoLane.OddDegree Flex

theorem two_short {D : Diam6Tree} (h : Hyp D) (hc : D.centerLeaves = 2)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (size : D.branchesA.length = 3) : Result D := by
  let T := D.toRootedH3Tree
  have part : Partition.Part D 2 := Partition.part_iff.mpr ⟨h,hc⟩
  let es := Partition.even T
  let os := Partition.odd T
  have lg : es.length = 2 := part.bounds.2.1
  have len := Partition.size T
  have lt : degree T = 5 := by simp [degree,T,hc,hb,size]
  have lm : os.length = 1 := by
    change (Partition.even T).length = 2 at lg
    change T.centerLeaves = 2 at hc
    unfold os
    omega
  have pos := (Partition.positive_iff (T := T)).mpr ⟨hb,hp⟩
  have a : ∀ x ∈ es, EvenRow x :=
    fun _ m => ⟨pos _ (mem_filter.mp m).1,Partition.even_length m⟩
  have b : ∀ x ∈ os, OddRow x :=
    fun _ m => ⟨pos _ (mem_filter.mp m).1,Partition.odd_length m⟩
  by_cases wide : ∃ r ∈ es, Wide r
  · have eq : Partition.nonemptyRows T = deep D := by
      simp only [Partition.nonemptyRows,T,hb,map_nil,nil_append,deep]
      apply map_congr_left
      intro u m
      simp only [hp u m,replicate_zero,append_nil]
    have eq' : es = evenPart D := by rw [show es = Partition.even T from rfl,Partition.even,eq]; rfl
    rw [eq'] at wide lg
    exact two_even D hb hp (by omega) lg (.inl wide)
  have nar : ∀ x ∈ es, Narrow x := fun _ m => ⟨a _ m,fun s => wide ⟨_,m,s⟩⟩
  obtain ⟨e,ge,he⟩ := classify narrow_kind nar
  obtain ⟨o,go,ho⟩ := classify odd_kind b
  obtain ⟨u,pu,f⟩ := OddDegree.Three.full e (ge.length.symm.trans lg) he
  obtain ⟨v,pv,route⟩ := f o (go.length.symm.trans lm) ho
  obtain ⟨xs,px,x⟩ := ge.perm pu
  obtain ⟨ys,py,y⟩ := go.perm pv
  have p := Partition.profile_perm T
  change T.centerLeaves = 2 at hc
  rw [hc] at p
  exact ⟨D.hasDiameter6,route (x.append y) (((px.append py).append_left _).trans p)⟩

theorem two_leaves (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 2)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0) : Result D := by
  have hd := h.1
  simp only [degree,hb,hc,length_nil] at hd
  have m := D.m_ge_two
  by_cases size : D.branchesA.length = 3
  · exact two_short h hc hb hp size
  · exact sd62_two_leaves D h hc hb hp (by omega)

end GracefulDiam6.SD62

