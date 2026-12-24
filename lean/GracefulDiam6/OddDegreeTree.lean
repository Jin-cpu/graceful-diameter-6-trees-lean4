import GracefulDiam6.OddDegreePair

/-! Returning from row multisets to actual diameter-six trees. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

def deep (D : Diam6Tree) : Rows := D.branchesA.map BranchA.stars
def evenPart (D : Diam6Tree) := (deep D).filter fun x => x.length%2 == 0

/-- Compatible even branches. The counts o,e refer to numbers of stars,
not to numbers of leaves. -/
def Compatible (rs : Rows) : Prop :=
  (∃ x ∈ rs, Wide x) ∨
  ((∃ x ∈ rs, o x%2 = 1) ∧ (∃ y ∈ rs, o y%2 = 0 ∧ 2 ≤ e y))

theorem deep_good (D : Diam6Tree) (x : List Nat) (h : x ∈ deep D) : Positive x ∧ 0 < x.length := by
  obtain ⟨b,_,rfl⟩ := mem_map.mp h
  exact ⟨b.stars_pos,length_pos_iff.mpr b.stars_ne⟩

theorem evenPart_good (D : Diam6Tree) : ∀ x ∈ evenPart D, EvenRow x := by
  intro x hx
  obtain ⟨m,p⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := deep_good D x m
  exact ⟨a,b,beq_iff_eq.mp p⟩

theorem of_deep (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (can : Can 0 false (deep D)) : Result D := by
  let T : RootedH3Tree := { D.toRootedH3Tree with centerLeaves := 0 }
  have eq : profile T = deep D := by
    simp only [profile,T,hb,replicate_zero,map_nil,nil_append,deep]
    apply map_congr_left
    intro a m
    simp only [hp a m,replicate_zero,append_nil]
  apply TwoLane.restore (tree := T) (count := D.centerLeaves)
  · simp only [KCutClosure.addCenterLeaves,T,Nat.zero_add]
  · apply Can.zero
    rw [eq]
    exact can

theorem of_ready (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (hd : D.branchesA.length%2 = 1) (he : (evenPart D).length%2 = 0)
    (ready : Ready (evenPart D)) : Result D := by
  let rs := (deep D).filter fun x => !(x.length%2 == 0)
  have q : (rs ++ evenPart D).Perm (deep D) :=
    perm_append_comm.trans (filter_append_perm _ _)
  have len := q.length_eq
  rw [length_append,show (deep D).length = D.branchesA.length from length_map BranchA.stars] at len
  have good : ∀ x ∈ rs, OddRow x := by
    intro x m
    obtain ⟨hx,par⟩ := mem_filter.mp m
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at par
    exact ⟨(deep_good D x hx).1,by omega⟩
  exact of_deep D hb hp ((ready.odd_prefix (by omega) good 0 false).reorder q)

theorem ready_two {rs : Rows} (good : ∀ x ∈ rs, EvenRow x)
    (len : rs.length = 2) (ok : Compatible rs) : Ready rs := by
  obtain ⟨x,t,rfl⟩ := exists_cons_of_length_pos (show 0 < rs.length by omega)
  obtain ⟨y,rfl⟩ := length_eq_one_iff.mp (show t.length = 1 by rw [length_cons] at len; omega)
  have hx := good x (by simp)
  have hy := good y (by simp)
  apply Safe.ready
  simp only [Compatible,mem_cons,not_mem_nil,or_false] at ok
  rcases ok with ⟨a,rfl|rfl,wide⟩ | ⟨⟨a,rfl|rfl,odd⟩,⟨b,rfl|rfl,even,ge⟩⟩
  · exact safe_wide hx hy wide
  · exact (safe_wide hy hx wide).symm
  · omega
  · exact (safe_cross hy hx even ge odd).symm
  · exact safe_cross hx hy even ge odd
  · omega

/-- Two even rows and any positive odd number of odd rows. There is no
upper bound on branch lengths, star sizes, or the number of center leaves. -/
theorem two_even (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (hd : D.branchesA.length%2 = 1) (he : (evenPart D).length = 2)
    (ok : Compatible (evenPart D)) : Result D :=
  of_ready D hb hp hd (by omega) (ready_two (evenPart_good D) he ok)

end GracefulDiam6.SD62.TwoLane.OddDegree

