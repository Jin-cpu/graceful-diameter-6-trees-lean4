import GracefulDiam6.OddDegreeTable

/-! Sufficient conditions for a final pair, independent of the entrance state. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

def EvenRow (x : List Nat) : Prop := Positive x ∧ 0 < x.length ∧ x.length%2 = 0
def OddRow (x : List Nat) : Prop := Positive x ∧ x.length%2 = 1
def Wide (x : List Nat) : Prop := 4 ≤ x.length ∧ 0 < o x ∧ 0 < e x
def Safe (x y : List Nat) : Prop := ∃ a b, Has x a ∧ Has y b ∧ Both a b

/-- A tail that can always follow one last odd row. -/
def Ready (rs : Rows) : Prop :=
  ∀ l, OddRow l → ∀ k i, Can k i (l :: rs)

variable {x y : List Nat} {rs ss : Rows}

theorem ordinary_cases (h : EvenRow x) :
    Fits x 2 0 ∨ Fits x 0 2 ∨ Fits x 0 4 ∨ Fits x 1 1 ∨ Fits x 1 3 := by
  obtain ⟨pos,len,par⟩ := h
  have sum := counts x
  simp only [Fits,pos,true_and]
  by_cases ho : o x % 2 = 1
  · right; right; right; omega
  · by_cases he : e x % 4 = 2
    · right; left; omega
    · by_cases hx : o x = 0
      · right; right; left; omega
      · left; omega

theorem wide_cases (h : EvenRow x) (w : Wide x) :
    Fits x 1 3 ∨ Fits x 3 1 ∨ Fits x 1 5 ∨ Fits x 2 2 ∨ Fits x 2 4 := by
  obtain ⟨pos,len,par⟩ := h
  obtain ⟨width,ho,he⟩ := w
  have sum := counts x
  simp only [Fits,pos,true_and]
  by_cases odd : o x % 2 = 1
  · by_cases three : e x % 4 = 3
    · left; omega
    · by_cases large : 3 ≤ o x
      · right; left; omega
      · right; right; left; omega
  · right; right; right; omega

theorem Safe.symm (h : Safe x y) : Safe y x := by
  obtain ⟨a,b,hx,hy,ok⟩ := h
  exact ⟨b,a,hy,hx,ok.symm⟩

theorem Safe.ready (h : Safe x y) : Ready [x,y] := by
  obtain ⟨a,b,hx,hy,ok⟩ := h
  exact fun _ l => ok.finish hx hy l.1 l.2

theorem Ready.reorder (h : Ready rs) (p : rs.Perm ss) : Ready ss :=
  fun l g k i => (h l g k i).reorder (.cons l p)

theorem safe_wide (hx : EvenRow x) (hy : EvenRow y) (w : Wide x) : Safe x y := by
  rcases wide_cases hx w with g|g|g|g|g
  · rcases ordinary_cases hy with h|h|h|h|h
    · exact ⟨_,_,g,h,Table.both13_20⟩
    · exact ⟨_,_,g,h,Table.both13_02⟩
    · exact ⟨_,_,g,h,Table.both13_04⟩
    · exact ⟨_,_,g,h,Table.both13_11⟩
    · exact ⟨_,_,g,h,Table.both13_13⟩
  · rcases ordinary_cases hy with h|h|h|h|h
    · exact ⟨_,_,g,h,Table.both31_20⟩
    · exact ⟨_,_,g,h,Table.both31_02⟩
    · exact ⟨_,_,g,h,Table.both31_04⟩
    · exact ⟨_,_,g,h,Table.both31_11⟩
    · exact ⟨_,_,g,h,Table.both31_13⟩
  · rcases ordinary_cases hy with h|h|h|h|h
    · exact ⟨_,_,g,h,Table.both15_20⟩
    · exact ⟨_,_,g,h,Table.both15_02⟩
    · exact ⟨_,_,g,h,Table.both15_04⟩
    · exact ⟨_,_,g,h,Table.both15_11⟩
    · exact ⟨_,_,g,h,Table.both15_13⟩
  · rcases ordinary_cases hy with h|h|h|h|h
    · exact ⟨_,_,g,h,Table.both22_20⟩
    · exact ⟨_,_,g,h,Table.both22_02⟩
    · exact ⟨_,_,g,h,Table.both22_04⟩
    · exact ⟨_,_,g,h,Table.both22_11⟩
    · exact ⟨_,_,g,h,Table.both22_13⟩
  · rcases ordinary_cases hy with h|h|h|h|h
    · exact ⟨_,_,g,h,Table.both24_20⟩
    · exact ⟨_,_,g,h,Table.both24_02⟩
    · exact ⟨_,_,g,h,Table.both24_04⟩
    · exact ⟨_,_,g,h,Table.both24_11⟩
    · exact ⟨_,_,g,h,Table.both24_13⟩

/-- The first row has an even number of odd stars and at least two even
stars. The other has odd counts of both kinds. -/
theorem safe_cross (hx : EvenRow x) (hy : EvenRow y) (par : o x % 2 = 0) (he : 2 ≤ e x)
    (odd : o y % 2 = 1) : Safe x y := by
  obtain ⟨px,lx,fx⟩ := hx
  obtain ⟨py,ly,fy⟩ := hy
  have cx := counts x
  have cy := counts y
  by_cases rem : e y % 4 = 1
  · have yy : Has y (1,1) := ⟨py,by omega,by omega,by omega,by omega⟩
    by_cases two : e x % 4 = 2
    · exact ⟨(0,2),_,⟨px,by omega,by omega,by omega,by omega⟩,yy,Table.both02_11⟩
    · exact ⟨(0,4),_,⟨px,by omega,by omega,by omega,by omega⟩,yy,Table.both04_11⟩
  · exact (safe_wide ⟨py,ly,fy⟩ ⟨px,lx,fx⟩ ⟨by omega,by omega,by omega⟩).symm

theorem three_pivots (x y z : List Nat) (t : Rows) :
    ∃ a b r, (a::b::r).Perm (x::y::z::t) ∧ pivot a = pivot b := by
  by_cases xy : pivot x = pivot y
  · exact ⟨x,y,z::t,.refl _,xy⟩
  by_cases xz : pivot x = pivot z
  · exact ⟨x,z,y::t,.cons _ (.swap ..),xz⟩
  have hx := pivot_cases x
  have hy := pivot_cases y
  have hz := pivot_cases z
  exact ⟨y,z,x::t,perm_middle (l₁ := [y,z]),by omega⟩

theorem Ready.odd_prefix (h : Ready ss) (odd : rs.length % 2 = 1)
    (good : ∀ x ∈ rs, OddRow x) (k : Nat) (i : Bool) : Can k i (rs ++ ss) := by
  suffices ∀ n, rs.length = 2*n+1 → Can k i (rs ++ ss) from this (rs.length/2) (by omega)
  intro n
  clear odd
  induction n generalizing rs k i with
  | zero =>
    intro len
    obtain ⟨l,rfl⟩ := length_eq_one_iff.mp (show rs.length = 1 by omega)
    exact h l (good l (by simp)) k i
  | succ n ih =>
    intro len
    obtain ⟨x,r,rfl⟩ := exists_cons_of_length_pos (show 0 < rs.length by omega)
    obtain ⟨y,s,rfl⟩ := exists_cons_of_length_pos (show 0 < r.length by simp only [length_cons] at len; omega)
    obtain ⟨z,t,rfl⟩ := exists_cons_of_length_pos (show 0 < s.length by simp only [length_cons] at len; omega)
    obtain ⟨a,b,u,m,same⟩ := three_pivots x y z t
    have rest : ∀ l ∈ a::b::u, OddRow l := fun l ml => good _ (m.mem_iff.mp ml)
    simp only [forall_mem_cons] at rest
    obtain ⟨p,A,ap,pa,hp⟩ := tip rest.1.1 rest.1.2
    obtain ⟨q,B,bq,pb,hq⟩ := tip rest.2.1.1 rest.2.1.2
    rw [← same] at hq
    obtain ⟨j,carry⟩ := ((pa.append (same_pair hp hq)).append pb).2 i
    have step := paired (perm_append_comm.trans ap) bq pa.1 pb.1 k
    have lengths := m.length_eq
    simp only [length_cons] at len lengths
    have tail := ih rest.2.2 (k+1) j (by omega)
    exact (tail.prepend (rs := [a,b]) (by simp) step carry.carry).reorder (m.append_right ss)

end GracefulDiam6.SD62.TwoLane.OddDegree

