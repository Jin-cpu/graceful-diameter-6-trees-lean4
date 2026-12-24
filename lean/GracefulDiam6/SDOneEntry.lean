import GracefulDiam6.Superdock62Reduce

/-! Three even and three odd positive rows with one genuine empty rank.
A shifted all-odd representative must be refined at a row that actually
contains an even star. Both possible locations have their own rule. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree.One
open List

def alphabet : List Kind := [(0,2,3),(0,4,3),(1,1,3),(1,3,3),(2,0,3)]
abbrev blank : Kind := (0,0,0)
abbrev pCode : Kind := (2,0,3)
abbrev withFour : Kind := (2,4,3)

inductive Entry (i : Bool) (es os : List Kind) : Prop where
  | ordinary : Handles i (blank :: (es ++ os)) → Entry i es os
  | wet : i = true → es = [pCode,pCode,pCode] → os = [aCode,aCode,aCode] →
      Handles i [blank,pCode,pCode,withFour,aCode,aCode,aCode] →
      Handles i [blank,pCode,pCode,pCode,aCode,aCode,extra] → Entry i es os

def Full (i : Bool) := Comb 3 alphabet fun es => Comb 3 oddAlphabet (Entry i es)

variable {i : Bool} {r : List Nat} {es os : Rows} {eqs oqs : List Kind}

theorem kind (h : EvenRow r) : ∃ q ∈ alphabet, FitsKind r q := by
  rcases ordinary_cases h with v|v|v|v|v
  · exact ⟨(2,0,3),by decide,v,by simp,by simp⟩
  · exact ⟨(0,2,3),by decide,v,by simp,by simp⟩
  · exact ⟨(0,4,3),by decide,v,by simp,by simp⟩
  · exact ⟨(1,1,3),by decide,v,by simp,by simp⟩
  · exact ⟨(1,3,3),by decide,v,by simp,by simp⟩

theorem empty_fits : FitsKind [] blank := by
  simp [FitsKind,Fits,Positive,o,e,odds,evens]

theorem raise_p (g : FitsKind r pCode) (h : e r ≠ 0) : FitsKind r withFour := by
  simp only [FitsKind,Fits] at g ⊢
  exact ⟨⟨g.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem lift_even (g : Realizes [pCode,pCode,pCode] es) (h : ¬ Dry es) :
    ∃ ss, ss.Perm es ∧ Realizes [pCode,pCode,withFour] ss := by
  cases g with
  | @cons _ a _ _ ha s =>
    cases s with
    | @cons _ b _ _ hb t =>
      cases t with
      | @cons _ c _ _ hc v =>
        cases v
        simp only [Dry,forall_mem_cons,not_and] at h
        by_cases za : e a = 0
        · by_cases zb : e b = 0
          · refine ⟨[a,b,c],.refl _,.cons ha (.cons hb (.cons (raise_p hc ?_) .nil))⟩
            intro zc
            exact h za zb zc (by simp)
          · exact ⟨[a,c,b],.cons _ (.swap ..),.cons ha (.cons hc (.cons (raise_p hb zb) .nil))⟩
        · exact ⟨[b,c,a],perm_middle (l₁ := [b,c]),.cons hb (.cons hc (.cons (raise_p ha za) .nil))⟩

theorem Entry.use (f : Entry i eqs oqs) (a : Realizes eqs es) (b : Realizes oqs os)
    (h : Allowed i ([] :: es) os) (k : Nat) : Solved k i ([] :: (es ++ os)) := by
  cases f with
  | ordinary g => exact g _ (.cons empty_fits (a.append b)) k
  | wet j x y left right =>
    rw [x] at a
    rw [y] at b
    by_cases dry : Dry es
    · have d : Dry ([] :: es) := by
        simp only [Dry,forall_mem_cons]
        exact ⟨rfl,dry⟩
      obtain ⟨s,m,g⟩ := lift_odd b (h j d).2
      exact (right _ (.cons empty_fits (a.append g)) k).reorder (.cons _ (m.append_left es))
    · obtain ⟨s,m,g⟩ := lift_even a dry
      exact (left _ (.cons empty_fits (g.append b)) k).reorder (.cons _ (m.append_right os))

theorem conclude (all : ∀ i, Full i) : Partition.Last 1 3 3 := by
  intro es os i a b l m h k
  obtain ⟨a',ga,ha⟩ := classify kind a
  obtain ⟨b',gb,hb⟩ := classify odd_kind b
  obtain ⟨x,px,fx⟩ := all i a' (ga.length.symm.trans l) ha
  obtain ⟨y,py,fy⟩ := fx b' (gb.length.symm.trans m) hb
  obtain ⟨u,pu,hu⟩ := ga.perm px
  obtain ⟨v,pv,hv⟩ := gb.perm py
  have ok : Allowed i ([] :: u) v := h.perm (.cons [] pu) pv
  exact (fy.use hu hv ok k).reorder (.cons [] (pu.append pv))

end GracefulDiam6.SD62.TwoLane.OddDegree.One

