import GracefulDiam6.OddDegreeOutline

/-! Splitting congruence classes and verifying a whole multiset alphabet.
Each split distinguishes exact counts from coordinates increased by one
or more periods. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

variable {q : Kind} {qs us : List Kind} {rs ss : Rows}
variable {a b n : Nat} {i : Bool}

theorem Handles.splitOne
    (fixed : Handles i ((a,b,0)::qs)) (odd : Handles i ((a+2,b,1)::qs)) :
    Handles i ((a,b,1)::qs) := by
  intro rows g
  cases g with
  | @cons _ r _ rs h t =>
    by_cases large : a < o r
    · apply odd _ (.cons _ t)
      simp only [FitsKind,Fits] at h ⊢
      exact ⟨⟨h.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
    · apply fixed _ (.cons _ t)
      simp only [FitsKind,Fits] at h ⊢
      exact ⟨h.1,by omega,by omega⟩

theorem Handles.splitBoth (fixed : Handles i ((a,b,0)::qs))
    (odd : Handles i ((a+2,b,3)::qs)) (even : Handles i ((a,b+4,2)::qs)) :
    Handles i ((a,b,3)::qs) := by
  intro rows g
  cases g with
  | @cons _ r _ rs h t =>
    by_cases large : a < o r
    · apply odd _ (.cons _ t)
      simp only [FitsKind,Fits] at h ⊢
      exact ⟨⟨h.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
    by_cases eLarge : b < e r
    · apply even _ (.cons _ t)
      simp only [FitsKind,Fits] at h ⊢
      exact ⟨⟨h.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
    · apply fixed _ (.cons _ t)
      simp only [FitsKind,Fits] at h ⊢
      exact ⟨h.1,by omega,by omega⟩

theorem Realizes.append (p : Realizes qs rs) (q : Realizes us ss) :
    Realizes (qs ++ us) (rs ++ ss) := by
  induction p with
  | nil => exact q
  | cons a _ ih => exact .cons a ih

theorem Realizes.perm (h : Realizes qs rs) (p : us.Perm qs) :
    ∃ ss, ss.Perm rs ∧ Realizes us ss := by
  induction p generalizing rs with
  | nil => exact ⟨rs,.refl _,h⟩
  | cons a _ ih =>
    cases h with
    | cons u v =>
      obtain ⟨s,g,q⟩ := ih v
      exact ⟨_,.cons _ g,.cons u q⟩
  | swap x y l =>
    cases h with
    | cons a z =>
      cases z with
      | cons b t => exact ⟨_,.swap ..,.cons b (.cons a t)⟩
  | trans _ _ ih jh =>
    obtain ⟨s,g,q⟩ := jh h
    obtain ⟨t,u,m⟩ := ih q
    exact ⟨t,u.trans g,m⟩

def Comb (n : Nat) (alphabet : List Kind) (P : List Kind → Prop) : Prop :=
  ∀ xs : List Kind, xs.length = n → (∀ q ∈ xs, q ∈ alphabet) →
    ∃ ys, ys.Perm xs ∧ P ys

namespace Comb
variable {P : List Kind → Prop}

theorem zero (p : P []) : Comb 0 qs P := by
  intro xs len _
  rw [length_eq_zero_iff.mp len]
  exact ⟨[],.nil,p⟩

theorem empty : Comb (n+1) [] P := by
  intro xs len h
  obtain ⟨x,t,rfl⟩ := exists_cons_of_length_pos (show 0 < xs.length by omega)
  exact False.elim (not_mem_nil (h x mem_cons_self))

theorem step (take : Comb n (q::qs) (fun t => P (q::t))) (skip : Comb (n+1) qs P) :
    Comb (n+1) (q::qs) P := by
  intro xs len h
  by_cases m : q ∈ xs
  · have p := perm_cons_erase m
    have l := p.length_eq
    rw [length_cons] at l
    obtain ⟨ys,g,d⟩ := take (xs.erase q) (by omega) (fun _ t => h _ (mem_of_mem_erase t))
    exact ⟨q::ys,(Perm.cons q g).trans p.symm,d⟩
  · apply skip xs len
    intro u t
    rcases mem_cons.mp (h u t) with e|e
    · exact False.elim (m (e ▸ t))
    · exact e
end Comb

def evenAlphabet : List Kind := [(0,2,2),(0,4,2),(1,1,0),(2,0,1)]
def oddAlphabet : List Kind := [(0,1,3),(0,3,3),(1,0,3),(1,2,3)]

abbrev xCode : Kind := (2,0,1)
abbrev aCode : Kind := (1,0,3)
abbrev extra : Kind := (1,4,3)

/-- Only two shifted entrances need a side condition. -/
inductive Entry (i : Bool) (es os : List Kind) : Prop where
  | ordinary : Handles i (es ++ os) → Entry i es os
  | five : i = true → es = [xCode,xCode] → os = [aCode,aCode,aCode] →
      Handles i [xCode,xCode,aCode,aCode,extra] → Entry i es os
  | seven : i = true → es = replicate 6 xCode → Entry i es os

def Complete (i : Bool) (ne no : Nat) :=
  Comb ne evenAlphabet (fun es => Comb no oddAlphabet (Entry i es))

end GracefulDiam6.SD62.TwoLane.OddDegree

