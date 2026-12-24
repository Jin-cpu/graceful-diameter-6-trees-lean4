import GracefulDiam6.SD62Recall

/-! Frequency refinements for the three-row ending. The guard always
refers to the actual rows, so changing representatives is harmless. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree.Recall
open List Prefix Flex
variable {a b x y z : List Nat} {rs os ps ss ts : Rows} {i : Bool} {j k n m : Nat}
variable {q : Kind} {qs cs ds : List Kind}

theorem Finish.split (tiny : Finish ((m,n,0)::qs))
    (odd : Finish ((m+2,n,3)::qs)) (even : Finish ((m,n+4,2)::qs)) :
    Finish ((m,n,3)::qs) := by
  intro rs ps h p d
  cases h with
  | @cons _ r _ rs g u =>
    by_cases large : m < o r
    · apply odd (.cons _ u) p d
      simp only [FitsKind,Fits] at g ⊢
      exact ⟨⟨g.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
    by_cases eLarge : n < e r
    · apply even (.cons _ u) p d
      simp only [FitsKind,Fits] at g ⊢
      exact ⟨⟨g.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
    · apply tiny (.cons _ u) p d
      simp only [FitsKind,Fits] at g ⊢
      exact ⟨g.1,by omega,by omega⟩

theorem Finish.dry (small : Finish ((2,0,1)::qs)) (big : Finish ((2,4,3)::qs)) :
    Finish ((2,0,3)::qs) := by
  intro rs ps h p d
  cases h with
  | @cons _ r _ rs g u =>
    by_cases z : e r = 0
    · exact small (.cons ⟨g.1,by simp,fun _ => z⟩ u) p d
    · exact big (.cons (One.raise_p g z) u) p d

theorem Finish.pure (small : Finish ((0,m,2)::qs)) (big : Finish ((2,m,3)::qs)) :
    Finish ((0,m,3)::qs) := by
  intro rs ps h p d
  cases h with
  | @cons _ r _ rs g u =>
    by_cases z : o r = 0
    · exact small (.cons ⟨g.1,fun _ => z,by simp⟩ u) p d
    · apply big (.cons _ u) p d
      simp only [FitsKind,Fits] at g ⊢
      exact ⟨⟨g.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

def Complete := Comb 1 One.alphabet fun es => Comb 3 oddAlphabet fun os => Finish (es ++ os)

theorem conclude (all : Complete) (good : EvenRow x)
    (odd : ∀ u ∈ os, OddRow u) (len : os.length = 2*n+3) : Three (x::os) := by
  obtain ⟨rs,ps,g,l,e,guard⟩ := keep odd len
  have h : ∀ z ∈ rs ++ ps, OddRow z := fun z m => odd _ (g.mem_iff.mp m)
  have a : ∀ z ∈ rs, OddRow z := fun z m => h _ (mem_append_left _ m)
  have size := g.length_eq.trans len
  rw [length_append] at size
  have p : Pack ps := ⟨fun z m => h _ (mem_append_right _ m),by omega,e⟩
  obtain ⟨q,m,f⟩ := One.kind good
  obtain ⟨c,u,b⟩ := classify odd_kind a
  obtain ⟨es,pe,w⟩ := all [q] rfl (by simpa using m)
  obtain ⟨d,pd,t⟩ := w c (u.length.symm.trans l) b
  have ready : Finish ([q] ++ c) := t.perm (pe.append pd)
  have eq : (x::rs).filter (fun x => x.length%2 == 1) = rs := by
    have z : rs.filter (fun x => x.length%2 == 1) = rs :=
      filter_eq_self.mpr (fun z hz => beq_iff_eq.mpr (a z hz).2)
    simp only [filter_cons,good.2.2,z]
    rfl
  have sol := ready (.cons f u) p (eq.symm ▸ guard)
  exact sol.perm (.cons x g)

end GracefulDiam6.SD62.TwoLane.OddDegree.Recall
