import GracefulDiam6.SD62Arch
import GracefulDiam6.SD62Merge
import GracefulDiam6.SD62Routes

/-! Four nonempty rows. Separate mixed rows by extracting a pair of
odd stars or a quadruple of even stars, then use the two explicit cuts. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane TwoLane.OddDegree

variable {x y z t : List Nat} {a b c d : Kind} {k l r : Nat}

theorem Routes.use4 (h : Routes r [a,b,c,d]) (p : FitsKind x a)
    (q : FitsKind y b) (v : FitsKind z c) (w : FitsKind t d) :
    Free (replicate r [] ++ [x,y,z,t]) :=
  h (.cons p (.cons q (.cons v (.cons w .nil))))

theorem Routes.four (solve : ∀ x y z t, FitsKind x a → FitsKind y b →
    FitsKind z c → FitsKind t d → Free (replicate r [] ++ [x,y,z,t])) :
    Routes r [a,b,c,d] := by
  intro rs h
  cases h with
  | cons p h =>
    cases h with
    | cons q h =>
      cases h with
      | cons v h =>
        cases h with
        | cons w h =>
          cases h
          exact solve _ _ _ _ p q v w

theorem liftO (p : FitsKind x (k,l,3)) (h : k < o x) : FitsKind x (k+2,l,3) := by
  simp only [FitsKind,Fits] at p ⊢
  exact ⟨⟨p.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem liftE (p : FitsKind x (k,l,3)) (h : l < e x) : FitsKind x (k,l+4,3) := by
  simp only [FitsKind,Fits] at p ⊢
  exact ⟨⟨p.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem fixedKind (p : FitsKind x (k,l,3)) (h : ¬ k < o x) (g : ¬ l < e x) :
    FitsKind x (k,l,0) := by
  simp only [FitsKind,Fits] at p ⊢
  exact ⟨p.1,by omega,by omega⟩

theorem pureEven (p : FitsKind x (0,l,3)) (h : ¬ 0 < o x) :
    All Even x ∧ x.length%4 = l%4 ∧ l ≤ x.length :=
  allEven (f := 2) ⟨p.1,fun _ => Nat.eq_zero_of_not_pos h,by simp⟩ (by decide)

theorem pureOdd (p : FitsKind x (k,0,3)) (h : ¬ 0 < e x) :
    All Odd x ∧ x.length%2 = k%2 ∧ k ≤ x.length :=
  allOdd (f := 1) ⟨p.1,by simp,fun _ => Nat.eq_zero_of_not_pos h⟩ (by decide)

theorem fixedLength (p : FitsKind x (k,l,0)) : x.length = k+l := by
  rw [← counts x,p.2.1 rfl,p.2.2 (by simp)]

namespace Four

theorem arch (mixed : Routes 1 [(2,0,3),(2,0,3),(2,2,3),(0,1,3)])
    (wet : Routes 1 [(2,0,3),(2,4,3),(0,2,3),(0,1,3)])
    (moreO : Routes 1 [(2,0,3),(2,0,3),(0,2,3),(2,1,3)])
    (moreE : Routes 1 [(2,0,3),(2,0,3),(0,2,3),(0,5,3)]) :
    Routes 1 [(2,0,3),(2,0,3),(0,2,3),(0,1,3)] := by
  apply Routes.four
  intro x y z t p q v w
  by_cases e₁ : 0 < e x
  · exact (wet.use4 q (liftE p e₁) v w).perm (.cons _ (.swap ..))
  by_cases e₂ : 0 < e y
  · exact wet.use4 p (liftE q e₂) v w
  by_cases o₃ : 0 < o z
  · exact mixed.use4 p q (liftO v o₃) w
  by_cases o₄ : 0 < o t
  · exact moreO.use4 p q v (liftO w o₄)
  by_cases e₄ : 1 < e t
  · exact moreE.use4 p q v (liftE w e₄)
  obtain ⟨pa,la,na⟩ := pureOdd p e₁
  obtain ⟨pb,lb,nb⟩ := pureOdd q e₂
  obtain ⟨pc,lc,nc⟩ := pureEven v o₃
  obtain ⟨pd,ld,nd⟩ := pureEven w o₄
  obtain ⟨u,rfl⟩ := length_eq_one_iff.mp (fixedLength (fixedKind w o₄ e₄))
  exact Arch.free (a := x.length/2-1) (b := y.length/2-1) (h := z.length/4)
    (by omega) (by omega) (by omega) pa pb pc (pd u mem_cons_self)

theorem merge (kind : k = 2 ∨ k = 4)
    (mixed : Routes 1 [(0,k,3),(2,k,3),(2,0,3),(1,0,3)])
    (wet : Routes 1 [(0,k,3),(0,k,3),(2,4,3),(1,0,3)])
    (long : Routes 1 [(0,k,3),(0,k,3),(4,0,3),(1,0,3)])
    (moreO : Routes 1 [(0,k,3),(0,k,3),(2,0,3),(3,0,3)])
    (moreE : Routes 1 [(0,k,3),(0,k,3),(2,0,3),(1,4,3)]) :
    Routes 1 [(0,k,3),(0,k,3),(2,0,3),(1,0,3)] := by
  apply Routes.four
  intro x y z t p q v w
  by_cases o₁ : 0 < o x
  · exact (mixed.use4 q (liftO p o₁) v w).perm (.cons _ (.swap ..))
  by_cases o₂ : 0 < o y
  · exact mixed.use4 p (liftO q o₂) v w
  by_cases e₃ : 0 < e z
  · exact wet.use4 p q (liftE v e₃) w
  by_cases o₃ : 2 < o z
  · exact long.use4 p q (liftO v o₃) w
  by_cases o₄ : 1 < o t
  · exact moreO.use4 p q v (liftO w o₄)
  by_cases e₄ : 0 < e t
  · exact moreE.use4 p q v (liftE w e₄)
  obtain ⟨pa,la,na⟩ := pureEven p o₁
  obtain ⟨pb,lb,nb⟩ := pureEven q o₂
  obtain ⟨pc,lc,nc⟩ := pureOdd v e₃
  obtain ⟨pd,ld,nd⟩ := pureOdd w e₄
  obtain ⟨u,rfl⟩ := length_eq_one_iff.mp (fixedLength (fixedKind w o₄ e₄))
  have sz := fixedLength (fixedKind v o₃ e₃)
  obtain ⟨i,s,rfl,hi,ls,ps⟩ := uncons (a := 1) sz pc
  obtain ⟨j,rfl⟩ := length_eq_one_iff.mp ls
  exact Merge.free (a := x.length/2-1) (b := y.length/2-1)
    (by omega) (by omega) (by omega) pa pb hi (ps j mem_cons_self) (pd u mem_cons_self)

theorem unequal (small : Routes 1 [(0,2,3),(0,4,3),(2,0,0),(1,0,3)])
    (wet : Routes 1 [(0,2,3),(0,4,3),(2,4,3),(1,0,3)])
    (long : Routes 1 [(0,2,3),(0,4,3),(4,0,3),(1,0,3)]) :
    Routes 1 [(0,2,3),(0,4,3),(2,0,3),(1,0,3)] := by
  apply Routes.four
  intro x y z t p q v w
  by_cases m : 0 < e z
  · exact wet.use4 p q (liftE v m) w
  by_cases n : 2 < o z
  · exact long.use4 p q (liftO v n) w
  exact small.use4 p q (fixedKind v n m) w

end Four
end GracefulDiam6.SD62.Flex

