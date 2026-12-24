import GracefulDiam6.SDFourRoutes

/-! A run of arbitrary pairs read with the low line first. Two terminal
patterns for a row of 4h+2 or 4h+4 even stars beside 2b+1 odd stars. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover

variable {n x y a b s i j u v w : Nat} {lo hi ps al ah bl bh : List Nat}

theorem ur (ll : lo.length = s) (lh : hi.length = s)
    (l : All Odd lo) (h : All Odd hi) (tail : Reach n (x+s) (y+s) ps) :
    Reach n x y (price n true x lo ++ price n false (y+1) hi ++ ps) := by
  induction s generalizing lo hi x y with
  | zero =>
    rw [eq_nil_of_length_eq_zero ll,eq_nil_of_length_eq_zero lh]
    exact tail
  | succ s ih =>
    obtain ⟨u,ls,rfl,gu,sl,pl⟩ := uncons ll l
    obtain ⟨v,hs,rfl,gv,sh,ph⟩ := uncons lh h
    rw [show x+(s+1) = x+1+s by omega, show y+(s+1) = y+1+s by omega] at tail
    have p := ((ih sl sh pl ph tail).oddR gv).oddU gu
    apply p.reorder
    simp only [price,host,Bool.false_eq_true,ite_false,ite_true]
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl

theorem twoUp (h : Reach n x (y+2) ps) (p : Even u) :
    Reach n x y (replicate u x ++ ps) :=
  Lane.two (vertical := true) (level := y) (other := 0) h p rfl

theorem twoRight (h : Reach n (x+2) y ps) (p : Even u) :
    Reach n x y (replicate u (n-y) ++ ps) :=
  Lane.across (vertical := true) (col := x) h p

theorem upRight (h : Reach n (x+2) (y+2) ps) (p : Even u) (q : Even v) :
    Reach n x y (replicate u x ++ (replicate v (n-(y+2)) ++ ps)) :=
  twoUp (twoRight h q) p

namespace Duo

theorem body (la : al.length = 2*a) (ha : ah.length = 2*a)
    (lb : bl.length = b) (hb : bh.length = b)
    (pa : All Even al) (qa : All Even ah) (pb : All Odd bl) (qb : All Odd bh)
    (p : Even u) (q : Even v) (jval : j = 2+2*a)
    (tail : Reach n (j+1+b) (j+b) ps) :
    Reach n 1 0 (replicate u 1 ++ replicate v (n-j) ++
      (price n true 2 al ++ price n false 2 ah) ++
      (price n true (j+1) bl ++ price n false (j+1) bh) ++ ps) := by
  have b₁ := ur lb hb pb qb tail
  rw [show j+1=1+2*a+2 by omega] at b₁
  have b₂ := twoRight b₁ q
  rw [jval] at b₂
  have z := twoUp (cycle la ha pa qa b₂) p
  apply z.reorder
  simp only [jval,show (1:Nat)+1=2 by rfl,show 2+2*a+1=1+2*a+2 by omega]
  apply perm_iff_count.mpr
  intro t
  simp only [count_append]
  ac_rfl

theorem pair {xs : List Nat} {P : Nat → Prop} (l : xs.length = 2*a+2)
    (p : All P xs) : ∃ u v lo hi, xs = u::v::(lo++hi) ∧ P u ∧ P v ∧
    lo.length = a ∧ hi.length = a ∧ All P lo ∧ All P hi := by
  obtain ⟨u,x,rfl,hu,t,q⟩ := uncons (a := 2*a+1) l p
  obtain ⟨v,y,rfl,hv,s,r⟩ := uncons (a := 2*a) t q
  obtain ⟨lo,hi,rfl,sa,sb,pl,ph⟩ := split_list (a := a) (b := a) (by omega) r
  exact ⟨u,v,lo,hi,rfl,hu,hv,sa,sb,pl,ph⟩

theorem single {xs : List Nat} (l : xs.length = 2*a+1)
    (p : All Odd xs) : ∃ u lo hi, xs = u::(lo++hi) ∧ Odd u ∧
    lo.length = a ∧ hi.length = a ∧ All Odd lo ∧ All Odd hi := by
  obtain ⟨u,x,rfl,hu,t,q⟩ := uncons (a := 2*a) l p
  obtain ⟨lo,hi,rfl,sa,sb,pl,ph⟩ := split_list (a := a) (b := a) (by omega) q
  exact ⟨u,lo,hi,rfl,hu,sa,sb,pl,ph⟩

end Duo
end GracefulDiam6.SD62.Flex

