import GracefulDiam6.SD62DuoRuns

/-! The pinned leaf of TwoDeep on an arbitrary profile, and a common
payment prefix for the longer even-star rows. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Duo

variable {n a b i j u v w k : Nat} {al ah bl bh ps : List Nat}

theorem o1 {xs : List Nat} (l : xs.length = 2*a+2) (p : All Odd xs) (q : Even v) :
    Free [[],[],xs,[v]] := by
  obtain ⟨i,j,lo,hi,rfl,pi,pj,ll,lh,pl,ph⟩ := pair l p
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt q.1)
  have pu : Odd u := by unfold Odd; unfold Even at q; omega
  intro T slots
  let n := T.numEdges
  have left := (Slots.star 1 (n-4) i).join ((Slots.star 1 (n-(5+a)) j).join
    ((Slots.strip 1 n true 3 lo).join (Slots.strip 1 n false 5 hi)))
  have tree := Forest.cons (Slots.nil (n-1)) (Forest.cons (Slots.nil (n-3))
    (Forest.cons left (Forest.cons (Slots.pin n 2 (n-2) u) Forest.nil)))
  have tail : Reach n (2+a) (5+a) (replicate j (n-(5+a)) ++ []) :=
    Reach.oddR .stop pj
  have mid := ru ll lh pl ph tail
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,pin,strip,owed,blank,ll,lh] at limit
  change _ ≤ n at limit
  apply forest.close (x := 1) (y := 4) (c := a+2)
  · simp only [join,attach,star,pin,strip,owed,blank,ll,lh]
    omega
  · have z := (mid.oddU pu).oddR pi
    simp only [join,attach,star,pin,strip,owed,blank,append_nil,nil_append,append_assoc] at z ⊢
    apply z.reorder
    simp only [show (2:Nat)+1=3 by rfl]
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl
  · intro i pos small outside
    change i ≤ n at small
    change i < a+2+1 ∨ n < i+4+(a+2) at outside
    simp only [star,pin,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,ll,lh,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < a+2 ∨ n < d+1+4+(a+2) at outside
    simp (disch := omega) only [star,pin,weight_join,weight_attach,weight_blank,weight_owed,
      weightLL,weightLH,weight_root,ll,lh,or_false]
    simp only [dist_iff]
    omega

theorem start (la : al.length = 2*a) (ha : ah.length = 2*a)
    (lb : bl.length = b) (hb : bh.length = b)
    (pa : All Even al) (qa : All Even ah) (pb : All Odd bl) (qb : All Odd bh)
    (p : Even u) (q : Odd v) (r : Even w) (pi : Odd i) (pj : Odd j)
    (kv : k = 4+2*a) (tail : Reach n (k+1+b) (k+b) ps) :
    Reach n 0 1 (replicate 1 0 ++ (replicate i 2 ++ (replicate j 3 ++
      (price n true (k+1) bl ++ (price n false (k+1) bh ++
       (replicate u (n-2) ++ (replicate v (n-3) ++ (replicate w (n-k) ++
        (price n true 4 al ++ (price n false 4 ah ++ ps)))))))))) := by
  have l := ur lb hb pb qb tail
  rw [show k+1=3+2*a+2 by omega] at l
  have m := twoRight l r
  rw [kv] at m
  have n₁ := cycle la ha pa qa m
  have z := (twoRight (((n₁.oddU pj).oddR q).oddU pi) p).oddU (a := 1) rfl
  apply z.reorder
  simp only [kv,show (3:Nat)+1=4 by rfl,show 4+2*a+1=3+2*a+2 by omega]
  apply perm_iff_count.mpr
  intro t
  simp only [count_append]
  ac_rfl

theorem triple {xs : List Nat} (l : xs.length = 2*a+3) (p : All Even xs) :
    ∃ u v w lo hi, xs = u::(v+1)::w::(lo++hi) ∧ Even u ∧ Odd v ∧ Even w ∧
      lo.length = a ∧ hi.length = a ∧ All Even lo ∧ All Even hi := by
  obtain ⟨u,t,rfl,hu,m,g⟩ := uncons (a := 2*a+2) l p
  obtain ⟨v,w,lo,hi,rfl,hv,hw,ll,lh,pl,ph⟩ := pair m g
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv.1)
  exact ⟨u,s,w,lo,hi,rfl,hu,by unfold Even at hv; unfold Odd; omega,hw,ll,lh,pl,ph⟩

end Duo
end GracefulDiam6.SD62.Flex

