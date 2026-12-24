import GracefulDiam6.SD62DuoRuns

/-! Two opposite homogeneous rows. The even-length row consists of
positive even stars. Its length mod four sets the number of empty roots. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Duo

variable {a b : Nat} {xs ys : List Nat}

theorem e2 (lx : xs.length = 4*a+2) (ly : ys.length = 2*b+1)
    (px : All Even xs) (py : All Odd ys) : Free [[],xs,ys] := by
  obtain ⟨u,v,al,ah,rfl,p,q,la,ha,pa,qa⟩ :=
    pair (a := 2*a) (by omega) px
  obtain ⟨w,bl,bh,rfl,r,lb,hb,pb,qb⟩ := single ly py
  intro T slots
  let n := T.numEdges
  let j := 2+2*a
  have left := (Slots.star (n-1) 1 u).join ((Slots.star (n-1) (n-j) v).join
    ((Slots.strip (n-1) n true 2 al).join (Slots.strip (n-1) n false 2 ah)))
  have right := (Slots.star n (j+1+b) w).join
    ((Slots.strip n n true (j+1) bl).join (Slots.strip n n false (j+1) bh))
  have tree := Forest.cons (Slots.nil j) (Forest.cons left (Forest.cons right Forest.nil))
  have tail : Reach n (j+1+b) (j+b) (replicate w (j+1+b) ++ []) :=
    Reach.oddU .stop r
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := 1) (y := 0) (c := j+1+b)
  · simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb]
    omega
  · have z := body la ha lb hb pa qa pb qb p q (show j=2+2*a by rfl) tail
    simp only [join,attach,star,strip,owed,blank,append_nil,nil_append,append_assoc] at z ⊢
    apply z.reorder
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl
  · intro i pos small outside
    change i ≤ n at small
    change i < j+1+b+1 ∨ n < i+0+(j+1+b) at outside
    simp only [star,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < j+1+b ∨ n < d+1+0+(j+1+b) at outside
    simp (disch := omega) only [star,weight_join,weight_attach,weight_blank,weight_owed,
      weightHL,weightHH,weightNL,weightNH,weight_root,la,ha,lb,hb,or_false]
    simp only [dist_iff]
    omega

theorem e4 (lx : xs.length = 4*a+4) (ly : ys.length = 2*b+1)
    (px : All Even xs) (py : All Odd ys) : Free [[],[],[],xs,ys] := by
  obtain ⟨s,ls,rfl,hs,l,f⟩ := uncons (a := 4*a+3) lx px
  obtain ⟨t,lt,rfl,ht,l',g⟩ := uncons (a := 4*a+2) l f
  obtain ⟨u,v,al,ah,rfl,p,q,la,ha,pa,qa⟩ :=
    pair (a := 2*a) (by omega) g
  obtain ⟨w,bl,bh,rfl,r,lb,hb,pb,qb⟩ := single ly py
  intro T slots
  let n := T.numEdges
  let j := 2+2*a
  have core := (Slots.star (n-1) 1 u).join ((Slots.star (n-1) (n-j) v).join
    ((Slots.strip (n-1) n true 2 al).join (Slots.strip (n-1) n false 2 ah)))
  have left := (Slots.star (n-1) (j+1+b) s).join
    ((Slots.star (n-1) (n-(j+b+2)) t).join core)
  have right := (Slots.star n (j+1+b+2) w).join
    ((Slots.strip n n true (j+1) bl).join (Slots.strip n n false (j+1) bh))
  have tree := Forest.cons (Slots.nil j) (Forest.cons (Slots.nil (j+b+2))
    (Forest.cons (Slots.nil (n-(j+1+b))) (Forest.cons left (Forest.cons right Forest.nil))))
  have endp : Reach n (j+1+b+2) (j+b+2) (replicate w (j+1+b+2) ++ []) :=
    Reach.oddU .stop r
  have tail := upRight endp hs ht
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := 1) (y := 0) (c := j+3+b)
  · simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb]
    omega
  · have z := body la ha lb hb pa qa pb qb p q (show j=2+2*a by rfl) tail
    simp only [join,attach,star,strip,owed,blank,append_nil,nil_append,append_assoc] at z ⊢
    apply z.reorder
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl
  · intro i pos small outside
    change i ≤ n at small
    change i < j+3+b+1 ∨ n < i+0+(j+3+b) at outside
    simp only [star,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < j+3+b ∨ n < d+1+0+(j+3+b) at outside
    simp (disch := omega) only [star,weight_join,weight_attach,weight_blank,weight_owed,
      weightHL,weightHH,weightNL,weightNH,weight_root,la,ha,lb,hb,or_false]
    simp only [dist_iff]
    omega

theorem eo (lx : xs.length%2 = 0) (nz : 0 < xs.length) (ly : ys.length%2 = 1)
    (px : All Even xs) (py : All Odd ys) : Free [[],[],[],xs,ys] := by
  by_cases g : xs.length%4 = 2
  · exact (e2 (a := xs.length/4) (b := ys.length/2) (by omega) (by omega) px py).more.more
  · exact e4 (a := xs.length/4-1) (b := ys.length/2) (by omega) (by omega) px py

end Duo
end GracefulDiam6.SD62.Flex

