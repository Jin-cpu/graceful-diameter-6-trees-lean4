import GracefulDiam6.SD62DuoPin

/-! One true center leaf is deferred. A real leaf of the star at n-3
is assigned label 1. The remaining even-star quadruples and odd-star
pairs can grow independently. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Duo

variable {a b : Nat} {xs ys : List Nat}

theorem o3 (lx : xs.length = 2*b+2) (ly : ys.length = 4*a+3)
    (px : All Odd xs) (py : All Even ys) : Free [[],[],[],xs,ys] := by
  obtain ⟨i,j,bl,bh,rfl,pi,pj,lb,hb,pb,qb⟩ := pair lx px
  obtain ⟨u,v,w,al,ah,rfl,p,q,r,la,ha,pa,qa⟩ := triple (a := 2*a) (by omega) py
  intro T slots
  let n := T.numEdges
  let k := 4+2*a
  have left := (Slots.star n 2 i).join ((Slots.star n 3 j).join
    ((Slots.strip n n true (k+1) bl).join (Slots.strip n n false (k+1) bh)))
  have right := (Slots.star (n-1) (n-2) u).join ((Slots.pin (n-1) (n-3) 1 v).join
    ((Slots.star (n-1) (n-k) w).join
      ((Slots.strip (n-1) n true 4 al).join (Slots.strip (n-1) n false 4 ah))))
  have tree := (Forest.cons (Slots.nil k) (Forest.cons (Slots.nil (n-(k+1+b)))
    (Forest.cons left (Forest.cons right Forest.nil)))).defer
  have tail : Reach n (k+1+b) (k+b) [] := .stop
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,pin,strip,owed,blank,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := 0) (y := 1) (c := k+b+1)
  · simp only [join,attach,star,pin,strip,owed,blank,la,ha,lb,hb]
    omega
  · have z := start la ha lb hb pa qa pb qb p q r pi pj (show k=4+2*a by rfl) tail
    simp only [join,attach,star,pin,strip,owed,blank,append_nil,nil_append,append_assoc] at z ⊢
    exact z
  · intro i pos small outside
    change i ≤ n at small
    change i < k+b+1+0 ∨ n < i+1+(k+b+1) at outside
    simp only [star,pin,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < k+b+1 ∨ n < d+0+1+(k+b+1) at outside
    simp (disch := omega) only [star,pin,weight_join,weight_attach,weight_blank,weight_owed,
      weightHL,weightHH,weightNL,weightNH,weight_root,la,ha,lb,hb,or_false]
    simp only [dist_iff]
    omega

theorem o5 (lx : xs.length = 2*b+2) (ly : ys.length = 4*a+5)
    (px : All Odd xs) (py : All Even ys) : Free [[],[],[],xs,ys] := by
  obtain ⟨i,j,bl,bh,rfl,pi,pj,lb,hb,pb,qb⟩ := pair lx px
  obtain ⟨s,ls,rfl,hs,l,g⟩ := uncons (a := 4*a+4) ly py
  obtain ⟨t,lt,rfl,ht,m,f⟩ := uncons (a := 4*a+3) l g
  obtain ⟨u,v,w,al,ah,rfl,p,q,r,la,ha,pa,qa⟩ := triple (a := 2*a) (by omega) f
  intro T slots
  let n := T.numEdges
  let k := 4+2*a
  have left := (Slots.star n 2 i).join ((Slots.star n 3 j).join
    ((Slots.strip n n true (k+1) bl).join (Slots.strip n n false (k+1) bh)))
  have core := (Slots.star (n-1) (n-2) u).join ((Slots.pin (n-1) (n-3) 1 v).join
    ((Slots.star (n-1) (n-k) w).join
      ((Slots.strip (n-1) n true 4 al).join (Slots.strip (n-1) n false 4 ah))))
  have right := (Slots.star (n-1) (k+1+b) s).join
    ((Slots.star (n-1) (n-(k+b+2)) t).join core)
  have tree := (Forest.cons (Slots.nil k) (Forest.cons (Slots.nil (n-(k+1+b)))
    (Forest.cons left (Forest.cons right Forest.nil)))).defer
  have tail := upRight (n := n) (x := k+1+b) (y := k+b) (ps := []) .stop hs ht
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,pin,strip,owed,blank,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := 0) (y := 1) (c := k+b+2)
  · simp only [join,attach,star,pin,strip,owed,blank,la,ha,lb,hb]
    omega
  · have z := start la ha lb hb pa qa pb qb p q r pi pj (show k=4+2*a by rfl) tail
    simp only [join,attach,star,pin,strip,owed,blank,append_nil,nil_append,append_assoc] at z ⊢
    apply z.reorder
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl
  · intro i pos small outside
    change i ≤ n at small
    change i < k+b+2+0 ∨ n < i+1+(k+b+2) at outside
    simp only [star,pin,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < k+b+2 ∨ n < d+0+1+(k+b+2) at outside
    simp (disch := omega) only [star,pin,weight_join,weight_attach,weight_blank,weight_owed,
      weightHL,weightHH,weightNL,weightNH,weight_root,la,ha,lb,hb,or_false]
    simp only [dist_iff]
    omega

theorem oe (lx : xs.length%2 = 0) (nz : 0 < xs.length) (ly : ys.length%2 = 1)
    (px : All Odd xs) (py : All Even ys) : Free [[],[],[],xs,ys] := by
  by_cases g : ys.length = 1
  · obtain ⟨v,rfl⟩ := length_eq_one_iff.mp g
    exact (o1 (a := xs.length/2-1) (by omega) px (py v mem_cons_self)).more
  by_cases h : ys.length%4 = 3
  · exact o3 (b := xs.length/2-1) (a := ys.length/4) (by omega) (by omega) px py
  · exact o5 (b := xs.length/2-1) (a := ys.length/4-1) (by omega) (by omega) px py

end Duo
end GracefulDiam6.SD62.Flex

