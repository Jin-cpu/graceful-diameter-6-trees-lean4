import GracefulDiam6.SD62CrossRuns
import GracefulDiam6.SD62Ranges

/-! Two positive even rows with lengths congruent mod 4. After paying
two even stars in each row, their strips meet at a common junction,
so only the sum of the two remaining half lengths needs to be even. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Merge

variable {a b u v w z i j f n : Nat} {al ah bl bh : List Nat}

theorem pay (la : al.length = a) (ha : ah.length = a)
    (lb : bl.length = b) (hb : bh.length = b) (even : (a+b)%2 = 0)
    (pa : All Even al) (qa : All Even ah) (pb : All Even bl) (qb : All Even bh)
    (p : Even u) (q : Even v) (r : Even w) (s : Even z)
    (hi : Odd i) (hj : Odd j) (hf : Odd f) (n : Nat) :
    Reach n 1 3
      (replicate 1 0 ++ ((replicate u (n-5) ++ replicate v (n-(6+(a+b))) ++
          (price n true 5 al ++ price n false 6 ah)) ++
       ((replicate w 3 ++ replicate z (n-4) ++
          (price n true (5+a) bl ++ price n false (6+a) bh)) ++
        ((replicate i 4 ++ replicate j (n-3)) ++ replicate f 2)))) := by
  have last : Lane n true (4+(a+b)) (6+(a+b)) (replicate v (host n (!true) (6+(a+b))) ++ []) :=
    Lane.across Lane.stop q
  have tail : Reach n (4+2*((a+b)/2)) (6+2*((a+b)/2))
      (replicate v (n-(6+(a+b))) ++ []) := by
    rw [show 2*((a+b)/2)=a+b by omega]
    exact last
  have mid := cycle (s := (a+b)/2)
    (by rw [length_append,la,lb]; omega) (by rw [length_append,ha,hb]; omega)
    (pa.append pb) (qa.append qb) tail
  have up : Lane n false 5 4 _ := mid.oddU hi
  have left : Lane n true 2 5 _ := up.two p r.2
  have start := ((left.up hf).across s).up (size := 1) rfl |>.left hj
  apply Reach.reorder (show Reach n 1 3 _ from start)
  simp only [concat_price,ha,la,host,ite_true,ite_false,Bool.false_eq_true,Bool.not_true,
    append_nil,show (4:Nat)+1=5 by rfl, show (2:Nat)+1=3 by rfl]
  apply perm_iff_count.mpr
  intro t
  simp only [count_append]
  ac_rfl

theorem free {xs ys : List Nat}
    (lx : xs.length = 2*a+2) (ly : ys.length = 2*b+2) (even : (a+b)%2 = 0)
    (px : All Even xs) (py : All Even ys) (hi : Odd i) (hj : Odd j) (hf : Odd f) :
    Free [[],xs,ys,[i,j],[f]] := by
  obtain ⟨u,x,rfl,p,l,gx⟩ := uncons (a := 2*a+1) lx px
  obtain ⟨v,x',rfl,q,l',gx'⟩ := uncons (a := 2*a) l gx
  obtain ⟨al,ah,rfl,la,ha,pa,qa⟩ := split_list (a := a) (b := a) (by omega) gx'
  obtain ⟨w,y,rfl,r,m,gy⟩ := uncons (a := 2*b+1) ly py
  obtain ⟨z,y',rfl,s,m',gy'⟩ := uncons (a := 2*b) m gy
  obtain ⟨bl,bh,rfl,lb,hb,pb,qb⟩ := split_list (a := b) (b := b) (by omega) gy'
  intro T slots
  let n := T.numEdges
  have left := (Slots.star 1 (n-5) u).join ((Slots.star 1 (n-(6+(a+b))) v).join
    ((Slots.strip 1 n true 5 al).join (Slots.strip 1 n false 6 ah)))
  have right := (Slots.star (n-2) 3 w).join ((Slots.star (n-2) (n-4) z).join
    ((Slots.strip (n-2) n true (5+a) bl).join (Slots.strip (n-2) n false (6+a) bh)))
  have pair := (Slots.star n 4 i).join (Slots.star n (n-3) j)
  have tree := (Forest.cons left (Forest.cons right (Forest.cons pair
    (Forest.cons (Slots.star (n-1) 2 f) Forest.nil)))).defer
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := 1) (y := 3) (c := a+b+4)
  · simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb]
    omega
  · have z := pay la ha lb hb even pa qa pb qb p q r s hi hj hf n
    simp only [join,attach,star,strip,owed,blank,append_nil,append_assoc] at z ⊢
    exact z
  · intro i pos small outside
    change i ≤ n at small
    change i < a+b+4+1 ∨ n < i+3+(a+b+4) at outside
    simp only [star,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < a+b+4 ∨ n < d+1+3+(a+b+4) at outside
    simp (disch := omega) only [star,weight_join,weight_attach,weight_blank,weight_owed,
      weightLL,weightLH,weightHL,weightHH,weight_root,la,ha,lb,hb,or_false]
    simp only [dist_iff]
    omega

end Merge
end GracefulDiam6.SD62.Flex

