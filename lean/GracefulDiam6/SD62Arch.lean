import GracefulDiam6.SD62CrossRuns
import GracefulDiam6.SD62Ranges

/-! Two positive even-length rows of odd stars, a row of 4h+2 positive
even stars, one singleton even star and one empty row. The root at 4
and the slot at 2 exchange their usual order. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Arch

variable {a b h u v w i j f g n : Nat} {al ah bl bh el eh : List Nat}

theorem pay (la : al.length = a) (ha : ah.length = a)
    (lb : bl.length = b) (hb : bh.length = b)
    (le : el.length = 2*h) (he : eh.length = 2*h)
    (pa : All Odd al) (qa : All Odd ah) (pb : All Odd bl) (qb : All Odd bh)
    (pe : All Even el) (qe : All Even eh)
    (p : Even u) (q : Even v) (r : Even w)
    (hi : Odd i) (hj : Odd j) (hf : Odd f) (hg : Odd g) (n : Nat) :
    Reach n 2 1
      ((replicate i (n-3) ++ replicate j (n-(5+a+b)) ++
          (price n true 6 al ++ price n false 5 ah)) ++
       ((replicate f 3 ++ replicate g 5 ++
          (price n true (6+a) bl ++ price n false (5+a) bh)) ++
        ((replicate u (n-4) ++ replicate v (6+a+b+2*h) ++
          (price n true (6+a+b) el ++ price n false (6+a+b) eh)) ++ replicate w 2))) := by
  have last : Reach n (6+a+b+2*h) (5+a+b+2*h) (replicate v (6+a+b+2*h) ++ []) :=
    Lane.two (vertical := true) (other := 0) Lane.stop q rfl
  have e := turnCycle le he pe qe last
  rw [show 5+a+b+1 = 6+a+b by omega] at e
  rw [← show 5+a+b+1 = 6+a+b by omega] at e
  have e' := e.oddR hj
  rw [show 5+a+b+1 = 6+a+b by omega] at e'
  have br := ru lb hb pb qb e'
  have ar := ru la ha pa qa br
  have head : Lane n true 3 4 _ := Lane.across (show Lane n true 5 4 _ from ar.oddU hg) p
  have endp := Lane.two (vertical := true) (other := 0) (head.up hf |>.right hi) r rfl
  apply Reach.reorder (show Reach n 2 1 _ from endp)
  simp only [host,ite_true,ite_false,Bool.false_eq_true,Bool.not_true,
    replicate_zero,nil_append,append_nil,show (5:Nat)+1=6 by rfl,show 5+a+1=6+a by omega]
  apply perm_iff_count.mpr
  intro t
  simp only [count_append]
  ac_rfl

theorem free {xs ys es : List Nat}
    (lx : xs.length = 2*a+2) (ly : ys.length = 2*b+2) (lz : es.length = 4*h+2)
    (px : All Odd xs) (py : All Odd ys) (pz : All Even es) (r : Even w) :
    Free [[],xs,ys,es,[w]] := by
  obtain ⟨i,x,rfl,hi,l,gx⟩ := uncons (a := 2*a+1) lx px
  obtain ⟨j,x',rfl,hj,l',gx'⟩ := uncons (a := 2*a) l gx
  obtain ⟨al,ah,rfl,la,ha,pa,qa⟩ := split_list (a := a) (b := a) (by omega) gx'
  obtain ⟨f,y,rfl,hf,m,gy⟩ := uncons (a := 2*b+1) ly py
  obtain ⟨g,y',rfl,hg,m',gy'⟩ := uncons (a := 2*b) m gy
  obtain ⟨bl,bh,rfl,lb,hb,pb,qb⟩ := split_list (a := b) (b := b) (by omega) gy'
  obtain ⟨u,z,rfl,p,l,gz⟩ := uncons (a := 4*h+1) lz pz
  obtain ⟨v,s,rfl,q,ls,gs⟩ := uncons (a := 4*h) l gz
  obtain ⟨el,eh,rfl,le,he,pe,qe⟩ := split_list (a := 2*h) (b := 2*h) (by omega) gs
  intro T slots
  let n := T.numEdges
  have left := (Slots.star 1 (n-3) i).join ((Slots.star 1 (n-(5+a+b)) j).join
    ((Slots.strip 1 n true 6 al).join (Slots.strip 1 n false 5 ah)))
  have right := (Slots.star n 3 f).join ((Slots.star n 5 g).join
    ((Slots.strip n n true (6+a) bl).join (Slots.strip n n false (5+a) bh)))
  have center := (Slots.star (n-1) (n-4) u).join ((Slots.star (n-1) (6+a+b+2*h) v).join
    ((Slots.strip (n-1) n true (6+a+b) el).join (Slots.strip (n-1) n false (6+a+b) eh)))
  have tree := Forest.cons (Slots.nil (n-2)) (Forest.cons left (Forest.cons right
    (Forest.cons center (Forest.cons (Slots.star 4 2 w) Forest.nil))))
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb,le,he] at limit
  change _ ≤ n at limit
  apply forest.close (x := 2) (y := 1) (c := a+b+2*h+5)
  · simp only [join,attach,star,strip,owed,blank,la,ha,lb,hb,le,he]
    omega
  · have z := pay la ha lb hb le he pa qa pb qb pe qe p q r hi hj hf hg n
    simp only [join,attach,star,strip,owed,blank,append_nil,nil_append,append_assoc] at z ⊢
    exact z
  · intro i pos small outside
    change i ≤ n at small
    change i < a+b+2*h+5+2 ∨ n < i+1+(a+b+2*h+5) at outside
    simp only [star,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,le,he,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < a+b+2*h+5 ∨ n < d+2+1+(a+b+2*h+5) at outside
    simp (disch := omega) only [star,weight_join,weight_attach,weight_blank,weight_owed,
      weightLL,weightLH,weightHL,weightHH,weightNL,weightNH,weight_root,la,ha,lb,hb,le,he,or_false]
    simp only [dist_iff]
    omega

end Arch
end GracefulDiam6.SD62.Flex

