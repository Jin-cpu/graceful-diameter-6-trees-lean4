import GracefulDiam6.SD62FanCross

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Relay

variable {n q a b s t x y u v w z l r : Nat} {xs ys al ah bl bh ps : List Nat}

private theorem stepTwo {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ a, motive a → motive (a+2)) (a : Nat) : motive a := by
  suffices v : motive a ∧ motive (a+1) from v.1
  induction a with
  | zero => exact ⟨zero,one⟩
  | succ a ih => exact ⟨ih.2,more a ih.1⟩

/-- A run of even pairs followed by a run of odd pairs, both of
arbitrary length. For odd length the second run starts low. -/
theorem runs (la : al.length = a) (ha : ah.length = a)
    (lb : bl.length = q) (hb : bh.length = q)
    (pa : All Even al) (qa : All Even ah) (pb : All Odd bl) (qb : All Odd bh)
    (n x : Nat) :
    Reach n x (x+1) (price n true (x+1) al ++ price n false (x+1) ah ++
      price n true (x+1+a) bl ++ price n false (x+1+a) bh) := by
  induction a using stepTwo generalizing x al ah with
  | zero =>
    rw [eq_nil_of_length_eq_zero la,eq_nil_of_length_eq_zero ha]
    have p := ru lb hb pb qb (n := n) (x := x) (y := x+1) (ps := []) .stop
    simp only [append_nil] at p
    exact p.reorder perm_append_comm
  | one =>
    obtain ⟨u,rfl⟩ := length_eq_one_iff.mp la
    obtain ⟨v,rfl⟩ := length_eq_one_iff.mp ha
    have l := pa u mem_cons_self
    have h := qa v mem_cons_self
    have p := ur lb hb pb qb (n := n) (x := x+2) (y := x+1) (ps := []) .stop
    have g := p.firstTwoHigh (x := x) (v/2-1) (u/2)
    unfold Even at l h
    rw [show 2*(v/2-1)+2=v by omega,show 2*(u/2)=u by omega] at g
    apply g.reorder
    simp only [price,host,ite_true,Bool.false_eq_true,ite_false,append_nil,append_assoc]
    exact perm_append_comm_assoc ..
  | more a ih =>
    obtain ⟨u,ls,rfl,gu,sl,pl⟩ := uncons la pa
    obtain ⟨v,hs,rfl,gv,sh,ph⟩ := uncons ha qa
    obtain ⟨s,ls',rfl,gs,sl',pl'⟩ := uncons sl pl
    obtain ⟨t,hs',rfl,gt,sh',ph'⟩ := uncons sh ph
    have p := four (x := x) (y := x+1) (ih sl' sh' pl' ph' (x+2)) gv gu gt gs
    apply p.reorder
    simp only [price,host,ite_true,Bool.false_eq_true,ite_false,
      show x+2+1+a = x+1+(a+2) by omega]
    apply perm_iff_count.mpr
    intro d
    simp only [count_append]
    ac_rfl

/-- UURDRUU, the first and last two visits absorb independent even sizes. -/
theorem eoStart (hu : Even u) (hv : Even v) (hw : Odd w) (hs : Odd s) (ht : Odd t)
    (p : Reach n (x+2) (x+3) ps) :
    Reach n x x (replicate u x ++ (replicate v (x+2) ++
      (replicate w (x+1) ++ (replicate s (n-(x+1)) ++ (replicate t (n-(x+2)) ++ ps))))) := by
  have a := twoUp (y := x+1) p hv
  have b := (show Lane n true (x+1) (x+1) _ from a.oddR hs).down hw
  have c := twoUp (y := x) (show Reach n x (x+2) _ from b.right ht) hu
  apply c.reorder
  simp only [host,ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
  apply perm_iff_count.mpr
  intro d
  simp only [count_append]
  ac_rfl

/-- Positive even stars in the even row and one odd star per odd row.
The layout uses no direct leaves. -/
theorem eo (lx : xs.length = 2*a+2) (ly : ys.length = 2*q+3)
    (px : All Even xs) (py : All Odd ys) : Free (xs :: singles ys) := by
  obtain ⟨u,v,al,ah,rfl,hu,hv,la,ha,pa,qa⟩ := Duo.pair lx px
  obtain ⟨w,ys,rfl,hw,l,g⟩ := uncons (a := 2*q+2) ly py
  obtain ⟨s,t,bl,bh,rfl,hs,ht,lb,hb,pb,qb⟩ := Duo.pair l g
  intro T slots
  let n := T.numEdges
  let j := q+5+a
  have body := (Slots.star (n-2) (q+2) u).join ((Slots.star (n-2) (q+4) v).join
    ((Slots.strip (n-2) n true (q+5) al).join (Slots.strip (n-2) n false (q+5) ah)))
  have rest := (Forest.fan n true j (straight 3) bl).join (Forest.fan n false j (straight 2) bh)
  have tree := Forest.cons body (Forest.cons (Slots.star n (q+3) w)
    (Forest.cons (Slots.star (n-1) (n-(q+3)) s) (Forest.cons (Slots.star 1 (n-(q+4)) t) rest)))
  simp only [singles,map_cons,map_append] at slots tree
  have tail := runs la ha lb hb pa qa pb qb n (q+4)
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,fan,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := q+2) (y := q+2) (c := q+a+3)
  · simp only [join,attach,star,strip,owed,fan,la,ha,lb,hb]
    omega
  · have z := eoStart (x := q+2) hu hv hw hs ht tail
    simp only [join,attach,star,strip,owed,fan,append_assoc] at z ⊢
    apply z.reorder
    simp only [show q+2+2=q+4 by rfl,show q+2+1=q+3 by rfl,show q+4+1=q+5 by rfl,j]
    apply perm_iff_count.mpr
    intro d
    simp only [count_append]
    ac_rfl
  · intro i pos small outside
    change i ≤ n at small
    change i < q+a+3+q+2 ∨ n < i+q+2+(q+a+3) at outside
    simp (disch := omega) only [star,mark_join,mark_attach,mark_owed,mark_strip,
      mark_straight,inside,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < q+a+3 ∨ n < d+q+2+q+2+(q+a+3) at outside
    simp (disch := omega) only [star,weight_join,weight_attach,weight_owed,
      weightHL,weightHH,weight_root,weight_straight,
      Bool.not_false,Bool.not_true,inside,Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    simp only [dist_iff,stripe]
    omega

end Relay
end GracefulDiam6.SD62.Flex
