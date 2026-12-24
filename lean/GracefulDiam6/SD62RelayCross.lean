import GracefulDiam6.SD62FanCross

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Relay

variable {n q a b s t x y u v w z l r : Nat} {xs ys al ah bl bh ps : List Nat}

theorem crossedPay (par : q%2 = 0)
    (la : al.length = a+1) (ha : ah.length = a+1)
    (lb : bl.length = q) (hb : bh.length = q)
    (pa : All Odd al) (qa : All Odd ah) (pb : All Even bl) (qb : All Even bh)
    (hu : Even u) (hv : Even v) (hw : Even w) (n : Nat) :
    Reach n (q+1) (q+3) (price n true (2*q+4) al ++ price n false (2*q+5) ah ++
      (replicate u (q+3) ++ (replicate v (n-(q+3)) ++ (replicate w (n-(2*q+6+a)) ++
        (price n true (q+4) bl ++ price n false (q+5) bh))))) := by
  have last : Reach n (q+3+q+(a+1)) (q+5+q+(a+1))
      (replicate w (n-(q+5+q+(a+1))) ++ []) := twoRight .stop hw
  have g := ru la ha pa qa last
  have l : bl.length = 2*(q/2) := by omega
  have h : bh.length = 2*(q/2) := by omega
  rw [show q+3+q = q+3+2*(q/2) by omega,show q+5+q = q+5+2*(q/2) by omega] at g
  have mid := cycle l h pb qb g
  have path := bend (x := q+1) (y := q+3) mid hv hu
  apply path.reorder
  simp only [append_nil,show 2*q+5+(a+1)=2*q+6+a by omega,
    show q+3+2*(q/2)+1=2*q+4 by omega,show q+5+2*(q/2)=2*q+5 by omega,
    show q+1+2=q+3 by rfl,show q+3+1=q+4 by rfl]
  apply perm_iff_count.mpr
  intro d
  simp only [count_append]
  ac_rfl

/-- One row of 2a+2 odd stars and 4h+3 singleton even stars.
Two direct leaves separate the root and slot intervals. -/
theorem crossed (par : q%2 = 0)
    (lx : xs.length = 2*a+2) (ly : ys.length = 2*q+3)
    (px : All Odd xs) (py : All Even ys) : Free ([] :: [] :: xs :: singles ys) := by
  obtain ⟨al,ah,rfl,la,ha,pa,qa⟩ := split_list (a := a+1) (b := a+1) (by omega) px
  obtain ⟨u,ys,rfl,hu,l,g⟩ := uncons (a := 2*q+2) ly py
  obtain ⟨v,w,bl,bh,rfl,hv,hw,lb,hb,pb,qb⟩ := Duo.pair l g
  intro T slots
  let n := T.numEdges
  have body := (Slots.strip (n-(q+2)) n true (2*q+4) al).join
    (Slots.strip (n-(q+2)) n false (2*q+5) ah)
  have rest := (Forest.fan n true (q+4) (straight 2) bl).join
    (Forest.fan n false (q+5) cross bh)
  have tree := Forest.cons (Slots.nil (n-1)) (Forest.cons (Slots.nil (n-(q+4)))
    (Forest.cons body (Forest.cons (Slots.star n (q+3) u)
    (Forest.cons (Slots.star 2 (n-(q+3)) v)
    (Forest.cons (Slots.star (q+1) (n-(2*q+6+a)) w) rest)))))
  simp only [singles,map_cons,map_append] at slots tree
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,blank,fan,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := q+1) (y := q+3) (c := q+a+4)
  · simp only [join,attach,star,strip,owed,blank,fan,la,ha,lb,hb]
    omega
  · have z := crossedPay par la ha lb hb pa qa pb qb hu hv hw n
    simp only [join,attach,star,strip,owed,blank,fan,nil_append,append_assoc] at z ⊢
    exact z
  · intro i pos small outside
    change i ≤ n at small
    change i < q+a+4+q+1 ∨ n < i+q+3+(q+a+4) at outside
    simp (disch := omega) only [star,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,
      mark_straight,mark_cross,used,inside,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < q+a+4 ∨ n < d+q+1+q+3+(q+a+4) at outside
    simp (disch := omega) only [star,weight_join,weight_attach,weight_blank,weight_owed,
      weightHL,weightHH,weight_root,weight_straight,weight_cross,
      Bool.not_true,inside,Bool.false_eq_true,ite_false,la,ha,lb,hb,or_false]
    have low : d < q+a+4 → used q d ∨ d = 2 ∨ d = q+1 ∨
        (2*q+5 ≤ q+2+d ∧ q+2+d < 2*q+5+(a+1)) := by
      unfold used
      omega
    have mid : q+6+d ≤ n → n < q+6+d+2*q →
        stripe n (2+(q+4)) q d ∨ stripe n (q+5+2) q d := by
      rw [show 2+(q+4) = q+6 by omega,show q+5+2 = q+6+1 by omega]
      exact fun l u => stripes.mpr ⟨l,u⟩
    simp only [dist_iff]
    rcases outside with h|h
    · rcases low h with h'|h'
      · simp only [h',or_true,true_or]
      omega
    · by_cases m : q+6+d ≤ n ∧ n < q+6+d+2*q
      · rcases mid m.1 m.2 with h'|h' <;> simp only [h',or_true,true_or]
      omega

end Relay
end GracefulDiam6.SD62.Flex
