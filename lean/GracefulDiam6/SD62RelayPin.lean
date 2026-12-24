import GracefulDiam6.SD62FanCross

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Relay

variable {n q a b s t x y u v w z l r : Nat} {xs ys al ah bl bh ps : List Nat}

theorem pinnedEnd (hu : Odd u) (hv : Odd v) (hw : Odd w)
    (hs : Even s) (ht : Even t) (hl : Even l) (hr : Even r)
    (tail : Reach n (x+3) (x+5) ps) :
    Reach n x (x+1) (replicate u (n-(x+3)) ++ (replicate v (n-(x+4)) ++
      (replicate w (n-(x+2)) ++ (replicate s (x+3) ++ (replicate t (x+2) ++
      (replicate l (x+1) ++ (replicate r (n-(x+1)) ++ ps))))))) := by
  have base : Lane n true (x+3) (x+5) ps := tail
  have right := ((((base.two (other := 0) hs rfl).right hu).down (OddDegree.even_sub_odd ht)).right hv)
  have left := (((right.two (other := 0) hl rfl).left hw).up (show Odd 1 from rfl)).across hr
  apply Reach.reorder (show Reach n x (x+1) _ from left)
  rw [OddDegree.split_even_bill ht (x+2)]
  simp only [host,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,
    replicate_zero,nil_append]
  apply perm_iff_count.mpr
  intro d
  simp only [count_append]
  ac_rfl

theorem pinnedPay (par : q%2 = 0)
    (la : al.length = a) (ha : ah.length = a)
    (lb : bl.length = q) (hb : bh.length = q)
    (pa : All Odd al) (qa : All Odd ah) (pb : All Even bl) (qb : All Even bh)
    (hu : Odd u) (hv : Odd v) (hw : Odd w)
    (hs : Even s) (ht : Even t) (hl : Even l) (hr : Even r) (n : Nat) :
    Reach n (q+3) (q+4)
      (replicate u (n-(2*q+6)) ++ replicate v (n-(2*q+7)) ++
       price n true (2*q+7) al ++ price n false (2*q+8) ah ++
       (replicate w (n-(2*q+5)) ++ (replicate s (2*q+6) ++ (replicate t (2*q+5) ++
        (replicate l (2*q+4) ++ (replicate r (n-(2*q+4)) ++
        (price n true (q+4) bl ++ price n false (q+4) bh))))))) := by
  let j := q+3+2*(q/2)
  have tail := ru la ha pa qa (n := n) (x := j+3) (y := j+5) (ps := []) .stop
  have mid := pinnedEnd (x := j) hu hv hw hs ht hl hr tail
  rw [show j+1 = q+4+2*(q/2) by omega] at mid
  have path := cycle (x := q+3) (y := q+4) (s := q/2) (by omega) (by omega) pb qb mid
  apply path.reorder
  simp only [append_nil,show q+4+2*(q/2)=2*q+4 by omega,show j+2=2*q+5 by omega,
    show j+3=2*q+6 by omega,show j+4=2*q+7 by omega,show j+5=2*q+8 by omega,
    show q+3+1=q+4 by rfl,show 2*q+6+1 = 2*q+7 by rfl]
  apply perm_iff_count.mpr
  intro d
  simp only [count_append]
  ac_rfl

private theorem pinnedWeights (la : al.length = a) (ha : ah.length = a)
    (lb : bl.length = q) (hb : bh.length = q) (limit : 14+4*q+2*a ≤ n)
    (u v w s t l r d : Nat) (pos : 0 < d) (small : d ≤ n)
    (outside : d < q+a+4 ∨ n < d+q+3+q+4+(q+a+4)) :
    Weighed
      (join (attach 0 (q+3) (join (star (q+3) (n-(2*q+6)) u)
        (join (star (q+3) (n-(2*q+7)) v)
          (join (strip (q+3) n true (2*q+7) al) (strip (q+3) n false (2*q+8) ah)))))
      (join (attach 0 (n-(q+3)) (pin (n-(q+3)) (n-(2*q+5)) (q+2) w))
      (join (attach 0 (n-(q+2)) (star (n-(q+2)) (2*q+6) s))
      (join (attach 0 (n-(q+1)) (star (n-(q+1)) (2*q+5) t))
      (join (attach 0 (n-q) (star (n-q) (2*q+4) l))
      (join (attach 0 (q+1) (star (q+1) (n-(2*q+4)) r))
      (join (fan n true (q+4) (straight 0) bl) (fan n false (q+4) (straight 1) bh)))))))) d := by
  simp (disch := omega) only [star,pin,weight_join,weight_attach,weight_owed,
    weightLL,weightLH,weight_root,weight_straight,
    Bool.not_false,Bool.not_true,inside,Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
  simp only [dist_iff]
  have mid : q+4+d ≤ n → n < q+4+d+2*q →
      stripe n (0+(q+4)) q d ∨ stripe n (1+(q+4)) q d := by
    rw [show 0+(q+4) = q+4 by omega,show 1+(q+4) = q+4+1 by omega]
    exact fun l u => stripes.mpr ⟨l,u⟩
  by_cases m : q+4+d ≤ n ∧ n < q+4+d+2*q
  · rcases mid m.1 m.2 with h'|h' <;> simp only [h',or_true,true_or]
  omega

private theorem pinnedLabels (la : al.length = a) (ha : ah.length = a)
    (lb : bl.length = q) (hb : bh.length = q) (limit : 14+4*q+2*a ≤ n)
    (u v w s t l r d : Nat) (pos : 0 < d) (small : d ≤ n)
    (outside : d < q+a+4+q+3 ∨ n < d+q+4+(q+a+4)) :
    Marked
      (join (attach 0 (q+3) (join (star (q+3) (n-(2*q+6)) u)
        (join (star (q+3) (n-(2*q+7)) v)
          (join (strip (q+3) n true (2*q+7) al) (strip (q+3) n false (2*q+8) ah)))))
      (join (attach 0 (n-(q+3)) (pin (n-(q+3)) (n-(2*q+5)) (q+2) w))
      (join (attach 0 (n-(q+2)) (star (n-(q+2)) (2*q+6) s))
      (join (attach 0 (n-(q+1)) (star (n-(q+1)) (2*q+5) t))
      (join (attach 0 (n-q) (star (n-q) (2*q+4) l))
      (join (attach 0 (q+1) (star (q+1) (n-(2*q+4)) r))
      (join (fan n true (q+4) (straight 0) bl) (fan n false (q+4) (straight 1) bh)))))))) d := by
  simp (disch := omega) only [star,pin,mark_join,mark_attach,mark_owed,mark_strip,
    mark_straight,inside,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true,la,ha,lb,hb,or_false]
  omega

/-- A pinned leaf for a row of 2a+2 odd stars with 4h+5 single even stars. -/
theorem pinned (par : q%2 = 0)
    (lx : xs.length = 2*a+2) (ly : ys.length = 2*q+5)
    (px : All Odd xs) (py : All Even ys) : Free (xs :: singles ys) := by
  obtain ⟨u,v,al,ah,rfl,hu,hv,la,ha,pa,qa⟩ := Duo.pair lx px
  obtain ⟨w,ys,rfl,hw,m₁,g₁⟩ := uncons (a := 2*q+4) ly py
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw.1)
  have hw' : Odd w := by unfold Odd; unfold Even at hw; omega
  obtain ⟨s,ys,rfl,hs,m₂,g₂⟩ := uncons (a := 2*q+3) m₁ g₁
  obtain ⟨t,ys,rfl,ht,m₃,g₃⟩ := uncons (a := 2*q+2) m₂ g₂
  obtain ⟨l,r,bl,bh,rfl,hl,hr,lb,hb,pb,qb⟩ := Duo.pair m₃ g₃
  intro T slots
  let n := T.numEdges
  have body := (Slots.star (q+3) (n-(2*q+6)) u).join ((Slots.star (q+3) (n-(2*q+7)) v).join
    ((Slots.strip (q+3) n true (2*q+7) al).join (Slots.strip (q+3) n false (2*q+8) ah)))
  have rest := (Forest.fan n true (q+4) (straight 0) bl).join
    (Forest.fan n false (q+4) (straight 1) bh)
  have tree := Forest.cons body (Forest.cons (Slots.pin (n-(q+3)) (n-(2*q+5)) (q+2) w)
    (Forest.cons (Slots.star (n-(q+2)) (2*q+6) s)
    (Forest.cons (Slots.star (n-(q+1)) (2*q+5) t)
    (Forest.cons (Slots.star (n-q) (2*q+4) l)
    (Forest.cons (Slots.star (q+1) (n-(2*q+4)) r) rest)))))
  simp only [singles,map_cons,map_append] at slots tree
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,pin,strip,owed,fan,la,ha,lb,hb] at limit
  change _ ≤ n at limit
  apply forest.close (x := q+3) (y := q+4) (c := q+a+4)
  · simp only [join,attach,star,pin,strip,owed,fan,la,ha,lb,hb]
    omega
  · have z := pinnedPay par la ha lb hb pa qa pb qb hu hv hw' hs ht hl hr n
    simp only [join,attach,star,pin,strip,owed,fan,append_assoc] at z ⊢
    exact z
  · exact pinnedLabels la ha lb hb (n := n) (by omega) u v w s t l r
  · exact pinnedWeights la ha lb hb (n := n) (by omega) u v w s t l r

end Relay
end GracefulDiam6.SD62.Flex
