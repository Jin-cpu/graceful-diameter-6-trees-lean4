import GracefulDiam6.SD62FanCross

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Relay

variable {n q a b s t x y u v w z l r : Nat} {xs ys al ah bl bh ps : List Nat}

theorem triplePay (la : al.length = a+1) (ha : ah.length = a+1)
    (pa : All Odd al) (qa : All Odd ah)
    (hu : Even u) (hv : Even v) (hw : Even w) (hs : Even s) (ht : Even t) (n : Nat) :
    Reach n 2 2 (price n true 3 al ++ price n false 4 ah ++
      (replicate u (n-(5+a)) ++ (replicate v (4+a) ++ (replicate w 2 ++
        (replicate s (5+a) ++ replicate t (n-2)))))) := by
  have z := twoUp (x := 2+(a+1)+2) (y := 4+(a+1)) (ps := []) (n := n) .stop hs
  have endp := z.firstTwoHigh (x := 2+(a+1)) (u/2-1) (v/2)
  have step := ru la ha pa qa endp
  have path := (twoUp (y := 2) step hw).high (t/2)
  unfold Even at hu hv ht
  rw [show 2*(u/2-1)+2=u by omega,show 2*(v/2)=v by omega,show 2*(t/2)=t by omega,
    show 2+(a+1)+2=5+a by omega,show 4+(a+1)=5+a by omega,show 2+(a+1)+1=4+a by omega] at path
  apply path.reorder
  simp only [append_nil,show (2:Nat)+1=3 by rfl]
  apply perm_iff_count.mpr
  intro d
  simp only [count_append]
  ac_rfl

/-- The only nonsingleton odd row in this residual family has three entries. -/
theorem triple (lx : xs.length = 2*a+2) (px : All Odd xs)
    (hu : Even u) (hv : Even v) (hw : Even w) (hs : Even s) (ht : Even t) :
    Free [xs,[u],[v],[w,s,t]] := by
  obtain ⟨al,ah,rfl,la,ha,pa,qa⟩ := split_list (a := a+1) (b := a+1) (by omega) px
  intro T slots
  let n := T.numEdges
  have body := (Slots.strip (n-1) n true 3 al).join (Slots.strip (n-1) n false 4 ah)
  have last := (Slots.star n 2 w).join ((Slots.star n (5+a) s).join (Slots.star n (n-2) t))
  have tree := Forest.cons body (Forest.cons (Slots.star 1 (n-(5+a)) u)
    (Forest.cons (Slots.star (n-3) (4+a) v) (Forest.cons last Forest.nil)))
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,blank,la,ha] at limit
  change _ ≤ n at limit
  apply forest.close (x := 2) (y := 2) (c := 4+a)
  · simp only [join,attach,star,strip,owed,blank,la,ha]
    omega
  · have z := triplePay la ha pa qa hu hv hw hs ht n
    simp only [join,attach,star,strip,owed,blank,append_nil,append_assoc] at z ⊢
    exact z
  · intro i pos small outside
    change i ≤ n at small
    change i < 4+a+2 ∨ n < i+2+(4+a) at outside
    simp only [star,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < 4+a ∨ n < d+2+2+(4+a) at outside
    simp (disch := omega) only [star,weight_join,weight_attach,weight_blank,weight_owed,
      weightHL,weightHH,weight_root,la,ha,or_false]
    simp only [dist_iff]
    omega

end Relay
end GracefulDiam6.SD62.Flex
