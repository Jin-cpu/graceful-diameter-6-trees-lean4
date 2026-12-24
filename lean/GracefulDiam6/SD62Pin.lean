import GracefulDiam6.SD62Twin

/-! A singleton positive even star, two more positive even stars in
one row and any positive even number of odd stars in another. Reserve
one actual leaf of the pair before the final walk. No direct leaves needed. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
namespace Pin

variable {n s u v w : Nat} {al ah : List Nat}

theorem pay (la : al.length = s) (ha : ah.length = s)
    (pa : All Odd al) (qa : All Odd ah) (a : Odd u) (b : Even v)
    (c : Even w) (p q n : Nat) (hp : Odd p) (hq : Odd q) :
    Reach n 1 3
      ((price n true 4 al ++ price n false 6 ah) ++
        ((replicate p (n-4) ++ replicate q (n-5)) ++
        ((replicate u 2 ++ replicate v 3) ++ replicate w (n-3)))) := by
  have g : Reach n 3 6 (price n false 6 ah ++ price n true 4 al) := by
    simpa only [append_nil] using ru la ha pa qa (n := n) (x := 3) (y := 6) (ps := []) .stop
  have r : Odd (v-1) := by unfold Even at b; unfold Odd; omega
  have g₁ := ((g.oddU r).oddR hq).oddU a
  have g₂ := Lane.left (show Lane n true 2 4 _ from g₁) hp
  have g₃ := (g₂.up (size := 1) rfl).across c
  apply Reach.reorder (show Reach n 1 3 _ from g₃)
  have z : replicate v 3 = replicate 1 3 ++ replicate (v-1) 3 := by
    rw [replicate_append_replicate,Nat.add_sub_of_le b.1]
  rw [z]
  simp only [host,ite_true,ite_false,Bool.false_eq_true,Bool.not_true]
  apply perm_iff_count.mpr
  intro t
  simp only [count_append]
  ac_rfl

theorem free {xs : List Nat} (len : xs.length = 2*s+2) (h : All Odd xs)
    (z : Even u) (b : Even v) (c : Even w) :
    Free [xs,[u,v],[w]] := by
  obtain ⟨p,x,rfl,hp,l,f⟩ := uncons (a := 2*s+1) len h
  obtain ⟨q,y,rfl,hq,t,g⟩ := uncons (a := 2*s) l f
  obtain ⟨al,ah,rfl,la,ha,pa,qa⟩ := split_list (a := s) (b := s) (by omega) g
  obtain ⟨u',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z.1)
  have a : Odd u' := by unfold Odd; unfold Even at z; omega
  intro T slots
  let n := T.numEdges
  have l₁ := ((Slots.star 1 (n-4) p).join (Slots.star 1 (n-5) q)).join
    ((Slots.strip 1 n true 4 al).join (Slots.strip 1 n false 6 ah))
  have l₂ := (Slots.pin n 2 (n-2) u').join (Slots.star n 3 v)
  have prf := Forest.cons l₁ (Forest.cons l₂ (Forest.cons (Slots.star (n-1) (n-3) w) Forest.nil))
  have forest := prf.perm slots
  have limit := forest.bound
  simp only [join,attach,star,pin,strip,owed,blank,la,ha] at limit
  change _ ≤ n at limit
  apply forest.close (x := 1) (y := 3) (c := s+3)
  · simp only [join,attach,star,pin,strip,owed,blank,la,ha]
    omega
  · have proof := pay la ha pa qa a b c p q n hp hq
    apply proof.reorder
    simp only [join,attach,star,pin,strip,owed,blank,append_nil]
    apply perm_iff_count.mpr
    intro r
    simp only [count_append]
    ac_rfl
  · intro i pos small outside
    change i ≤ n at small
    change i < s+3+1 ∨ n < i+3+(s+3) at outside
    simp only [star,pin,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < s+3 ∨ n < d+1+3+(s+3) at outside
    simp only [star,pin,weight_join,weight_attach,weight_blank,weight_owed,weight_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la,ha,or_false,dist_iff]
    omega

end Pin
end GracefulDiam6.SD62.Flex

