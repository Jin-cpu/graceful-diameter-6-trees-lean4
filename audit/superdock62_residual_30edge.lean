import GracefulDiam6.SD62GapLift

/- Independent construction extending the 30-edge example of §6.2.
   This file is separate from the submitted proof library.
   All slot assignments are on the core, before restoring direct leaves. -/
namespace GracefulDiam6.SD62.Flex.Review
open List Ranks TwoLane IntervalCover

variable {n a b c e d f g v w : Nat}

private theorem doubleDown {x y k : Nat} {ps : List Nat}
    (h : Reach n x y ps) (a : Even k) :
    Reach n x (y+2) (replicate k x ++ ps) := by
  have hh := h.d.d.low (k/2-1)
  have eq : k = 2*(k/2-1)+2 := by unfold Even at a; omega
  rw [eq,← replicate_append_replicate,append_assoc]
  exact hh

/-- At (3,2) run L(UD)^v R, then arbitrary RL pairs. -/
private theorem extra {ps : List Nat} (h : Reach n 3 2 ps)
    (ok : v = 0 ∨ 0 < w) :
    Reach n 3 2 (replicate (2*v) 2 ++ (replicate (2*w) (n-2) ++ ps)) := by
  rcases ok with rfl|pos
  · exact h.high w
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have hh := (Reach.r (x := 2) (h.high k) |>.low v).l
    apply hh.reorder
    rw [show 2*(k+1)=2*k+1+1 by omega,replicate_succ,replicate_succ]
    simp only [cons_append]
    exact perm_middle.symm

private theorem finish (n : Nat) (ha : Even a) (hb : Even b)
    (hc : Odd c) (he : Even e) (hd : Odd d) (hf : Odd f) (hg : Odd g)
    (ok : v = 0 ∨ 0 < w) :
    Reach n 3 2 (replicate (2*v) 2 ++ (replicate (2*w) (n-2) ++
      (replicate a 3 ++ (replicate d (n-4) ++ (replicate c 4 ++
      (replicate f (n-5) ++ (replicate e 5 ++ (replicate b (n-3) ++
       (replicate g 7 ++ []))))))))) := by
  -- UURURDDRRU, with the prescribed odd or even multiplicities.
  have last := Reach.oddU (n := n) (x := 7) (y := 3) .stop hg
  have rr := twoRight (x := 5) last hb
  have dd := doubleDown rr he
  have r := Reach.oddR (x := 4) dd hf
  have u := Reach.oddU (y := 4) r hc
  have r' := Reach.oddR (x := 3) u hd
  exact extra (twoUp (y := 2) r' ha) ok

private theorem ordered (ha : Even a) (hb : Even b) (hc : Odd c)
    (he : Even e) (hd : Odd d) (hf : Odd f) (hg : Odd g)
    (ok : v = 0 ∨ 0 < w) :
    Free [[a], [b], [c,d,e], f :: replicate (2*v+2) 0,
      g :: replicate (2*w+2) 0] := by
  intro T slots
  let n := T.numEdges
  have rowA := Slots.star n 3 a
  have rowB := Slots.star 1 (n-3) b
  have rowC := (Slots.star (n-1) 4 c).join
    ((Slots.star (n-1) (n-4) d).join (Slots.star (n-1) 5 e))
  have rowF := (Slots.star 2 (n-5) f).join ((Slots.star 2 6 0).join
    ((Slots.star 2 (n-6) 0).join (Slots.zeros 2 (2*v))))
  have rowG := (Slots.star (n-2) 7 g).join ((Slots.star (n-2) 8 0).join
    ((Slots.star (n-2) (n-7) 0).join (Slots.zeros (n-2) (2*w))))
  have tree := Forest.cons rowA (Forest.cons rowB (Forest.cons rowC
    (Forest.cons rowF (Forest.cons rowG Forest.nil))))
  have forest := tree.perm slots
  have bound := forest.bound
  change 16 ≤ n at bound
  apply forest.close (x := 3) (y := 2) (c := 6)
  · rfl
  · apply (finish n ha hb hc he hd hf hg ok).reorder
    simp only [Flex.join,attach,star,owed,blank,replicate_zero,nil_append,append_nil]
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl
  · intro i pos small outside
    change i ≤ n at small
    change i < 6+3 ∨ n < i+2+6 at outside
    simp only [star,mark_join,mark_attach,mark_blank,mark_owed,or_false]
    omega
  · intro j pos small outside
    change j ≤ n at small
    change j < 6 ∨ n < j+3+2+6 at outside
    simp only [star,weight_join,weight_attach,weight_blank,weight_owed,or_false,dist_iff]
    omega

/-- Four center leaves, a mixed triple, two even singletons, and two
    odd-star rows with arbitrary *positive even* counts of level-two leaves. -/
theorem residualFamily (v w : Nat) (ha : Even a) (hb : Even b) (hc : Odd c)
    (he : Even e) (hd : Odd d) (hf : Odd f) (hg : Odd g) :
    Free [[], [], [], [], [a], [b], [c,d,e], f :: replicate (2*v+2) 0,
      g :: replicate (2*w+2) 0] := by
  apply Free.more
  apply Free.more
  apply Free.more
  apply Free.more
  by_cases ok : v = 0 ∨ 0 < w
  · exact ordered ha hb hc he hd hf hg ok
  · apply (ordered ha hb hc he hd hg hf (v := w) (w := v) (by omega)).perm
    exact .cons _ (.cons _ (.cons _ (.swap _ _ _)))

theorem thirtyEdges :
    Free [[], [], [], [], [2], [2], [1,1,2], [1,0,0], [1,0,0]] :=
  residualFamily 0 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

#print axioms residualFamily
#print axioms thirtyEdges
end GracefulDiam6.SD62.Flex.Review
