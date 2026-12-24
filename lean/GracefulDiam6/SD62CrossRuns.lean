import GracefulDiam6.SD62Twin

/-! The transpose of a run of even quadruples. A center leaf may also
be left for the final walk, with its actual parent fixed at zero. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover

variable {n x y a b c d s : Nat} {lo hi ps xs ys : List Nat} {P : Nat → Prop}

theorem All.append (u : All P xs) (v : All P ys) : All P (xs ++ ys) := by
  intro z m
  exact (mem_append.mp m).elim (u z) (v z)

theorem turnFour (h : Reach n (x+2) (y+2) ps) (a₁ : Even a) (b₁ : Even b)
    (c₁ : Even c) (d₁ : Even d) :
    Reach n x y (replicate a x ++ (replicate b (n-(y+1)) ++
      (replicate c (x+1) ++ (replicate d (n-(y+2)) ++ ps)))) := by
  have hp := h.four (a/2-1) (b/2) (c/2) (d/2-1)
  unfold Even at a₁ b₁ c₁ d₁
  rwa [show 2*(a/2-1)+2=a by omega,show 2*(b/2)=b by omega,
    show 2*(c/2)=c by omega,show 2*(d/2-1)+2=d by omega] at hp

theorem turnCycle (ll : lo.length = 2*s) (lh : hi.length = 2*s)
    (l : All Even lo) (h : All Even hi) (tail : Reach n (x+2*s) (y+2*s) ps) :
    Reach n x y (price n true x lo ++ price n false (y+1) hi ++ ps) := by
  induction s generalizing lo hi x y with
  | zero =>
    rw [eq_nil_of_length_eq_zero ll,eq_nil_of_length_eq_zero lh]
    exact tail
  | succ s ih =>
    obtain ⟨u,ls,rfl,gu,sl,pl⟩ := uncons (a := 2*s+1) (by omega) l
    obtain ⟨v,hs,rfl,gv,sh,ph⟩ := uncons (a := 2*s+1) (by omega) h
    obtain ⟨u',ls',rfl,gu',sl',pl'⟩ := uncons sl pl
    obtain ⟨v',hs',rfl,gv',sh',ph'⟩ := uncons sh ph
    rw [show x+2*(s+1) = x+2+2*s by omega,show y+2*(s+1) = y+2+2*s by omega] at tail
    have p := turnFour (ih sl' sh' pl' ph' tail) gu gv gu' gv'
    apply p.reorder
    simp only [price,host,Bool.false_eq_true,ite_false,ite_true]
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl

theorem Forest.defer {rs : Rows} {p : Block} (h : Forest rs p) :
    Forest ([] :: rs) (join (owed 0 1) p) := by
  intro T us pa m
  cases us with
  | nil => contradiction
  | cons u v =>
    simp only [map_cons,cons.injEq] at m
    have e : children u = [] := map_eq_nil_iff.mp m.1
    have group : (u :: (children u ++ (children u).flatMap third)).Perm (row u) := by
      simpa only [flatMap_cons,flatMap_nil,append_nil,nil_append,cons_append] using
        children_group [u]
    rw [e,flatMap_nil,nil_append] at group
    have top := Built.owed (T := T) (x := .center) (us := [u]) (by
      intro z mem
      rw [mem_singleton.mp mem]
      exact pa u mem_cons_self) 0
    rw [flatMap_cons]
    exact (top.perm group).append (h v (fun z t => pa z (mem_cons_of_mem _ t)) m.2)

end GracefulDiam6.SD62.Flex

