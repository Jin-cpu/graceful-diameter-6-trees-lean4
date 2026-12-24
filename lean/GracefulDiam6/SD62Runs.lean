import GracefulDiam6.SD62Strip

/-! Arbitrarily many RU pairs on two parallel segments, or blocks of
four positive even hosts. The end point is preserved for a continuation. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover

variable {n x y a b c d s : Nat} {lo hi ps xs : List Nat} {P : Nat → Prop}

def All (P : Nat → Prop) (xs : List Nat) := ∀ z ∈ xs, P z

theorem split_list (len : xs.length = a+b) (p : All P xs) :
    ∃ l h, xs = l++h ∧ l.length = a ∧ h.length = b ∧ All P l ∧ All P h := by
  refine ⟨xs.take a,xs.drop a,(take_append_drop _ _).symm,?_,?_,?_,?_⟩
  · rw [length_take]; omega
  · rw [length_drop]; omega
  · exact fun _ m => p _ (mem_of_mem_take m)
  · exact fun _ m => p _ (mem_of_mem_drop m)

theorem uncons (len : xs.length = a+1) (p : All P xs) :
    ∃ z l, xs = z::l ∧ P z ∧ l.length = a ∧ All P l := by
  obtain ⟨z,l,rfl⟩ := exists_cons_of_length_pos (show 0 < xs.length by omega)
  exact ⟨z,l,rfl,p _ mem_cons_self,by rw [length_cons] at len; omega,
    fun _ m => p _ (mem_cons_of_mem _ m)⟩

/-- A run of odd pairs on the high then the low line. -/
theorem ru (ll : lo.length = s) (lh : hi.length = s)
    (l : All Odd lo) (h : All Odd hi) (tail : Reach n (x+s) (y+s) ps) :
    Reach n x y (price n false y hi ++ price n true (x+1) lo ++ ps) := by
  induction s generalizing lo hi x y with
  | zero =>
    rw [eq_nil_of_length_eq_zero ll,eq_nil_of_length_eq_zero lh]
    exact tail
  | succ s ih =>
    obtain ⟨u,ls,rfl,gu,sl,pl⟩ := uncons ll l
    obtain ⟨v,hs,rfl,gv,sh,ph⟩ := uncons lh h
    rw [show x+(s+1) = x+1+s by omega, show y+(s+1) = y+1+s by omega] at tail
    have p := ((ih sl sh pl ph tail).oddU gu).oddR gv
    apply p.reorder
    simp only [price,host,Bool.false_eq_true,ite_false,ite_true]
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl

theorem four (h : Reach n (x+2) (y+2) ps) (a₁ : Even a) (b₁ : Even b)
    (c₁ : Even c) (d₁ : Even d) :
    Reach n x y (replicate a (n-y) ++ (replicate b (x+1) ++
      (replicate c (n-(y+1)) ++ (replicate d (x+2) ++ ps)))) := by
  have hp := h.fourHigh (a/2-1) (b/2) (c/2) (d/2-1)
  unfold Even at a₁ b₁ c₁ d₁
  rwa [show 2*(a/2-1)+2=a by omega,show 2*(b/2)=b by omega,
    show 2*(c/2)=c by omega,show 2*(d/2-1)+2=d by omega] at hp

/-- Two paired positive even lines can also have length zero. -/
theorem cycle (ll : lo.length = 2*s) (lh : hi.length = 2*s)
    (l : All Even lo) (h : All Even hi) (tail : Reach n (x+2*s) (y+2*s) ps) :
    Reach n x y (price n false y hi ++ price n true (x+1) lo ++ ps) := by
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
    have p := four (ih sl' sh' pl' ph' tail) gv gu gv' gu'
    apply p.reorder
    simp only [price,host,Bool.false_eq_true,ite_false,ite_true]
    apply perm_iff_count.mpr
    intro t
    simp only [count_append]
    ac_rfl

theorem bend (h : Reach n (x+2) (y+2) ps) (u : Even a) (v : Even b) :
    Reach n x y (replicate a (n-y) ++ (replicate b (x+2) ++ ps)) := by
  have more : Lane n true (x+2) y (replicate b (x+2) ++ ps) := Lane.two (other := 0)
    (show Lane n true (x+2) (y+2) ps from h) v rfl
  exact more.across u

end GracefulDiam6.SD62.Flex

