import GracefulDiam6.SD62DuoRuns

/-! A block of single-star rows. Slot labels are consecutive on one
side. The root offsets may be any function of the slot index. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
variable {n x y a b d k t : Nat} {p q : Block} {f : Nat → Nat}
variable {xs ys : List Nat} {rs ss : Rows} {s : Bool}

theorem Forest.join (h : Forest rs p) (g : Forest ss q) :
    Forest (rs ++ ss) (Flex.join p q) := by
  intro T us pa m
  obtain ⟨u,v,rfl,r,w⟩ := map_eq_append_iff.mp m
  rw [flatMap_append]
  exact (h u (fun z hz => pa z (mem_append_left _ hz)) r).append
    (g v (fun z hz => pa z (mem_append_right _ hz)) w)

theorem Forest.weaken (h : Forest rs p) (l : p.size = q.size)
    (edges : ∀ i j, q.edge i j → p.edge i j) (due : p.due = q.due) :
    Forest rs q := fun ⦃_⦄ us pa m => (h us pa m).weaken l edges due

def singles (xs : List Nat) : Rows := xs.map fun z => [z]

def fan (n : Nat) (s : Bool) (k : Nat) (f : Nat → Nat) (xs : List Nat) : Block :=
  ⟨2*xs.length,fun i j => ∃ u, u < xs.length ∧
    ((i = 0 ∧ j = host n (!s) (f u)) ∨
      (i = host n (!s) (f u) ∧ j = host n s (k+u))), price n s k xs⟩

theorem Forest.fan (n : Nat) (s : Bool) (k : Nat) (f : Nat → Nat) (xs : List Nat) :
    Forest (singles xs) (Flex.fan n s k f xs) := by
  induction xs generalizing k f with
  | nil =>
    exact Forest.nil.weaken rfl (fun _ _ h => by obtain ⟨_,l,_⟩ := h; simp at l) rfl
  | cons t xs ih =>
    have h := Forest.cons (Slots.star (host n (!s) (f 0)) (host n s k) t)
      (ih (k+1) (fun u => f (u+1)))
    refine h.weaken (by simp only [Flex.join,Flex.fan,attach,star,owed,length_cons]; omega) ?_ rfl
    rintro i j ⟨u,l,g⟩
    cases u with
    | zero => exact .inl (g.imp_right Or.inl)
    | succ u =>
      refine .inr ⟨u,by rw [length_cons] at l; omega,?_⟩
      rwa [show k+1+u = k+u.succ by omega]

theorem mark_fan : Marked (fan n s k f xs) t ↔
    ∃ u, u < xs.length ∧ (t = host n (!s) (f u) ∨ t = host n s (k+u)) := by
  constructor
  · rintro ⟨_,u,l,⟨_,r⟩|⟨_,r⟩⟩
    · exact ⟨u,l,.inl r⟩
    · exact ⟨u,l,.inr r⟩
  · rintro ⟨u,l,h|h⟩
    · exact ⟨0,u,l,.inl ⟨rfl,h⟩⟩
    · exact ⟨_,u,l,.inr ⟨rfl,h⟩⟩

theorem weight_fan (bound : ∀ u, u < xs.length → k + u + f u ≤ n) :
    Weighed (fan n s k f xs) d ↔
      ∃ u, u < xs.length ∧ (d = host n (!s) (f u) ∨ d+k+u+f u=n) := by
  constructor
  · rintro ⟨i,j,⟨u,l,h⟩,w⟩
    refine ⟨u,l,?_⟩
    have b := bound u l
    rw [dist_iff] at w
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left; omega
    · right; cases s <;> simp [host] at w <;> omega
  · rintro ⟨u,l,h|h⟩
    · exact ⟨_,_,⟨u,l,.inl ⟨rfl,rfl⟩⟩,(weight_root _ _).mpr h.symm⟩
    · have b := bound u l
      refine ⟨_,_,⟨u,l,.inr ⟨rfl,rfl⟩⟩,?_⟩
      rw [dist_iff]
      cases s <;> simp [host] <;> omega

def straight (a i : Nat) := a+i
def stripe (n a m d : Nat) := a+d ≤ n ∧ n < a+d+2*m ∧ (n-a-d)%2 = 0

theorem mark_straight (h : a+xs.length ≤ n+1) (l : k+xs.length ≤ n+1) :
    Marked (fan n s k (straight a) xs) t ↔
    inside n (!s) a xs.length t ∨ inside n s k xs.length t := by
  rw [mark_fan]
  cases s <;> simp only [host,straight,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,ite_true,inside]
  · constructor
    · rintro ⟨u,w,r⟩; omega
    · rintro (r|r)
      · exact ⟨t-a,by omega,by omega⟩
      · exact ⟨n-t-k,by omega,by omega⟩
  · constructor
    · rintro ⟨u,w,r⟩; omega
    · rintro (r|r)
      · exact ⟨n-t-a,by omega,by omega⟩
      · exact ⟨t-k,by omega,by omega⟩

theorem weight_straight (h : a+k+2*xs.length ≤ n+1) :
    Weighed (fan n s k (straight a) xs) d ↔
      inside n (!s) a xs.length d ∨ stripe n (a+k) xs.length d := by
  rw [weight_fan (by intro u hu; unfold straight; omega)]
  cases s <;> simp only [host,straight,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,ite_true,inside,stripe]
  · constructor
    · rintro ⟨u,w,r⟩; omega
    · rintro (r|r)
      · exact ⟨d-a,by omega,by omega⟩
      · exact ⟨(n-a-k-d)/2,by omega,by omega⟩
  · constructor
    · rintro ⟨u,w,r⟩; omega
    · rintro (r|r)
      · exact ⟨n-d-a,by omega,by omega⟩
      · exact ⟨(n-a-k-d)/2,by omega,by omega⟩

end GracefulDiam6.SD62.Flex
