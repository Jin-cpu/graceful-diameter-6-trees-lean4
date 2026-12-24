import GracefulDiam6.Superdock62Travel

/-! A common reserve for translations of either sign. The same receiver
can occur several times. Pick the lexicographically first available pair
over all pending requests. Each remaining translation then loses at most
one pair, even if two different coordinates were deleted. -/

namespace GracefulDiam6.SD62.Slide
open List

structure Choice where
  q : Nat
  x : Nat
  y : Nat

variable {p q x y u v h d : Nat} {qs xs ys : List Nat}

/-- There are h different available first coordinates. -/
def Room (p q h : Nat) (xs ys : List Nat) : Prop :=
  ∃ s : List Nat, s.Nodup ∧ h ≤ s.length ∧
    ∀ x ∈ s, x ∈ xs ∧ ∃ y ∈ ys, p + x = q + y

private theorem least {P : Nat → Prop} (a : ∃ x, P x) :
    ∃ x, P x ∧ ∀ z, P z → x ≤ z := by
  classical
  obtain ⟨x,px⟩ := a
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ z, P z ∧ z < x
    · obtain ⟨z,hz,g⟩ := e
      exact ih z g hz
    · exact ⟨x,px,fun z hz => Nat.le_of_not_lt (fun l => e ⟨z,hz,l⟩)⟩

theorem Room.initial (left : p ≤ q + d) (right : q ≤ p + d) (h : Nat) :
    Room p q h (range (h+d)) (range (h+d)) := by
  refine ⟨range' (q-p) h, nodup_range' 1, by simp, ?_⟩
  intro x hx
  obtain ⟨i,hi,eq⟩ := mem_range'.mp hx
  rw [Nat.one_mul] at eq
  exact ⟨mem_range.mpr (by omega),p-q+i,mem_range.mpr (by omega),by omega⟩

theorem Room.drop (r : Room p u (h+1) xs ys) (eq : p+x = q+y)
    (before : ∀ a ∈ xs, ∀ b ∈ ys, p+a = u+b → x ≤ a ∧ (x = a → y ≤ b)) :
    Room p u h (xs.erase x) (ys.erase y) := by
  obtain ⟨s,nd,len,g⟩ := r
  -- If u ≤ q, losing y cannot remove a later x-coordinate.
  -- Otherwise x was never available for u.
  let t := x + (u-q)
  refine ⟨s.erase t,nd.erase _,?_,?_⟩
  · have l : s.length - 1 ≤ (s.erase t).length := le_length_erase
    omega
  · intro a ha
    obtain ⟨ne,m⟩ := nd.mem_erase_iff.mp ha
    obtain ⟨ma,b,mb,w⟩ := g a m
    obtain ⟨xa,yb⟩ := before a ma b mb w
    unfold t at ne
    exact ⟨(mem_erase_of_ne (by omega : a ≠ x)).mpr ma,b,
      (mem_erase_of_ne (by omega : b ≠ y)).mpr mb,w⟩

/-- Both unused lists are retained for the two reflected assignments. -/
def Match (p : Nat) (qs xs ys : List Nat) : Prop :=
  ∃ (cs : List Choice) (left right : List Nat),
    (cs.map Choice.q).Perm qs ∧
    (cs.map Choice.x ++ left).Perm xs ∧ (cs.map Choice.y ++ right).Perm ys ∧
    ∀ c ∈ cs, p + c.x = c.q + c.y

theorem greedy (size : qs.length = h)
    (room : ∀ q ∈ qs, Room p q h xs ys) : Match p qs xs ys := by
  induction h generalizing qs xs ys with
  | zero =>
    rw [eq_nil_of_length_eq_zero size]
    exact ⟨[],xs,ys,.nil,.refl _,.refl _,by simp⟩
  | succ h ih =>
    let A := fun x y => x ∈ xs ∧ y ∈ ys ∧ ∃ q ∈ qs, p+x = q+y
    have existsPair : ∃ x, ∃ y, A x y := by
      obtain ⟨q,m⟩ := exists_mem_of_length_pos (show 0 < qs.length by omega)
      obtain ⟨s,_,l,w⟩ := room q m
      obtain ⟨x,mx⟩ := exists_mem_of_length_pos (show 0 < s.length by omega)
      obtain ⟨nx,y,ny,g⟩ := w x mx
      exact ⟨x,y,nx,ny,q,m,g⟩
    obtain ⟨x,ex,lx⟩ := least existsPair
    obtain ⟨y,⟨mx,my,q,mq,g⟩,ly⟩ := least ex
    have tail : ∀ u ∈ qs.erase q, Room p u h (xs.erase x) (ys.erase y) := by
      intro u mu
      have m := mem_of_mem_erase mu
      apply (room u m).drop g
      intro a ma b mb w
      have r : A a b := ⟨ma,mb,u,m,w⟩
      exact ⟨lx _ ⟨b,r⟩,fun he => ly _ (he.symm ▸ r)⟩
    obtain ⟨cs,l,r,hq,hx,hy,eq⟩ := ih (by rw [length_erase,ite_eq_left mq,size]; rfl) tail
    refine ⟨⟨q,x,y⟩::cs,l,r,(hq.cons q).trans (perm_cons_erase mq).symm,
      (hx.cons x).trans (perm_cons_erase mx).symm,
      (hy.cons y).trans (perm_cons_erase my).symm,?_⟩
    intro c mc
    rcases mem_cons.mp mc with rfl|m
    · exact g
    · exact eq c m

theorem shared (bound : ∀ q ∈ qs, p ≤ q+d ∧ q ≤ p+d) :
    Match p qs (range (qs.length+d)) (range (qs.length+d)) :=
  greedy rfl fun q m => Room.initial (bound q m).1 (bound q m).2 _

end GracefulDiam6.SD62.Slide
