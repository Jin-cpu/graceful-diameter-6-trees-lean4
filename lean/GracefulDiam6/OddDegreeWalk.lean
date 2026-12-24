import GracefulDiam6.Superdock62Shifted

/-!
Balanced two-column pieces for odd numbers of deep branches.
A ticket records both the branch rank and the actual number of third-level
leaves.  Time order in Walk differs from the high-first order in Deal.
-/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

abbrev Stock := List (Nat × Nat)
abbrev tag (k : Nat) (xs : List Nat) : Stock := xs.map (Prod.mk k)

def Piece (x y u v : Nat) (word : List Nat) (stock : Stock) : Prop :=
  ∃ lo hi : Stock, Walk x y u v ⟨lo.map Prod.fst, hi.map Prod.fst⟩ ∧
    Deal (hi.map Prod.snd) (lo.map Prod.snd) word ∧ (lo ++ hi).Perm stock

private theorem deal_join {a b w c d t : List Nat} (p : Deal a b w) (q : Deal c d t)
    (bal : a.length = b.length) : Deal (a ++ c) (b ++ d) (w ++ t) := by
  induction a generalizing b w with
  | nil => cases p; exact q
  | cons _ _ ih =>
    cases p with
    | cons p =>
      cases p with
      | nil => simp at bal
      | cons p => exact .cons (.cons (ih p (by simpa using bal)))

private theorem distribute (w : List Nat) :
    ∃ hi lo, Deal hi lo w ∧ (lo ++ hi).Perm w ∧ hi.length = (w.length+1)/2 ∧
      lo.length = w.length/2 := by
  induction w with
  | nil => exact ⟨[], [], .nil, .nil, rfl, rfl⟩
  | cons h t ih =>
    obtain ⟨a,b,p,m,la,lb⟩ := ih
    refine ⟨h::b,a,.cons p,perm_middle.trans (.cons _ (perm_append_comm.trans m)),?_,?_⟩
    · simp only [length_cons]; omega
    · exact la

variable {x y u v x' y' k : Nat} {w t : List Nat} {s r : Stock}

theorem Piece.join (l : Piece x x u u w s) (p : Piece u u x' y' t r) :
    Piece x x x' y' (w ++ t) (s ++ r) := by
  obtain ⟨a,b,walk,h,stock⟩ := l
  obtain ⟨c,d,path,g,bill⟩ := p
  have bounds := walk.bounds.2
  simp only [length_map] at bounds
  refine ⟨a ++ c, b ++ d, ?_, ?_, ?_⟩
  · simp only [map_append]
    exact walk.join path
  · simp only [map_append]
    exact deal_join h g (by simp only [length_map]; omega)
  · apply Perm.trans _ (stock.append bill)
    exact perm_iff_count.mpr fun z => by simp only [count_append]; omega

theorem Piece.reorder (p : Piece x y u v w s) (q : s.Perm r) : Piece x y u v w r := by
  obtain ⟨a,b,h,g,m⟩ := p
  exact ⟨a,b,h,g,m.trans q⟩

theorem Piece.horizontal (k : Nat) (xs : List Nat) (he : xs.length % 2 = 0) :
    Piece k k k k xs (tag (2*k) xs) := by
  obtain ⟨a,b,h,m,la,lb⟩ := distribute xs
  refine ⟨tag (2*k) b, tag (2*k) a, ?_, ?_, ?_⟩
  · have hw := horizontal_walk k k xs.length
    simp only [he, Nat.add_zero] at hw
    simp only [tag, map_map, Function.comp_def, map_const', la, lb,
      show (xs.length+1)/2 = xs.length/2 by omega]
    unfold TwoLane.horizontal at hw
    rw [show (xs.length+1)/2 = xs.length/2 by omega] at hw
    exact hw
  · simpa [tag, map_map, Function.comp_def] using h
  · simpa only [tag, map_append] using m.map (Prod.mk (2*k))

theorem Piece.vertical (k : Nat) (xs : List Nat) :
    Piece (k+1) (k+1) (k+1) (k+1+xs.length%2) xs (tag (2*k+1) xs) := by
  obtain ⟨a,b,h,m,la,lb⟩ := distribute xs
  refine ⟨tag (2*k+1) b, tag (2*k+1) a, ?_, ?_, ?_⟩
  · have hw := vertical_walk (k+1) (k+1) xs.length (by omega)
    unfold TwoLane.vertical at hw
    rw [show 2*(k+1)-1 = 2*k+1 by omega] at hw
    simp only [tag, map_map, Function.comp_def, map_const', la, lb]
    exact hw
  · simpa [tag, map_map, Function.comp_def] using h
  · simpa only [tag, map_append] using m.map (Prod.mk (2*k+1))

theorem Piece.pause (k : Nat) (xs : List Nat) (he : xs.length % 2 = 0) :
    Piece (k+1) (k+1) (k+1) (k+1) xs (tag (2*k+1) xs) := by
  simpa only [he,Nat.add_zero] using Piece.vertical k xs

theorem Piece.pair (k p q : Nat) :
    Piece k k (k+1) (k+1) [q,p] [(2*k,p),(2*k+1,q)] :=
  ⟨[(2*k,p)], [(2*k+1,q)], .right (.up .nil), .cons (.cons .nil), .refl _⟩

/-- Two odd rows, crossing at their distinguished entries. -/
theorem paired {a b xs ys : List Nat} {p q : Nat}
    (ha : (xs ++ [p]).Perm a) (hb : (q::ys).Perm b)
    (hx : xs.length%2 = 0) (hy : ys.length%2 = 0) (k : Nat) :
    Piece k k (k+1) (k+1) (xs ++ [q,p] ++ ys) (inventory (2*k) [a,b]) := by
  apply (((Piece.horizontal k xs hx).join (Piece.pair k p q)).join (Piece.pause k ys hy)).reorder
  simp only [inventory, append_nil]
  apply Perm.trans _ ((ha.map (Prod.mk (2*k))).append (hb.map (Prod.mk (2*k+1))))
  simp only [tag, map_append, map_cons, map_nil, append_assoc, cons_append, nil_append]
  exact .refl _

/-- After the crossing, alternate even pieces of the horizontal and vertical
rows and use an odd vertical piece to finish one step above the diagonal. -/
theorem lastThree {a b c xs U V W Z : List Nat} {p q : Nat}
    (ha : (xs ++ [p]).Perm a) (hb : (q :: (V ++ Z)).Perm b) (hc : (U ++ W).Perm c)
    (hx : xs.length%2 = 0) (hu : U.length%2 = 0) (hv : V.length%2 = 0)
    (hw : W.length%2 = 0) (hz : Z.length%2 = 1) (k : Nat) :
    Piece k k (k+1) (k+2) (xs ++ [q,p] ++ U ++ V ++ W ++ Z)
      (inventory (2*k) [a,b,c]) := by
  have m := (((((Piece.horizontal k xs hx).join (Piece.pair k p q)).join
    (Piece.horizontal (k+1) U hu)).join (Piece.pause k V hv)).join
    (Piece.horizontal (k+1) W hw)).join (Piece.vertical k Z)
  rw [hz] at m
  apply m.reorder
  simp only [inventory, append_nil]
  apply Perm.trans _ ((ha.map (Prod.mk (2*k))).append
    ((hb.map (Prod.mk (2*k+1))).append (hc.map (Prod.mk (2*k+1+1)))))
  rw [show 2*k+1+1 = 2*(k+1) by omega]
  apply perm_iff_count.mpr
  intro z
  simp only [tag, map_append, map_cons, map_nil, count_append, count_cons, count_nil]
  omega

theorem inventory_append (k : Nat) (a b : Rows) :
    inventory k (a ++ b) = inventory k a ++ inventory (k+a.length) b := by
  induction a generalizing k with
  | nil => rfl
  | cons h t ih =>
    simp only [cons_append,inventory,ih,length_cons,append_assoc,
      show k + t.length.succ = k+1+t.length by omega]

end GracefulDiam6.SD62.TwoLane.OddDegree

