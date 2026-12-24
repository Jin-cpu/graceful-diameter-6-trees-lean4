import GracefulDiam6.OddDegreeTree

/-! Two balanced walks across four consecutive even ranks. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

variable {A B C D L R : List Nat} {a b c d a' b' c' d' : Nat}

/-- RRUL, any vertical/horizontal/vertical pauses on ranks 1,2,1, then
RU.  The two pauses on rank 1 together supply that entire row.
The name RRULUDRU is the case of a single two-entry pause. -/
theorem triangle (k : Nat) (a a' c c' d d' : Nat) (A L C R D : List Nat)
    (ha : A.length%2 = 0) (hl : L.length%2 = 0) (hc : C.length%2 = 0)
    (hr : R.length%2 = 0) (hd : D.length%2 = 0) :
    Piece k k (k+2) (k+2) (A ++ [d,a,c,a'] ++ L ++ C ++ R ++ [d',c'] ++ D)
      (inventory (2*k) [A ++ [a,a'], L ++ R, C ++ [c,c'], D ++ [d,d']]) := by
  have p : Piece k k (k+1) (k+1) [d,a,c,a']
      [(2*k,a),(2*k,a'),(2*(k+1)+1,d),(2*(k+1),c)] :=
    ⟨[(2*k,a),(2*k,a')],[(2*(k+1)+1,d),(2*(k+1),c)],
      .right (.right (.up (.left .nil))),.cons (.cons (.cons (.cons .nil))),.refl _⟩
  have path := ((((((Piece.horizontal k A ha).join p).join (Piece.pause k L hl)).join
    (Piece.horizontal (k+1) C hc)).join (Piece.pause k R hr)).join
    (Piece.pair (k+1) c' d')).join (Piece.pause (k+1) D hd)
  apply path.reorder
  simp only [inventory,tag,map_append,map_cons,map_nil,append_nil]
  rw [show 2*k+1+1 = 2*(k+1) by omega]
  apply perm_iff_count.mpr
  intro z
  simp only [count_append,count_cons,count_nil]
  omega

/-- RU, two pauses, then DRURLU. The distinguished pairs form a four-cycle
in the high-first word. This lets all four rows have one star of each kind. -/
theorem cycle (k : Nat) (a a' b b' c c' d d' : Nat) (A B C D : List Nat)
    (ha : A.length%2 = 0) (hb : B.length%2 = 0)
    (hc : C.length%2 = 0) (hd : D.length%2 = 0) :
    Piece k k (k+2) (k+2) (A ++ [b,a] ++ B ++ C ++ [d,b',c,a',d',c'] ++ D)
      (inventory (2*k) [A ++ [a,a'], B ++ [b,b'], C ++ [c,c'], D ++ [d,d']]) := by
  have p : Piece (k+1) (k+1) (k+2) (k+2) [d,b',c,a',d',c']
      [(2*k+1,b'),(2*k,a'),(2*(k+1),c'),(2*(k+1)+1,d),
        (2*(k+1),c),(2*(k+1)+1,d')] := by
    exact ⟨[(2*k+1,b'),(2*k,a'),(2*(k+1),c')],
      [(2*(k+1)+1,d),(2*(k+1),c),(2*(k+1)+1,d')],
      .down (.right (.up (.right (.left (.up .nil))))),
      .cons (.cons (.cons (.cons (.cons (.cons .nil))))),.refl _⟩
  have path := (((((Piece.horizontal k A ha).join (Piece.pair k a b)).join
    (Piece.pause k B hb)).join (Piece.horizontal (k+1) C hc)).join p).join
    (Piece.pause (k+1) D hd)
  apply path.reorder
  simp only [inventory,tag,map_append,map_cons,map_nil,append_nil]
  rw [show 2*k+1+1 = 2*(k+1) by omega]
  apply perm_iff_count.mpr
  intro z
  simp only [count_append,count_cons,count_nil]
  omega

def Block (rs : Rows) (i j : Bool) : Prop :=
  ∃ ss w, ss.Perm rs ∧ Carry i j w ∧
    ∀ k, Piece k k (k+2) (k+2) w (inventory (2*k) ss)

def Peel (rs : Rows) := ∀ i, ∃ j ss w, ss.Perm rs ∧ Pairs i j w ∧
  ∀ k, Piece k k (k+2) (k+2) w (inventory (2*k) ss)

variable {rs ss ts : Rows} {i j : Bool}

theorem Block.reorder (h : Block rs i j) (p : rs.Perm ss) : Block ss i j := by
  obtain ⟨t,w,q,g,f⟩ := h
  exact ⟨t,w,q.trans p,g,f⟩

theorem Peel.reorder (h : Peel rs) (p : rs.Perm ss) : Peel ss := by
  intro i
  obtain ⟨j,t,w,q,g,f⟩ := h i
  exact ⟨j,t,w,q.trans p,g,f⟩

theorem Block.use (h : Block rs i j) (len : rs.length = 4) {k : Nat}
    (tail : Can (k+2) j ss) : Can k i (rs ++ ss) := by
  obtain ⟨t,w,p,c,f⟩ := h
  exact (tail.prepend (p.length_eq.trans len) (f k) c).reorder (p.append_right _)

theorem Ready.step (p : Peel rs) (len : rs.length = 4) (h : Ready ss) : Ready (rs ++ ss) := by
  intro l hl k i
  obtain ⟨j,t,w,q,g,f⟩ := p i
  have step : Block rs i j := ⟨t,w,q,g.carry,f⟩
  exact (step.use len (h l hl (k+2) j)).reorder perm_middle

end GracefulDiam6.SD62.TwoLane.OddDegree

