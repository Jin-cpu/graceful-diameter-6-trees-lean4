import GracefulDiam6.OddDegreeRows

/-! A checked tail instruction, including the order of the two even rows. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

abbrev Shape := Nat × Nat
abbrev Has (xs : List Nat) (a : Shape) := Fits xs a.1 a.2
abbrev model (a : Shape) := base a.1 a.2

/-- A solution from the point (k,k), with state i for the second walk. -/
def Can (k : Nat) (i : Bool) (rows : Rows) : Prop :=
  ∃ rs n w, rs.Perm rows ∧ rows.length = 2*n+1 ∧
    Piece k k (k+n) (k+n+1) w (inventory (2*k) rs) ∧ Accept (phase i) w

variable {i j : Bool} {k p n : Nat} {a b : Shape} {xs ys u v w z : List Nat} {rs ss : Rows}

theorem Can.reorder (h : Can k i rs) (p : rs.Perm ss) : Can k i ss := by
  obtain ⟨t,m,s,q,l,path,pay⟩ := h
  exact ⟨t,m,s,q.trans p,p.length_eq.symm.trans l,path,pay⟩

theorem Can.prepend (h : Can (k+n) j ss) (len : rs.length = 2*n)
    (step : Piece k k (k+n) (k+n) w (inventory (2*k) rs)) (pay : Carry i j w) :
    Can k i (rs ++ ss) := by
  obtain ⟨t,m,s,q,l,path,ok⟩ := h
  refine ⟨rs ++ t,n+m,w ++ s,q.append_left _,by rw [length_append,len,l]; omega,?_,pay _ ok⟩
  rw [inventory_append,len,show 2*k+2*n = 2*(k+n) by omega,← Nat.add_assoc]
  exact step.join path

theorem Can.zero {tree : RootedH3Tree} (h : Can 0 false (profile tree)) : Zero tree := by
  obtain ⟨rs,n,w,q,l,⟨lo,hi,path,order,stock⟩,pay⟩ := h
  have len := q.length_eq.trans l
  apply realize (vertical := false) (out := ⟨lo.map Prod.fst, hi.map Prod.fst⟩) q (by omega)
  · simpa only [corner,show rs.length/2 = n by omega,Nat.zero_add,Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false] using path
  · exact ⟨lo,hi,rfl,rfl,stock,w,order,pay⟩

/-- A recipe checks the actual owner of every symbol, the parity of each
geometric piece, and the entire high-first payment word. -/
inductive Recipe (a b : Shape) (i : Bool) (p : Nat) : Prop where
  | mk (q : Nat) (u v w z : List Nat) :
    (q = 1 ∨ q = 2) ∧ (q :: (v ++ z)).Perm (model a) ∧ (u ++ w).Perm (model b) ∧
    width u%2 = 0 ∧ width v%2 = 0 ∧ width w%2 = 0 ∧ width z%2 = 1 →
    PaysAll i (q::p::(u ++ (v ++ (w ++ z)))) → Recipe a b i p

def EitherOrder (a b : Shape) (i : Bool) (p : Nat) : Prop :=
  Recipe a b i p ∨ Recipe b a i p

def Both (a b : Shape) : Prop :=
  EitherOrder a b false 1 ∧ EitherOrder a b false 2 ∧
  EitherOrder a b true 1 ∧ EitherOrder a b true 2

theorem Both.use (h : Both a b) (i : Bool) (xs : List Nat) : EitherOrder a b i (pivot xs) := by
  obtain ⟨nn,ne,dn,de⟩ := h
  rcases pivot_cases xs with hp|hp <;> rw [hp] <;> cases i <;> assumption

theorem Both.symm (h : Both a b) : Both b a := by
  obtain ⟨nn,ne,dn,de⟩ := h
  exact ⟨nn.symm,ne.symm,dn.symm,de.symm⟩

private theorem uncons {q} (h : Expand (q::w) xs) (hq : q = 1 ∨ q = 2) :
    ∃ y t, Atom q [y] ∧ Expand w t ∧ xs = y::t := by
  rcases hq with rfl|rfl
  · obtain ⟨y,t,g,f,r⟩ := h.one
    exact ⟨y,t,.one g,f,r⟩
  · obtain ⟨y,t,g,f,r⟩ := h.two
    exact ⟨y,t,.two g,f,r⟩

theorem Recipe.finish {l body : List Nat} {x : Nat} (h : Recipe a b j p)
    (hx : Has xs a) (hy : Has ys b) (hl : (body ++ [x]).Perm l) (tip : Atom p [x])
    (even : body.length%2 = 0) (carry : Carry i j body) (k : Nat) :
    Can k i [l,xs,ys] := by
  obtain ⟨q,u,v,w,z,⟨hq,px,py,hu,hv,hw,hz⟩,pays⟩ := h
  obtain ⟨r,hr,pr⟩ := hx.expand px
  obtain ⟨s,hs,ps⟩ := hy.expand py
  obtain ⟨y,t,ty,g,rfl⟩ := uncons hr hq
  obtain ⟨V,Z,ev,ez,rfl⟩ := g.split
  obtain ⟨U,W,eu,ew,rfl⟩ := hs.split
  have paid := pays _ (.cons ty (.cons tip (eu.append (ev.append (ew.append ez)))))
  have step := lastThree hl pr ps even (eu.parity.trans hu) (ev.parity.trans hv)
    (ew.parity.trans hw) (ez.parity.trans hz) k
  refine ⟨_,1,_,.refl _,by simp,step,?_⟩
  simpa only [append_assoc,cons_append,nil_append] using carry _ paid

theorem EitherOrder.finish {l body : List Nat} {x : Nat} (h : EitherOrder a b j p)
    (hx : Has xs a) (hy : Has ys b) (hl : (body ++ [x]).Perm l) (tip : Atom p [x])
    (even : body.length%2 = 0) (carry : Carry i j body) (k : Nat) :
    Can k i [l,xs,ys] := by
  rcases h with h|h
  · exact h.finish hx hy hl tip even carry k
  · exact (h.finish hy hx hl tip even carry k).reorder (.cons _ (.swap ..))

theorem Both.finish {l : List Nat} (h : Both a b)
    (hx : Has xs a) (hy : Has ys b) (hl : Positive l) (len : l.length%2 = 1)
    (k : Nat) (i : Bool) : Can k i [l,xs,ys] := by
  obtain ⟨x,body,perm,⟨even,g⟩,atom⟩ := tip hl len
  obtain ⟨j,carry⟩ := g i
  exact (h.use j l).finish hx hy (perm_append_comm.trans perm) atom even carry.carry k

end GracefulDiam6.SD62.TwoLane.OddDegree

