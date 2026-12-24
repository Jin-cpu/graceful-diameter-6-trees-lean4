import GracefulDiam6.OddDegreeQuadWalk

/-! Odd stars are denoted by false and even stars by true in this module.
A pair of the same kind is payable from either entrance. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

inductive Color where
  | X | Y | Z
  deriving DecidableEq, Repr

def color (xs : List Nat) : Color :=
  if o xs%2 = 1 then .Z else if e xs = 0 then .X else .Y

def Star (i : Bool) (p : Nat) := if i then Even p else Odd p

def Duo (xs : List Nat) (i j : Bool) : Prop :=
  ∃ r p q, (r ++ [p,q]).Perm xs ∧ Pass r ∧ Star i p ∧ Star j q

variable {a b c d x y z : List Nat} {i j : Bool} {u v : Nat}

theorem Star.pair (h : Star i u) (g : Star i v) : Pass [u,v] := by
  cases i
  · exact (Neutral.oo h g).pass
  · exact .ee h g

theorem Duo.swap (h : Duo x i j) : Duo x j i := by
  obtain ⟨r,p,q,pr,hr,hp,hq⟩ := h
  exact ⟨r,q,p,((Perm.swap p q []).append_left _).trans pr,hr,hq,hp⟩

theorem Duo.pass (h : Duo x i i) : ∃ ys, ys.Perm x ∧ Pass ys := by
  obtain ⟨r,p,q,pr,hr,hp,hq⟩ := h
  exact ⟨_,pr,hr.append (hp.pair hq)⟩

theorem duo_oo (h : EvenRow x) (par : o x%2 = 0) (len : 2 ≤ o x) : Duo x false false := by
  have sum := counts x
  obtain ⟨pos,_,even⟩ := h
  obtain ⟨r,s,t,hr,hs,ht,ls,lt,f⟩ := reserve pos len (b := 0) (by omega)
  obtain ⟨p,r',hp,g,rfl⟩ := Expand.one (w := [1]) hr
  obtain ⟨q,r'',hq,g',rfl⟩ := g.one
  cases g'
  exact ⟨s++t,p,q,perm_append_comm.trans f,
    (neutral_odd hs (by omega)).pass.append (pass_even ht (by omega)),hp,hq⟩

theorem duo_ee (h : EvenRow x) (par : o x%2 = 0) (len : 2 ≤ e x) : Duo x true true := by
  have sum := counts x
  obtain ⟨pos,_,even⟩ := h
  obtain ⟨r,s,t,hr,hs,ht,ls,lt,f⟩ := reserve pos (a := 0) (by omega) len
  obtain ⟨p,r',hp,g,rfl⟩ := Expand.two (w := [2]) hr
  obtain ⟨q,r'',hq,g',rfl⟩ := g.two
  cases g'
  exact ⟨s++t,p,q,perm_append_comm.trans f,
    (neutral_odd hs (by omega)).pass.append (pass_even ht (by omega)),hp,hq⟩

theorem duo_oe (h : EvenRow x) (par : o x%2 = 1) : Duo x false true := by
  have sum := counts x
  obtain ⟨pos,_,even⟩ := h
  obtain ⟨r,s,t,hr,hs,ht,ls,lt,f⟩ := reserve pos (a := 1) (b := 1) (by omega) (by omega)
  obtain ⟨p,r',hp,g,rfl⟩ := Expand.one (w := [2]) hr
  obtain ⟨q,r'',hq,g',rfl⟩ := g.two
  cases g'
  exact ⟨s++t,p,q,perm_append_comm.trans f,
    (neutral_odd hs (by omega)).pass.append (pass_even ht (by omega)),hp,hq⟩

theorem x_info (h : EvenRow x) (cx : color x = .X) : o x%2 = 0 ∧ 2 ≤ o x ∧ e x = 0 := by
  have sum := counts x
  obtain ⟨_,len,par⟩ := h
  unfold color at cx
  split at cx
  · contradiction
  · split at cx <;> first | contradiction | omega

theorem y_info (h : EvenRow x) (cx : color x = .Y) : o x%2 = 0 ∧ 2 ≤ e x := by
  have sum := counts x
  obtain ⟨_,len,par⟩ := h
  unfold color at cx
  split at cx
  · contradiction
  · split at cx <;> first | contradiction | omega

theorem z_info (cx : color x = .Z) : o x%2 = 1 := by
  unfold color at cx
  split at cx
  · assumption
  · split at cx <;> contradiction

theorem x_duo (h : EvenRow x) (cx : color x = .X) : Duo x false false :=
  duo_oo h (x_info h cx).1 (x_info h cx).2.1

theorem y_duo (h : EvenRow x) (cx : color x = .Y) : Duo x true true :=
  duo_ee h (y_info h cx).1 (y_info h cx).2

theorem z_duo (h : EvenRow x) (cx : color x = .Z) : Duo x false true :=
  duo_oe h (z_info cx)

theorem inv4 {A B C D : List Nat} (pa : A.Perm a) (pb : B.Perm b)
    (pc : C.Perm c) (pd : D.Perm d) (k : Nat) :
    (inventory k [A,B,C,D]).Perm (inventory k [a,b,c,d]) := by
  simp only [inventory,append_nil]
  exact (pa.map _).append ((pb.map _).append ((pc.map _).append (pd.map _)))

/-- Edges of the triangle join (d,a), (c,a), (d,c).
The remaining row b pays itself. -/
theorem peel_triangle {r s : Bool} (ha : Duo a i j) (hb : Duo b s s)
    (hc : Duo c j r) (hd : Duo d i r) : Peel [a,b,c,d] := by
  obtain ⟨A,u,u',pa,ga,au,au'⟩ := ha
  obtain ⟨B,pb,gb⟩ := hb.pass
  obtain ⟨C,w,w',pc,gc,cw,cw'⟩ := hc
  obtain ⟨D,v,v',pd,gd,dv,dv'⟩ := hd
  have g := ((((ga.append ((dv.pair au).append (cw.pair au'))).append gc).append gb).append
    (dv'.pair cw')).append gd
  intro t
  obtain ⟨l,carry⟩ := g.2 t
  refine ⟨l,[a,b,c,d],_,.refl _,carry,fun k => ?_⟩
  have f := triangle k u u' w w' v v' A [] C B D ga.1 rfl gc.1 gb.1 gd.1
  simp only [append_nil,nil_append] at f
  exact f.reorder (inv4 pa pb pc pd _)

theorem peel_cycle (ha : Duo a false true) (hb : Duo b false true)
    (hc : Duo c false true) (hd : Duo d false true) : Peel [a,b,c,d] := by
  obtain ⟨A,u,u',pa,ga,au,au'⟩ := ha.swap
  obtain ⟨B,v,v',pb,gb,bv,bv'⟩ := hb.swap
  obtain ⟨C,w,w',pc,gc,cw,cw'⟩ := hc
  obtain ⟨D,r,r',pd,gd,dr,dr'⟩ := hd
  have g := ((((ga.append (bv.pair au)).append gb).append gc).append
    (((dr.pair bv').append (cw.pair au')).append (dr'.pair cw'))).append gd
  intro t
  obtain ⟨l,carry⟩ := g.2 t
  refine ⟨l,[a,b,c,d],_,.refl _,carry,fun k => ?_⟩
  exact (cycle k u u' v v' w w' r r' A B C D ga.1 gb.1 gc.1 gd.1).reorder (inv4 pa pb pc pd _)

end GracefulDiam6.SD62.TwoLane.OddDegree

