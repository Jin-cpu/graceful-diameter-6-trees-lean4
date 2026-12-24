import GracefulDiam6.OddDegreeColors

/-! A four-row block can sometimes select either outgoing state. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

def Move (i j : Bool) (w : List Nat) := ∀ xs, Expand w xs → Carry i j xs

variable {i j : Bool} {w : List Nat}

namespace Move

theorem nil : Move i i [] := by
  intro xs hx
  cases hx
  exact fun _ h => h

theorem pad (m : Move i j w) : Move i j (0::w) := by
  intro xs h
  cases h with
  | cons a b => cases a with | pad z => exact (z.2 i).carry.append (m _ b)

theorem o (m : Move false j w) : Move false j (1::w) := by
  intro xs h t ok
  obtain ⟨_,_,x,g,rfl⟩ := h.one
  exact .odd x (m _ g t ok)

theorem oo (m : Move true j w) : Move true j (1::1::w) := by
  intro xs h t ok
  obtain ⟨_,_,x,g,rfl⟩ := h.one
  obtain ⟨_,_,y,l,rfl⟩ := g.one
  exact .doo x y (m _ l t ok)

theorem ee (m : Move (!i) j w) : Move i j (2::2::w) := by
  intro xs h
  obtain ⟨_,_,x,g,rfl⟩ := h.two
  obtain ⟨_,_,y,l,rfl⟩ := g.two
  exact (Carry.ee x y i).append (m _ l)

theorem eoooe (m : Move false j w) : Move false j (2::1::1::1::2::w) := by
  intro xs h t ok
  obtain ⟨_,_,a,ha,rfl⟩ := h.two
  obtain ⟨_,_,b,hb,rfl⟩ := ha.one
  obtain ⟨_,_,c,hc,rfl⟩ := hb.one
  obtain ⟨_,_,d,hd,rfl⟩ := hc.one
  obtain ⟨_,_,e,he,rfl⟩ := hd.two
  exact .eoooe a b c d e (m _ he t ok)

theorem oeooe (m : Move false j w) : Move true j (1::2::1::1::2::w) := by
  intro xs h t ok
  obtain ⟨_,_,a,ha,rfl⟩ := h.one
  obtain ⟨_,_,b,hb,rfl⟩ := ha.two
  obtain ⟨_,_,c,hc,rfl⟩ := hb.one
  obtain ⟨_,_,d,hd,rfl⟩ := hc.one
  obtain ⟨_,_,e,he,rfl⟩ := hd.two
  exact .doeooe a b c d e (m _ he t ok)

end Move

def Two (s : Shape) (u v : Nat) (A : List Nat) :=
  (u = 1 ∨ u = 2) ∧ (v = 1 ∨ v = 2) ∧ (u::v::A).Perm (model s) ∧ width A%2 = 0

instance (s : Shape) (u v : Nat) (A : List Nat) : Decidable (Two s u v A) := by
  unfold Two; infer_instance

private theorem takeOne {x : Nat} {xs : List Nat} (h : Expand (x::w) xs) (ok : x = 1 ∨ x = 2) :
    ∃ u t, Atom x [u] ∧ Expand w t ∧ xs = u::t := by
  rcases ok with rfl|rfl
  · obtain ⟨u,t,p,g,rfl⟩ := h.one
    exact ⟨u,t,.one p,g,rfl⟩
  · obtain ⟨u,t,p,g,rfl⟩ := h.two
    exact ⟨u,t,.two p,g,rfl⟩

theorem Two.extract {s : Shape} {u v : Nat} {A x : List Nat} (q : Two s u v A)
    (h : Has x s) : ∃ r p t, (r ++ [p,t]).Perm x ∧ r.length%2 = 0 ∧ Expand A r ∧
      Atom u [p] ∧ Atom v [t] := by
  obtain ⟨hu,hv,m,even⟩ := q
  obtain ⟨z,g,p⟩ := h.expand m
  obtain ⟨a,_,ha,f,rfl⟩ := takeOne g hu
  obtain ⟨b,r,hb,e,rfl⟩ := takeOne f hv
  exact ⟨r,a,b,perm_append_comm.trans p,e.parity.trans even,e,ha,hb⟩

variable {sa sb sc sd : Shape} {a b c d : List Nat}

theorem block_triangle (ha : Has a sa) (hb : Has b sb) (hc : Has c sc) (hd : Has d sd)
    (x x' z z' t t' : Nat) (A L C R D : List Nat)
    (ok : Two sa x x' A ∧ (L ++ R).Perm (model sb) ∧ width L%2 = 0 ∧ width R%2 = 0 ∧
      Two sc z z' C ∧ Two sd t t' D)
    (m : Move i j (A ++ [t,x,z,x'] ++ L ++ C ++ R ++ [t',z'] ++ D)) :
    Block [a,b,c,d] i j := by
  obtain ⟨ta,pb,hl,hr,tc,td⟩ := ok
  obtain ⟨f,u,u',pa,fa,ea,eu,eu'⟩ := ta.extract ha
  obtain ⟨s,es,ps⟩ := hb.expand pb
  obtain ⟨l,r,el,er,rfl⟩ := es.split
  obtain ⟨g,v,v',pc,fc,ec,ev,ev'⟩ := tc.extract hc
  obtain ⟨h,y,y',pd,fd,ed,ey,ey'⟩ := td.extract hd
  have e₁ : Expand [t,x,z,x'] [y,u,v,u'] := .cons ey (.cons eu (.cons ev (.cons eu' .nil)))
  have e₂ : Expand [t',z'] [y',v'] := .cons ey' (.cons ev' .nil)
  have pay := m _ ((((((ea.append e₁).append el).append ec).append er).append e₂).append ed)
  refine ⟨_,_,.refl _,pay,fun k => ?_⟩
  exact (triangle k u u' v v' y y' f l g r h fa (el.parity.trans hl) fc
    (er.parity.trans hr) fd).reorder (inv4 pa ps pc pd _)

theorem block_cycle (ha : Has a sa) (hb : Has b sb) (hc : Has c sc) (hd : Has d sd)
    (x x' y y' z z' t t' : Nat) (A B C D : List Nat)
    (ok : Two sa x x' A ∧ Two sb y y' B ∧ Two sc z z' C ∧ Two sd t t' D)
    (m : Move i j (A ++ [y,x] ++ B ++ C ++ [t,y',z,x',t',z'] ++ D)) :
    Block [a,b,c,d] i j := by
  obtain ⟨ta,tb,tc,td⟩ := ok
  obtain ⟨f,u,u',pa,fa,ea,eu,eu'⟩ := ta.extract ha
  obtain ⟨s,w,w',pb,fb,eb,ew,ew'⟩ := tb.extract hb
  obtain ⟨g,v,v',pc,fc,ec,ev,ev'⟩ := tc.extract hc
  obtain ⟨h,q,q',pd,fd,ed,eq,eq'⟩ := td.extract hd
  have e₁ : Expand [y,x] [w,u] := .cons ew (.cons eu .nil)
  have e₂ : Expand [t,y',z,x',t',z'] [q,w',v,u',q',v'] :=
    .cons eq (.cons ew' (.cons ev (.cons eu' (.cons eq' (.cons ev' .nil)))))
  have pay := m _ (((((ea.append e₁).append eb).append ec).append e₂).append ed)
  refine ⟨_,_,.refl _,pay,fun k => ?_⟩
  exact (cycle k u u' w w' v v' q q' f s g h fa fb fc fd).reorder (inv4 pa pb pc pd _)

def Switch (rs : Rows) : Prop := ∀ i j, Block rs i j

theorem Switch.reorder {rs ss : Rows} (h : Switch rs) (p : rs.Perm ss) : Switch ss :=
  fun i j => (h i j).reorder p

theorem perm4 {r s t u : List Nat} (pa : Nat) (pb pc pd : Nat)
    (idx : [pa,pb,pc,pd].Perm [0,1,2,3]) (f : Nat → List Nat)
    (eq : [f pa,f pb,f pc,f pd] = [r,s,t,u])
    (eq' : [f 0,f 1,f 2,f 3] = [a,b,c,d]) : [r,s,t,u].Perm [a,b,c,d] := by
  rw [← eq,← eq']
  exact idx.map f

end GracefulDiam6.SD62.TwoLane.OddDegree

