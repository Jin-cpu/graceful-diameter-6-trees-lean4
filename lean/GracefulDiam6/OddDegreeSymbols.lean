import GracefulDiam6.OddDegreeWalk

/-!
The symbol 0 is a slot for a neutral block (possibly empty).
It is never an actual star of size zero.  Symbols 1 and 2 are one
positive odd and one positive even star, respectively.
-/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

def phase (d : Bool) : State := if d then .D else .N

def Carry (d e : Bool) (xs : List Nat) : Prop :=
  ∀ t, Accept (phase e) t → Accept (phase d) (xs ++ t)

/-- Payment by consecutive pairs can be read from either column first. -/
inductive Pairs : Bool → Bool → List Nat → Prop where
  | nil {i} : Pairs i i []
  | oo {i j a b t} : Odd a → Odd b → Pairs i j t → Pairs i j (a::b::t)
  | ee {i j a b t} : Even a → Even b → Pairs (!i) j t → Pairs i j (a::b::t)

def Pass (xs : List Nat) : Prop := xs.length%2 = 0 ∧ ∀ d, ∃ e, Pairs d e xs

def Neutral (xs : List Nat) : Prop := xs.length%2 = 0 ∧ ∀ d, Pairs d d xs

variable {a b c d : Nat} {xs ys zs : List Nat}

theorem Carry.append {i j k} (h : Carry i j xs) (g : Carry j k ys) :
    Carry i k (xs ++ ys) := fun t ok => by rw [append_assoc]; exact h _ (g t ok)

theorem Pairs.append {i j k} (h : Pairs i j xs) (g : Pairs j k ys) :
    Pairs i k (xs ++ ys) := by
  induction h with
  | nil => exact g
  | oo a b _ ih => exact .oo a b (ih g)
  | ee a b _ ih => exact .ee a b (ih g)

theorem Pass.append (h : Pass xs) (g : Pass ys) : Pass (xs ++ ys) := by
  refine ⟨by rw [length_append]; have := h.1; have := g.1; omega, fun i => ?_⟩
  obtain ⟨j, p⟩ := h.2 i
  obtain ⟨k, q⟩ := g.2 j
  exact ⟨k,p.append q⟩

theorem Neutral.append (h : Neutral xs) (g : Neutral ys) : Neutral (xs ++ ys) := by
  refine ⟨by rw [length_append]; have := h.1; have := g.1; omega, fun i => ?_⟩
  exact (h.2 i).append (g.2 i)

theorem Neutral.pass (h : Neutral xs) : Pass xs := ⟨h.1,fun i => ⟨i,h.2 i⟩⟩

theorem Neutral.empty : Neutral [] := ⟨rfl, fun _ => .nil⟩

theorem Neutral.oo (ha : Odd a) (hb : Odd b) : Neutral [a,b] :=
  ⟨by simp,fun _ => .oo ha hb .nil⟩

theorem Carry.ee (ha : Even a) (hb : Even b) (i : Bool) : Carry i (!i) [a,b] := by
  intro t ok
  cases i
  · exact .ee ha hb.2 ok
  · exact .dee ha.2 hb ok

theorem Pairs.carry {i j} (h : Pairs i j xs) : Carry i j xs := by
  induction h with
  | nil => exact fun _ a => a
  | @oo i j a b t ha hb _ ih =>
    intro r ok
    cases i
    · exact .odd ha (.odd hb (ih _ ok))
    · exact .doo ha hb (ih _ ok)
  | ee ha hb _ ih => exact (Carry.ee ha hb _).append ih

theorem Neutral.eeee (ha : Even a) (hb : Even b) (hc : Even c) (hd : Even d) :
    Neutral [a,b,c,d] := by
  refine ⟨by simp, fun i => .ee ha hb (.ee hc hd ?_)⟩
  rw [Bool.not_not]
  exact .nil

theorem Pass.ee (ha : Even a) (hb : Even b) : Pass [a,b] :=
  ⟨by simp,fun i => ⟨!i, .ee ha hb .nil⟩⟩

inductive Atom : Nat → List Nat → Prop where
  | pad {s} : Neutral s → Atom 0 s
  | one {x} : Odd x → Atom 1 [x]
  | two {x} : Even x → Atom 2 [x]

inductive Expand : List Nat → List Nat → Prop where
  | nil : Expand [] []
  | cons {x w s t} : Atom x s → Expand w t → Expand (x::w) (s ++ t)

variable {u v w : List Nat}

theorem Expand.append (h : Expand u xs) (g : Expand v ys) : Expand (u ++ v) (xs ++ ys) := by
  induction h with
  | nil => exact g
  | cons h _ ih => rw [cons_append, append_assoc]; exact .cons h ih

theorem Expand.split (h : Expand (u ++ v) xs) :
    ∃ s t, Expand u s ∧ Expand v t ∧ xs = s ++ t := by
  induction u generalizing xs with
  | nil => exact ⟨[],xs,.nil,h,rfl⟩
  | cons x u ih =>
    cases h with
    | @cons _ _ a b f g =>
      obtain ⟨s,t,p,q,rfl⟩ := ih g
      exact ⟨a ++ s,t,.cons f p,q,(append_assoc ..).symm⟩

theorem Expand.reorder (p : u.Perm v) (h : Expand u xs) :
    ∃ ys, Expand v ys ∧ ys.Perm xs := by
  induction p generalizing xs with
  | nil => exact ⟨_,h,.refl _⟩
  | cons x _ ih =>
    cases h with
    | cons f g =>
      obtain ⟨s,p,q⟩ := ih g
      exact ⟨_,.cons f p,q.append_left _⟩
  | swap x y l =>
    cases h with
    | cons f g =>
      cases g with
      | @cons _ _ _ t a b =>
        refine ⟨_,.cons a (.cons f b), ?_⟩
        rw [← append_assoc, ← append_assoc]
        exact perm_append_comm.append_right t
  | trans _ _ ih jh =>
    obtain ⟨s,p,q⟩ := ih h
    obtain ⟨t,r,g⟩ := jh p
    exact ⟨t,r,g.trans q⟩

def width (u : List Nat) := u.count 1 + u.count 2

theorem Expand.parity (h : Expand u xs) : xs.length%2 = width u%2 := by
  unfold width
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [length_append]
    cases a with
    | pad z => have := z.1; simp only [count_cons]; simp; omega
    | one => simp; omega
    | two => simp; omega

theorem Expand.one (h : Expand (1::w) xs) : ∃ x t, Odd x ∧ Expand w t ∧ xs = x::t := by
  cases h with
  | cons a b => cases a with | one hx => exact ⟨_,_,hx,b,rfl⟩

theorem Expand.two (h : Expand (2::w) xs) : ∃ x t, Even x ∧ Expand w t ∧ xs = x::t := by
  cases h with
  | cons a b => cases a with | two hx => exact ⟨_,_,hx,b,rfl⟩

/-- Proving a payment on symbols suffices for every possible expansion. -/
def PaysAll (i : Bool) (u : List Nat) := ∀ xs, Expand u xs → Accept (phase i) xs

namespace PaysAll
variable {i : Bool}

theorem nil : PaysAll i [] := by
  intro xs h
  cases h
  exact .stop

theorem pad (p : PaysAll i w) : PaysAll i (0::w) := by
  intro xs h
  cases h with
  | cons a b => cases a with | pad z => exact (z.2 i).carry _ (p _ b)

theorem o (p : PaysAll false w) : PaysAll false (1::w) := by
  intro xs h
  obtain ⟨_,_,x,g,rfl⟩ := h.one
  exact .odd x (p _ g)

theorem ee (p : PaysAll (!i) w) : PaysAll i (2::2::w) := by
  intro xs h
  obtain ⟨_,_,x,g,rfl⟩ := h.two
  obtain ⟨_,_,y,j,rfl⟩ := g.two
  exact Carry.ee x y i _ (p _ j)

theorem oo (p : PaysAll true w) : PaysAll true (1::1::w) := by
  intro xs h
  obtain ⟨_,_,x,g,rfl⟩ := h.one
  obtain ⟨_,_,y,j,rfl⟩ := g.one
  exact .doo x y (p _ j)

theorem e : PaysAll false [2] := by
  intro xs h
  obtain ⟨_,_,_,g,rfl⟩ := h.two
  cases g
  exact .last .stop

theorem eo : PaysAll true [2,1] := by
  intro xs h
  obtain ⟨_,_,x,g,rfl⟩ := h.two
  obtain ⟨_,_,y,j,rfl⟩ := g.one
  cases j
  exact .deo x.2 y .stop

theorem eee : PaysAll false [2,2,2] := by
  intro xs h
  obtain ⟨_,_,x,g,rfl⟩ := h.two
  obtain ⟨_,_,y,j,rfl⟩ := g.two
  obtain ⟨_,_,z,k,rfl⟩ := j.two
  cases k
  exact .eee x y z

theorem oeooo : PaysAll true [1,2,1,1,1] := by
  intro xs h
  obtain ⟨_,_,a,ha,rfl⟩ := h.one
  obtain ⟨_,_,b,hb,rfl⟩ := ha.two
  obtain ⟨_,_,c,hc,rfl⟩ := hb.one
  obtain ⟨_,_,d,hd,rfl⟩ := hc.one
  obtain ⟨_,_,e,he,rfl⟩ := hd.one
  cases he
  exact .doeooo a b c d e

theorem oeooe (p : PaysAll false w) : PaysAll true (1::2::1::1::2::w) := by
  intro xs h
  obtain ⟨_,_,a,ha,rfl⟩ := h.one
  obtain ⟨_,_,b,hb,rfl⟩ := ha.two
  obtain ⟨_,_,c,hc,rfl⟩ := hb.one
  obtain ⟨_,_,d,hd,rfl⟩ := hc.one
  obtain ⟨_,_,e,he,rfl⟩ := hd.two
  exact .doeooe a b c d e (p _ he)

end PaysAll

end GracefulDiam6.SD62.TwoLane.OddDegree

