import GracefulDiam6.OddDegreeExpand
import GracefulDiam6.OddDegreeBand
import GracefulDiam6.OddDegreeTrace

/-! Combine an expandable geometric outline and a payment proof over the
same ordered tickets. No star, including the first in a group, is shared. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

def singles (s : List Nat) := s.map fun r => (r,false)

variable {b i : Bool} {x y u v m n k a d r : Nat}
variable {s t : List Nat} {w : List (Nat × Bool)} {qs : List Kind} {rs : Rows}

theorem Spread.fixed (h : Spread (singles s ++ w) t) :
    ∃ z, t = s ++ z ∧ Spread w z := by
  induction s generalizing t with
  | nil => exact ⟨t,rfl,h⟩
  | cons a s ih =>
    cases h with
    | single g =>
      obtain ⟨z,rfl,p⟩ := ih g
      exact ⟨z,rfl,p⟩

def Outline (b : Bool) (x y u v : Nat) (w : List (Nat × Bool)) :=
  ∀ t, Spread w t → Span b x y u v t

theorem Outline.nil : Outline b x y x y [] := by
  intro t h
  cases h
  exact fun _ => Walk.nil.cover

theorem Outline.start (p : Span b x y a d s)
    (q : Outline (after b s.length) a d u v w) :
    Outline b x y u v (singles s ++ w) := by
  intro t h
  obtain ⟨z,rfl,g⟩ := h.fixed
  exact p.append (q z g)

theorem Outline.insert (r : Nat) (allowed : r = 2*y ∨ r+1 = 2*x)
    (p : Outline b x y u v w) : Outline b x y u v ((r,true)::w) := by
  intro t h
  cases h with
  | @many _ l _ z e g =>
    apply (Span.pause (b := b) allowed e).append
    rw [show after b (replicate l r).length = b by simp [after,e]]
    exact p z g

def Handles (i : Bool) (qs : List Kind) : Prop :=
  ∀ rs, Realizes qs rs → ∀ k, Solved k i rs

theorem Handles.perm {us : List Kind} (h : Handles i qs) (p : qs.Perm us) :
    Handles i us := by
  intro rs g
  suffices ∃ ss, ss.Perm rs ∧ Realizes qs ss by
    obtain ⟨ss,m,e⟩ := this
    exact fun k => (h ss e k).reorder m
  clear h
  induction p generalizing rs with
  | nil => exact ⟨rs,.refl _,g⟩
  | cons a _ ih =>
    cases g with
    | cons u v =>
      obtain ⟨s,h,q⟩ := ih _ v
      exact ⟨_,.cons _ h,.cons u q⟩
  | swap x y l =>
    cases g with
    | cons a z =>
      cases z with
      | cons b t => exact ⟨_,.swap ..,.cons b (.cons a t)⟩
  | trans _ _ ih jh =>
    obtain ⟨s,h,q⟩ := jh _ g
    obtain ⟨t,u,m⟩ := ih _ q
    exact ⟨t,u.trans h,m⟩

theorem byStock {stock : Stock}
    (len : qs.length = 2*n+1)
    (inv : stock.Perm (inventory 0 (qs.map rowWord)))
    (outline : Outline b 0 0 (corner n b) (corner n (!b)) (stock.map mark))
    (pay : PaidFor i (stock.map Prod.snd)) :
    Handles i qs := by
  intro rs g k
  obtain ⟨raw,p,sig⟩ := g.expand 0
  obtain ⟨ts,q,m⟩ := p.reorder inv.symm
  let lo := (column b ts).map (shift (2*k))
  let hi := (column (!b) ts).map (shift (2*k))
  refine ⟨rs,n,b,lo,hi,ts.map Prod.snd,.refl _,g.length.trans len,?_,?_,?_,pay _ q.values⟩
  · have c := outline _ q.spread k
    have eq (b : Bool) : k+corner n b = corner (k+n) b := by cases b <;> rfl
    rw [eq,eq] at c
    simpa only [sides,column_map,map_map,Function.comp_def,locate,lo,hi,shift,Nat.add_zero] using c
  · have a := ((column_perm b ts).trans (m.trans sig)).map (shift (2*k))
    rw [map_append,shift_inv] at a
    exact a
  · have e := column_deal (ts.map Prod.snd)
    rw [column_map,column_map] at e
    cases b <;> simpa only [lo,hi,Read,map_map,Function.comp_def,shift,
      Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] using e

end GracefulDiam6.SD62.TwoLane.OddDegree

