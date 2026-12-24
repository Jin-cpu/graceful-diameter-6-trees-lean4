import GracefulDiam6.OddDegreeRows
import GracefulDiam6.OddDegreeCover

/-! A stock expansion retains the rank even when the entry is a free slot.
A row class allows increments of two odd stars and/or four even stars. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

abbrev Kind := Nat × Nat × Nat

/-- The two low bits of f control which coordinates can grow. -/
def FitsKind (r : List Nat) (q : Kind) : Prop :=
  let a := q.1
  let b := q.2.1
  let f := q.2.2
  Fits r a b ∧ (f%2 = 0 → o r = a) ∧ (f < 2 → e r = b)

def rowWord (q : Kind) : List Nat :=
  replicate q.1 1 ++ replicate q.2.1 2 ++ (if q.2.2 = 0 then [] else [0])

variable {s t u : Stock} {rs ss : Rows} {r w : List Nat}
variable {q : Kind} {qs : List Kind} {k : Nat}

theorem FitsKind.expand (h : FitsKind r q) : ∃ ys, Expand (rowWord q) ys ∧ ys.Perm r := by
  obtain ⟨⟨a,b,c,d,f⟩,g,l⟩ := h
  unfold rowWord
  split
  · next eq =>
      have ho := expand_ones (all_odd r)
      have he := expand_twos (all_even a)
      rw [show (odds r).length = q.1 from g (by omega)] at ho
      rw [show (evens r).length = q.2.1 from l (by omega)] at he
      rw [append_nil]
      exact ⟨_,ho.append he,partition r⟩
  · exact Fits.expand ⟨a,b,c,d,f⟩ (.refl _)

inductive MatchStock : Stock → Stock → Prop where
  | nil : MatchStock [] []
  | cons {i c s u r} : Atom c r → MatchStock s u →
      MatchStock ((i,c)::s) (tag i r ++ u)

theorem MatchStock.append {v : Stock} (h : MatchStock s t) (g : MatchStock u v) :
    MatchStock (s ++ u) (t ++ v) := by
  induction h with
  | nil => exact g
  | cons a _ ih => rw [cons_append,append_assoc]; exact .cons a ih

theorem MatchStock.row (h : Expand w r) (k : Nat) : MatchStock (tag k w) (tag k r) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => unfold tag; rw [map_append]; exact .cons a ih

theorem MatchStock.reorder (h : MatchStock s t) (p : s.Perm u) :
    ∃ v, MatchStock u v ∧ v.Perm t := by
  induction p generalizing t with
  | nil => exact ⟨_,h,.refl _⟩
  | cons x _ ih =>
    cases h with
    | cons f g =>
      obtain ⟨v,m,q⟩ := ih g
      exact ⟨_,.cons f m,q.append_left _⟩
  | swap x y l =>
    cases h with
    | cons f g =>
      cases g with
      | @cons _ _ _ t _ a b =>
        refine ⟨_,.cons a (.cons f b), ?_⟩
        rw [← append_assoc, ← append_assoc]
        exact perm_append_comm.append_right t
  | trans _ _ ih jh =>
    obtain ⟨v,m,q⟩ := ih h
    obtain ⟨v',m',q'⟩ := jh m
    exact ⟨v',m',q'.trans q⟩

theorem MatchStock.values (h : MatchStock s t) : Expand (s.map Prod.snd) (t.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | @cons i c s u r a _ ih =>
    have e : (tag i r).map Prod.snd = r := by rw [tag,map_map]; exact map_id r
    rw [map_append,e]
    exact .cons a ih

inductive Realizes : List Kind → Rows → Prop where
  | nil : Realizes [] []
  | cons {q : Kind} {r : List Nat} {qs : List Kind} {rs : Rows} :
      FitsKind r q → Realizes qs rs → Realizes (q::qs) (r::rs)

theorem Realizes.length (h : Realizes qs rs) : rs.length = qs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Realizes.expand (h : Realizes qs rs) (k : Nat) :
    ∃ s, MatchStock (inventory k (qs.map rowWord)) s ∧ s.Perm (inventory k rs) := by
  induction h generalizing k with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons a _ ih =>
    obtain ⟨ys,ex,p⟩ := a.expand
    obtain ⟨v,m,g⟩ := ih (k+1)
    exact ⟨_,(MatchStock.row ex k).append m,(p.map (Prod.mk k)).append g⟩

def shift (k : Nat) (z : Nat × Nat) := (k+z.1,z.2)

theorem shift_inv (rs : Rows) (k n : Nat) :
    (inventory n rs).map (shift k) = inventory (k+n) rs := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    simp only [inventory,map_append,map_map,shift,Function.comp_def] at *
    rw [ih, Nat.add_assoc]

def mark (z : Nat × Nat) := (z.1, z.2 == 0)

inductive Spread : List (Nat × Bool) → List Nat → Prop where
  | nil : Spread [] []
  | single {r : Nat} {w : List (Nat × Bool)} {t : List Nat} : Spread w t → Spread ((r,false)::w) (r::t)
  | many {r n : Nat} {w : List (Nat × Bool)} {t : List Nat} :
      n%2 = 0 → Spread w t → Spread ((r,true)::w) (replicate n r ++ t)

theorem MatchStock.spread (h : MatchStock s t) : Spread (s.map mark) (t.map Prod.fst) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    cases a with
    | one => exact .single ih
    | two => exact .single ih
    | pad p =>
      simp only [tag,map_append,map_map,Function.comp_def,map_const']
      exact .many p.1 ih

end GracefulDiam6.SD62.TwoLane.OddDegree

