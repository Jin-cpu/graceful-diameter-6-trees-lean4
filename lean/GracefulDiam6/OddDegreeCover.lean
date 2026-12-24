import GracefulDiam6.OddDegreeWalk

/-! Composition of interval covers and reading two columns in either order. -/

namespace GracefulDiam6.SD62.TwoLane
open List Ranks

theorem Side.split {tree : RootedH3Tree} {f : V tree → Nat} {n a : Nat}
    {b : Bool} {s t : List Nat} (h : Side f n b a (s ++ t)) :
    Side f n b a s ∧ Side f n b (a+s.length) t := by
  induction s generalizing a with
  | nil => exact ⟨trivial,h⟩
  | cons r s ih =>
    rw [cons_append,Side] at h
    obtain ⟨p,q⟩ := ih h.2
    exact ⟨⟨h.1,p⟩,by rw [length_cons,show a+(s.length+1) = a+1+s.length by omega]; exact q⟩

theorem Cover.join {x y u v a b : Nat} {s t : Trace} (p : Cover x y u v s)
    (q : Cover u v a b t) : Cover x y a b (s ⋄ t) := by
  have hp := p.bounds
  have hq := q.bounds
  constructor
  · simp only [Trace.join,length_append]
    omega
  · intro T f total lower bottom remaining lo hi low high tail
    obtain ⟨l,l'⟩ := Side.split (s := s.low) low
    obtain ⟨h,h'⟩ := Side.split (s := s.high) high
    simp only [Trace.join,length_append] at hi tail ⊢
    rw [show s.low.length+t.low.length+(s.high.length+t.high.length)+remaining =
        s.low.length+s.high.length+(t.low.length+t.high.length+remaining) by omega]
    apply p.fill lo (by omega) l h
    intro start floor eq eq' size
    apply q.fill eq' size
    · rwa [eq]
    · rwa [show v + floor = y+bottom+s.high.length by omega]
    · intro next base pos
      exact tail next base (by omega)

namespace OddDegree
variable {α β : Type}

/-- The selected alternating subsequence. -/
def column (b : Bool) : List α → List α
  | [] => []
  | a :: s => if b then a :: column (!b) s else column (!b) s

def after (b : Bool) (n : Nat) : Bool := if n%2 = 0 then b else !b

theorem column_append (b : Bool) (s t : List α) :
    column b (s ++ t) = column b s ++ column (after b s.length) t := by
  induction s generalizing b with
  | nil => simp [column,after]
  | cons x xs ih =>
    have eq : after b (xs.length+1) = after (!b) xs.length := by
      unfold after
      split <;> split <;> first | omega | rfl | exact (Bool.not_not _).symm
    simp only [cons_append,column,length_cons,eq,ih]
    cases b <;> rfl

theorem column_map (b : Bool) (g : α → β) (s : List α) :
    column b (s.map g) = (column b s).map g := by
  induction s generalizing b with
  | nil => rfl
  | cons x xs ih => cases b <;> simp [column,ih]

theorem column_perm (b : Bool) (s : List α) :
    (column b s ++ column (!b) s).Perm s := by
  induction s generalizing b with
  | nil => exact .nil
  | cons x xs ih =>
    cases b
    · exact (perm_middle (l₁ := column true xs)).trans (.cons _ (ih true))
    · exact .cons _ (ih false)

theorem column_deal (s : List Nat) : Deal (column true s) (column false s) s := by
  induction s with
  | nil => exact .nil
  | cons x xs ih => exact .cons ih

def locate (k r : Nat) := 2*k+r

def sides (b : Bool) (k : Nat) (s : List Nat) : Trace :=
  ⟨(column b s).map (locate k),(column (!b) s).map (locate k)⟩

theorem sides_append (b : Bool) (k : Nat) (s t : List Nat) :
    sides b k (s ++ t) = sides b k s ⋄ sides (after b s.length) k t := by
  have eq : after (!b) s.length = !(after b s.length) := by
    unfold after
    split <;> rfl
  simp only [sides,Trace.join,column_append,map_append,eq]

/-- All rank indices are local to a suffix. A prefix of 2k rows translates
the two starting coordinates by k and every rank by 2k. -/
def Span (b : Bool) (x y u v : Nat) (s : List Nat) : Prop :=
  ∀ k, Cover (k+x) (k+y) (k+u) (k+v) (sides b k s)

theorem Span.append {b : Bool} {x y u v a d : Nat} {s t : List Nat}
    (p : Span b x y u v s) (q : Span (after b s.length) u v a d t) :
    Span b x y a d (s ++ t) := by
  intro k
  rw [sides_append]
  exact (p k).join (q k)

end OddDegree
end GracefulDiam6.SD62.TwoLane

