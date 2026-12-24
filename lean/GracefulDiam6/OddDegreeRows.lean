import GracefulDiam6.OddDegreeSymbols

/-! Reducing positive rows to finite parity data without bounding their length. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

def Positive (xs : List Nat) : Prop := ∀ x ∈ xs, 0 < x
def isOdd (x : Nat) := x%2 == 1
def odds (xs : List Nat) := xs.filter isOdd
def evens (xs : List Nat) := xs.filter fun x => !(isOdd x)
abbrev o (xs : List Nat) := (odds xs).length
abbrev e (xs : List Nat) := (evens xs).length
def pivot (xs : List Nat) := if o xs % 2 = 1 then 1 else 2

/-- The residual counts can be sent through a single neutral slot. -/
def Fits (xs : List Nat) (a b : Nat) : Prop :=
  Positive xs ∧ a ≤ o xs ∧ b ≤ e xs ∧ (o xs - a)%2 = 0 ∧ (e xs - b)%4 = 0

def base (a b : Nat) := replicate a 1 ++ replicate b 2 ++ [0]

variable {xs ys zs w : List Nat} {a b : Nat}

theorem partition (xs : List Nat) : (odds xs ++ evens xs).Perm xs :=
  filter_append_perm _ _

theorem counts (xs : List Nat) : o xs + e xs = xs.length := by
  simpa only [o,e,length_append] using (partition xs).length_eq

theorem all_odd (xs : List Nat) : ∀ x ∈ odds xs, Odd x := by
  intro x hx
  exact beq_iff_eq.mp (mem_filter.mp hx).2

theorem all_even (h : Positive xs) : ∀ x ∈ evens xs, Even x := by
  intro x hx
  obtain ⟨m,p⟩ := mem_filter.mp hx
  simp only [isOdd,Bool.not_eq_true',beq_eq_false_iff_ne] at p
  exact ⟨h x m,by omega⟩

theorem neutral_odd {xs : List Nat} (hs : ∀ x ∈ xs, Odd x) (len : xs.length%2 = 0) : Neutral xs := by
  match xs with
  | [] => exact .empty
  | [_] => simp at len
  | x::y::t =>
    simp only [forall_mem_cons] at hs
    exact (Neutral.oo hs.1 hs.2.1).append (neutral_odd hs.2.2 (by simp only [length_cons] at len; omega))
termination_by structural xs

theorem pass_even {xs : List Nat} (hs : ∀ x ∈ xs, Even x) (len : xs.length%2 = 0) : Pass xs := by
  match xs with
  | [] => exact Neutral.empty.pass
  | [_] => simp at len
  | x::y::t =>
    simp only [forall_mem_cons] at hs
    exact (Pass.ee hs.1 hs.2.1).append (pass_even hs.2.2 (by simp only [length_cons] at len; omega))
termination_by structural xs

theorem neutral_even {xs : List Nat} (hs : ∀ x ∈ xs, Even x) (len : xs.length%4 = 0) : Neutral xs := by
  match xs with
  | [] => exact .empty
  | [_] | [_,_] | [_,_,_] => simp at len
  | x::y::z::a::t =>
    simp only [forall_mem_cons] at hs
    exact (Neutral.eeee hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).append
      (neutral_even hs.2.2.2.2 (by simp only [length_cons] at len; omega))
termination_by structural xs

theorem expand_ones (hs : ∀ x ∈ xs, Odd x) : Expand (replicate xs.length 1) xs := by
  induction xs with
  | nil => exact .nil
  | cons x t ih =>
    simp only [forall_mem_cons] at hs
    rw [length_cons,replicate_succ]
    exact .cons (.one hs.1) (ih hs.2)

theorem expand_twos (hs : ∀ x ∈ xs, Even x) : Expand (replicate xs.length 2) xs := by
  induction xs with
  | nil => exact .nil
  | cons x t ih =>
    simp only [forall_mem_cons] at hs
    rw [length_cons,replicate_succ]
    exact .cons (.two hs.1) (ih hs.2)

/-- Reserve the first a odd and b even entries. -/
theorem reserve (h : Positive xs) (ha : a ≤ o xs) (hb : b ≤ e xs) :
    ∃ r s t, Expand (replicate a 1 ++ replicate b 2) r ∧
      (∀ x ∈ s, Odd x) ∧ (∀ x ∈ t, Even x) ∧ s.length = o xs - a ∧ t.length = e xs - b ∧
      (r ++ (s ++ t)).Perm xs := by
  have ho := expand_ones (xs := (odds xs).take a)
    (fun _ m => all_odd xs _ (mem_of_mem_take m))
  have he := expand_twos (xs := (evens xs).take b)
    (fun _ m => all_even h _ (mem_of_mem_take m))
  rw [length_take_of_le ha] at ho
  rw [length_take_of_le hb] at he
  refine ⟨_,(odds xs).drop a,(evens xs).drop b,ho.append he,
    fun _ m => all_odd xs _ (mem_of_mem_drop m), fun _ m => all_even h _ (mem_of_mem_drop m),
    length_drop,length_drop,?_⟩
  apply Perm.trans _ (partition xs)
  apply perm_iff_count.mpr
  intro z
  have h₁ := congrArg (count z) (take_append_drop a (odds xs))
  have h₂ := congrArg (count z) (take_append_drop b (evens xs))
  simp only [count_append] at *
  omega

theorem Fits.expand (h : Fits xs a b) (p : w.Perm (base a b)) :
    ∃ ys, Expand w ys ∧ ys.Perm xs := by
  obtain ⟨pos,ha,hb,oa,eb⟩ := h
  obtain ⟨r,s,t,hr,hs,ht,ls,lt,q⟩ := reserve pos ha hb
  have n := (neutral_odd hs (ls.symm ▸ oa)).append (neutral_even ht (lt.symm ▸ eb))
  have pad : Expand [0] (s ++ t) := by
    simpa only [append_nil] using Expand.cons (.pad n) .nil
  obtain ⟨ys,g,m⟩ := (hr.append pad).reorder p.symm
  exact ⟨ys,g,m.trans q⟩

theorem pivot_cases (xs : List Nat) : pivot xs = 1 ∨ pivot xs = 2 := by
  unfold pivot; split <;> simp

theorem tip (h : Positive xs) (odd : xs.length%2 = 1) :
    ∃ p body, (p::body).Perm xs ∧ Pass body ∧ Atom (pivot xs) [p] := by
  have sum := counts xs
  unfold pivot
  split
  · obtain ⟨r,s,t,hr,hs,ht,ls,lt,q⟩ := reserve h (a := 1) (b := 0) (by omega) (by omega)
    obtain ⟨x,u,hx,g,rfl⟩ := Expand.one (w := []) hr
    cases g
    exact ⟨x,s++t,q, (neutral_odd hs (by omega)).pass.append (pass_even ht (by omega)),.one hx⟩
  · obtain ⟨r,s,t,hr,hs,ht,ls,lt,q⟩ := reserve h (a := 0) (b := 1) (by omega) (by omega)
    obtain ⟨x,u,hx,g,rfl⟩ := Expand.two (w := []) hr
    cases g
    exact ⟨x,s++t,q, (neutral_odd hs (by omega)).pass.append (pass_even ht (by omega)),.two hx⟩

theorem same_pair {p q : Nat} (hp : Atom (pivot xs) [p]) (hq : Atom (pivot xs) [q]) :
    Pass [q,p] := by
  rcases pivot_cases xs with h|h <;> rw [h] at hp hq
  · cases hp with | one a => cases hq with | one b => exact (Neutral.oo b a).pass
  · cases hp with | two a => cases hq with | two b => exact .ee b a

end GracefulDiam6.SD62.TwoLane.OddDegree

