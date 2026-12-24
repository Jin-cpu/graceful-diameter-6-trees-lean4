import GracefulDiam6.Superdock62Reduce

/-! An exact phase invariant for removing an even number of odd rows.
The terminal block, including the number of retained center leaves, can
be chosen after computing the phase. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
namespace Prefix

def toll (rs : Rows) := (rs.flatMap evens).length
def bit (i : Bool) : Nat := if i then 2 else 0

variable {a b w : List Nat} {rs ss ts : Rows} {m n k : Nat} {i j : Bool}

theorem perm (h : rs.Perm ss) : toll rs = toll ss :=
  (h.flatMap_right evens).length_eq

@[simp] theorem nil : toll [] = 0 := rfl
@[simp] theorem cons : toll (a::rs) = e a + toll rs := by
  simp only [toll,flatMap_cons,length_append]

theorem append : toll (rs ++ ss) = toll rs + toll ss := by
  simp only [toll,flatMap_append,length_append]

theorem dry (d : Dry rs) : toll rs = 0 := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [Dry,forall_mem_cons] at d
    rw [cons,d.1,ih d.2]

theorem eperm (p : a.Perm b) : e a = e b :=
  (p.filter fun x => !(isOdd x)).length_eq

theorem phase (p : Pairs i j w) : (bit i + e w)%4 = bit j := by
  induction p with
  | nil => simp [bit,e,evens]; split <;> decide
  | @oo i j a b w x y _ ih =>
    have h : e (a::b::w) = e w := by simp [e,evens,isOdd,x,y]
    rw [h,ih]
  | @ee i j a b w x y _ ih =>
    have h : e (a::b::w) = e w + 2 := by simp [e,evens,isOdd,x.2,y.2]
    rw [h]
    cases i <;> simp only [bit,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_false,ite_true] at ih ⊢ <;> omega

theorem same (x : OddRow a) (y : OddRow b) :
    pivot a = pivot b ↔ (e a + e b)%2 = 0 := by
  have la := x.2
  have lb := y.2
  have ca := counts a
  have cb := counts b
  unfold pivot
  split <;> split <;> omega

/-- Remove the chosen prefix. All word orderings and all offsets are
handled uniformly. The only two packing hypotheses are both necessary
for a partition into pairs having the same pivot. -/
theorem lift (h : ∀ x ∈ rs, OddRow x) (len : rs.length = 2*n)
    (even : toll rs%2 = 0) (k : Nat) (i : Bool) :
    ∃ j, (bit i + toll rs)%4 = bit j ∧
      ∀ t : Rows, Solved (k+n) j t → Solved k i (rs ++ t) := by
  induction n generalizing rs k i with
  | zero =>
    have eq := length_eq_zero_iff.mp (show rs.length = 0 by omega)
    subst rs
    refine ⟨i,by cases i <;> decide,?_⟩
    simp
  | succ n ih =>
    obtain ⟨a,s,rfl⟩ := exists_cons_of_length_pos (show 0 < rs.length by omega)
    obtain ⟨b,u,rfl⟩ := exists_cons_of_length_pos
      (show 0 < s.length by simp only [length_cons] at len; omega)
    have step : ∃ x y v, (x::y::v).Perm (a::b::u) ∧ pivot x = pivot y := by
      cases u with
      | nil =>
        simp only [forall_mem_cons] at h
        simp only [cons,nil] at even
        exact ⟨a,b,[],.refl _, (same h.1 h.2.1).mpr (by omega)⟩
      | cons c t => exact three_pivots a b c t
    obtain ⟨x,y,v,r,p⟩ := step
    have g : ∀ z ∈ x::y::v, OddRow z := fun z hz => h z (r.mem_iff.mp hz)
    simp only [forall_mem_cons] at g
    have count := (same g.1 g.2.1).mp p
    have card := r.length_eq.trans len
    simp only [length_cons] at card
    have val := perm r
    rw [cons,cons] at val
    obtain ⟨P,A,ap,pa,hp⟩ := tip g.1.1 g.1.2
    obtain ⟨Q,B,bq,pb,hq⟩ := tip g.2.1.1 g.2.1.2
    rw [← p] at hq
    obtain ⟨u',pairs⟩ := ((pa.append (same_pair hp hq)).append pb).2 i
    have path := paired (perm_append_comm.trans ap) bq pa.1 pb.1 k
    have cost := phase pairs
    have q : (A ++ [Q,P] ++ B).Perm (x ++ y) := by
      rw [append_assoc]
      have hA : (A ++ [P]).Perm x := perm_append_comm.trans ap
      apply Perm.trans _ (hA.append bq)
      rw [append_assoc]
      exact (Perm.swap ..).append_left _
    rw [eperm q,show e (x ++ y) = e x + e y by simp [e,evens]] at cost
    obtain ⟨j,eq,go⟩ := ih g.2.2 (by omega) (by omega) (k+1) u'
    refine ⟨j,by omega,?_⟩
    intro t z
    rw [show k+n.succ = k+1+n by omega] at z
    exact ((go _ z).prepend (rs := [x,y]) (by simp) path pairs).reorder (r.append_right _)

end Prefix
end GracefulDiam6.SD62.TwoLane.OddDegree
