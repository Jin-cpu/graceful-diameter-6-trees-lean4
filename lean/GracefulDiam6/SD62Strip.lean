import GracefulDiam6.SD62Forest
import GracefulDiam6.Superdock62Partition

/-! Consecutive low or high slots of one row, the two required outer
intervals, and a proposition about an abstract row multiset. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover

variable {T : RootedH3Tree} {a b c d j k m n x y : Nat} {p q : Block}
variable {xs ys : List Nat} {rs ss : Rows} {side : Bool}

/-- A statement insensitive to the order of the actual branches. -/
def Free (rs : Rows) := ∀ ⦃T : RootedH3Tree⦄, rs.Perm (profile T) → Zero T

theorem Free.perm (g : Free rs) (l : rs.Perm ss) : Free ss := fun ⦃_⦄ h => g (l.trans h)

theorem Free.more (g : Free rs) : Free ([] :: rs) := by
  intro T h
  have pos : 0 < T.centerLeaves := by
    have mem := h.mem_iff.mp mem_cons_self
    by_cases z : T.centerLeaves = 0
    · change [] ∈ replicate T.centerLeaves [] ++ Partition.nonemptyRows T at mem
      rw [z,replicate_zero,nil_append] at mem
      exact False.elim (Nat.lt_irrefl _ (Partition.positive_length mem))
    · omega
  let S := { T with centerLeaves := T.centerLeaves-1 }
  have eq : KCutClosure.addCenterLeaves S 1 = T := by
    simp only [KCutClosure.addCenterLeaves,S,Nat.sub_add_cancel pos]
  have pr : profile T = [] :: profile S := by
    change replicate T.centerLeaves [] ++ Partition.nonemptyRows T =
      [] :: (replicate (T.centerLeaves-1) [] ++ Partition.nonemptyRows T)
    rw [← cons_append,← replicate_succ,Nat.sub_add_cancel pos]
  rw [pr] at h
  exact eq ▸ add_leaves S 1 (g h.cons_inv)

theorem Free.many (g : Free rs) (k : Nat) : Free (replicate k [] ++ rs) := by
  induction k with
  | zero => exact g
  | succ k ih => rw [replicate_succ,cons_append]; exact ih.more

def inside (n : Nat) (side : Bool) (k l j : Nat) : Prop :=
  if side then k ≤ j ∧ j < k+l else k+j ≤ n ∧ n < k+j+l

def strip (a n : Nat) (side : Bool) (k : Nat) (xs : List Nat) : Block :=
  ⟨xs.length,fun i j => i = a ∧ inside n side k xs.length j,price n side k xs⟩

theorem Slots.strip (a n : Nat) (s : Bool) (k : Nat) (xs : List Nat) :
    Slots a xs (Flex.strip a n s k xs) := by
  induction xs generalizing k with
  | nil =>
    refine (Slots.nil a).weaken (q := Flex.strip a n s k []) rfl ?_ rfl
    intro i j h
    have w := h.2
    cases s <;> simp [inside] at w <;> omega
  | cons t xs ih =>
    have g := (Slots.star a (host n s k) t).join (ih (k+1))
    refine g.weaken (q := Flex.strip a n s k (t :: xs))
      (by simp [Flex.strip,Flex.join,Flex.star,attach,owed,Nat.add_comm]) ?_ rfl
    rintro i j ⟨rfl,h⟩
    by_cases m : j = host n s k
    · exact .inl (.inl ⟨rfl,m⟩)
    · refine .inr ⟨rfl,?_⟩
      cases s <;> simp only [inside,host,length_cons,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

def Marked (p : Block) (j : Nat) := ∃ i, p.edge i j
def Weighed (p : Block) (d : Nat) := ∃ i j, p.edge i j ∧ natDist j i = d

theorem mark_join : Marked (join p q) j ↔ Marked p j ∨ Marked q j := by
  simp only [Marked,join,exists_or]

theorem mark_attach : Marked (attach a b p) j ↔ j = b ∨ Marked p j := by
  simp [Marked,attach,exists_or]

theorem mark_strip : Marked (strip a n side k xs) j ↔ inside n side k xs.length j := by
  simp [Marked,strip]

theorem mark_blank : Marked blank j ↔ False := by simp [Marked,blank]
theorem mark_owed : Marked (owed a k) j ↔ False := by simp [Marked,owed]

theorem weight_join : Weighed (join p q) d ↔ Weighed p d ∨ Weighed q d := by
  simp only [Weighed,join,or_and_right,exists_or]

theorem weight_attach : Weighed (attach a b p) d ↔ natDist b a = d ∨ Weighed p d := by
  simp [Weighed,attach,or_and_right,exists_or,and_assoc]

theorem weight_blank : Weighed blank d ↔ False := by simp [Weighed,blank]
theorem weight_owed : Weighed (owed a k) d ↔ False := by simp [Weighed,owed]

theorem weight_strip : Weighed (strip a n side k xs) d ↔
    inside n side k xs.length (a+d) ∨ d ≤ a ∧ inside n side k xs.length (a-d) := by
  constructor
  · rintro ⟨i,j,⟨rfl,h⟩,e⟩
    unfold natDist at e
    split at e
    · right
      exact ⟨by omega,by rwa [show i-d = j by omega]⟩
    · left
      rwa [show i+d = j by omega]
  · rintro (h|⟨b,h⟩)
    · exact ⟨a,a+d,⟨rfl,h⟩,by unfold natDist; split <;> omega⟩
    · exact ⟨a,a-d,⟨rfl,h⟩,by unfold natDist; split <;> omega⟩

theorem Forest.bound (h : Forest (profile T) p) : p.size ≤ T.numEdges := by
  obtain ⟨s,t,m,l,_⟩ := h.build
  have g := m.length_eq
  rw [length_append,length_map,l,T.nonRootVertices_length] at g
  omega

theorem Forest.close (h : Forest (profile T) p)
    (size : p.size+1 = x+y+2*c) (walk : Reach T.numEdges x y p.due)
    (labels : ∀ j, 0 < j → j ≤ T.numEdges →
      j < c+x ∨ T.numEdges < j+y+c → Marked p j)
    (weights : ∀ d, 0 < d → d ≤ T.numEdges →
      d < c ∨ T.numEdges < d+x+y+c → Weighed p d) : Zero T :=
  h.build.close size walk labels weights

end GracefulDiam6.SD62.Flex

