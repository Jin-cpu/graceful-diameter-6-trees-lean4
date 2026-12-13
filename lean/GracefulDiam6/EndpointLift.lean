import GracefulDiam6.IntervalCover

/-! Add one new star and p pendant children at an extremally labelled first branch.
    The remaining branches, shallow stars and center leaves are unrestricted. -/

namespace GracefulDiam6.EndpointLift
open IntervalCover

def prepend (b : BranchA) (T : RootedH3Tree) : RootedH3Tree :=
  { T with branchesA := b :: T.branchesA }

def enlarge (b : BranchA) (p s : Nat) : BranchA where
  p := b.p + p
  stars := (s+1) :: b.stars
  stars_ne := by simp
  stars_pos := by
    intro t ht
    rcases List.mem_cons.mp ht with h|h
    · omega
    · exact b.stars_pos t h

variable (b : BranchA) (T : RootedH3Tree) (p s : Nat)

abbrev small := prepend b T
abbrev big := prepend (enlarge b p s) T

def hub : H3Vertex (small b T) := .aRoot ⟨0, Nat.zero_lt_succ _⟩

theorem edges :
    (big b T p s).numEdges = (small b T).numEdges + (p+1) + (s+1) := by
  simp [small, big, prepend, enlarge, RootedH3Tree.numEdges, BranchA.numEdges,
    BranchA.numL2, BranchA.numL3]
  omega

def embed : H3Vertex (small b T) → H3Vertex (big b T p s)
  | .center => .center
  | .l1Leaf i => .l1Leaf i
  | .bRoot j => .bRoot j
  | .bLeaf j k => .bLeaf j k
  | .aRoot i => .aRoot i
  | .aL2Leaf ⟨0,h⟩ k => .aL2Leaf ⟨0,h⟩ ⟨k.val, Nat.lt_add_right p k.isLt⟩
  | .aL2Leaf ⟨i+1,h⟩ k => .aL2Leaf ⟨i+1,h⟩ k
  | .aL2Star ⟨0,h⟩ j => .aL2Star ⟨0,h⟩ j.succ
  | .aL2Star ⟨i+1,h⟩ j => .aL2Star ⟨i+1,h⟩ j
  | .aL3Leaf ⟨0,h⟩ j k => .aL3Leaf ⟨0,h⟩ j.succ k
  | .aL3Leaf ⟨i+1,h⟩ j k => .aL3Leaf ⟨i+1,h⟩ j k

theorem embed_parent (v : H3Vertex (small b T)) :
    (embed b T p s v).parent = embed b T p s v.parent := by
  cases v with
  | aL2Leaf i k | aL2Star i k | aL3Leaf i k _ =>
    rcases i with ⟨_|i,hi⟩ <;> rfl
  | _ => rfl

variable (f : H3Vertex (small b T) → Fin ((small b T).numEdges+1))

def label : H3Vertex (big b T p s) → Nat
  | .center => (f .center).val + (p+1)
  | .l1Leaf i => (f (.l1Leaf i)).val + (p+1)
  | .bRoot j => (f (.bRoot j)).val + (p+1)
  | .bLeaf j k => (f (.bLeaf j k)).val + (p+1)
  | .aRoot i => (f (.aRoot i)).val + (p+1)
  | .aL2Leaf ⟨0,h⟩ k =>
      if hk : k.val < b.p then (f (.aL2Leaf ⟨0,h⟩ ⟨k.val,hk⟩)).val + (p+1)
      else k.val-b.p+1
  | .aL2Leaf ⟨i+1,h⟩ k => (f (.aL2Leaf ⟨i+1,h⟩ k)).val + (p+1)
  | .aL2Star ⟨0,_⟩ ⟨0,_⟩ => 0
  | .aL2Star ⟨0,h⟩ ⟨j+1,hj⟩ =>
      (f (.aL2Star ⟨0,h⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩)).val + (p+1)
  | .aL2Star ⟨i+1,h⟩ j => (f (.aL2Star ⟨i+1,h⟩ j)).val + (p+1)
  | .aL3Leaf ⟨0,_⟩ ⟨0,_⟩ k => (small b T).numEdges + (p+1) + 1 + k.val
  | .aL3Leaf ⟨0,h⟩ ⟨j+1,hj⟩ k =>
      (f (.aL3Leaf ⟨0,h⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ k)).val + (p+1)
  | .aL3Leaf ⟨i+1,h⟩ j k => (f (.aL3Leaf ⟨i+1,h⟩ j k)).val + (p+1)

theorem on_old (v : H3Vertex (small b T)) :
    label b T p s f (embed b T p s v) = (f v).val + (p+1) := by
  cases v with
  | aL2Leaf i k =>
    rcases i with ⟨_|i,hi⟩
    · have hk : k.val < b.p := k.isLt
      simp [embed,label,hk]
      rfl
    · rfl
  | aL2Star i k | aL3Leaf i k _ =>
    rcases i with ⟨_|i,hi⟩ <;> rfl
  | _ => rfl

variable (hf : IsGraceful (small b T).numEdges (small b T).toGraph f)
    (hu : (f (hub b T)).val = (small b T).numEdges)

include hu in
theorem bottom (x : Nat) (hx : x ≤ p) :
    At (label b T p s f) ((small b T).numEdges+(p+1)) x := by
  have e : (f (.aRoot ⟨0,Nat.zero_lt_succ _⟩)).val = (small b T).numEdges := hu
  cases x with
  | zero =>
    refine ⟨.aL2Star ⟨0,Nat.zero_lt_succ _⟩ ⟨0,Nat.zero_lt_succ _⟩,rfl,?_⟩
    exact congrArg (· + (p+1)) e
  | succ i =>
    have hi : b.p+i < b.p+p := by omega
    refine ⟨.aL2Leaf ⟨0,Nat.zero_lt_succ _⟩ ⟨b.p+i,hi⟩,?_,congrArg (· + (p+1)) e⟩
    simp [label, show ¬ (b.p+i < b.p) by omega]

theorem top (x : Nat) (lo : (small b T).numEdges+(p+1) < x)
    (hi : x ≤ (big b T p s).numEdges) : At (label b T p s f) 0 x := by
  rw [edges] at hi
  let k : Fin (s+1) := ⟨x-((small b T).numEdges+(p+1)+1),by omega⟩
  refine ⟨.aL3Leaf ⟨0,Nat.zero_lt_succ _⟩ ⟨0,Nat.zero_lt_succ _⟩ k,?_,rfl⟩
  change (small b T).numEdges+(p+1)+1+k.val=x
  dsimp [k]
  omega

include hf in
theorem old_weights (d : Nat) (hd : d ≤ (small b T).numEdges) :
    Hit (weight (label b T p s f)) d := by
  by_cases hz : d = 0
  · exact ⟨.center, (natDist_self _).trans hz.symm⟩
  obtain ⟨u,v,adj,lt,diff,_⟩ := hf.2 d (by omega) hd
  change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at adj
  rcases adj with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · refine ⟨embed b T p s u,?_⟩
    rw [weight,embed_parent,on_old,on_old,natDist_shift,natDist_of_lt lt,diff]
  · refine ⟨embed b T p s v,?_⟩
    rw [weight,embed_parent,on_old,on_old,natDist_shift,natDist_symm,natDist_of_lt lt,diff]

include hf hu in
theorem attach_star_at_max :
    HasGracefulLabeling (big b T p s).numEdges (big b T p s).toGraph := by
  apply graceful (f:=label b T p s f)
  · intro x hx
    by_cases hl : x ≤ p
    · exact (at_hits (bottom b T p s f hu x hl)).1
    by_cases ht : (small b T).numEdges+(p+1) < x
    · exact (at_hits (top b T p s f x ht hx)).1
    let j : Fin ((small b T).numEdges+1) := ⟨x-(p+1),by omega⟩
    obtain ⟨v,hv⟩ := hf.1.2 j
    refine ⟨embed b T p s v,?_⟩
    rw [on_old,hv]
    dsimp [j]
    omega
  · intro d hd
    by_cases hl : d ≤ (small b T).numEdges
    · exact old_weights b T p s f hf d hl
    let H := (small b T).numEdges+(p+1)
    by_cases ht : H < d
    · have h := (at_hits (top b T p s f d ht hd)).2
      have he : natDist d 0 = d := by unfold natDist; split <;> omega
      rwa [he] at h
    have h := (at_hits (bottom b T p s f hu (H-d) (by dsimp [H] at *; omega))).2
    have he : natDist (H-d) H = d := by unfold natDist; split <;> omega
    exact he ▸ h

include hf in
theorem attach_star_at_endpoint
    (hu' : (f (hub b T)).val = 0 ∨ (f (hub b T)).val = (small b T).numEdges) :
    HasGracefulLabeling (big b T p s).numEdges (big b T p s).toGraph := by
  rcases hu' with hz|hm
  · apply attach_star_at_max b T p s _ (isGraceful_complement hf)
    simp [complementLabel,hz]
  · exact attach_star_at_max b T p s f hf hm

end GracefulDiam6.EndpointLift
