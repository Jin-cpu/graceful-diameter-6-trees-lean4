import GracefulDiam6.IntervalCover

/-! Three branches of two stars. Four of the six sizes are odd.
    One of the two remaining stars lies in each of the first two branches.
    The first branch may also carry any number of pendant children. -/

namespace GracefulDiam6.ThreePairs
open IntervalCover

structure Params where
  p : Nat
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  t : Nat

namespace Params

variable (z : Params)

def first : BranchA :=
  ⟨z.p, [z.s+1, 2*z.b+1], by simp, by simp⟩
def second : BranchA :=
  ⟨0, [2*z.a+1, z.t+1], by simp, by simp⟩
def third : BranchA :=
  ⟨0, [2*z.c+1, 2*z.d+1], by simp, by simp⟩

def tree : Diam6Tree where
  branchesA := [z.first, z.second, z.third]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 0
  m_ge_two := by simp

abbrev T := z.tree.toRootedH3Tree
def q := z.p+1
def h := 13+2*z.a+2*z.b+2*z.c+2*z.d+z.t
def H := z.q+z.h

theorem size : z.T.numEdges = z.H + z.s + 1 := by
  simp [T, tree, RootedH3Tree.numEdges, first, second, third, BranchA.numEdges,
    BranchA.numL2, BranchA.numL3, H, q, h]
  omega

def l0 := z.q+4
def r0 := z.H-5
def l1 := z.l0+z.a+1
def r1 := z.r0-z.a
def l2 := z.l1+z.b
def r2 := z.r1-(z.b+1)
def l3 := z.l2+z.c+1
def r3 := z.r2-z.c
def l4 := z.l3+z.d
def r4 := z.r3-(z.d+1)

def leaf (i j k : Nat) : Nat :=
  match i, j with
  | 0, 0 => z.H+1+k
  | 0, _ => pairLabel z.l1 z.r1 z.l2 z.r2 k
  | 1, 0 => pairLabel z.l0 z.r0 z.l1 z.r1 k
  | 1, _ => z.l4+k
  | _, 0 => pairLabel z.l2 z.r2 z.l3 z.r3 k
  | _, _ => pairLabel z.l3 z.r3 z.l4 z.r4 k

def label : H3Vertex z.T → Nat
  | .center => z.q
  | .l1Leaf _ | .bRoot _ | .bLeaf .. => 0
  | .aRoot i => match i.val with
    | 0 => z.H
    | 1 => z.q+1
    | _ => z.H-1
  | .aL2Leaf _ k => k.val+1
  | .aL2Star i j => match i.val, j.val with
    | 0, 0 => 0
    | 0, _ => z.q+2
    | 1, 0 => z.H-2
    | 1, _ => z.H-4
    | _, 0 => z.H-3
    | _, _ => z.q+3
  | .aL3Leaf i j k => z.leaf i.val j.val k.val

private theorem chain4 : Covers z.label (z.H-4) z.l4 z.r4 := by
  intro x hx hy
  have he : z.r4 = z.l4 + z.t := by
    simp only [l4,r4,l3,r3,l2,r2,l1,r1,l0,r0,H,h]
    omega
  let j : Fin (z.t+1) := ⟨x-z.l4, by omega⟩
  apply at_hits
  refine ⟨.aL3Leaf ⟨1,by exact of_decide_eq_true rfl⟩ ⟨1,by exact of_decide_eq_true rfl⟩ j, ?_,rfl⟩
  change z.l4 + (x-z.l4) = x
  omega

private theorem chain3 : Covers z.label (z.q+3) z.l3 z.r3 := by
  have hb : z.d+1 ≤ z.r3 := by simp only [r3,r2,r1,r0,H,h]; omega
  apply shrink _ _ (chain4 z)
  · simp only [l4,r4,l3,r3,l2,r2,l1,r1,l0,r0,H,h]
    omega
  · apply splitChildren (m:=2*z.d+1)
      (fun k => H3Vertex.aL3Leaf (T:=z.T) ⟨2,by exact of_decide_eq_true rfl⟩ ⟨1,by exact of_decide_eq_true rfl⟩ k)
    · unfold l4; omega
    · unfold r4; omega
    · unfold l4 r4; omega
    · intro k; rfl
    · intro k; rfl

private theorem chain2 : Covers z.label (z.H-3) z.l2 z.r2 := by
  have hb : z.c ≤ z.r2 := by simp only [r2,r1,r0,H,h]; omega
  apply shrink _ _ (chain3 z)
  · simp only [l3,r3,l2,r2,l1,r1,l0,r0,H,h]
    omega
  · apply splitChildren (m:=2*z.c+1)
      (fun k => H3Vertex.aL3Leaf (T:=z.T) ⟨2,by exact of_decide_eq_true rfl⟩ ⟨0,by exact of_decide_eq_true rfl⟩ k)
    · unfold l3; omega
    · unfold r3; omega
    · unfold l3 r3; omega
    · intro k; rfl
    · intro k; rfl

private theorem chain1 : Covers z.label (z.q+2) z.l1 z.r1 := by
  have hb : z.b+1 ≤ z.r1 := by simp only [r1,r0,H,h]; omega
  apply shrink _ _ (chain2 z)
  · simp only [l2,r2,l1,r1,l0,r0,H,h]
    omega
  · apply splitChildren (m:=2*z.b+1)
      (fun k => H3Vertex.aL3Leaf (T:=z.T) ⟨0,by exact of_decide_eq_true rfl⟩ ⟨1,by exact of_decide_eq_true rfl⟩ k)
    · unfold l2; omega
    · unfold r2; omega
    · unfold l2 r2; omega
    · intro k; rfl
    · intro k; rfl

theorem chain : Covers z.label (z.H-2) z.l0 z.r0 := by
  have hb : z.a ≤ z.r0 := by simp only [r0,H,h]; omega
  apply shrink _ _ (chain1 z)
  · simp only [l1,r1,l0,r0,H,h]
    omega
  · apply splitChildren (m:=2*z.a+1)
      (fun k => H3Vertex.aL3Leaf (T:=z.T) ⟨1,by exact of_decide_eq_true rfl⟩ ⟨0,by exact of_decide_eq_true rfl⟩ k)
    · unfold l1; omega
    · unfold r1; omega
    · unfold l1 r1; omega
    · intro k; rfl
    · intro k; rfl

private theorem trunk : Covers z.label z.q (z.q+1) z.H := by
  have hq : z.q + 13 ≤ z.H := by unfold H h; omega
  have c₄ : Covers z.label (z.q+1) (z.q+4) (z.H-4) := by
    apply shrink _ _ (chain z)
    · unfold l0 r0; omega
    · intro x xl xr xo
      have ex : x = z.H-4 := by unfold l0 r0 at xo; omega
      subst x
      exact ⟨.aL2Star ⟨1,by exact of_decide_eq_true rfl⟩ ⟨1,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
  have c₃ : Covers z.label (z.H-1) (z.q+3) (z.H-3) := by
    apply shrink _ _ c₄
    · omega
    · intro x xl xr xo
      rcases xo with h | h
      · have ex : x = z.q+3 := by omega
        subst x
        exact ⟨.aL2Star ⟨2,by exact of_decide_eq_true rfl⟩ ⟨1,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
      · have ex : x = z.H-3 := by omega
        subst x
        exact ⟨.aL2Star ⟨2,by exact of_decide_eq_true rfl⟩ ⟨0,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
  have c₂ : Covers z.label (z.q+1) (z.q+3) (z.H-2) := by
    apply shrink _ _ c₃
    · omega
    · intro x xl xr xo
      have ex : x = z.H-2 := by omega
      subst x
      exact ⟨.aL2Star ⟨1,by exact of_decide_eq_true rfl⟩ ⟨0,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
  have c₁ : Covers z.label z.H (z.q+2) (z.H-2) := by
    apply shrink _ _ c₂
    · omega
    · intro x xl xr xo
      have ex : x = z.q+2 := by omega
      subst x
      exact ⟨.aL2Star ⟨0,by exact of_decide_eq_true rfl⟩ ⟨1,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
  apply shrink _ _ c₁
  · omega
  · intro x xl xr xo
    have h : x = z.q+1 ∨ x = z.H-1 ∨ x = z.H := by omega
    rcases h with rfl | rfl | rfl
    · exact ⟨.aRoot ⟨1,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
    · exact ⟨.aRoot ⟨2,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
    · exact ⟨.aRoot ⟨0,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩

private theorem bottom (x : Nat) (hx : x < z.q) : At z.label z.H x := by
  by_cases h : x = 0
  · subst x; exact ⟨.aL2Star ⟨0,by exact of_decide_eq_true rfl⟩ ⟨0,by exact of_decide_eq_true rfl⟩, rfl, rfl⟩
  let j : Fin z.p := ⟨x-1,by unfold q at hx; omega⟩
  refine ⟨.aL2Leaf ⟨0,by exact of_decide_eq_true rfl⟩ j, ?_, rfl⟩
  change x-1+1 = x
  omega

private theorem top (x : Nat) (hx : z.H < x) (hy : x ≤ z.H+z.s+1) :
    At z.label 0 x := by
  let j : Fin (z.s+1) := ⟨x-(z.H+1),by omega⟩
  refine ⟨.aL3Leaf ⟨0,by exact of_decide_eq_true rfl⟩ ⟨0,by exact of_decide_eq_true rfl⟩ j, ?_,rfl⟩
  change z.H+1+(x-(z.H+1)) = x
  omega

theorem three_pairs_graceful :
    HasGracefulLabeling z.T.numEdges z.T.toGraph := by
  apply graceful (f:=z.label)
  · intro x hx
    rw [size] at hx
    by_cases lo : x < z.q
    · exact (at_hits (bottom z x lo)).1
    by_cases eq : x = z.q
    · exact ⟨.center,eq.symm⟩
    by_cases hi : z.H < x
    · exact (at_hits (top z x hi hx)).1
    exact (trunk z x (by omega) (by omega)).1
  · intro d hd
    rw [size] at hd
    by_cases h0 : d = 0
    · exact ⟨.center, (natDist_self z.q).trans h0.symm⟩
    have hh : z.H = z.q + z.h := rfl
    by_cases h1 : d ≤ z.h
    · have hit := (trunk z (z.q+d) (by omega) (by omega)).2
      rwa [natDist_symm,natDist_of_lt (by omega),Nat.add_sub_cancel_left] at hit
    by_cases h2 : d ≤ z.H
    · have hit := (at_hits (bottom z (z.H-d) (by omega))).2
      have he : natDist (z.H-d) z.H = d := by rw [natDist_of_lt (by omega)]; omega
      rwa [he] at hit
    have hit := (at_hits (top z d (by omega) hd)).2
    have he : natDist d 0 = d := by unfold natDist; split <;> omega
    rwa [he] at hit

end Params
end GracefulDiam6.ThreePairs
