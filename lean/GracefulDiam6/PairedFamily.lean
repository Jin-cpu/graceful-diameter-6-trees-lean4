import GracefulDiam6.AlphaRows

/-! A family with arbitrary numbers of branches and center leaves.
    Each long branch has stars of sizes 1,1,2k. The two shallow stars have
    sizes 1 and b. The center is not assigned an extremal label. -/

namespace GracefulDiam6.PairedFamily
open AlphaRows IntervalCover

structure Params where
  d : Nat
  k : Nat
  b : Nat
  r : Nat
  min_d : 2 ≤ d
  min_k : 1 ≤ k
  min_b : 1 ≤ b

namespace Params

variable (z : Params)

def arm : BranchA :=
  ⟨0,[1,1,2*z.k],by simp,by have := z.min_k; simp; omega⟩

def tree : Diam6Tree where
  branchesA := List.replicate z.d z.arm
  starsB := [1,z.b]
  starsB_pos := by simp; exact z.min_b
  centerLeaves := z.r
  m_ge_two := by simpa using z.min_d

abbrev T := z.tree.toRootedH3Tree
def n := 2*z.k+5
def frame : Frame := ⟨z.d,z.n+1,z.r,1,z.b,by unfold n; omega⟩
def flip (i : Nat) := z.d-1-i

private theorem count_arm : z.arm.numEdges = z.n+1 := by
  simp [arm,BranchA.numEdges,BranchA.numL2,BranchA.numL3,n]
  omega

theorem size : z.T.numEdges = z.frame.c+z.b := by
  simp only [T,tree,RootedH3Tree.numEdges,List.map_replicate,count_arm,
    List.sum_replicate_nat,Frame.c,Frame.low,Frame.gap,frame,List.sum_cons,List.sum_nil,
    List.map_cons,List.map_nil]
  omega

def leaf (k j : Nat) : Nat :=
  if j=0 then 0 else if j≤k then j+2 else j+4

def label : H3Vertex z.T → Nat
  | .center => z.frame.c
  | .l1Leaf i => i.val+1
  | .bRoot i => if i.val=0 then z.r+1 else 0
  | .bLeaf i t => if i.val=0 then z.frame.low+z.frame.gap else z.frame.c+1+t.val
  | .aRoot i => z.frame.pos i.val 1
  | .aL2Leaf .. => 0
  | .aL2Star i j => z.frame.pos (z.flip i.val)
      (match j.val with | 0 => 2 | 1 => z.n-1 | _ => z.n)
  | .aL3Leaf i j u => z.frame.pos i.val
      (match j.val with | 0 => z.k+4 | 1 => z.k+3 | _ => leaf z.k u.val)

private def idx (i : Nat) (hi : i < z.d) : Fin z.T.branchesA.length :=
  ⟨i, by simpa [T,tree] using hi⟩

private theorem arm_at (i : Fin z.T.branchesA.length) :
    z.T.branchesA[i]=z.arm := by exact List.getElem_replicate (by exact i.isLt)

private theorem root (i : Nat) (hi : i < z.d) :
    At z.label z.frame.c (z.frame.pos i 1) :=
  ⟨.aRoot (z.idx i hi),rfl,rfl⟩

private theorem limbs (i j : Nat) (hij : i+j+1=z.d) :
    At z.label (z.frame.pos i 1) (z.frame.pos j 2) ∧
    At z.label (z.frame.pos i 1) (z.frame.pos j (z.n-1)) ∧
    At z.label (z.frame.pos i 1) (z.frame.pos j z.n) ∧
    At z.label (z.frame.pos j 2) (z.frame.pos i (z.k+4)) ∧
    At z.label (z.frame.pos j (z.n-1)) (z.frame.pos i (z.k+3)) ∧
    (∀ x, x < z.n → x≠1 → x≠2 → x≠z.n-1 → x≠z.k+4 → x≠z.k+3 →
       At z.label (z.frame.pos j z.n) (z.frame.pos i x)) := by
  have hk := z.min_k
  let u := z.idx i (by omega)
  have ha := z.arm_at u
  have hf : z.flip i = j := by unfold flip; omega
  let a : Fin (z.T.branchesA[u]).stars.length := ⟨0,by rw [ha]; simp [arm]⟩
  let b : Fin (z.T.branchesA[u]).stars.length := ⟨1,by rw [ha]; simp [arm]⟩
  let c : Fin (z.T.branchesA[u]).stars.length := ⟨2,by rw [ha]; simp [arm]⟩
  have va : (z.T.branchesA[u]).stars[a]=1 := by simp [a,ha,arm]
  have vb : (z.T.branchesA[u]).stars[b]=1 := by simp [b,ha,arm]
  have vc : (z.T.branchesA[u]).stars[c]=2*z.k := by simp [c,ha,arm]
  have fa : z.label (.aL2Star u a)=z.frame.pos j 2 := by rw [← hf]; rfl
  have fb : z.label (.aL2Star u b)=z.frame.pos j (z.n-1) := by rw [← hf]; rfl
  have fc : z.label (.aL2Star u c)=z.frame.pos j z.n := by rw [← hf]; rfl
  refine ⟨⟨.aL2Star u a,fa,rfl⟩,⟨.aL2Star u b,fb,rfl⟩,⟨.aL2Star u c,fc,rfl⟩,
          ⟨.aL3Leaf u a ⟨0,by omega⟩,rfl,fa⟩,⟨.aL3Leaf u b ⟨0,by omega⟩,rfl,fb⟩,?_⟩
  intro x h0 h1 h2 h3 h4 h5
  let v := if x=0 then 0 else if x≤z.k+2 then x-2 else x-4
  have hn : z.n=2*z.k+5 := rfl
  have hv : v<2*z.k := by unfold v; split <;> first | omega | (split <;> omega)
  refine ⟨.aL3Leaf u c ⟨v,by omega⟩,?_,fc⟩
  change z.frame.pos i (leaf z.k v)=z.frame.pos i x
  congr 1
  unfold leaf v
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : x ≤ z.k+2
  · rw [ite_eq_right hx,ite_eq_left hy,ite_eq_right (by omega),ite_eq_left (by omega)]
    omega
  rw [ite_eq_right hx,ite_eq_right hy,ite_eq_right (by omega),ite_eq_right (by omega)]
  omega

private theorem local_full (i x : Nat) (hi : i < z.d) (hx : x < z.n+1) :
    Hit z.label (z.frame.pos i x) := by
  let j := z.flip i
  have he : i+j+1=z.d := by unfold j flip; omega
  obtain ⟨_,_,_,u,v,last⟩ := z.limbs i j he
  obtain ⟨p,q,s,_⟩ := z.limbs j i (by omega)
  by_cases h1 : x=1
  · subst x; exact (at_hits (z.root i hi)).1
  by_cases h2 : x=2
  · subst x; exact (at_hits p).1
  by_cases h3 : x=z.n-1
  · subst x; exact (at_hits q).1
  by_cases h4 : x=z.n
  · subst x; exact (at_hits s).1
  by_cases h5 : x=z.k+4
  · subst x; exact (at_hits u).1
  by_cases h6 : x=z.k+3
  · subst x; exact (at_hits v).1
  exact (at_hits (last x (by omega) h1 h2 h3 h5 h6)).1

theorem local_cross (i j : Nat) (hij : i+j+1=z.d) (t : Nat)
    (ht : 0<t) (hu : t<z.n+1) :
    ∃ x, x+t < z.n+1 ∧ Frame.Link z.label (z.frame.pos i x) (z.frame.pos j (x+t)) := by
  have hk := z.min_k
  have hn : z.n=2*z.k+5 := rfl
  obtain ⟨one,penult,top,_,other,last⟩ := z.limbs i j hij
  obtain ⟨_,_,_,second,_⟩ := z.limbs j i (by omega)
  by_cases h1 : t=1
  · subst t; exact ⟨1,by omega,Or.inl one⟩
  by_cases h2 : t=z.n-2
  · refine ⟨1,by omega,Or.inl ?_⟩
    rw [show 1+t=z.n-1 by omega]
    exact penult
  by_cases h3 : t=z.n-1
  · refine ⟨1,by omega,Or.inl ?_⟩
    rw [show 1+t=z.n by omega]
    exact top
  by_cases h4 : t=z.k+1
  · refine ⟨z.k+3,by omega,Or.inr ?_⟩
    rw [show z.k+3+t=z.n-1 by omega]
    exact other
  by_cases h5 : t=z.k+2
  · refine ⟨2,by omega,Or.inl ?_⟩
    rw [show 2+t=z.k+4 by omega]
    exact second
  refine ⟨z.n-t,by omega,Or.inr ?_⟩
  rw [show z.n-t+t=z.n by omega]
  exact last _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem aligned : z.frame.Aligned z.label := by
  refine ⟨rfl,?_,?_,?_,z.local_full,z.root,z.local_cross⟩
  · intro x hx
    change x<z.r+2 at hx
    by_cases h0 : x=0
    · subst x; exact ⟨.bRoot ⟨1,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
    by_cases h1 : x=z.r+1
    · subst x; exact ⟨.bRoot ⟨0,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
    let u : Fin z.r := ⟨x-1,by omega⟩
    refine ⟨.l1Leaf u,?_,rfl⟩
    change x-1+1=x
    omega
  · intro x hx
    change x<1 at hx
    have : x=0 := by omega
    subst x
    exact ⟨.bLeaf ⟨0,by exact of_decide_eq_true rfl⟩ ⟨0,by exact of_decide_eq_true rfl⟩,rfl,rfl⟩
  · intro x hx
    exact ⟨.bLeaf ⟨1,by exact of_decide_eq_true rfl⟩ ⟨x,hx⟩,rfl,rfl⟩

theorem paired_family_graceful :
    HasGracefulLabeling z.T.numEdges z.T.toGraph :=
  Frame.graceful_of_rows z.aligned z.size

theorem diameter_and_graceful :
    HasDiameter6 z.T.toGraph ∧ HasGracefulLabeling z.T.numEdges z.T.toGraph :=
  ⟨z.tree.hasDiameter6,z.paired_family_graceful⟩

end Params
end GracefulDiam6.PairedFamily
