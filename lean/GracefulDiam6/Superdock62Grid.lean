import GracefulDiam6.KCutClosure
import GracefulDiam6.OpenCut

/-! Common target, two-end grid rule, and kernel-checked labeling interface. -/
namespace GracefulDiam6.SD62
open IntervalCover KCutClosure

def degree (T : RootedH3Tree) : Nat :=
  T.branchesA.length + T.starsB.length + T.centerLeaves

def evenRows (T : RootedH3Tree) : Nat :=
  (T.branchesA.filter fun b => b.numL2 % 2 == 0).length +
  (T.starsB.filter fun b => b % 2 == 0).length + T.centerLeaves

def internal (T : RootedH3Tree) : Nat :=
  T.branchesA.length + T.starsB.length + (T.branchesA.map fun b => b.stars.length).sum

def Hyp (T : Diam6Tree) : Prop :=
  degree T.toRootedH3Tree % 2 = 1 ∧ evenRows T.toRootedH3Tree = 4

def Zero (T : RootedH3Tree) : Prop :=
  HasZeroCenteredGraceful T.numEdges T.toGraph .center

def Result (T : Diam6Tree) : Prop :=
  HasDiameter6 T.toRootedH3Tree.toGraph ∧ Zero T.toRootedH3Tree

theorem of_hits {T : RootedH3Tree} {f : H3Vertex T → Nat}
    (hc : f .center = 0)
    (hv : ∀ j, j ≤ T.numEdges → Hit f j)
    (hw : ∀ j, j ≤ T.numEdges → Hit (weight f) j) : Zero T :=
  ⟨mkGracefulFin f hv, isGraceful_of_hits hv hw, hc⟩

theorem add_leaves (T : RootedH3Tree) (r : Nat) (h : Zero T) :
    Zero (addCenterLeaves T r) := by
  obtain ⟨f, hf, hc⟩ := h
  let E := extAtCenter T r
  obtain ⟨g, hg, he, _⟩ := E.kCut_graceful hf (isKCut_top T f) (Or.inl (by omega))
  refine ⟨g, hg, ?_⟩
  have same : E.embed .center = .center := rfl
  rw [← same, he .center, hc, shiftAt_lt (by omega)]

/-- Coverage of two half-open intervals with no assumption on the order of visits. -/
def Filled {T : RootedH3Tree} (f : H3Vertex T → Nat) (a c n : Nat) : Prop :=
  (∀ x, a ≤ x → x < a+n → Hit f x) ∧
  (∀ d, c ≤ d → d < c+n → Hit (weight f) d)

theorem empty {T : RootedH3Tree} (f : H3Vertex T → Nat) (a c : Nat) :
    Filled f a c 0 := by
  constructor <;> intros <;> omega

/-- The two Boolean flags select the lower ends of the label and weight intervals. -/
theorem step {T : RootedH3Tree} {f : H3Vertex T → Nat}
    {a c n u : Nat} (lowLabel lowWeight : Bool)
    (h : At f u (if lowLabel then a else a+n))
    (hd : natDist (if lowLabel then a else a+n) u = if lowWeight then c else c+n)
    (rest : Filled f (if lowLabel then a+1 else a) (if lowWeight then c+1 else c) n) :
    Filled f a c (n+1) := by
  have ⟨hl, hw⟩ := at_hits h
  rw [hd] at hw
  constructor
  · intro x hx hx'
    by_cases he : x = (if lowLabel then a else a+n)
    · rwa [he]
    have p := rest.1
    cases lowLabel <;> simp at he p <;> exact p x (by omega) (by omega)
  · intro x hx hx'
    by_cases he : x = (if lowWeight then c else c+n)
    · rwa [he]
    have p := rest.2
    cases lowWeight <;> simp at he p <;> exact p x (by omega) (by omega)

variable {T : RootedH3Tree} {f : H3Vertex T → Nat} {a c n u : Nat}

theorem right (h : At f u a) (hu : u = a+c+n)
    (rest : Filled f (a+1) c n) : Filled f a c (n+1) :=
  step true false h (by simp [natDist] <;> split <;> omega) rest

theorem left (h : At f u (a+n)) (hu : u = a+c+n)
    (rest : Filled f a (c+1) n) : Filled f a c (n+1) :=
  step false true h (by simp [natDist] <;> split <;> omega) rest

theorem up (h : At f u (a+n)) (hu : u+c = a)
    (rest : Filled f a c n) : Filled f a c (n+1) :=
  step false false h (by simp [natDist] <;> split <;> omega) rest

theorem down (h : At f u a) (hu : u+c = a)
    (rest : Filled f (a+1) (c+1) n) : Filled f a c (n+1) :=
  step true true h (by simp [natDist] <;> split <;> omega) rest

theorem close_grid (hc : f .center = 0)
    (hv : ∀ j, j ≤ T.numEdges → j < a ∨ a+n ≤ j → Hit f j)
    (hw : ∀ j, j ≤ T.numEdges → j < c ∨ c+n ≤ j → Hit (weight f) j)
    (h : Filled f a c n) : Zero T :=
  of_hits hc
    (fun j hj => if ht : j < a ∨ a+n ≤ j then hv j hj ht else h.1 j (by omega) (by omega))
    (fun j hj => if ht : j < c ∨ c+n ≤ j then hw j hj ht else h.2 j (by omega) (by omega))

/-- A cut can be closed without losing the label of the center. -/
theorem close_cut (F : OpenCut.Frame) (gap : Nat)
    (hc : f .center = 0) (size : T.numEdges = F.edges+gap)
    (real : OpenCut.Realized F gap f)
    (fill : Covers f (OpenCut.widen F gap F.first) F.cut (F.cut+gap-1)) :
    Zero T := by
  obtain ⟨hv, hw⟩ := OpenCut.hits_of_open_cut F gap f size real fill
  exact of_hits hc hv hw

end GracefulDiam6.SD62
