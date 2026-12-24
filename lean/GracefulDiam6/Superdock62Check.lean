import GracefulDiam6.Superdock62Grid

/-! A shared certificate interface for the cut, seam and uniform constructions.
    Neither the producer nor the order it chose for the edges is trusted. -/
namespace GracefulDiam6.SD62
open IntervalCover

structure Labels where
  centerLeaves : List Nat
  shallow : List (Nat × List Nat)
  deep : List (Nat × List Nat × List (Nat × List Nat))

private def readAt {α : Type} [Inhabited α] (xs : List α) (i : Nat) : α :=
  xs[i]?.getD default

/-- Indices and the parent operation come from T. Missing entries read as zero,
    which cannot produce a valid labeling at a noncentral vertex. -/
def Labels.eval (e : Labels) {T : RootedH3Tree} : H3Vertex T → Nat
  | .center => 0
  | .l1Leaf k => readAt e.centerLeaves k.val
  | .bRoot j => (readAt e.shallow j.val).1
  | .bLeaf j k => readAt (readAt e.shallow j.val).2 k.val
  | .aRoot i => (readAt e.deep i.val).1
  | .aL2Leaf i k => readAt (readAt e.deep i.val).2.1 k.val
  | .aL2Star i j => (readAt (readAt e.deep i.val).2.2 j.val).1
  | .aL3Leaf i j k => readAt (readAt (readAt e.deep i.val).2.2 j.val).2 k.val

def coversAll (T : RootedH3Tree) (g : H3Vertex T → Nat) : Bool :=
  (List.range (T.numEdges + 1)).all fun j => (T.allVertices.map g).contains j

private theorem coversAll_sound {T : RootedH3Tree} {g : H3Vertex T → Nat}
    (e : coversAll T g = true) : ∀ j, j ≤ T.numEdges → Hit g j := by
  intro j hj
  have h := List.all_eq_true.mp e j (List.mem_range.mpr (by omega))
  have h' : j ∈ T.allVertices.map g := List.contains_iff_mem.mp h
  obtain ⟨v, _, hv⟩ := List.mem_map.mp h'
  exact ⟨v, hv⟩

def check (T : RootedH3Tree) (e : Labels) : Bool :=
  coversAll T e.eval && coversAll T (weight e.eval)

theorem check_sound {T : RootedH3Tree} {e : Labels} (ok : check T e = true) : Zero T := by
  obtain ⟨hv, hd⟩ := Bool.and_eq_true_iff.mp ok
  exact of_hits (f := e.eval) rfl (coversAll_sound hv) (coversAll_sound hd)

def check62 (T : Diam6Tree) (e : Labels) : Bool :=
  (degree T.toRootedH3Tree % 2 == 1) && (evenRows T.toRootedH3Tree == 4) &&
    check T.toRootedH3Tree e

theorem check62_sound {T : Diam6Tree} {e : Labels} (ok : check62 T e = true) :
    Hyp T ∧ Result T := by
  simp only [check62, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1, T.hasDiameter6, check_sound ok.2⟩

end GracefulDiam6.SD62
