import GracefulDiam6.Superdock62Unified

/- Independent referee checks for the canonical tree model, Lean 4.36.0. -/
namespace Review
open GracefulDiam6 GracefulDiam6.IntervalCover GracefulDiam6.SD62

variable {T : RootedH3Tree}

/-- Strict parent-edge convention in Definition 2.2 of the paper. -/
def PaperAt (f : H3Vertex T → Nat) (u v : Nat) : Prop :=
  ∃ z, z ≠ .center ∧ f z = v ∧ f z.parent = u

theorem exactAt (f : H3Vertex T → Nat) (u v : Nat) :
    At f u v ↔ PaperAt f u v ∨ (u = f .center ∧ v = f .center) := by
  constructor
  · rintro ⟨z, hv, hu⟩
    by_cases h : z = .center
    · subst z
      exact Or.inr ⟨hu.symm, hv.symm⟩
    · exact Or.inl ⟨z, h, hv, hu⟩
  · rintro (⟨z, _, hv, hu⟩ | ⟨rfl,rfl⟩)
    · exact ⟨z,hv,hu⟩
    · exact ⟨.center,rfl,rfl⟩

def binary (z : H3Vertex T) := if z = .center then 0 else 1

theorem atMismatch (T : RootedH3Tree) :
    At (binary (T := T)) 0 0 ∧ ¬PaperAt (binary (T := T)) 0 0 := by
  constructor
  · exact ⟨.center, by simp [binary], by simp [binary,H3Vertex.parent]⟩
  · rintro ⟨z,ne,hv,_⟩
    simp [binary,ne] at hv

private def tab {n : Nat} {α : Type} [Inhabited α] (l : List α) (i : Fin n) : α :=
  l[i.val]?.getD default

private theorem tabOfFn {n : Nat} {α : Type} [Inhabited α]
    (f : Fin n → α) (i : Fin n) : tab (List.ofFn f) i = f i := by
  unfold tab
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

def encode (g : H3Vertex T → Nat) : Labels where
  centerLeaves := List.ofFn (fun k => g (.l1Leaf k))
  shallow := List.ofFn (fun j => (g (.bRoot j),List.ofFn (fun k => g (.bLeaf j k))))
  deep := List.ofFn (fun i => (g (.aRoot i),
    List.ofFn (fun k => g (.aL2Leaf i k)),
    List.ofFn (fun j => (g (.aL2Star i j),List.ofFn (fun k => g (.aL3Leaf i j k))))))

theorem decode (g : H3Vertex T → Nat) (h : g .center = 0) :
    (encode g).eval (T := T) = g := by
  funext v
  cases v with
  | center => exact h.symm
  | l1Leaf i =>
    change tab (encode g).centerLeaves i = _
    simp only [encode,tabOfFn]
  | bRoot i =>
    change (tab (encode g).shallow i).1 = _
    simp only [encode,tabOfFn]
  | bLeaf i j =>
    change tab (tab (encode g).shallow i).2 j = _
    simp only [encode,tabOfFn]
  | aRoot i =>
    change (tab (encode g).deep i).1 = _
    simp only [encode,tabOfFn]
  | aL2Leaf i j =>
    change tab (tab (encode g).deep i).2.1 j = _
    simp only [encode,tabOfFn]
  | aL2Star i j =>
    change (tab (tab (encode g).deep i).2.2 j).1 = _
    simp only [encode,tabOfFn]
  | aL3Leaf i j k =>
    change tab (tab (tab (encode g).deep i).2.2 j).2 k = _
    simp only [encode,tabOfFn]

private theorem coversAllOfHits {g : H3Vertex T → Nat}
    (hits : ∀ j, j ≤ T.numEdges → Hit g j) : coversAll T g = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have := List.mem_range.mp hj
  obtain ⟨v,hv⟩ := hits j (by omega)
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨v,T.mem_allVertices v,hv⟩)

theorem checkComplete (hz : Zero T) : ∃ e : Labels, check T e = true := by
  obtain ⟨f,⟨bij,edges⟩,center⟩ := hz
  let g : H3Vertex T → Nat := fun v => (f v).val
  refine ⟨encode g,?_⟩
  rw [check,decode g center,Bool.and_eq_true]
  constructor
  · apply coversAllOfHits
    intro j hj
    obtain ⟨v,hv⟩ := bij.2 ⟨j,by omega⟩
    exact ⟨v,congrArg Fin.val hv⟩
  · apply coversAllOfHits
    intro j hj
    by_cases z : j = 0
    · subst j
      exact ⟨.center,natDist_self _⟩
    obtain ⟨u,v,ha,lt,eq,_⟩ := edges j (by omega) hj
    change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at ha
    rcases ha with ⟨_,hu⟩|⟨_,hv⟩
    · refine ⟨u,?_⟩
      rw [weight,hu]
      exact (natDist_of_lt lt).trans eq
    · refine ⟨v,?_⟩
      rw [weight,hv,natDist_symm]
      exact (natDist_of_lt lt).trans eq

theorem exactCheck62 (D : Diam6Tree) :
    (∃ e : Labels, check62 D e = true) ↔ Hyp D ∧ Result D := by
  constructor
  · rintro ⟨_,ok⟩
    exact check62_sound ok
  · rintro ⟨h,_,hz⟩
    obtain ⟨e,he⟩ := checkComplete hz
    refine ⟨e,?_⟩
    simp only [check62,Bool.and_eq_true,beq_iff_eq]
    exact ⟨h,he⟩

/-- Existence of a witness for Covered includes the certificate constructor. -/
theorem exactCovered (D : Diam6Tree) : Covered D ↔ Hyp D ∧ Result D := by
  constructor
  · exact fun w => superdock62 w
  · intro h
    obtain ⟨e,hc⟩ := (exactCheck62 D).mpr h
    exact Covered.checked e hc

#print axioms exactAt
#print axioms atMismatch
#print axioms exactCheck62
#print axioms exactCovered

end Review
