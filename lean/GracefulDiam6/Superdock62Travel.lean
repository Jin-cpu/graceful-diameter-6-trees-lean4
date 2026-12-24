import GracefulDiam6.Superdock62Layers

/-! Completing the residual intervals by an arbitrary prescribed grid walk. -/
namespace GracefulDiam6.SD62.Ranks
open IntervalCover

/-- The low host is x, the high host is n-y. The word records actual host labels. -/
inductive Travel (n : Nat) : Nat → Nat → List Nat → Prop where
  | stop {x y : Nat} : Travel n x y []
  | up {x y : Nat} {ps : List Nat} : Travel n x (y+1) ps → Travel n x y (x :: ps)
  | down {x y : Nat} {ps : List Nat} : Travel n x y ps → Travel n x (y+1) (x :: ps)
  | right {x y : Nat} {ps : List Nat} : Travel n (x+1) y ps → Travel n x y ((n-y) :: ps)
  | left {x y : Nat} {ps : List Nat} : Travel n x y ps → Travel n (x+1) y ((n-y) :: ps)

variable {T : RootedH3Tree} {n x y a c : Nat} {ps : List Nat}

theorem Travel.fill {vs : List (H3Vertex T)} {f : H3Vertex T → Nat}
    (nd : vs.Nodup) (external : ∀ v ∈ vs, v.parent ∉ vs)
    (walk : Travel n x y (vs.map fun v => f v.parent))
    (lo : a = c+x) (hi : n+1 = y+a+c+vs.length) :
    ∃ g : H3Vertex T → Nat, (∀ v, v ∉ vs → g v = f v) ∧ Filled g a c vs.length := by
  induction vs generalizing f a c x y with
  | nil => exact ⟨f, by simp, empty _ _ _⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons] at walk
    rw [List.length_cons] at hi ⊢
    have emit (b : Nat) {a' c' x' y' : Nat}
        (w : Travel n x' y' (vs.map fun z => f z.parent))
        (l : a' = c' + x') (h : n+1 = y'+a'+c'+vs.length) :
        ∃ g : H3Vertex T → Nat, (∀ z, z ∉ v :: vs → g z = f z) ∧
          At g (f v.parent) b ∧ Filled g a' c' vs.length := by
      let f' := fun z => if z = v then b else f z
      have e : (vs.map fun z => f' z.parent) = (vs.map fun z => f z.parent) := by
        apply List.map_congr_left
        intro z hz
        have ne := external z (List.mem_cons_of_mem v hz)
        simp only [List.mem_cons, not_or] at ne
        exact ite_eq_right ne.1
      have tail : ∀ z ∈ vs, z.parent ∉ vs := fun z hz hmem =>
        external z (List.mem_cons_of_mem v hz) (List.mem_cons_of_mem v hmem)
      obtain ⟨g, eg, filled⟩ := ih (f := f') nd.2 tail (e.symm ▸ w) l h
      have same : ∀ z, z ∉ v :: vs → g z = f z := by
        intro z hz
        simp only [List.mem_cons, not_or] at hz
        rw [eg z hz.2]
        exact ite_eq_right hz.1
      exact ⟨g, same, ⟨v, by rw [eg v nd.1]; simp [f'],
        same v.parent (external v (by simp))⟩, filled⟩
    generalize he : f v.parent = u at walk
    cases walk with
    | up w =>
      obtain ⟨g, e, hit, rest⟩ := emit (a+vs.length) (a' := a) (c' := c) w (by omega) (by omega)
      exact ⟨g, e, SD62.up hit (by omega) rest⟩
    | down w =>
      obtain ⟨g, e, hit, rest⟩ := emit a (a' := a+1) (c' := c+1) w (by omega) (by omega)
      exact ⟨g, e, SD62.down hit (by omega) rest⟩
    | right w =>
      obtain ⟨g, e, hit, rest⟩ := emit a (a' := a+1) (c' := c) w (by omega) (by omega)
      exact ⟨g, e, SD62.right hit (by omega) rest⟩
    | left w =>
      obtain ⟨g, e, hit, rest⟩ := emit (a+vs.length) (a' := a) (c' := c+1) w (by omega) (by omega)
      exact ⟨g, e, SD62.left hit (by omega) rest⟩

/-- Only the multiplicities of the leaf hosts matter. -/
def Reach (n x y : Nat) (ps : List Nat) := ∃ ws, List.Perm ws ps ∧ Travel n x y ws

theorem Reach.fill {vs : List (H3Vertex T)} {f : H3Vertex T → Nat}
    (nd : vs.Nodup) (external : ∀ v ∈ vs, v.parent ∉ vs)
    (plan : Reach n x y (vs.map fun v => f v.parent))
    (lo : a = c+x) (hi : n+1 = y+a+c+vs.length) :
    ∃ g : H3Vertex T → Nat, (∀ v, v ∉ vs → g v = f v) ∧ Filled g a c vs.length := by
  obtain ⟨word, perm, walk⟩ := plan
  obtain ⟨out, po, eq⟩ := route perm
  rw [← eq] at walk
  have ho : ∀ v ∈ out, v.parent ∉ out :=
    fun v hv hm => external v (po.mem_iff.mp hv) (po.mem_iff.mp hm)
  obtain ⟨g, e, done⟩ := Travel.fill (po.symm.nodup nd) ho walk lo
    (by rw [po.length_eq, hi])
  rw [po.length_eq] at done
  exact ⟨g, fun v hv => e v (fun h => hv (po.mem_iff.mp h)), done⟩

end GracefulDiam6.SD62.Ranks
