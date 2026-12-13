import GracefulDiam6.Basic

/-! A coverage criterion for direct formulas on the original H3 vertices.
    Vertex coverage and parent-distance coverage use the same finite cardinality.
    The root contributes the sole distance zero. -/

namespace GracefulDiam6
namespace IntervalCover

variable {T : RootedH3Tree}

def weight (f : H3Vertex T → Nat) (v : H3Vertex T) : Nat :=
  natDist (f v) (f v.parent)

def Hit (f : H3Vertex T → Nat) (x : Nat) : Prop := ∃ v, f v = x

theorem exactRange {f : H3Vertex T → Nat} (h : ∀ j, j ≤ T.numEdges → Hit f j) :
    Function.Injective f ∧ ∀ x, f x ≤ T.numEdges := by
  let s : Fin (T.numEdges + 1) → H3Vertex T :=
    fun j => Classical.choose (h j.val (by omega))
  have hs : ∀ j, f (s j) = j.val := fun j => Classical.choose_spec (h j.val (by omega))
  let g := fun j => T.vertexEquiv.toFun (s j)
  have hg : Function.Injective g := by
    intro i j hij
    have he : s i = s j := T.vertexEquiv.bijective.1 hij
    exact Fin.ext (by rw [← hs i, ← hs j, he])
  have hall : ∀ v, ∃ j, s j = v := by
    intro v
    obtain ⟨j, hj⟩ := fin_surjective_of_injective g hg (T.vertexEquiv.toFun v)
    exact ⟨j, T.vertexEquiv.bijective.1 hj⟩
  constructor
  · intro x y hxy
    obtain ⟨i, rfl⟩ := hall x
    obtain ⟨j, rfl⟩ := hall y
    rw [hs, hs] at hxy
    exact congrArg s (Fin.ext hxy)
  · intro x
    obtain ⟨j, rfl⟩ := hall x
    rw [hs]
    omega

theorem graceful {f : H3Vertex T → Nat}
    (hf : ∀ j, j ≤ T.numEdges → Hit f j)
    (hw : ∀ j, j ≤ T.numEdges → Hit (weight f) j) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  have ⟨inj, bd⟩ := exactRange hf
  have wi := (exactRange hw).1
  let F : H3Vertex T → Fin (T.numEdges + 1) := fun x => ⟨f x, Nat.lt_succ_of_le (bd x)⟩
  refine ⟨F, bijective_of_injective_equiv T.vertexEquiv (fun _ _ h => inj (congrArg Fin.val h)), ?_⟩
  intro d hd hn
  obtain ⟨v, hv⟩ := hw d hn
  have ne : v ≠ .center := by
    intro he
    subst v
    simp [weight, H3Vertex.parent, natDist_self] at hv
    omega
  have uniq : ∀ u w, T.toGraph.adj u w → f u < f w → f w - f u = d →
      (u = v ∧ w = v.parent) ∨ (w = v ∧ u = v.parent) := by
    intro u w hadj hlt hdiff
    change (u ≠ .center ∧ u.parent = w) ∨ (w ≠ .center ∧ w.parent = u) at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have he : u = v := wi (by rw [hv, weight, natDist_of_lt hlt, hdiff])
      exact Or.inl ⟨he, congrArg H3Vertex.parent he⟩
    · have he : w = v := wi (by rw [hv, weight, natDist_symm, natDist_of_lt hlt, hdiff])
      exact Or.inr ⟨he, congrArg H3Vertex.parent he⟩
  unfold weight at hv
  by_cases hl : f v < f v.parent
  · refine ⟨v, v.parent, Or.inl ⟨ne,rfl⟩, hl, (natDist_of_lt hl).symm.trans hv, ?_⟩
    intro x y ha hxy hdif
    rcases uniq x y ha hxy hdif with h | ⟨rfl,rfl⟩
    · exact h
    · exact False.elim (Nat.lt_asymm hl hxy)
  · have hr : f v.parent < f v := by unfold natDist at hv; split at hv <;> omega
    refine ⟨v.parent, v, Or.inr ⟨ne,rfl⟩, hr, ?_, ?_⟩
    · change f v - f v.parent = d
      rw [← natDist_of_lt hr, natDist_symm, hv]
    · intro x y ha hxy hdif
      rcases uniq x y ha hxy hdif with ⟨rfl,rfl⟩ | h
      · exact False.elim (Nat.lt_asymm hr hxy)
      · exact ⟨h.2,h.1⟩

def At (f : H3Vertex T → Nat) (u x : Nat) : Prop :=
  ∃ v, f v = x ∧ f v.parent = u

def Covers (f : H3Vertex T → Nat) (u l r : Nat) : Prop :=
  ∀ x, l ≤ x → x ≤ r → Hit f x ∧ Hit (weight f) (natDist x u)

theorem at_hits {f : H3Vertex T → Nat} {u x : Nat} (h : At f u x) :
    Hit f x ∧ Hit (weight f) (natDist x u) := by
  obtain ⟨v,hx,hu⟩ := h
  exact ⟨⟨v,hx⟩,⟨v,by rw [weight,hx,hu]⟩⟩

theorem shrink {f : H3Vertex T → Nat} {u v l r a b : Nat}
    (hs : a + b = u + v)
    (outer : ∀ x, l ≤ x → x ≤ r → (x < a ∨ b < x) → At f u x)
    (inner : Covers f v a b) : Covers f u l r := by
  intro x xl xr
  by_cases h : x < a ∨ b < x
  · exact at_hits (outer x xl xr h)
  let y := a+b-x
  have he : x+y = u+v := by dsimp [y]; omega
  refine ⟨(inner x (by omega) (by omega)).1, ?_⟩
  have eq : natDist x u = natDist y v := by unfold natDist; split <;> split <;> omega
  rw [eq]
  exact (inner y (by dsimp [y]; omega) (by dsimp [y]; omega)).2

/-- A child taking the two outside intervals in ascending order. -/
def pairLabel (l _r a b k : Nat) : Nat :=
  if k < a-l then l+k else b+1+(k-(a-l))

theorem splitChildren {f : H3Vertex T → Nat} {u l r a b m : Nat}
    (p : Fin m → H3Vertex T)
    (hl : l ≤ a) (hr : b ≤ r) (hs : m = (a-l)+(r-b))
    (hf : ∀ j, f (p j) = pairLabel l r a b j.val)
    (hp : ∀ j, f (p j).parent = u) :
    ∀ x, l ≤ x → x ≤ r → (x < a ∨ b < x) → At f u x := by
  intro x xl xr h
  by_cases hx : x < a
  · let j : Fin m := ⟨x-l, by omega⟩
    refine ⟨p j, ?_,hp j⟩
    rw [hf]; simp only [pairLabel,j]; split <;> omega
  · let j : Fin m := ⟨(a-l)+(x-(b+1)), by omega⟩
    refine ⟨p j, ?_,hp j⟩
    rw [hf]; simp only [pairLabel,j]; split <;> omega

end IntervalCover
end GracefulDiam6
