/-
  GracefulDiam6.KCutClosure
  =========================
  Zero-sorry, zero-Mathlib Lean 4.36.0 formalization of the Method 4b universal
  leaf/star/branch closure operators on `RootedH3Tree` and `Diam6Tree`:

  1. Explicit `Fin`-valued refinement `isGraceful_of_hits` of `IntervalCover.graceful`,
     tracking exact vertex label values after re-indexing.
  2. Unified `IsKCut` & `LeafBatchExt` algebra (`kCut_isGraceful`), covering in one
     master theorem:
       - Interior `k`-cut batch-leaf insertion (`1 ≤ g ≤ m₀`, crossing differences
         `{k, ..., m₀}`), attaching `t` leaves to `g - k` or `g + k - 1 + t` while
         preserving both extreme labels `0` and `m₀ + t`;
       - Universal endpoint batch-leaf attachment at label `0` (`g = m₀ + 1, k = m₀ + 1`);
       - Universal endpoint batch-leaf attachment at label `m₀` (`g = 0, k = m₀ + 1`).
  3. All 7 concrete distance-≤-2 `RootedH3Tree` leaf-batch extensions (`extAtCenter`,
     `extAtL1Leaf`, `extAtBRootHead`, `extAtBLeaf`, `extAtARootHead`, `extAtAL2Leaf`,
     `extAtAL2StarHead`), plus endpoint star-lift from a center leaf or shallow star
     (`lift_star_l1Leaf_end`, `lift_star_bRoot_end`)
     and endpoint α-wrapping (`0` or `m₀`).
  4. Two-anchor composition theorems (`kCut_then_endpoint_graceful`,
     `kCut_then_endpointLift_graceful`, `kCut_then_liftBRoot_graceful`,
     `kCut_then_liftL1Leaf_graceful`, `kCut_then_alphaWrap_caterpillar`,
     `kCut_then_alphaWrap_starB`, `atZero_then_kCut_graceful`,
     `atMax_then_kCut_graceful`).
-/

import GracefulDiam6.IntervalCover
import GracefulDiam6.EndpointLift
import GracefulDiam6.TransferAlgebra

namespace GracefulDiam6
namespace KCutClosure

open IntervalCover

private theorem ite_true_kc {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp [hc]
  · exact absurd h hc

private theorem ite_false_kc {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact absurd hc h
  · simp [hc]

/-! ## 1. Explicit `IsGraceful` Refinement of `IntervalCover` -/

/-- Construct the explicit `Fin (T.numEdges + 1)` labeling from a `Nat`-valued map `f`
    satisfying vertex coverage `hf`. -/
noncomputable def mkGracefulFin {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (hf : ∀ j, j ≤ T.numEdges → Hit f j) : H3Vertex T → Fin (T.numEdges + 1) :=
  fun x => ⟨f x, Nat.lt_succ_of_le ((exactRange hf).2 x)⟩

@[simp] theorem mkGracefulFin_val {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (hf : ∀ j, j ≤ T.numEdges → Hit f j) (x : H3Vertex T) :
    (mkGracefulFin f hf x).val = f x := rfl

/-- Explicit-function version of `IntervalCover.graceful`: returns `IsGraceful` directly on
    `mkGracefulFin f hf` so callers retain exact control over endpoint labels `0` and `numEdges`. -/
theorem isGraceful_of_hits {T : RootedH3Tree} {f : H3Vertex T → Nat}
    (hf : ∀ j, j ≤ T.numEdges → Hit f j)
    (hw : ∀ j, j ≤ T.numEdges → Hit (weight f) j) :
    IsGraceful T.numEdges T.toGraph (mkGracefulFin f hf) := by
  have ⟨inj, _⟩ := exactRange hf
  have wi := (exactRange hw).1
  refine ⟨bijective_of_injective_equiv T.vertexEquiv (fun _ _ h => inj (congrArg Fin.val h)), ?_⟩
  intro d hd hn
  obtain ⟨v, hv⟩ := hw d hn
  have ne : v ≠ .center := by
    intro he; subst he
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
  · refine ⟨v, v.parent, Or.inl ⟨ne, rfl⟩, hl, (natDist_of_lt hl).symm.trans hv, ?_⟩
    intro x y ha hxy hdif
    rcases uniq x y ha hxy hdif with h | ⟨rfl, rfl⟩
    · exact h
    · exact False.elim (Nat.lt_asymm hl hxy)
  · have hr : f v.parent < f v := by unfold natDist at hv; split at hv <;> omega
    refine ⟨v.parent, v, Or.inr ⟨ne, rfl⟩, hr, ?_, ?_⟩
    · change f v - f v.parent = d
      rw [← natDist_of_lt hr, natDist_symm, hv]
    · intro x y ha hxy hdif
      rcases uniq x y ha hxy hdif with ⟨rfl, rfl⟩ | h
      · exact False.elim (Nat.lt_asymm hr hxy)
      · exact ⟨h.2, h.1⟩

/-! ## 2. Unified `IsKCut` and `LeafBatchExt` Algebra -/

/-- Shift labels `≥ g` upward by `t`, opening the contiguous vacant interval `[g, g + t - 1]`. -/
def shiftAt (g t x : Nat) : Nat :=
  if x < g then x else x + t

theorem shiftAt_lt {g t x : Nat} (h : x < g) : shiftAt g t x = x :=
  ite_true_kc h _ _

theorem shiftAt_ge {g t x : Nat} (h : g ≤ x) : shiftAt g t x = x + t :=
  ite_false_kc (by omega) _ _

theorem natDist_shiftAt_same {g t x y : Nat} (hx : x < y)
    (hsame : ¬(x < g ∧ g ≤ y)) :
    natDist (shiftAt g t x) (shiftAt g t y) = y - x := by
  unfold shiftAt natDist
  split <;> split <;> split <;> omega

theorem natDist_shiftAt_cross {g t x y : Nat} (hcross : x < g ∧ g ≤ y) :
    natDist (shiftAt g t x) (shiftAt g t y) = (y - x) + t := by
  unfold shiftAt natDist
  split <;> split <;> split <;> omega

/-- A `(g, k)`-cut on a labeled tree `(T₀, f₀)` (`m₀ = T₀.numEdges`):
    every tree edge `{u, v}` with `f₀ u < f₀ v` crosses `g` (`f₀ u < g ≤ f₀ v`) if and only if
    its edge difference satisfies `k ≤ f₀ v - f₀ u`.
    Note:
    - `1 ≤ g ≤ m₀` and `1 ≤ k ≤ m₀` is an interior `k`-cut (`k = 1` is an α-cut);
    - `g = m₀ + 1, k = m₀ + 1` holds vacuously for EVERY labeling (endpoint attachment at `0`);
    - `g = 0, k = m₀ + 1` holds vacuously for EVERY labeling (endpoint attachment at `m₀`). -/
def IsKCut (T₀ : RootedH3Tree) (f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)) (g k : Nat) : Prop :=
  g ≤ T₀.numEdges + 1 ∧
  1 ≤ k ∧
  k ≤ T₀.numEdges + 1 ∧
  ∀ u v : H3Vertex T₀, T₀.toGraph.adj u v → (f₀ u).val < (f₀ v).val →
    (((f₀ u).val < g ∧ g ≤ (f₀ v).val) ↔ k ≤ (f₀ v).val - (f₀ u).val)

/-- Top cut `(m₀ + 1, m₀ + 1)` holds unconditionally on every labeled tree. -/
theorem isKCut_top (T₀ : RootedH3Tree) (f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)) :
    IsKCut T₀ f₀ (T₀.numEdges + 1) (T₀.numEdges + 1) := by
  refine ⟨Nat.le_refl _, by omega, Nat.le_refl _, fun u v _ _ => ?_⟩
  have hv := (f₀ v).isLt
  constructor <;> (intro h; omega)

/-- Bottom cut `(0, m₀ + 1)` holds unconditionally on every labeled tree. -/
theorem isKCut_bot (T₀ : RootedH3Tree) (f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)) :
    IsKCut T₀ f₀ 0 (T₀.numEdges + 1) := by
  refine ⟨by omega, by omega, Nat.le_refl _, fun u v _ _ => ?_⟩
  have hv := (f₀ v).isLt
  constructor <;> (intro h; omega)

/-- Abstract structural witness that `T₁` is obtained from `T₀` by attaching `t` new leaf
    vertices directly to `anchor : H3Vertex T₀`. -/
structure LeafBatchExt (T₀ T₁ : RootedH3Tree) (anchor : H3Vertex T₀) (t : Nat) where
  edges_eq : T₁.numEdges = T₀.numEdges + t
  embed : H3Vertex T₀ → H3Vertex T₁
  newLeaf : Fin t → H3Vertex T₁
  labelMap : (H3Vertex T₀ → Nat) → (Fin t → Nat) → H3Vertex T₁ → Nat
  labelMap_embed : ∀ (fo : H3Vertex T₀ → Nat) (fn : Fin t → Nat) (v : H3Vertex T₀),
    labelMap fo fn (embed v) = fo v
  labelMap_new : ∀ (fo : H3Vertex T₀ → Nat) (fn : Fin t → Nat) (j : Fin t),
    labelMap fo fn (newLeaf j) = fn j
  embed_parent : ∀ v : H3Vertex T₀, (embed v).parent = embed v.parent
  newLeaf_parent : ∀ j : Fin t, (newLeaf j).parent = embed anchor

/-- Raw `Nat`-valued vertex labeling produced by `(g, k)`-cut batch insertion of `t` leaves. -/
def LeafBatchExt.kCutRaw {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    (f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)) (g : Nat) : H3Vertex T₁ → Nat :=
  E.labelMap (fun v => shiftAt g t (f₀ v).val) (fun j => g + j.val)

theorem LeafBatchExt.kCut_vertex_hits {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hsurj : Function.Surjective f₀)
    {g : Nat} (hg_le : g ≤ T₀.numEdges + 1) :
    ∀ x, x ≤ T₁.numEdges → Hit (E.kCutRaw f₀ g) x := by
  intro x hx
  rw [E.edges_eq] at hx
  by_cases hlt : x < g
  · obtain ⟨v, hv⟩ := hsurj ⟨x, by omega⟩
    have hval : (f₀ v).val = x := congrArg Fin.val hv
    refine ⟨E.embed v, ?_⟩
    dsimp [LeafBatchExt.kCutRaw]
    rw [E.labelMap_embed, hval, shiftAt_lt hlt]
  · by_cases hmid : x < g + t
    · let j : Fin t := ⟨x - g, by omega⟩
      refine ⟨E.newLeaf j, ?_⟩
      dsimp [LeafBatchExt.kCutRaw]
      rw [E.labelMap_new]
      dsimp [j]
      omega
    · have hge_g : g ≤ x - t := by omega
      have hle_m : x - t ≤ T₀.numEdges := by omega
      obtain ⟨v, hv⟩ := hsurj ⟨x - t, Nat.lt_succ_of_le hle_m⟩
      have hval : (f₀ v).val = x - t := congrArg Fin.val hv
      refine ⟨E.embed v, ?_⟩
      dsimp [LeafBatchExt.kCutRaw]
      rw [E.labelMap_embed, hval, shiftAt_ge hge_g]
      omega

theorem LeafBatchExt.kCut_weight_hits {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat}
    (hcut : IsKCut T₀ f₀ g k)
    (hanc : (f₀ anchor).val + k = g ∨ (g ≤ (f₀ anchor).val ∧ (f₀ anchor).val = g + k - 1)) :
    ∀ d, d ≤ T₁.numEdges → Hit (weight (E.kCutRaw f₀ g)) d := by
  rcases hcut with ⟨hg_le, hk_pos, hk_le, hiff⟩
  intro d hd
  rw [E.edges_eq] at hd
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨E.embed .center, ?_⟩
    unfold weight
    rw [E.embed_parent]
    change natDist (E.kCutRaw f₀ g (E.embed .center)) (E.kCutRaw f₀ g (E.embed .center)) = 0
    exact natDist_self _
  · by_cases hdk : d < k
    · have hdm : d ≤ T₀.numEdges := by omega
      obtain ⟨u, v, hadj, hlt, hdiff, _⟩ := hf₀.2 d (by omega) hdm
      have hnc : ¬((f₀ u).val < g ∧ g ≤ (f₀ v).val) := by
        intro hc
        have := (hiff u v hadj hlt).mp hc
        omega
      have hdist : natDist (E.kCutRaw f₀ g (E.embed u)) (E.kCutRaw f₀ g (E.embed v)) = d := by
        dsimp [LeafBatchExt.kCutRaw]
        rw [E.labelMap_embed, E.labelMap_embed, natDist_shiftAt_same hlt hnc, hdiff]
      change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at hadj
      rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨E.embed u, by unfold weight; rw [E.embed_parent, hdist]⟩
      · exact ⟨E.embed v, by unfold weight; rw [E.embed_parent, natDist_symm, hdist]⟩
    · by_cases hdmid : d < k + t
      · rcases hanc with hlo | ⟨hge_a, hhi⟩
        · let j : Fin t := ⟨d - k, by omega⟩
          refine ⟨E.newLeaf j, ?_⟩
          unfold weight
          rw [E.newLeaf_parent]
          dsimp [LeafBatchExt.kCutRaw]
          rw [E.labelMap_new, E.labelMap_embed, shiftAt_lt (by omega)]
          dsimp [j]
          unfold natDist; split <;> omega
        · let j : Fin t := ⟨k + t - 1 - d, by omega⟩
          refine ⟨E.newLeaf j, ?_⟩
          unfold weight
          rw [E.newLeaf_parent]
          dsimp [LeafBatchExt.kCutRaw]
          rw [E.labelMap_new, E.labelMap_embed, shiftAt_ge hge_a]
          dsimp [j]
          unfold natDist; split <;> omega
      · let d₀ := d - t
        have hd₀_ge_k : k ≤ d₀ := by dsimp [d₀]; omega
        have hd₀_le_m : d₀ ≤ T₀.numEdges := by dsimp [d₀]; omega
        obtain ⟨u, v, hadj, hlt, hdiff, _⟩ := hf₀.2 d₀ (by omega) hd₀_le_m
        have hcr : (f₀ u).val < g ∧ g ≤ (f₀ v).val :=
          (hiff u v hadj hlt).mpr (by omega)
        have hdist : natDist (E.kCutRaw f₀ g (E.embed u)) (E.kCutRaw f₀ g (E.embed v)) = d := by
          dsimp [LeafBatchExt.kCutRaw]
          rw [E.labelMap_embed, E.labelMap_embed, natDist_shiftAt_cross hcr, hdiff]
          dsimp [d₀]; omega
        change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at hadj
        rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨E.embed u, by unfold weight; rw [E.embed_parent, hdist]⟩
        · exact ⟨E.embed v, by unfold weight; rw [E.embed_parent, natDist_symm, hdist]⟩

/-- **Master `k`-Cut & Endpoint Batch-Leaf Insertion Theorem**:
    Produces an explicit graceful labeling `f₁` of `T₁` with controlled vertex values on both
    embedded vertices (`shiftAt g t (f₀ v).val`) and newly inserted leaves (`g + j`). -/
theorem LeafBatchExt.kCut_graceful {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat}
    (hcut : IsKCut T₀ f₀ g k)
    (hanc : (f₀ anchor).val + k = g ∨ (g ≤ (f₀ anchor).val ∧ (f₀ anchor).val = g + k - 1)) :
    ∃ f₁ : H3Vertex T₁ → Fin (T₁.numEdges + 1),
      IsGraceful T₁.numEdges T₁.toGraph f₁ ∧
      (∀ v : H3Vertex T₀, (f₁ (E.embed v)).val = shiftAt g t (f₀ v).val) ∧
      (∀ j : Fin t, (f₁ (E.newLeaf j)).val = g + j.val) := by
  have hv_hits := E.kCut_vertex_hits hf₀.1.2 hcut.1
  have hw_hits := E.kCut_weight_hits hf₀ hcut hanc
  refine ⟨mkGracefulFin (E.kCutRaw f₀ g) hv_hits, isGraceful_of_hits hv_hits hw_hits, ?_, ?_⟩
  · intro v; dsimp [mkGracefulFin, LeafBatchExt.kCutRaw]; exact E.labelMap_embed _ _ v
  · intro j; dsimp [mkGracefulFin, LeafBatchExt.kCutRaw]; exact E.labelMap_new _ _ j

/-- **Interior `k`-Cut Batch-Leaf Insertion with Endpoint Preservation** (`1 ≤ g ≤ m₀`):
    Preserves BOTH extreme endpoints `0` and `m₀` (mapping `0 ↦ 0` and `m₀ ↦ T₁.numEdges`). -/
theorem LeafBatchExt.kCut_preserves_ends
    {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg_pos : 1 ≤ g) (hg_le : g ≤ T₀.numEdges)
    (hcut : IsKCut T₀ f₀ g k)
    (hanc : (f₀ anchor).val + k = g ∨ (g ≤ (f₀ anchor).val ∧ (f₀ anchor).val = g + k - 1)) :
    ∃ f₁ : H3Vertex T₁ → Fin (T₁.numEdges + 1),
      IsGraceful T₁.numEdges T₁.toGraph f₁ ∧
      (∀ v : H3Vertex T₀, (f₀ v).val = 0 → (f₁ (E.embed v)).val = 0) ∧
      (∀ v : H3Vertex T₀, (f₀ v).val = T₀.numEdges → (f₁ (E.embed v)).val = T₁.numEdges) := by
  obtain ⟨f₁, hf₁, hemb, _⟩ := E.kCut_graceful hf₀ hcut hanc
  refine ⟨f₁, hf₁, ?_, ?_⟩
  · intro v hv0
    rw [hemb v, hv0, shiftAt_lt (by omega)]
  · intro v hvm
    rw [hemb v, hvm, shiftAt_ge hg_le, E.edges_eq]

/-- **Universal Endpoint Batch-Leaf Attachment (`0` or `numEdges`)**:
    For ANY vertex `anchor` labeled `0` or `T₀.numEdges`, attaching `t` leaves to `anchor`
    yields a graceful labeling of `T₁` with no cut condition on `f₀`. -/
theorem LeafBatchExt.endpoint_graceful
    {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    (hend : (f₀ anchor).val = 0 ∨ (f₀ anchor).val = T₀.numEdges) :
    HasGracefulLabeling T₁.numEdges T₁.toGraph := by
  rcases hend with hz | hm
  · obtain ⟨f₁, hf₁, _, _⟩ :=
      E.kCut_graceful hf₀ (isKCut_top T₀ f₀) (Or.inl (by omega))
    exact ⟨f₁, hf₁⟩
  · obtain ⟨f₁, hf₁, _, _⟩ :=
      E.kCut_graceful hf₀ (isKCut_bot T₀ f₀) (Or.inr ⟨Nat.zero_le _, by omega⟩)
    exact ⟨f₁, hf₁⟩

/-! ## 3. Concrete `LeafBatchExt` Instances Across All 7 `RootedH3Tree` Sites -/

/-- (1) Attach `t` leaves directly to `.center`. -/
def addCenterLeaves (T : RootedH3Tree) (t : Nat) : RootedH3Tree :=
  { T with centerLeaves := T.centerLeaves + t }

def extAtCenter (T : RootedH3Tree) (t : Nat) :
    LeafBatchExt T (addCenterLeaves T t) .center t where
  edges_eq := by simp [addCenterLeaves, RootedH3Tree.numEdges]; omega
  embed
    | .center => .center
    | .l1Leaf i => .l1Leaf ⟨i.val, Nat.lt_add_right t i.isLt⟩
    | .bRoot j => .bRoot j
    | .bLeaf j k => .bLeaf j k
    | .aRoot i => .aRoot i
    | .aL2Leaf i k => .aL2Leaf i k
    | .aL2Star i j => .aL2Star i j
    | .aL3Leaf i j k => .aL3Leaf i j k
  newLeaf j := .l1Leaf ⟨T.centerLeaves + j.val, by dsimp [addCenterLeaves]; omega⟩
  labelMap fo fn
    | .center => fo .center
    | .l1Leaf idx =>
        if h : idx.val < T.centerLeaves then fo (.l1Leaf ⟨idx.val, h⟩)
        else fn ⟨idx.val - T.centerLeaves, by have := idx.isLt; dsimp [addCenterLeaves] at this; omega⟩
    | .bRoot j => fo (.bRoot j)
    | .bLeaf j k => fo (.bLeaf j k)
    | .aRoot i => fo (.aRoot i)
    | .aL2Leaf i k => fo (.aL2Leaf i k)
    | .aL2Star i j => fo (.aL2Star i j)
    | .aL3Leaf i j k => fo (.aL3Leaf i j k)
  labelMap_embed fo fn v := by
    cases v with
    | l1Leaf i => simp [i.isLt]
    | _ => rfl
  labelMap_new fo fn j := by
    have hnot : ¬(T.centerLeaves + j.val < T.centerLeaves) := by omega
    simp [hnot]
  embed_parent v := by cases v <;> rfl
  newLeaf_parent _ := rfl

/-- (2) Attach `t ≥ 1` leaves to the last center leaf `.l1Leaf`, promoting it to a new
    height-2 star `B₀` of size `t`. -/
def promoteL1LeafTree (T : RootedH3Tree) (t : Nat) (ht : 1 ≤ t) : RootedH3Tree :=
  T.wrapStarB t ht 0

def extAtL1Leaf (T : RootedH3Tree) (t : Nat) (ht : 1 ≤ t) :
    LeafBatchExt (addCenterLeaves T 1) (promoteL1LeafTree T t ht)
      (.l1Leaf ⟨T.centerLeaves, Nat.lt_succ_self _⟩) t where
  edges_eq := by
    have h1 := T.wrapStarB_numEdges t ht 0
    dsimp [promoteL1LeafTree, addCenterLeaves, RootedH3Tree.numEdges] at h1 ⊢
    omega
  embed
    | .center => .center
    | .l1Leaf idx =>
        if h : idx.val < T.centerLeaves then
          .l1Leaf ⟨idx.val, by dsimp [promoteL1LeafTree, RootedH3Tree.wrapStarB]; omega⟩
        else
          .bRoot ⟨0, by simp [promoteL1LeafTree, RootedH3Tree.wrapStarB]⟩
    | .bRoot j => .bRoot j.succ
    | .bLeaf j k => .bLeaf j.succ k
    | .aRoot i => .aRoot i
    | .aL2Leaf i k => .aL2Leaf i k
    | .aL2Star i j => .aL2Star i j
    | .aL3Leaf i j k => .aL3Leaf i j k
  newLeaf j := .bLeaf ⟨0, by simp [promoteL1LeafTree, RootedH3Tree.wrapStarB]⟩ j
  labelMap fo fn
    | .center => fo .center
    | .l1Leaf idx =>
        fo (.l1Leaf ⟨idx.val, by
          have := idx.isLt
          dsimp [promoteL1LeafTree, RootedH3Tree.wrapStarB, addCenterLeaves] at this ⊢
          omega⟩)
    | .bRoot ⟨0, _⟩ => fo (.l1Leaf ⟨T.centerLeaves, Nat.lt_succ_self _⟩)
    | .bRoot ⟨j + 1, hj⟩ => fo (.bRoot ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    | .bLeaf ⟨0, _⟩ k => fn k
    | .bLeaf ⟨j + 1, hj⟩ k => fo (.bLeaf ⟨j, Nat.lt_of_succ_lt_succ hj⟩ k)
    | .aRoot i => fo (.aRoot i)
    | .aL2Leaf i k => fo (.aL2Leaf i k)
    | .aL2Star i j => fo (.aL2Star i j)
    | .aL3Leaf i j k => fo (.aL3Leaf i j k)
  labelMap_embed fo fn v := by
    cases v with
    | l1Leaf idx =>
        by_cases h : idx.val < T.centerLeaves
        · simp [h]
        · have heq : idx = ⟨T.centerLeaves, Nat.lt_succ_self _⟩ := by
            apply Fin.ext; have := idx.isLt; dsimp [addCenterLeaves] at this ⊢; omega
          subst heq
          have hn : ¬(T.centerLeaves < T.centerLeaves) := Nat.lt_irrefl _
          simp [hn]
    | _ => rfl
  labelMap_new _ _ _ := rfl
  embed_parent v := by
    cases v with
    | l1Leaf idx => by_cases h : idx.val < T.centerLeaves <;> simp [h, H3Vertex.parent]
    | _ => rfl
  newLeaf_parent _ := by
    have hn : ¬(T.centerLeaves < T.centerLeaves) := Nat.lt_irrefl _
    simp [hn, H3Vertex.parent]

/-- (3) Attach `t` additional leaves to the head height-2 star `.bRoot 0`. -/
def extAtBRootHead (b₀ : Nat) (hb₀ : 1 ≤ b₀) (T : RootedH3Tree) (t : Nat) :
    LeafBatchExt (T.wrapStarB b₀ hb₀ 0) (T.wrapStarB (b₀ + t) (by omega) 0)
      (.bRoot ⟨0, by simp [RootedH3Tree.wrapStarB]⟩) t where
  edges_eq := by
    rw [T.wrapStarB_numEdges (b₀ + t) (by omega) 0, T.wrapStarB_numEdges b₀ hb₀ 0]
    omega
  embed
    | .center => .center
    | .l1Leaf i => .l1Leaf i
    | .bRoot j => .bRoot j
    | .bLeaf ⟨0, h⟩ k => .bLeaf ⟨0, h⟩ ⟨k.val, Nat.lt_add_right t k.isLt⟩
    | .bLeaf ⟨j + 1, h⟩ k => .bLeaf ⟨j + 1, h⟩ k
    | .aRoot i => .aRoot i
    | .aL2Leaf i k => .aL2Leaf i k
    | .aL2Star i j => .aL2Star i j
    | .aL3Leaf i j k => .aL3Leaf i j k
  newLeaf m := .bLeaf ⟨0, by simp [RootedH3Tree.wrapStarB]⟩
    ⟨b₀ + m.val, by simp [RootedH3Tree.wrapStarB]⟩
  labelMap fo fn
    | .center => fo .center
    | .l1Leaf i => fo (.l1Leaf i)
    | .bRoot j => fo (.bRoot j)
    | .bLeaf ⟨0, h⟩ k =>
        if hk : k.val < b₀ then fo (.bLeaf ⟨0, h⟩ ⟨k.val, hk⟩)
        else fn ⟨k.val - b₀, by have hlt := k.isLt; simp [RootedH3Tree.wrapStarB] at hlt; omega⟩
    | .bLeaf ⟨j + 1, h⟩ k => fo (.bLeaf ⟨j + 1, h⟩ k)
    | .aRoot i => fo (.aRoot i)
    | .aL2Leaf i k => fo (.aL2Leaf i k)
    | .aL2Star i j => fo (.aL2Star i j)
    | .aL3Leaf i j k => fo (.aL3Leaf i j k)
  labelMap_embed fo fn v := by
    cases v with
    | bLeaf j k =>
        rcases j with ⟨_ | j, hj⟩
        · rcases k with ⟨kv, hk⟩
          simp [RootedH3Tree.wrapStarB] at hk
          simp [hk]
        · rfl
    | _ => rfl
  labelMap_new fo fn m := by
    have hn : ¬(b₀ + m.val < b₀) := by omega
    simp [hn]
  embed_parent v := by
    cases v with
    | bLeaf j _ => rcases j with ⟨_ | j, _⟩ <;> rfl
    | _ => rfl
  newLeaf_parent _ := rfl

/-- (4) Attach `t` additional `L_2`-leaves directly to the head branch root `.aRoot 0`. -/
def addBranchLeaves (b : BranchA) (t : Nat) : BranchA :=
  { b with p := b.p + t }

def extAtARootHead (b : BranchA) (T : RootedH3Tree) (t : Nat) :
    LeafBatchExt (EndpointLift.prepend b T) (EndpointLift.prepend (addBranchLeaves b t) T)
      (.aRoot ⟨0, Nat.zero_lt_succ _⟩) t where
  edges_eq := by
    simp [EndpointLift.prepend, addBranchLeaves, RootedH3Tree.numEdges,
      BranchA.numEdges, BranchA.numL2, BranchA.numL3]
    omega
  embed
    | .center => .center
    | .l1Leaf i => .l1Leaf i
    | .bRoot j => .bRoot j
    | .bLeaf j k => .bLeaf j k
    | .aRoot i => .aRoot i
    | .aL2Leaf ⟨0, h⟩ k => .aL2Leaf ⟨0, h⟩ ⟨k.val, Nat.lt_add_right t k.isLt⟩
    | .aL2Leaf ⟨i + 1, h⟩ k => .aL2Leaf ⟨i + 1, h⟩ k
    | .aL2Star ⟨0, h⟩ j => .aL2Star ⟨0, h⟩ j
    | .aL2Star ⟨i + 1, h⟩ j => .aL2Star ⟨i + 1, h⟩ j
    | .aL3Leaf ⟨0, h⟩ j k => .aL3Leaf ⟨0, h⟩ j k
    | .aL3Leaf ⟨i + 1, h⟩ j k => .aL3Leaf ⟨i + 1, h⟩ j k
  newLeaf m := .aL2Leaf ⟨0, Nat.zero_lt_succ _⟩
    ⟨b.p + m.val, by simp [EndpointLift.prepend, addBranchLeaves]⟩
  labelMap fo fn
    | .center => fo .center
    | .l1Leaf i => fo (.l1Leaf i)
    | .bRoot j => fo (.bRoot j)
    | .bLeaf j k => fo (.bLeaf j k)
    | .aRoot i => fo (.aRoot i)
    | .aL2Leaf ⟨0, h⟩ k =>
        if hk : k.val < b.p then fo (.aL2Leaf ⟨0, h⟩ ⟨k.val, hk⟩)
        else fn ⟨k.val - b.p, by have hlt := k.isLt; simp [EndpointLift.prepend, addBranchLeaves] at hlt; omega⟩
    | .aL2Leaf ⟨i + 1, h⟩ k => fo (.aL2Leaf ⟨i + 1, h⟩ k)
    | .aL2Star ⟨0, h⟩ j => fo (.aL2Star ⟨0, h⟩ j)
    | .aL2Star ⟨i + 1, h⟩ j => fo (.aL2Star ⟨i + 1, h⟩ j)
    | .aL3Leaf ⟨0, h⟩ j k => fo (.aL3Leaf ⟨0, h⟩ j k)
    | .aL3Leaf ⟨i + 1, h⟩ j k => fo (.aL3Leaf ⟨i + 1, h⟩ j k)
  labelMap_embed fo fn v := by
    cases v with
    | aL2Leaf i k =>
        rcases i with ⟨_ | i, hi⟩
        · rcases k with ⟨kv, hk⟩
          simp [EndpointLift.prepend] at hk
          simp [hk]
        · rfl
    | aL2Star i _ | aL3Leaf i _ _ => rcases i with ⟨_ | i, _⟩ <;> rfl
    | _ => rfl
  labelMap_new fo fn m := by
    have hn : ¬(b.p + m.val < b.p) := by omega
    simp [hn]
  embed_parent v := by
    cases v with
    | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ => rcases i with ⟨_ | i, _⟩ <;> rfl
    | _ => rfl
  newLeaf_parent _ := rfl

/-- (5) Attach `t ≥ 1` leaves to an `L_2`-leaf `.aL2Leaf 0`, promoting it to a new `L_2`-star
    of size `t`. -/
def prependBranchStar (b : BranchA) (t : Nat) (ht : 1 ≤ t) : BranchA where
  p := b.p
  stars := t :: b.stars
  stars_ne := by simp
  stars_pos := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | h
    · exact ht
    · exact b.stars_pos s h

def extAtAL2Leaf (b : BranchA) (T : RootedH3Tree) (t : Nat) (ht : 1 ≤ t) :
    LeafBatchExt (EndpointLift.prepend (addBranchLeaves b 1) T)
      (EndpointLift.prepend (prependBranchStar b t ht) T)
      (.aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨b.p, Nat.lt_succ_self _⟩) t where
  edges_eq := by
    simp [EndpointLift.prepend, addBranchLeaves, prependBranchStar, RootedH3Tree.numEdges,
      BranchA.numEdges, BranchA.numL2, BranchA.numL3]
    omega
  embed
    | .center => .center
    | .l1Leaf i => .l1Leaf i
    | .bRoot j => .bRoot j
    | .bLeaf j k => .bLeaf j k
    | .aRoot i => .aRoot i
    | .aL2Leaf ⟨0, h⟩ k =>
        if hk : k.val < b.p then .aL2Leaf ⟨0, h⟩ ⟨k.val, hk⟩
        else .aL2Star ⟨0, h⟩ ⟨0, Nat.zero_lt_succ _⟩
    | .aL2Leaf ⟨i + 1, h⟩ k => .aL2Leaf ⟨i + 1, h⟩ k
    | .aL2Star ⟨0, h⟩ j => .aL2Star ⟨0, h⟩ j.succ
    | .aL2Star ⟨i + 1, h⟩ j => .aL2Star ⟨i + 1, h⟩ j
    | .aL3Leaf ⟨0, h⟩ j k => .aL3Leaf ⟨0, h⟩ j.succ k
    | .aL3Leaf ⟨i + 1, h⟩ j k => .aL3Leaf ⟨i + 1, h⟩ j k
  newLeaf m := .aL3Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ m
  labelMap fo fn
    | .center => fo .center
    | .l1Leaf i => fo (.l1Leaf i)
    | .bRoot j => fo (.bRoot j)
    | .bLeaf j k => fo (.bLeaf j k)
    | .aRoot i => fo (.aRoot i)
    | .aL2Leaf ⟨0, h⟩ k => fo (.aL2Leaf ⟨0, h⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    | .aL2Leaf ⟨i + 1, h⟩ k => fo (.aL2Leaf ⟨i + 1, h⟩ k)
    | .aL2Star ⟨0, h⟩ ⟨0, _⟩ => fo (.aL2Leaf ⟨0, h⟩ ⟨b.p, Nat.lt_succ_self _⟩)
    | .aL2Star ⟨0, h⟩ ⟨j + 1, hj⟩ => fo (.aL2Star ⟨0, h⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
    | .aL2Star ⟨i + 1, h⟩ j => fo (.aL2Star ⟨i + 1, h⟩ j)
    | .aL3Leaf ⟨0, _⟩ ⟨0, _⟩ m => fn m
    | .aL3Leaf ⟨0, h⟩ ⟨j + 1, hj⟩ k => fo (.aL3Leaf ⟨0, h⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ k)
    | .aL3Leaf ⟨i + 1, h⟩ j k => fo (.aL3Leaf ⟨i + 1, h⟩ j k)
  labelMap_embed fo fn v := by
    cases v with
    | aL2Leaf i k =>
        rcases i with ⟨_ | i, hi⟩
        · rcases k with ⟨kv, hk_lt⟩
          by_cases hk : kv < b.p
          · simp [hk]
          · have heq : kv = b.p := by
              simp [EndpointLift.prepend, addBranchLeaves] at hk_lt
              omega
            subst heq
            have hn : ¬(b.p < b.p) := Nat.lt_irrefl _
            simp [hn]
        · rfl
    | aL2Star i _ | aL3Leaf i _ _ => rcases i with ⟨_ | i, _⟩ <;> rfl
    | _ => rfl
  labelMap_new _ _ _ := rfl
  embed_parent v := by
    cases v with
    | aL2Leaf i k =>
        rcases i with ⟨_ | i, hi⟩
        · by_cases hk : k.val < b.p
          · simp [hk, H3Vertex.parent]; rfl
          · simp [hk, H3Vertex.parent]; rfl
        · rfl
    | aL2Star i _ | aL3Leaf i _ _ => rcases i with ⟨_ | i, _⟩ <;> rfl
    | _ => rfl
  newLeaf_parent _ := by
    have hn : ¬(b.p < b.p) := Nat.lt_irrefl _
    simp [hn, H3Vertex.parent]

/-- (6) Attach `t` additional `L_3`-leaves to the head `L_2`-star `.aL2Star 0 0`. -/
def mkBranchWithHeadStar (p s₀ : Nat) (hs₀ : 1 ≤ s₀) (rest : List Nat)
    (hrest : ∀ s ∈ rest, 1 ≤ s) : BranchA where
  p := p
  stars := s₀ :: rest
  stars_ne := by simp
  stars_pos := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | h
    · exact hs₀
    · exact hrest s h

def extAtAL2StarHead (p s₀ : Nat) (hs₀ : 1 ≤ s₀) (rest : List Nat)
    (hrest : ∀ s ∈ rest, 1 ≤ s) (T : RootedH3Tree) (t : Nat) :
    LeafBatchExt
      (EndpointLift.prepend (mkBranchWithHeadStar p s₀ hs₀ rest hrest) T)
      (EndpointLift.prepend (mkBranchWithHeadStar p (s₀ + t) (by omega) rest hrest) T)
      (.aL2Star ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩) t where
  edges_eq := by
    simp [EndpointLift.prepend, mkBranchWithHeadStar, RootedH3Tree.numEdges,
      BranchA.numEdges, BranchA.numL2, BranchA.numL3]
    omega
  embed
    | .center => .center
    | .l1Leaf i => .l1Leaf i
    | .bRoot j => .bRoot j
    | .bLeaf j k => .bLeaf j k
    | .aRoot i => .aRoot i
    | .aL2Leaf ⟨0, h⟩ k => .aL2Leaf ⟨0, h⟩ k
    | .aL2Leaf ⟨i + 1, h⟩ k => .aL2Leaf ⟨i + 1, h⟩ k
    | .aL2Star ⟨0, h⟩ j => .aL2Star ⟨0, h⟩ j
    | .aL2Star ⟨i + 1, h⟩ j => .aL2Star ⟨i + 1, h⟩ j
    | .aL3Leaf ⟨0, h⟩ ⟨0, hj⟩ k => .aL3Leaf ⟨0, h⟩ ⟨0, hj⟩ ⟨k.val, Nat.lt_add_right t k.isLt⟩
    | .aL3Leaf ⟨0, h⟩ ⟨j + 1, hj⟩ k => .aL3Leaf ⟨0, h⟩ ⟨j + 1, hj⟩ k
    | .aL3Leaf ⟨i + 1, h⟩ j k => .aL3Leaf ⟨i + 1, h⟩ j k
  newLeaf m := .aL3Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩
    ⟨s₀ + m.val, by simp [EndpointLift.prepend, mkBranchWithHeadStar]⟩
  labelMap fo fn
    | .center => fo .center
    | .l1Leaf i => fo (.l1Leaf i)
    | .bRoot j => fo (.bRoot j)
    | .bLeaf j k => fo (.bLeaf j k)
    | .aRoot i => fo (.aRoot i)
    | .aL2Leaf ⟨0, h⟩ k => fo (.aL2Leaf ⟨0, h⟩ k)
    | .aL2Leaf ⟨i + 1, h⟩ k => fo (.aL2Leaf ⟨i + 1, h⟩ k)
    | .aL2Star ⟨0, h⟩ j => fo (.aL2Star ⟨0, h⟩ j)
    | .aL2Star ⟨i + 1, h⟩ j => fo (.aL2Star ⟨i + 1, h⟩ j)
    | .aL3Leaf ⟨0, h⟩ ⟨0, hj⟩ k =>
        if hk : k.val < s₀ then fo (.aL3Leaf ⟨0, h⟩ ⟨0, hj⟩ ⟨k.val, hk⟩)
        else fn ⟨k.val - s₀, by have hlt := k.isLt; simp [EndpointLift.prepend, mkBranchWithHeadStar] at hlt; omega⟩
    | .aL3Leaf ⟨0, h⟩ ⟨j + 1, hj⟩ k => fo (.aL3Leaf ⟨0, h⟩ ⟨j + 1, hj⟩ k)
    | .aL3Leaf ⟨i + 1, h⟩ j k => fo (.aL3Leaf ⟨i + 1, h⟩ j k)
  labelMap_embed fo fn v := by
    cases v with
    | aL2Leaf i _ | aL2Star i _ => rcases i with ⟨_ | i, _⟩ <;> rfl
    | aL3Leaf i j k =>
        rcases i with ⟨_ | i, hi⟩
        · rcases j with ⟨_ | j, hj⟩
          · rcases k with ⟨kv, hk⟩
            simp [EndpointLift.prepend, mkBranchWithHeadStar] at hk
            simp [hk]
          · rfl
        · rfl
    | _ => rfl
  labelMap_new fo fn m := by
    have hn : ¬(s₀ + m.val < s₀) := by omega
    simp [hn]
  embed_parent v := by
    cases v with
    | aL2Leaf i _ | aL2Star i _ => rcases i with ⟨_ | i, _⟩ <;> rfl
    | aL3Leaf i j _ =>
        rcases i with ⟨_ | i, _⟩
        · rcases j with ⟨_ | j, _⟩ <;> rfl
        · rfl
    | _ => rfl
  newLeaf_parent _ := rfl

/-- (7) Attach `t ≥ 1` leaves to `.bLeaf 0 0` of a shallow star `B₀` of size `p + 1`,
    promoting that shallow star into a height-3 caterpillar branch `(p, [t])`. -/
def mkCaterpillarBranch (p t : Nat) (ht : 1 ≤ t) : BranchA where
  p := p
  stars := [t]
  stars_ne := by simp
  stars_pos := fun x hx => by simp at hx; omega

def extAtBLeaf (p : Nat) (T : RootedH3Tree) (t : Nat) (ht : 1 ≤ t) :
    LeafBatchExt (T.wrapStarB (p + 1) (by omega) 0)
      (EndpointLift.prepend (mkCaterpillarBranch p t ht) T)
      (.bLeaf ⟨0, by simp [RootedH3Tree.wrapStarB]⟩ ⟨0, by simp [RootedH3Tree.wrapStarB]⟩) t where
  edges_eq := by
    rw [T.wrapStarB_numEdges (p + 1) (by omega) 0]
    simp [mkCaterpillarBranch, EndpointLift.prepend, RootedH3Tree.numEdges,
      BranchA.numEdges, BranchA.numL2, BranchA.numL3]
    omega
  embed
    | .center => .center
    | .l1Leaf i => .l1Leaf i
    | .bRoot ⟨0, _⟩ => .aRoot ⟨0, Nat.zero_lt_succ _⟩
    | .bRoot ⟨j + 1, hj⟩ => .bRoot ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    | .bLeaf ⟨0, _⟩ ⟨0, _⟩ => .aL2Star ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩
    | .bLeaf ⟨0, _⟩ ⟨k + 1, hk⟩ => .aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨k, by
        simp [RootedH3Tree.wrapStarB, mkCaterpillarBranch, EndpointLift.prepend] at hk ⊢; omega⟩
    | .bLeaf ⟨j + 1, hj⟩ k => .bLeaf ⟨j, Nat.lt_of_succ_lt_succ hj⟩ k
    | .aRoot i => .aRoot i.succ
    | .aL2Leaf i k => .aL2Leaf i.succ k
    | .aL2Star i j => .aL2Star i.succ j
    | .aL3Leaf i j k => .aL3Leaf i.succ j k
  newLeaf m := .aL3Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ m
  labelMap fo fn
    | .center => fo .center
    | .l1Leaf i =>
        fo (.l1Leaf ⟨i.val, by
          have hlt := i.isLt; simp [EndpointLift.prepend, RootedH3Tree.wrapStarB] at hlt ⊢; omega⟩)
    | .bRoot j => fo (.bRoot j.succ)
    | .bLeaf j k => fo (.bLeaf j.succ k)
    | .aRoot ⟨0, _⟩ => fo (.bRoot ⟨0, by simp [RootedH3Tree.wrapStarB]⟩)
    | .aRoot ⟨i + 1, hi⟩ => fo (.aRoot ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
    | .aL2Leaf ⟨0, _⟩ k =>
        fo (.bLeaf ⟨0, by simp [RootedH3Tree.wrapStarB]⟩
          ⟨k.val + 1, by
            have hlt := k.isLt; simp [mkCaterpillarBranch, EndpointLift.prepend, RootedH3Tree.wrapStarB] at hlt ⊢; omega⟩)
    | .aL2Leaf ⟨i + 1, hi⟩ k => fo (.aL2Leaf ⟨i, Nat.lt_of_succ_lt_succ hi⟩ k)
    | .aL2Star ⟨0, _⟩ ⟨0, _⟩ =>
        fo (.bLeaf ⟨0, by simp [RootedH3Tree.wrapStarB]⟩ ⟨0, by simp [RootedH3Tree.wrapStarB]⟩)
    | .aL2Star ⟨0, _⟩ ⟨j + 1, hj⟩ => False.elim (by simp [mkCaterpillarBranch, EndpointLift.prepend] at hj)
    | .aL2Star ⟨i + 1, hi⟩ j => fo (.aL2Star ⟨i, Nat.lt_of_succ_lt_succ hi⟩ j)
    | .aL3Leaf ⟨0, _⟩ ⟨0, _⟩ m => fn m
    | .aL3Leaf ⟨0, _⟩ ⟨j + 1, hj⟩ _ => False.elim (by simp [mkCaterpillarBranch, EndpointLift.prepend] at hj)
    | .aL3Leaf ⟨i + 1, hi⟩ j k => fo (.aL3Leaf ⟨i, Nat.lt_of_succ_lt_succ hi⟩ j k)
  labelMap_embed fo fn v := by
    cases v with
    | l1Leaf i => rcases i with ⟨iv, hi⟩; dsimp
    | bRoot j => rcases j with ⟨_ | j, _⟩ <;> rfl
    | bLeaf j k =>
        rcases j with ⟨_ | j, _⟩
        · rcases k with ⟨_ | k, _⟩ <;> rfl
        · rfl
    | _ => rfl
  labelMap_new _ _ _ := rfl
  embed_parent v := by
    cases v with
    | bRoot j => rcases j with ⟨_ | j, _⟩ <;> rfl
    | bLeaf j k =>
        rcases j with ⟨_ | j, _⟩
        · rcases k with ⟨_ | k, _⟩ <;> rfl
        · rfl
    | _ => rfl
  newLeaf_parent _ := rfl

/-! ## 4. Endpoint Star-Lift Promotion & Endpoint α-Wrapping (`0` or `numEdges`) -/

/-- Endpoint α-wrapping of a caterpillar height-3 branch `(ℓ, [s])` + `r` center leaves onto
    ANY core `T'` where `.center` is labeled either `0` or `T'.numEdges`. -/
theorem alphaWrap_caterpillar_at_endpoint (T' : RootedH3Tree) (ℓ s r : Nat) (hs : 1 ≤ s)
    {f' : H3Vertex T' → Fin (T'.numEdges + 1)}
    (hf' : IsGraceful T'.numEdges T'.toGraph f')
    (hc : (f' .center).val = 0 ∨ (f' .center).val = T'.numEdges) :
    let A₀ : BranchA := { p := ℓ, stars := [s], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (T'.wrapBranchA A₀ r).numEdges (T'.wrapBranchA A₀ r).toGraph := by
  have hzc : HasZeroCenteredGraceful T'.numEdges T'.toGraph .center := by
    rcases hc with hz | hm
    · exact ⟨f', hf', hz⟩
    · refine ⟨complementLabel T'.numEdges f', isGraceful_complement hf', ?_⟩
      simp [complementLabel, hm]
  exact lemma3_alpha_wrap_caterpillar T' ℓ s r hs hzc

/-- Endpoint α-wrapping of a shallow height-2 star `t ≥ 1` + `r` center leaves onto
    ANY core `T'` where `.center` is labeled either `0` or `T'.numEdges`. -/
theorem alphaWrap_starB_at_endpoint (T' : RootedH3Tree) (t : Nat) (ht : 1 ≤ t) (r : Nat)
    {f' : H3Vertex T' → Fin (T'.numEdges + 1)}
    (hf' : IsGraceful T'.numEdges T'.toGraph f')
    (hc : (f' .center).val = 0 ∨ (f' .center).val = T'.numEdges) :
    HasGracefulLabeling (T'.wrapStarB t ht r).numEdges (T'.wrapStarB t ht r).toGraph := by
  have hzc : HasZeroCenteredGraceful T'.numEdges T'.toGraph .center := by
    rcases hc with hz | hm
    · exact ⟨f', hf', hz⟩
    · refine ⟨complementLabel T'.numEdges f', isGraceful_complement hf', ?_⟩
      simp [complementLabel, hm]
  exact lemma3_alpha_wrap_starB T' t r ht hzc

/-- Endpoint star-lift (`_lift(p, s+1)`) onto a shallow star `.bRoot 0` labeled `0` or `numEdges`,
    promoting `.bRoot 0` (of size `b₀`) into a height-3 branch `(b₀ + p, [s + 1])`. -/
theorem lift_star_bRoot_end (b₀ : Nat) (hb₀ : 1 ≤ b₀)
    (T : RootedH3Tree) (p s : Nat)
    {f₀ : H3Vertex (T.wrapStarB b₀ hb₀ 0) → Fin ((T.wrapStarB b₀ hb₀ 0).numEdges + 1)}
    (hf₀ : IsGraceful (T.wrapStarB b₀ hb₀ 0).numEdges (T.wrapStarB b₀ hb₀ 0).toGraph f₀)
    (hb : (f₀ (.bRoot ⟨0, by simp [RootedH3Tree.wrapStarB]⟩)).val = 0 ∨
          (f₀ (.bRoot ⟨0, by simp [RootedH3Tree.wrapStarB]⟩)).val = (T.wrapStarB b₀ hb₀ 0).numEdges) :
    let A_new : BranchA := { p := b₀ + p, stars := [s + 1], stars_ne := by simp,
                             stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (EndpointLift.prepend A_new T).numEdges
      (EndpointLift.prepend A_new T).toGraph := by
  -- Step 1: attach `p + 1` leaves to `.bRoot 0` at `m₀` (via complement if at `0`) so the new leaf
  -- at label `0` becomes the star center, then attach `s + 1` leaves at `0`!
  let T_sm := T.wrapStarB b₀ hb₀ 0
  let bRoot0 : H3Vertex T_sm := .bRoot ⟨0, by simp [T_sm, RootedH3Tree.wrapStarB]⟩
  obtain ⟨f_max, hf_max, hb_max⟩ :
      ∃ f_m : H3Vertex T_sm → Fin (T_sm.numEdges + 1),
        IsGraceful T_sm.numEdges T_sm.toGraph f_m ∧ (f_m bRoot0).val = T_sm.numEdges := by
    rcases hb with hz | hm
    · refine ⟨complementLabel T_sm.numEdges f₀, isGraceful_complement hf₀, ?_⟩
      dsimp [complementLabel]; rw [hz]; omega
    · exact ⟨f₀, hf₀, hm⟩
  -- Step 1a: attach `p + 1` leaves to `bRoot0` via `extAtBRootHead` at bottom cut `(0, m₀ + 1)`
  let E1 := extAtBRootHead b₀ hb₀ T (p + 1)
  obtain ⟨f₁, hf₁, _, hnew₁⟩ :=
    E1.kCut_graceful hf_max (isKCut_bot T_sm f_max)
      (Or.inr ⟨Nat.zero_le _, by change (f_max bRoot0).val = _; rw [hb_max]; omega⟩)
  -- In `T_mid := T.wrapStarB (b₀ + (p + 1)) _ 0`, leaf `E1.newLeaf ⟨0, _⟩` has label `0`!
  -- Now build `A_new` directly via `IntervalCover.graceful` using `f₁` on `T_mid`:
  let A_new : BranchA := { p := b₀ + p, stars := [s + 1], stars_ne := by simp,
                           stars_pos := fun x hx => by simp at hx; omega }
  let T_big := EndpointLift.prepend A_new T
  let T_mid := T.wrapStarB (b₀ + (p + 1)) (by omega) 0
  have hmid_last_lt : b₀ + p < b₀ + (p + 1) := by omega
  let w_in_mid : H3Vertex T_mid := E1.newLeaf ⟨0, Nat.zero_lt_succ p⟩
  have hw_zero : (f₁ w_in_mid).val = 0 := by rw [hnew₁]; simp
  -- Map every old vertex of `T_mid` into `T_big`, sending `w_in_mid` (`.bLeaf 0 ⟨b₀, _⟩`) to `.aL2Star 0 0`!
  let E2 : LeafBatchExt T_mid T_big (.bLeaf ⟨0, by simp [T_mid, RootedH3Tree.wrapStarB]⟩ ⟨b₀, by simp [T_mid, RootedH3Tree.wrapStarB]⟩) (s + 1) := {
    edges_eq := by
      dsimp [T_mid]
      rw [T.wrapStarB_numEdges (b₀ + (p + 1)) (by omega) 0]
      simp [T_big, A_new, EndpointLift.prepend, RootedH3Tree.numEdges,
        BranchA.numEdges, BranchA.numL2, BranchA.numL3]
      omega
    embed := fun
      | .center => .center
      | .l1Leaf i => .l1Leaf i
      | .bRoot ⟨0, _⟩ => .aRoot ⟨0, Nat.zero_lt_succ _⟩
      | .bRoot ⟨j + 1, hj⟩ => .bRoot ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      | .bLeaf ⟨0, _⟩ k =>
          if hk : k.val < b₀ then
            .aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨k.val, by simp [T_big, A_new, EndpointLift.prepend]; omega⟩
          else if hk0 : k.val = b₀ then
            .aL2Star ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩
          else
            .aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨k.val - 1, by
              have hlt := k.isLt; simp [T_mid, RootedH3Tree.wrapStarB, T_big, A_new, EndpointLift.prepend] at hlt ⊢; omega⟩
      | .bLeaf ⟨j + 1, hj⟩ k => .bLeaf ⟨j, Nat.lt_of_succ_lt_succ hj⟩ k
      | .aRoot i => .aRoot i.succ
      | .aL2Leaf i k => .aL2Leaf i.succ k
      | .aL2Star i j => .aL2Star i.succ j
      | .aL3Leaf i j k => .aL3Leaf i.succ j k
    newLeaf := fun m => .aL3Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ m
    labelMap := fun fo fn => fun
      | .center => fo .center
      | .l1Leaf i =>
          fo (.l1Leaf ⟨i.val, by
            have hlt := i.isLt; simp [T_big, EndpointLift.prepend, T_mid, RootedH3Tree.wrapStarB] at hlt ⊢; omega⟩)
      | .bRoot j => fo (.bRoot j.succ)
      | .bLeaf j k => fo (.bLeaf j.succ k)
      | .aRoot ⟨0, _⟩ => fo (.bRoot ⟨0, by simp [T_mid, RootedH3Tree.wrapStarB]⟩)
      | .aRoot ⟨i + 1, hi⟩ => fo (.aRoot ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
      | .aL2Leaf ⟨0, _⟩ k =>
          if hk : k.val < b₀ then
            fo (.bLeaf ⟨0, by simp [T_mid, RootedH3Tree.wrapStarB]⟩
              ⟨k.val, by simp [T_mid, RootedH3Tree.wrapStarB]; omega⟩)
          else
            fo (.bLeaf ⟨0, by simp [T_mid, RootedH3Tree.wrapStarB]⟩
              ⟨k.val + 1, by
                have hlt := k.isLt; simp [T_big, A_new, EndpointLift.prepend, T_mid, RootedH3Tree.wrapStarB] at hlt ⊢; omega⟩)
      | .aL2Leaf ⟨i + 1, hi⟩ k => fo (.aL2Leaf ⟨i, Nat.lt_of_succ_lt_succ hi⟩ k)
      | .aL2Star ⟨0, _⟩ ⟨0, _⟩ =>
          fo (.bLeaf ⟨0, by simp [T_mid, RootedH3Tree.wrapStarB]⟩
            ⟨b₀, by simp [T_mid, RootedH3Tree.wrapStarB]⟩)
      | .aL2Star ⟨0, _⟩ ⟨j + 1, hj⟩ => False.elim (by simp [T_big, A_new, EndpointLift.prepend] at hj)
      | .aL2Star ⟨i + 1, hi⟩ j => fo (.aL2Star ⟨i, Nat.lt_of_succ_lt_succ hi⟩ j)
      | .aL3Leaf ⟨0, _⟩ ⟨0, _⟩ m => fn m
      | .aL3Leaf ⟨0, _⟩ ⟨j + 1, hj⟩ _ => False.elim (by simp [T_big, A_new, EndpointLift.prepend] at hj)
      | .aL3Leaf ⟨i + 1, hi⟩ j k => fo (.aL3Leaf ⟨i, Nat.lt_of_succ_lt_succ hi⟩ j k)
    labelMap_embed := fun fo fn v => by
      cases v with
      | l1Leaf i => rcases i with ⟨iv, hi⟩; dsimp
      | bRoot j => rcases j with ⟨_ | j, hj⟩ <;> rfl
      | bLeaf j k =>
          rcases j with ⟨_ | j, hj⟩
          · rcases k with ⟨kv, hk_lt⟩
            by_cases hk : kv < b₀
            · simp [hk]
            · by_cases hk0 : kv = b₀
              · subst hk0
                simp
              · have hnot2 : ¬(kv - 1 < b₀) := by omega
                simp [hk, hk0, hnot2]
                have hkv : kv - 1 + 1 = kv := by omega
                congr
          · rfl
      | _ => rfl
    labelMap_new := fun _ _ _ => rfl
    embed_parent := fun v => by
      cases v with
      | bRoot j => rcases j with ⟨_ | j, _⟩ <;> rfl
      | bLeaf j k =>
          rcases j with ⟨_ | j, _⟩
          · by_cases hk : k.val < b₀
            · simp [hk, H3Vertex.parent]
            · by_cases hk0 : k.val = b₀ <;> simp [hk, hk0, H3Vertex.parent]
          · rfl
      | _ => rfl
    newLeaf_parent := fun _ => by
      have hn : ¬(b₀ < b₀) := Nat.lt_irrefl _
      simp [hn, H3Vertex.parent]
  }
  exact E2.endpoint_graceful hf₁ (Or.inl hw_zero)

/-- Endpoint star-lift (`_lift(p, s+1)`) onto a center leaf `.l1Leaf` labeled `0` or `numEdges`,
    promoting that center leaf directly into a height-3 branch `(p, [s + 1])`. -/
theorem lift_star_l1Leaf_end (T : RootedH3Tree) (p s : Nat)
    {f₀ : H3Vertex (addCenterLeaves T 1) → Fin ((addCenterLeaves T 1).numEdges + 1)}
    (hf₀ : IsGraceful (addCenterLeaves T 1).numEdges (addCenterLeaves T 1).toGraph f₀)
    (hl : (f₀ (.l1Leaf ⟨T.centerLeaves, Nat.lt_succ_self _⟩)).val = 0 ∨
          (f₀ (.l1Leaf ⟨T.centerLeaves, Nat.lt_succ_self _⟩)).val = (addCenterLeaves T 1).numEdges) :
    let A_new : BranchA := { p := p, stars := [s + 1], stars_ne := by simp,
                             stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (EndpointLift.prepend A_new T).numEdges
      (EndpointLift.prepend A_new T).toGraph := by
  let T_sm := addCenterLeaves T 1
  let l1Last : H3Vertex T_sm := .l1Leaf ⟨T.centerLeaves, Nat.lt_succ_self _⟩
  obtain ⟨f_max, hf_max, hl_max⟩ :
      ∃ f_m : H3Vertex T_sm → Fin (T_sm.numEdges + 1),
        IsGraceful T_sm.numEdges T_sm.toGraph f_m ∧ (f_m l1Last).val = T_sm.numEdges := by
    rcases hl with hz | hm
    · refine ⟨complementLabel T_sm.numEdges f₀, isGraceful_complement hf₀, ?_⟩
      dsimp [complementLabel]; rw [hz]; omega
    · exact ⟨f₀, hf₀, hm⟩
  -- Step 1: attach `p + 1 ≥ 1` leaves to `l1Last` at `m₀`, promoting it to `T_mid := T.wrapStarB (p + 1) _ 0`
  -- with its first leaf `newLeaf ⟨0, _⟩` labeled `0`!
  let E1 := extAtL1Leaf T (p + 1) (by omega)
  obtain ⟨f₁, hf₁, _, hnew₁⟩ :=
    E1.kCut_graceful hf_max (isKCut_bot T_sm f_max)
      (Or.inr ⟨Nat.zero_le _, by change (f_max l1Last).val = _; rw [hl_max]; omega⟩)
  have hw_zero : (f₁ (.bLeaf ⟨0, by simp [promoteL1LeafTree, RootedH3Tree.wrapStarB]⟩
      ⟨0, by simp [promoteL1LeafTree, RootedH3Tree.wrapStarB]⟩)).val = 0 :=
    hnew₁ ⟨0, Nat.zero_lt_succ p⟩
  exact (extAtBLeaf p T (s + 1) (by omega)).endpoint_graceful hf₁ (Or.inl hw_zero)

/-! ## 5. Two-Anchor Composition Theorems (`k`-Cut + Endpoint Batch / Lift / α-Wrap) -/

/-- **Two-Anchor Composition 1 (`k`-cut batch `t₁` + endpoint batch `t₂`)**:
    Applying an interior `k`-cut batch insertion (`1 ≤ g ≤ m₀`) on `E₁` preserves any `0`- or
    `m₀`-labeled anchor `u₂`, allowing immediate composition with any endpoint `LeafBatchExt` `E₂`. -/
theorem kCut_then_endpoint_graceful
    {T₀ T₁ T₂ : RootedH3Tree} {u₁ u₂ : H3Vertex T₀} {t₁ t₂ : Nat}
    (E₁ : LeafBatchExt T₀ T₁ u₁ t₁)
    (E₂ : LeafBatchExt T₁ T₂ (E₁.embed u₂) t₂)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg_pos : 1 ≤ g) (hg_le : g ≤ T₀.numEdges)
    (hcut : IsKCut T₀ f₀ g k)
    (hanc₁ : (f₀ u₁).val + k = g ∨ (g ≤ (f₀ u₁).val ∧ (f₀ u₁).val = g + k - 1))
    (hend₂ : (f₀ u₂).val = 0 ∨ (f₀ u₂).val = T₀.numEdges) :
    HasGracefulLabeling T₂.numEdges T₂.toGraph := by
  obtain ⟨f₁, hf₁, h0, hm⟩ := E₁.kCut_preserves_ends hf₀ hg_pos hg_le hcut hanc₁
  have hend₂' : (f₁ (E₁.embed u₂)).val = 0 ∨ (f₁ (E₁.embed u₂)).val = T₁.numEdges := by
    rcases hend₂ with hz | hmax
    · exact Or.inl (h0 u₂ hz)
    · exact Or.inr (hm u₂ hmax)
  exact E₂.endpoint_graceful hf₁ hend₂'

/-- **Two-Anchor Composition 2 (`k`-cut batch `t₁` + `EndpointLift.attach_star_at_endpoint`)**:
    Interior `k`-cut batch insertion followed by attaching `p` `L_2`-leaves and one `(s + 1)`-star
    at an extremally labeled head branch `.aRoot 0`. -/
theorem kCut_then_endpointLift_graceful
    {T₀ : RootedH3Tree} {b : BranchA} {T_rest : RootedH3Tree}
    {u₁ u_hub : H3Vertex T₀} {t₁ p s : Nat}
    (E₁ : LeafBatchExt T₀ (EndpointLift.prepend b T_rest) u₁ t₁)
    (hemb_hub : E₁.embed u_hub = EndpointLift.hub b T_rest)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg_pos : 1 ≤ g) (hg_le : g ≤ T₀.numEdges)
    (hcut : IsKCut T₀ f₀ g k)
    (hanc₁ : (f₀ u₁).val + k = g ∨ (g ≤ (f₀ u₁).val ∧ (f₀ u₁).val = g + k - 1))
    (hhub : (f₀ u_hub).val = 0 ∨ (f₀ u_hub).val = T₀.numEdges) :
    HasGracefulLabeling (EndpointLift.big b T_rest p s).numEdges
      (EndpointLift.big b T_rest p s).toGraph := by
  obtain ⟨f₁, hf₁, h0, hm⟩ := E₁.kCut_preserves_ends hf₀ hg_pos hg_le hcut hanc₁
  have hhub' : (f₁ (EndpointLift.hub b T_rest)).val = 0 ∨
      (f₁ (EndpointLift.hub b T_rest)).val = (EndpointLift.small b T_rest).numEdges := by
    rw [← hemb_hub]
    rcases hhub with hz | hmax
    · exact Or.inl (h0 u_hub hz)
    · exact Or.inr (hm u_hub hmax)
  exact EndpointLift.attach_star_at_endpoint b T_rest p s f₁ hf₁ hhub'

/-- **Two-Anchor Composition 2b (`k`-cut batch `t₁` + `lift_star_bRoot_end`)**:
    Interior `k`-cut batch insertion followed by attaching `p` `L_2`-leaves and one `(s + 1)`-star
    at an extremally labeled head shallow star `.bRoot 0`. -/
theorem kCut_then_liftBRoot_graceful
    {T₀ T_rest : RootedH3Tree} {b₀ : Nat} (hb₀ : 1 ≤ b₀)
    {u₁ u_b : H3Vertex T₀} {t₁ p s : Nat}
    (E₁ : LeafBatchExt T₀ (T_rest.wrapStarB b₀ hb₀ 0) u₁ t₁)
    (hemb_b : E₁.embed u_b = .bRoot ⟨0, by simp [RootedH3Tree.wrapStarB]⟩)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg_pos : 1 ≤ g) (hg_le : g ≤ T₀.numEdges)
    (hcut : IsKCut T₀ f₀ g k)
    (hanc₁ : (f₀ u₁).val + k = g ∨ (g ≤ (f₀ u₁).val ∧ (f₀ u₁).val = g + k - 1))
    (hb : (f₀ u_b).val = 0 ∨ (f₀ u_b).val = T₀.numEdges) :
    let A_new : BranchA := { p := b₀ + p, stars := [s + 1], stars_ne := by simp,
                             stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (EndpointLift.prepend A_new T_rest).numEdges
      (EndpointLift.prepend A_new T_rest).toGraph := by
  obtain ⟨f₁, hf₁, h0, hm⟩ := E₁.kCut_preserves_ends hf₀ hg_pos hg_le hcut hanc₁
  have hb' : (f₁ (.bRoot ⟨0, by simp [RootedH3Tree.wrapStarB]⟩)).val = 0 ∨
      (f₁ (.bRoot ⟨0, by simp [RootedH3Tree.wrapStarB]⟩)).val =
        (T_rest.wrapStarB b₀ hb₀ 0).numEdges := by
    rw [← hemb_b]
    rcases hb with hz | hmax
    · exact Or.inl (h0 u_b hz)
    · exact Or.inr (hm u_b hmax)
  exact lift_star_bRoot_end b₀ hb₀ T_rest p s hf₁ hb'

/-- **Two-Anchor Composition 2c (`k`-cut batch `t₁` + `lift_star_l1Leaf_end`)**:
    Interior `k`-cut batch insertion followed by attaching `p` `L_2`-leaves and one `(s + 1)`-star
    at an extremally labeled center leaf `.l1Leaf`. -/
theorem kCut_then_liftL1Leaf_graceful
    {T₀ T_rest : RootedH3Tree}
    {u₁ u_l : H3Vertex T₀} {t₁ p s : Nat}
    (E₁ : LeafBatchExt T₀ (addCenterLeaves T_rest 1) u₁ t₁)
    (hemb_l : E₁.embed u_l = .l1Leaf ⟨T_rest.centerLeaves, Nat.lt_succ_self _⟩)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg_pos : 1 ≤ g) (hg_le : g ≤ T₀.numEdges)
    (hcut : IsKCut T₀ f₀ g k)
    (hanc₁ : (f₀ u₁).val + k = g ∨ (g ≤ (f₀ u₁).val ∧ (f₀ u₁).val = g + k - 1))
    (hl : (f₀ u_l).val = 0 ∨ (f₀ u_l).val = T₀.numEdges) :
    let A_new : BranchA := { p := p, stars := [s + 1], stars_ne := by simp,
                             stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (EndpointLift.prepend A_new T_rest).numEdges
      (EndpointLift.prepend A_new T_rest).toGraph := by
  obtain ⟨f₁, hf₁, h0, hm⟩ := E₁.kCut_preserves_ends hf₀ hg_pos hg_le hcut hanc₁
  have hl' : (f₁ (.l1Leaf ⟨T_rest.centerLeaves, Nat.lt_succ_self _⟩)).val = 0 ∨
      (f₁ (.l1Leaf ⟨T_rest.centerLeaves, Nat.lt_succ_self _⟩)).val =
        (addCenterLeaves T_rest 1).numEdges := by
    rw [← hemb_l]
    rcases hl with hz | hmax
    · exact Or.inl (h0 u_l hz)
    · exact Or.inr (hm u_l hmax)
  exact lift_star_l1Leaf_end T_rest p s hf₁ hl'

/-- **Two-Anchor Composition 3 (`k`-cut batch `t₁` + endpoint α-wrapping of a caterpillar branch)**:
    Interior `k`-cut batch insertion on a `0`- or `m₀`-centered tree followed by wrapping a
    caterpillar branch `(ℓ, [s])` and `r` center leaves onto `.center`. -/
theorem kCut_then_alphaWrap_caterpillar
    {T₀ T₁ : RootedH3Tree} {u₁ : H3Vertex T₀} {t₁ : Nat}
    (E₁ : LeafBatchExt T₀ T₁ u₁ t₁)
    (hemb_c : E₁.embed .center = .center)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg_pos : 1 ≤ g) (hg_le : g ≤ T₀.numEdges)
    (hcut : IsKCut T₀ f₀ g k)
    (hanc₁ : (f₀ u₁).val + k = g ∨ (g ≤ (f₀ u₁).val ∧ (f₀ u₁).val = g + k - 1))
    (hc₀ : (f₀ .center).val = 0 ∨ (f₀ .center).val = T₀.numEdges)
    (ℓ s r : Nat) (hs : 1 ≤ s) :
    let A₀ : BranchA := { p := ℓ, stars := [s], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (T₁.wrapBranchA A₀ r).numEdges (T₁.wrapBranchA A₀ r).toGraph := by
  obtain ⟨f₁, hf₁, h0, hm⟩ := E₁.kCut_preserves_ends hf₀ hg_pos hg_le hcut hanc₁
  have hc₁ : (f₁ .center).val = 0 ∨ (f₁ .center).val = T₁.numEdges := by
    rw [← hemb_c]
    rcases hc₀ with hz | hmax
    · exact Or.inl (h0 .center hz)
    · exact Or.inr (hm .center hmax)
  exact alphaWrap_caterpillar_at_endpoint T₁ ℓ s r hs hf₁ hc₁

/-- **Two-Anchor Composition 4 (`k`-cut batch `t₁` + endpoint α-wrapping of a shallow star)**:
    Interior `k`-cut batch insertion on a `0`- or `m₀`-centered tree followed by wrapping a
    shallow star `b_sz ≥ 1` and `r` center leaves onto `.center`. -/
theorem kCut_then_alphaWrap_starB
    {T₀ T₁ : RootedH3Tree} {u₁ : H3Vertex T₀} {t₁ : Nat}
    (E₁ : LeafBatchExt T₀ T₁ u₁ t₁)
    (hemb_c : E₁.embed .center = .center)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    {g k : Nat} (hg_pos : 1 ≤ g) (hg_le : g ≤ T₀.numEdges)
    (hcut : IsKCut T₀ f₀ g k)
    (hanc₁ : (f₀ u₁).val + k = g ∨ (g ≤ (f₀ u₁).val ∧ (f₀ u₁).val = g + k - 1))
    (hc₀ : (f₀ .center).val = 0 ∨ (f₀ .center).val = T₀.numEdges)
    (b_sz : Nat) (hb : 1 ≤ b_sz) (r : Nat) :
    HasGracefulLabeling (T₁.wrapStarB b_sz hb r).numEdges (T₁.wrapStarB b_sz hb r).toGraph := by
  obtain ⟨f₁, hf₁, h0, hm⟩ := E₁.kCut_preserves_ends hf₀ hg_pos hg_le hcut hanc₁
  have hc₁ : (f₁ .center).val = 0 ∨ (f₁ .center).val = T₁.numEdges := by
    rw [← hemb_c]
    rcases hc₀ with hz | hmax
    · exact Or.inl (h0 .center hz)
    · exact Or.inr (hm .center hmax)
  exact alphaWrap_starB_at_endpoint T₁ b_sz hb r hf₁ hc₁

/-- Explicit `Fin`-valued labeling produced by attaching `t` leaves to a `0`-labeled vertex. -/
noncomputable def LeafBatchExt.attachAtZero
    {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀) :
    H3Vertex T₁ → Fin (T₁.numEdges + 1) :=
  mkGracefulFin (E.kCutRaw f₀ (T₀.numEdges + 1)) (E.kCut_vertex_hits hf₀.1.2 (Nat.le_refl _))

theorem LeafBatchExt.graceful_atZero
    {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    (hz : (f₀ anchor).val = 0) :
    IsGraceful T₁.numEdges T₁.toGraph (E.attachAtZero hf₀) :=
  isGraceful_of_hits (E.kCut_vertex_hits hf₀.1.2 (Nat.le_refl _))
    (E.kCut_weight_hits hf₀ (isKCut_top T₀ f₀) (Or.inl (by omega)))

/-- Explicit `Fin`-valued labeling produced by attaching `t` leaves to a `numEdges`-labeled vertex. -/
noncomputable def LeafBatchExt.attachAtMax
    {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀) :
    H3Vertex T₁ → Fin (T₁.numEdges + 1) :=
  mkGracefulFin (E.kCutRaw f₀ 0) (E.kCut_vertex_hits hf₀.1.2 (Nat.zero_le _))

theorem LeafBatchExt.graceful_atMax
    {T₀ T₁ : RootedH3Tree} {anchor : H3Vertex T₀} {t : Nat}
    (E : LeafBatchExt T₀ T₁ anchor t)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    (hm : (f₀ anchor).val = T₀.numEdges) :
    IsGraceful T₁.numEdges T₁.toGraph (E.attachAtMax hf₀) :=
  isGraceful_of_hits (E.kCut_vertex_hits hf₀.1.2 (Nat.zero_le _))
    (E.kCut_weight_hits hf₀ (isKCut_bot T₀ f₀) (Or.inr ⟨Nat.zero_le _, by omega⟩))

/-- **Two-Anchor Composition 5a (endpoint batch `t₁` at `0`, followed by `k`-cut batch `t₂`)**. -/
theorem atZero_then_kCut_graceful
    {T₀ T₁ T₂ : RootedH3Tree} {u₁ : H3Vertex T₀} {u₂ : H3Vertex T₁} {t₁ t₂ : Nat}
    (E₁ : LeafBatchExt T₀ T₁ u₁ t₁)
    (E₂ : LeafBatchExt T₁ T₂ u₂ t₂)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    (hz₁ : (f₀ u₁).val = 0)
    {g₂ k₂ : Nat}
    (hcut₂ : IsKCut T₁ (E₁.attachAtZero hf₀) g₂ k₂)
    (hanc₂ : ((E₁.attachAtZero hf₀) u₂).val + k₂ = g₂ ∨
             (g₂ ≤ ((E₁.attachAtZero hf₀) u₂).val ∧ ((E₁.attachAtZero hf₀) u₂).val = g₂ + k₂ - 1)) :
    HasGracefulLabeling T₂.numEdges T₂.toGraph := by
  obtain ⟨f₂, hf₂, _, _⟩ := E₂.kCut_graceful (E₁.graceful_atZero hf₀ hz₁) hcut₂ hanc₂
  exact ⟨f₂, hf₂⟩

/-- **Two-Anchor Composition 5b (endpoint batch `t₁` at `numEdges`, followed by `k`-cut batch `t₂`)**. -/
theorem atMax_then_kCut_graceful
    {T₀ T₁ T₂ : RootedH3Tree} {u₁ : H3Vertex T₀} {u₂ : H3Vertex T₁} {t₁ t₂ : Nat}
    (E₁ : LeafBatchExt T₀ T₁ u₁ t₁)
    (E₂ : LeafBatchExt T₁ T₂ u₂ t₂)
    {f₀ : H3Vertex T₀ → Fin (T₀.numEdges + 1)}
    (hf₀ : IsGraceful T₀.numEdges T₀.toGraph f₀)
    (hm₁ : (f₀ u₁).val = T₀.numEdges)
    {g₂ k₂ : Nat}
    (hcut₂ : IsKCut T₁ (E₁.attachAtMax hf₀) g₂ k₂)
    (hanc₂ : ((E₁.attachAtMax hf₀) u₂).val + k₂ = g₂ ∨
             (g₂ ≤ ((E₁.attachAtMax hf₀) u₂).val ∧ ((E₁.attachAtMax hf₀) u₂).val = g₂ + k₂ - 1)) :
    HasGracefulLabeling T₂.numEdges T₂.toGraph := by
  obtain ⟨f₂, hf₂, _, _⟩ := E₂.kCut_graceful (E₁.graceful_atMax hf₀ hm₁) hcut₂ hanc₂
  exact ⟨f₂, hf₂⟩

end KCutClosure
end GracefulDiam6
