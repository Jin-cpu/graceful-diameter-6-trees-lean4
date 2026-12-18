import GracefulDiam6.ShiftReflect

/-!
# Alpha-Inversion Center-Gluing (`AlphaGlue`)

Zero-sorry, zero-Mathlib Lean 4.36.0 formalization of Track 6 (`AlphaGlue`):
1. **Rosa Alpha-Inversion & Threshold Alpha-Labelings** (`IsThresholdAlpha`,
   `IsZeroAlpha`, `rosaInvert_isThresholdAlpha`, `rosaInvert_isZeroAlpha`):
   exact involution between `0`-centered α-labelings (`f(c) = 0`) and threshold
   α-labelings (`g(c) = λ`) on `RootedH3Tree`.
2. **Center-Gluing** (`glueAtCenter`, `alphaGlue_center_graceful`):
   gluing any threshold α-labeled cap `T₁` (`g₁(c) = λ`) onto any `0`-centered
   graceful core `T₀` (`f₀(c) = 0`) plus arbitrary `r ≥ 0` direct center leaves
   produces a graceful labeling of `T₁ ∪_c T₀ + r` leaves with center label `λ`.
   (A dual high-side formulation appears in `proofs/alpha_rows.md` §4.)
3. **Max-Hub `L₂`-Leaf Inflation** (`inflateBranch`, `inflateLabel`,
   `inflateHead_isThresholdAlpha`): if the head `L₁` hub of a threshold
   α-labeled cap carries the maximum label `n₁`, shifting all labels by `+q` and
   attaching `q ≥ 0` new `L₂`-leaves at `0, ..., q - 1` preserves
   `IsThresholdAlpha` (new threshold `λ + q`, new max label `n₁ + q`).
4. **Kernel-Verified Constant-Size Caps** (`u2Cap`, `u2_3Cap`, `vCap`, `vCapEq4`):
   all four verified by a proved-sound `Bool` checker using kernel `decide`
   (zero `native_decide`).
5. **Headline Infinite-Family Theorems**:
   - `alphaGlue_shiftReflect_cap_graceful`: gluing any threshold α-cap onto any
     `ShiftReflect` `SRPart a (b0 :: bs) 0` core (with arbitrary `h, r ≥ 0`).
   - `alphaGlue_Vm_graceful`: `V_m` for **all** integers `m ≥ 4` (even and odd)
     and all `r ≥ 0`.
   - `alphaGlue_U2m_graceful`: `U_{2,m}` (with optional `+q` `L₂`-leaf inflation
     on `[1, 1, 0^{2+q}]`) for **all** integers `m ≥ 4` (even and odd) and all
     `q, r ≥ 0` (covering `U_{2,4}` and all odd `U_{2,m}` at `r = 0`).
   - `alphaGlue_U2_3cap_graceful` and `alphaGlue_VcapEq4_graceful`: generalized
     corollaries for the remaining two caps with `+q`.
-/

namespace GracefulDiam6
namespace AlphaGlue

open IntervalCover KCutClosure ShiftReflect EndpointLift

/-! ## 1. Depth-Parity Helpers & Threshold α-Labelings -/

private theorem depth_parent_parity {T : RootedH3Tree} (v : H3Vertex T) (hv : v ≠ .center) :
    (v.depth % 2 = 0 ∧ v.parent.depth % 2 = 1) ∨
    (v.depth % 2 = 1 ∧ v.parent.depth % 2 = 0) := by
  cases v <;> simp [H3Vertex.depth, H3Vertex.parent] at hv ⊢

private theorem parity_eq_zero_of_ne_one {n : Nat} (h : n % 2 ≠ 1) : n % 2 = 0 := by omega
private theorem parity_eq_one_of_ne_zero {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 := by omega

private theorem len_append_sub {α : Type} {xs ys : List α} {i : Nat}
    (hi : i < (xs ++ ys).length) (hge : ¬ i < xs.length) : i - xs.length < ys.length := by
  rw [List.length_append] at hi; omega

private theorem len_append_l {α : Type} {xs ys : List α} {i : Nat}
    (hi : i < xs.length) : i < (xs ++ ys).length := by
  rw [List.length_append]; omega

private theorem len_append_r {α : Type} {xs ys : List α} {i : Nat}
    (hi : i < ys.length) : xs.length + i < (xs ++ ys).length := by
  rw [List.length_append]; omega

private theorem natDist_gt_iff (a b : Nat) (h : b < a) : natDist a b = a - b := by
  rw [natDist_symm, natDist_of_lt h]

private theorem natDist_add_left (c a b : Nat) : natDist (c + a) (c + b) = natDist a b := by
  by_cases h : a < b
  · rw [natDist_of_lt (by omega), natDist_of_lt h]; omega
  · by_cases h2 : b < a
    · rw [natDist_gt_iff _ _ (by omega), natDist_gt_iff _ _ h2]; omega
    · have heq : a = b := by omega
      subst heq; rw [natDist_self, natDist_self]

/-- A `Nat`-valued threshold α-labeling of `T` with bipartite threshold `lam`:
    even-depth vertices (including `.center`) occupy `[0, lam]` with `f .center = lam`,
    odd-depth vertices occupy `(lam, T.numEdges]`, and both vertex labels and parent
    edge weights cover `[0, T.numEdges]`. -/
structure IsThresholdAlpha (T : RootedH3Tree) (f : H3Vertex T → Nat) (lam : Nat) : Prop where
  hit_v : ∀ j, j ≤ T.numEdges → Hit f j
  hit_w : ∀ j, j ≤ T.numEdges → Hit (weight f) j
  center_eq : f .center = lam
  low_even : ∀ v : H3Vertex T, v.depth % 2 = 0 → f v ≤ lam
  high_odd : ∀ v : H3Vertex T, v.depth % 2 = 1 → lam < f v

/-- A `0`-centered α-labeling of `T` (`f .center = 0`, even depth `≤ lam`, odd depth `> lam`). -/
structure IsZeroAlpha (T : RootedH3Tree) (f : H3Vertex T → Nat) (lam : Nat) : Prop where
  hit_v : ∀ j, j ≤ T.numEdges → Hit f j
  hit_w : ∀ j, j ≤ T.numEdges → Hit (weight f) j
  center_eq : f .center = 0
  low_even : ∀ v : H3Vertex T, v.depth % 2 = 0 → f v ≤ lam
  high_odd : ∀ v : H3Vertex T, v.depth % 2 = 1 → lam < f v

theorem IsThresholdAlpha.le_numEdges {T : RootedH3Tree} {f : H3Vertex T → Nat} {lam : Nat}
    (h : IsThresholdAlpha T f lam) (v : H3Vertex T) : f v ≤ T.numEdges :=
  (exactRange h.hit_v).2 v

theorem IsThresholdAlpha.isAlphaLabeling {T : RootedH3Tree} {f : H3Vertex T → Nat} {lam : Nat}
    (h : IsThresholdAlpha T f lam) (hlam : lam < T.numEdges) :
    IsAlphaLabeling T.numEdges T.toGraph (mkGracefulFin f h.hit_v) := by
  refine ⟨isGraceful_of_hits h.hit_v h.hit_w, lam, hlam, ?_⟩
  intro u v hadj
  change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at hadj
  rcases hadj with ⟨hne, rfl⟩ | ⟨hne, rfl⟩
  · rcases depth_parent_parity u hne with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · have := h.low_even u hu; have := h.high_odd u.parent hp; simp only [mkGracefulFin_val]; omega
    · have := h.high_odd u hu; have := h.low_even u.parent hp; simp only [mkGracefulFin_val]; omega
  · rcases depth_parent_parity v hne with ⟨hv, hp⟩ | ⟨hv, hp⟩
    · have := h.low_even v hv; have := h.high_odd v.parent hp; simp only [mkGracefulFin_val]; omega
    · have := h.high_odd v hv; have := h.low_even v.parent hp; simp only [mkGracefulFin_val]; omega

/-- Rosa's bipartite α-inversion involution on `H3Vertex T`. -/
def rosaInvert {T : RootedH3Tree} (n lam : Nat) (f : H3Vertex T → Nat) (v : H3Vertex T) : Nat :=
  if v.depth % 2 = 0 then lam - f v else n + lam + 1 - f v

private theorem rosaInvert_hits {T : RootedH3Tree} {f : H3Vertex T → Nat} {lam : Nat}
    (hv : ∀ j, j ≤ T.numEdges → Hit f j)
    (hw : ∀ j, j ≤ T.numEdges → Hit (weight f) j)
    (hlo : ∀ v : H3Vertex T, v.depth % 2 = 0 → f v ≤ lam)
    (hhi : ∀ v : H3Vertex T, v.depth % 2 = 1 → lam < f v)
    (hlam : lam ≤ T.numEdges) :
    (∀ j, j ≤ T.numEdges → Hit (rosaInvert T.numEdges lam f) j) ∧
    (∀ d, d ≤ T.numEdges → Hit (weight (rosaInvert T.numEdges lam f)) d) := by
  have hbd := (exactRange hv).2
  constructor
  · intro j hj
    by_cases hjl : j ≤ lam
    · obtain ⟨v, hfv⟩ := hv (lam - j) (by omega)
      have hev : v.depth % 2 = 0 := parity_eq_zero_of_ne_one (fun h1 => by have := hhi v h1; omega)
      exact ⟨v, by simp [rosaInvert, hev, hfv]; omega⟩
    · obtain ⟨v, hfv⟩ := hv (T.numEdges + lam + 1 - j) (by omega)
      have hod : v.depth % 2 = 1 := parity_eq_one_of_ne_zero (fun h0 => by have := hlo v h0; omega)
      exact ⟨v, by simp [rosaInvert, hod, hfv]; omega⟩
  · intro d hd
    by_cases hd0 : d = 0
    · exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self, hd0]⟩
    · obtain ⟨v, hfw⟩ := hw (T.numEdges + 1 - d) (by omega)
      have hne : v ≠ .center := fun he => by
        subst he; simp [weight, H3Vertex.parent, natDist_self] at hfw; omega
      refine ⟨v, ?_⟩
      rcases depth_parent_parity v hne with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · have h0' := hlo v h0; have h1' := hhi v.parent h1; have hbp := hbd v.parent
        simp only [weight, rosaInvert, h0, h1, Nat.one_ne_zero, ↓reduceIte] at hfw ⊢
        rw [natDist_of_lt (by omega)] at hfw
        rw [natDist_of_lt (by omega)]; omega
      · have h1' := hhi v h1; have h0' := hlo v.parent h0; have hbv := hbd v
        simp only [weight, rosaInvert, h0, h1, Nat.one_ne_zero, ↓reduceIte] at hfw ⊢
        rw [natDist_gt_iff _ _ (by omega)] at hfw
        rw [natDist_gt_iff _ _ (by omega)]; omega

/-- **Lemma 1.1a (`rosaInvert_isThresholdAlpha`)**:
    Rosa's α-inversion turns any `0`-centered α-labeling (`lam ≤ T.numEdges`) into a
    threshold α-labeling (`g .center = lam`). -/
theorem rosaInvert_isThresholdAlpha {T : RootedH3Tree} {f : H3Vertex T → Nat} {lam : Nat}
    (h : IsZeroAlpha T f lam) (hlam : lam ≤ T.numEdges) :
    IsThresholdAlpha T (rosaInvert T.numEdges lam f) lam := by
  have ⟨gv, gw⟩ := rosaInvert_hits h.hit_v h.hit_w h.low_even h.high_odd hlam
  exact ⟨gv, gw, by simp [rosaInvert, H3Vertex.depth, h.center_eq],
    fun v hv => by simp [rosaInvert, hv],
    fun v hv => by have := (exactRange h.hit_v).2 v; simp [rosaInvert, hv]; omega⟩

/-- **Lemma 1.1b (`rosaInvert_isZeroAlpha`)**:
    Converse involution: Rosa's α-inversion turns any threshold α-labeling into a
    `0`-centered α-labeling. -/
theorem rosaInvert_isZeroAlpha {T : RootedH3Tree} {f : H3Vertex T → Nat} {lam : Nat}
    (h : IsThresholdAlpha T f lam) :
    IsZeroAlpha T (rosaInvert T.numEdges lam f) lam := by
  have hlam : lam ≤ T.numEdges := h.center_eq ▸ h.le_numEdges .center
  have ⟨gv, gw⟩ := rosaInvert_hits h.hit_v h.hit_w h.low_even h.high_odd hlam
  exact ⟨gv, gw, by simp [rosaInvert, H3Vertex.depth, h.center_eq],
    fun v hv => by simp [rosaInvert, hv],
    fun v hv => by have := h.le_numEdges v; simp [rosaInvert, hv]; omega⟩

/-! ## 2. Center-Gluing (`glueAtCenter`) -/

/-- Identify the centers of two `RootedH3Tree`s `T1` and `T0` (concatenating arms,
    shallow stars, and center leaves). -/
def glueAtCenter (T1 T0 : RootedH3Tree) : RootedH3Tree where
  branchesA := T1.branchesA ++ T0.branchesA
  starsB := T1.starsB ++ T0.starsB
  starsB_pos t ht := by
    rcases List.mem_append.mp ht with h | h
    · exact T1.starsB_pos t h
    · exact T0.starsB_pos t h
  centerLeaves := T1.centerLeaves + T0.centerLeaves

theorem glueAtCenter_numEdges (T1 T0 : RootedH3Tree) :
    (glueAtCenter T1 T0).numEdges = T1.numEdges + T0.numEdges := by
  simp [glueAtCenter, RootedH3Tree.numEdges]
  omega

/-- Diameter-6 wrapper for `glueAtCenter T1 T0` when `m₁ + m₀ ≥ 2`. -/
def glueAtCenterDiam6 (T1 T0 : RootedH3Tree)
    (hD : 2 ≤ T1.branchesA.length + T0.branchesA.length) : Diam6Tree where
  toRootedH3Tree := glueAtCenter T1 T0
  m_ge_two := by simp [glueAtCenter]; omega

private theorem lt_stars_getElem_eq {b1 b2 : BranchA} (hb : b1 = b2) {j : Nat}
    (hj1 : j < b1.stars.length) (hj2 : j < b2.stars.length) {k : Nat}
    (hk : k < b1.stars[j]'hj1) : k < b2.stars[j]'hj2 := by
  subst hb; exact hk

/-- Vertex map for `glueAtCenter T1 T0`: `T1` even-depth stays `f1`, `T1` odd-depth
    shifts by `+ n0`, and `T0` (including `.center`) shifts by `+ lam`. -/
def glueLabel {T1 T0 : RootedH3Tree}
    (f1 : H3Vertex T1 → Nat) (lam : Nat) (f0 : H3Vertex T0 → Nat) :
    H3Vertex (glueAtCenter T1 T0) → Nat
  | .center => lam
  | .l1Leaf i =>
      if hi : i.val < T1.centerLeaves then f1 (.l1Leaf ⟨i.val, hi⟩) + T0.numEdges
      else lam + f0 (.l1Leaf ⟨i.val - T1.centerLeaves, by have := i.isLt; simp only [glueAtCenter] at this; omega⟩)
  | .bRoot j =>
      if hj : j.val < T1.starsB.length then f1 (.bRoot ⟨j.val, hj⟩) + T0.numEdges
      else lam + f0 (.bRoot ⟨j.val - T1.starsB.length, len_append_sub j.isLt hj⟩)
  | .bLeaf j k =>
      if hj : j.val < T1.starsB.length then
        f1 (.bLeaf ⟨j.val, hj⟩ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (List.getElem_append_left hj)⟩)
      else
        lam + f0 (.bLeaf ⟨j.val - T1.starsB.length, len_append_sub j.isLt hj⟩
          ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (List.getElem_append_right (Nat.le_of_not_lt hj))⟩)
  | .aRoot i =>
      if hi : i.val < T1.branchesA.length then f1 (.aRoot ⟨i.val, hi⟩) + T0.numEdges
      else lam + f0 (.aRoot ⟨i.val - T1.branchesA.length, len_append_sub i.isLt hi⟩)
  | .aL2Leaf i k =>
      if hi : i.val < T1.branchesA.length then
        f1 (.aL2Leaf ⟨i.val, hi⟩ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (congrArg BranchA.p (List.getElem_append_left hi))⟩)
      else
        lam + f0 (.aL2Leaf ⟨i.val - T1.branchesA.length, len_append_sub i.isLt hi⟩
          ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (congrArg BranchA.p (List.getElem_append_right (Nat.le_of_not_lt hi)))⟩)
  | .aL2Star i j =>
      if hi : i.val < T1.branchesA.length then
        f1 (.aL2Star ⟨i.val, hi⟩ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (List.getElem_append_left hi))⟩)
      else
        lam + f0 (.aL2Star ⟨i.val - T1.branchesA.length, len_append_sub i.isLt hi⟩
          ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (List.getElem_append_right (Nat.le_of_not_lt hi)))⟩)
  | .aL3Leaf i j k =>
      if hi : i.val < T1.branchesA.length then
        let hj := Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (List.getElem_append_left hi))
        f1 (.aL3Leaf ⟨i.val, hi⟩ ⟨j.val, hj⟩
          ⟨k.val, lt_stars_getElem_eq (List.getElem_append_left hi) j.isLt hj k.isLt⟩) + T0.numEdges
      else
        let hi2 := len_append_sub i.isLt hi
        let hj := Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (List.getElem_append_right (Nat.le_of_not_lt hi)))
        lam + f0 (.aL3Leaf ⟨i.val - T1.branchesA.length, hi2⟩ ⟨j.val, hj⟩
          ⟨k.val, lt_stars_getElem_eq (List.getElem_append_right (Nat.le_of_not_lt hi)) j.isLt hj k.isLt⟩)

private def embedL {T1 T0 : RootedH3Tree} : H3Vertex T1 → H3Vertex (glueAtCenter T1 T0)
  | .center => .center
  | .l1Leaf i => .l1Leaf ⟨i.val, Nat.lt_add_right _ i.isLt⟩
  | .bRoot j => .bRoot ⟨j.val, len_append_l j.isLt⟩
  | .bLeaf j k => .bLeaf ⟨j.val, len_append_l j.isLt⟩
      ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (List.getElem_append_left j.isLt).symm⟩
  | .aRoot i => .aRoot ⟨i.val, len_append_l i.isLt⟩
  | .aL2Leaf i k => .aL2Leaf ⟨i.val, len_append_l i.isLt⟩
      ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (congrArg BranchA.p (List.getElem_append_left i.isLt).symm)⟩
  | .aL2Star i j => .aL2Star ⟨i.val, len_append_l i.isLt⟩
      ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (List.getElem_append_left i.isLt).symm)⟩
  | .aL3Leaf i j k =>
      let hj := Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (List.getElem_append_left i.isLt).symm)
      .aL3Leaf ⟨i.val, len_append_l i.isLt⟩ ⟨j.val, hj⟩
        ⟨k.val, lt_stars_getElem_eq (List.getElem_append_left i.isLt).symm j.isLt hj k.isLt⟩

private theorem getElem_append_add {α : Type} (xs ys : List α) {i : Nat}
    (hi : i < ys.length) : (xs ++ ys)[xs.length + i]'(len_append_r hi) = ys[i]'hi := by
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private def embedR {T1 T0 : RootedH3Tree} : H3Vertex T0 → H3Vertex (glueAtCenter T1 T0)
  | .center => .center
  | .l1Leaf i => .l1Leaf ⟨T1.centerLeaves + i.val, Nat.add_lt_add_left i.isLt _⟩
  | .bRoot j => .bRoot ⟨T1.starsB.length + j.val, len_append_r j.isLt⟩
  | .bLeaf j k => .bLeaf ⟨T1.starsB.length + j.val, len_append_r j.isLt⟩
      ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (getElem_append_add T1.starsB T0.starsB j.isLt).symm⟩
  | .aRoot i => .aRoot ⟨T1.branchesA.length + i.val, len_append_r i.isLt⟩
  | .aL2Leaf i k => .aL2Leaf ⟨T1.branchesA.length + i.val, len_append_r i.isLt⟩
      ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (congrArg BranchA.p (getElem_append_add T1.branchesA T0.branchesA i.isLt).symm)⟩
  | .aL2Star i j => .aL2Star ⟨T1.branchesA.length + i.val, len_append_r i.isLt⟩
      ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (getElem_append_add T1.branchesA T0.branchesA i.isLt).symm)⟩
  | .aL3Leaf i j k =>
      let hj := Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) (getElem_append_add T1.branchesA T0.branchesA i.isLt).symm)
      .aL3Leaf ⟨T1.branchesA.length + i.val, len_append_r i.isLt⟩ ⟨j.val, hj⟩
        ⟨k.val, lt_stars_getElem_eq (getElem_append_add T1.branchesA T0.branchesA i.isLt).symm j.isLt hj k.isLt⟩

private theorem embedL_parent {T1 T0 : RootedH3Tree} (v : H3Vertex T1) :
    (embedL (T0 := T0) v).parent = embedL (T0 := T0) v.parent := by
  cases v <;> rfl

private theorem embedR_parent {T1 T0 : RootedH3Tree} (v : H3Vertex T0) :
    (embedR (T1 := T1) v).parent = embedR (T1 := T1) v.parent := by
  cases v <;> rfl

private theorem glueLabel_embedL {T1 T0 : RootedH3Tree}
    (f1 : H3Vertex T1 → Nat) (lam : Nat) (f0 : H3Vertex T0 → Nat)
    (hc1 : f1 .center = lam) (v : H3Vertex T1) :
    glueLabel f1 lam f0 (embedL v) =
      if v.depth % 2 = 0 then f1 v else f1 v + T0.numEdges := by
  cases v with
  | center => simp [embedL, glueLabel, H3Vertex.depth, hc1]
  | l1Leaf i => simp [embedL, glueLabel, H3Vertex.depth, i.isLt]
  | bRoot j => simp [embedL, glueLabel, H3Vertex.depth, j.isLt]
  | bLeaf j k => simp [embedL, glueLabel, H3Vertex.depth, j.isLt]
  | aRoot i => simp [embedL, glueLabel, H3Vertex.depth, i.isLt]
  | aL2Leaf i k => simp [embedL, glueLabel, H3Vertex.depth, i.isLt]
  | aL2Star i j => simp [embedL, glueLabel, H3Vertex.depth, i.isLt]
  | aL3Leaf i j k => simp [embedL, glueLabel, H3Vertex.depth, i.isLt]

private theorem h3_bLeaf_eq {T : RootedH3Tree} {j1 j2 k1 k2 : Nat}
    {hj1 : j1 < T.starsB.length} {hj2 : j2 < T.starsB.length}
    {hk1 : k1 < T.starsB[j1]'hj1} {hk2 : k2 < T.starsB[j2]'hj2}
    (hj : j1 = j2) (hk : k1 = k2) :
    H3Vertex.bLeaf (⟨j1, hj1⟩ : Fin _) ⟨k1, hk1⟩ = H3Vertex.bLeaf (⟨j2, hj2⟩ : Fin _) ⟨k2, hk2⟩ := by
  subst hj; subst hk; rfl

private theorem h3_aL2Leaf_eq {T : RootedH3Tree} {i1 i2 k1 k2 : Nat}
    {hi1 : i1 < T.branchesA.length} {hi2 : i2 < T.branchesA.length}
    {hk1 : k1 < (T.branchesA[i1]'hi1).p} {hk2 : k2 < (T.branchesA[i2]'hi2).p}
    (hi : i1 = i2) (hk : k1 = k2) :
    H3Vertex.aL2Leaf (⟨i1, hi1⟩ : Fin _) ⟨k1, hk1⟩ = H3Vertex.aL2Leaf (⟨i2, hi2⟩ : Fin _) ⟨k2, hk2⟩ := by
  subst hi; subst hk; rfl

private theorem h3_aL2Star_eq {T : RootedH3Tree} {i1 i2 j1 j2 : Nat}
    {hi1 : i1 < T.branchesA.length} {hi2 : i2 < T.branchesA.length}
    {hj1 : j1 < (T.branchesA[i1]'hi1).stars.length} {hj2 : j2 < (T.branchesA[i2]'hi2).stars.length}
    (hi : i1 = i2) (hj : j1 = j2) :
    H3Vertex.aL2Star (⟨i1, hi1⟩ : Fin _) ⟨j1, hj1⟩ = H3Vertex.aL2Star (⟨i2, hi2⟩ : Fin _) ⟨j2, hj2⟩ := by
  subst hi; subst hj; rfl

private theorem h3_aL3Leaf_eq {T : RootedH3Tree} {i1 i2 j1 j2 k1 k2 : Nat}
    {hi1 : i1 < T.branchesA.length} {hi2 : i2 < T.branchesA.length}
    {hj1 : j1 < (T.branchesA[i1]'hi1).stars.length} {hj2 : j2 < (T.branchesA[i2]'hi2).stars.length}
    {hk1 : k1 < (T.branchesA[i1]'hi1).stars[j1]'hj1} {hk2 : k2 < (T.branchesA[i2]'hi2).stars[j2]'hj2}
    (hi : i1 = i2) (hj : j1 = j2) (hk : k1 = k2) :
    H3Vertex.aL3Leaf (⟨i1, hi1⟩ : Fin _) (⟨j1, hj1⟩ : Fin _) ⟨k1, hk1⟩ =
      H3Vertex.aL3Leaf (⟨i2, hi2⟩ : Fin _) (⟨j2, hj2⟩ : Fin _) ⟨k2, hk2⟩ := by
  subst hi; subst hj; subst hk; rfl

private theorem glueLabel_embedR {T1 T0 : RootedH3Tree}
    (f1 : H3Vertex T1 → Nat) (lam : Nat) (f0 : H3Vertex T0 → Nat)
    (hc0 : f0 .center = 0) (v : H3Vertex T0) :
    glueLabel f1 lam f0 (embedR v) = lam + f0 v := by
  cases v with
  | center => simp [embedR, glueLabel, hc0]
  | l1Leaf i =>
    have hnot : ¬ (T1.centerLeaves + i.val < T1.centerLeaves) := by omega
    simp only [embedR, glueLabel, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  | bRoot j =>
    have hnot : ¬ (T1.starsB.length + j.val < T1.starsB.length) := by omega
    simp only [embedR, glueLabel, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  | bLeaf j k =>
    have hnot : ¬ (T1.starsB.length + j.val < T1.starsB.length) := by omega
    simp only [embedR, glueLabel, hnot, ↓reduceDIte]
    rw [h3_bLeaf_eq (Nat.add_sub_cancel_left _ _) rfl]
  | aRoot i =>
    have hnot : ¬ (T1.branchesA.length + i.val < T1.branchesA.length) := by omega
    simp only [embedR, glueLabel, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  | aL2Leaf i k =>
    have hnot : ¬ (T1.branchesA.length + i.val < T1.branchesA.length) := by omega
    simp only [embedR, glueLabel, hnot, ↓reduceDIte]
    rw [h3_aL2Leaf_eq (Nat.add_sub_cancel_left _ _) rfl]
  | aL2Star i j =>
    have hnot : ¬ (T1.branchesA.length + i.val < T1.branchesA.length) := by omega
    simp only [embedR, glueLabel, hnot, ↓reduceDIte]
    rw [h3_aL2Star_eq (Nat.add_sub_cancel_left _ _) rfl]
  | aL3Leaf i j k =>
    have hnot : ¬ (T1.branchesA.length + i.val < T1.branchesA.length) := by omega
    simp only [embedR, glueLabel, hnot, ↓reduceDIte]
    rw [h3_aL3Leaf_eq (hi2 := i.isLt) (hj2 := j.isLt) (hk2 := k.isLt) (Nat.add_sub_cancel_left _ _) rfl rfl]
    rfl

private theorem isGraceful_hit_weight {T : RootedH3Tree} {f : H3Vertex T → Fin (T.numEdges + 1)}
    (hf : IsGraceful T.numEdges T.toGraph f) (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ T.numEdges) :
    Hit (weight (fun v => (f v).val)) d := by
  obtain ⟨u, v, hadj, hlt, hdiff, _⟩ := hf.2 d hd1 hd2
  change (u ≠ .center ∧ u.parent = v) ∨ (v ≠ .center ∧ v.parent = u) at hadj
  rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨u, by rw [weight, natDist_of_lt hlt, hdiff]⟩
  · exact ⟨v, by rw [weight, natDist_symm, natDist_of_lt hlt, hdiff]⟩

private theorem alphaGlue_base {T1 T0 : RootedH3Tree} {f1 : H3Vertex T1 → Nat} {lam : Nat}
    (h1 : IsThresholdAlpha T1 f1 lam)
    (h0 : HasZeroCenteredGraceful T0.numEdges T0.toGraph .center) :
    let T := glueAtCenter T1 T0
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f .center).val = lam := by
  obtain ⟨f0, hf0, hc0⟩ := h0
  let f0v : H3Vertex T0 → Nat := fun v => (f0 v).val
  have hc0' : f0v .center = 0 := hc0
  let g := glueLabel f1 lam f0v
  have hlam_le : lam ≤ T1.numEdges := h1.center_eq ▸ h1.le_numEdges .center
  have hgv : ∀ j, j ≤ (glueAtCenter T1 T0).numEdges → Hit g j := by
    intro j hj
    rw [glueAtCenter_numEdges] at hj
    by_cases hjl : j ≤ lam
    · obtain ⟨v1, hv1⟩ := h1.hit_v j (by omega)
      have hev : v1.depth % 2 = 0 := parity_eq_zero_of_ne_one (fun h1p => by have := h1.high_odd v1 h1p; omega)
      exact ⟨embedL v1, by
        dsimp [g]; rw [glueLabel_embedL f1 lam f0v h1.center_eq]; simp only [hev, ↓reduceIte, hv1]⟩
    · by_cases hjm : j ≤ lam + T0.numEdges
      · obtain ⟨v0, hv0⟩ := hf0.1.2 ⟨j - lam, by omega⟩
        exact ⟨embedR v0, by
          dsimp [g]; rw [glueLabel_embedR f1 lam f0v hc0']
          have hfv0 : f0v v0 = j - lam := congrArg Fin.val hv0
          omega⟩
      · obtain ⟨v1, hv1⟩ := h1.hit_v (j - T0.numEdges) (by omega)
        have hod : v1.depth % 2 = 1 := parity_eq_one_of_ne_zero (fun h0p => by have := h1.low_even v1 h0p; omega)
        exact ⟨embedL v1, by
          dsimp [g]; rw [glueLabel_embedL f1 lam f0v h1.center_eq]
          simp only [hod, Nat.one_ne_zero, ↓reduceIte, hv1]; omega⟩
  have hgw : ∀ d, d ≤ (glueAtCenter T1 T0).numEdges → Hit (weight g) d := by
    intro d hd
    rw [glueAtCenter_numEdges] at hd
    by_cases hd0 : d = 0
    · exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self, hd0]⟩
    · by_cases hdm : d ≤ T0.numEdges
      · obtain ⟨v0, hv0⟩ := isGraceful_hit_weight hf0 d (by omega) hdm
        refine ⟨embedR v0, ?_⟩
        dsimp [g, weight]
        rw [embedR_parent, glueLabel_embedR f1 lam f0v hc0', glueLabel_embedR f1 lam f0v hc0',
          natDist_add_left]
        exact hv0
      · obtain ⟨v1, hv1⟩ := h1.hit_w (d - T0.numEdges) (by omega)
        have hne : v1 ≠ .center := fun he => by
          subst he; simp [weight, H3Vertex.parent, natDist_self] at hv1; omega
        refine ⟨embedL v1, ?_⟩
        dsimp [g, weight]
        rw [embedL_parent, glueLabel_embedL f1 lam f0v h1.center_eq,
          glueLabel_embedL f1 lam f0v h1.center_eq]
        rcases depth_parent_parity v1 hne with ⟨h0p, h1p⟩ | ⟨h1p, h0p⟩
        · have h0l := h1.low_even v1 h0p; have h1h := h1.high_odd v1.parent h1p
          simp only [h0p, h1p, Nat.one_ne_zero, ↓reduceIte]
          dsimp [weight] at hv1; rw [natDist_of_lt (by omega)] at hv1
          rw [natDist_of_lt (by omega)]; omega
        · have h1h := h1.high_odd v1 h1p; have h0l := h1.low_even v1.parent h0p
          simp only [h0p, h1p, Nat.one_ne_zero, ↓reduceIte]
          dsimp [weight] at hv1; rw [natDist_gt_iff _ _ (by omega)] at hv1
          rw [natDist_gt_iff _ _ (by omega)]; omega
  exact ⟨mkGracefulFin g hgv, isGraceful_of_hits hgv hgw, rfl⟩

private theorem addCenterLeaves_zeroCentered (T₀ : RootedH3Tree) (r : Nat)
    (hzc : HasZeroCenteredGraceful T₀.numEdges T₀.toGraph .center) :
    HasZeroCenteredGraceful (addCenterLeaves T₀ r).numEdges
      (addCenterLeaves T₀ r).toGraph .center := by
  obtain ⟨f₀, hf₀, hc₀⟩ := hzc
  let E := extAtCenter T₀ r
  obtain ⟨f₁, hf₁, hemb, _⟩ := E.kCut_graceful hf₀ (isKCut_top T₀ f₀) (Or.inl (by omega))
  refine ⟨f₁, hf₁, ?_⟩
  have h1 : E.embed .center = .center := rfl
  rw [← h1, hemb .center, hc₀, shiftAt_lt (by omega)]

/-- **Theorem (`alphaGlue_center_graceful`)**:
    Gluing a threshold α-labeled cap `T1` (`f1 .center = lam`) onto a `0`-centered graceful
    core `T0` plus arbitrary `r ≥ 0` direct center leaves yields a graceful labeling with
    center label `lam`. -/
theorem alphaGlue_center_graceful {T1 T0 : RootedH3Tree} {f1 : H3Vertex T1 → Nat} {lam : Nat}
    (h1 : IsThresholdAlpha T1 f1 lam)
    (h0 : HasZeroCenteredGraceful T0.numEdges T0.toGraph .center) (r : Nat) :
    let T := glueAtCenter T1 (addCenterLeaves T0 r)
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f .center).val = lam :=
  alphaGlue_base h1 (addCenterLeaves_zeroCentered T0 r h0)

/-! ## 3. Max-Hub `L₂`-Leaf Inflation (`+q`) -/

/-- Add `q` direct `L₂`-leaves to a height-3 branch `b`. -/
def inflateBranch (b : BranchA) (q : Nat) : BranchA :=
  { b with p := b.p + q }

/-- Shift all labels of `prepend b T` by `+ q` and attach `q` new `L₂`-leaves
    labeled `0, ..., q - 1` to the head hub `.aRoot 0`. -/
def inflateLabel (b : BranchA) (T : RootedH3Tree) (f : H3Vertex (prepend b T) → Nat) (q : Nat) :
    H3Vertex (prepend (inflateBranch b q) T) → Nat
  | .center => f .center + q
  | .l1Leaf i => f (.l1Leaf i) + q
  | .bRoot j => f (.bRoot j) + q
  | .bLeaf j k => f (.bLeaf j k) + q
  | .aRoot i => f (.aRoot i) + q
  | .aL2Leaf ⟨0, _⟩ k =>
      if hk : k.val < b.p then f (.aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨k.val, hk⟩) + q
      else k.val - b.p
  | .aL2Leaf ⟨i + 1, hi⟩ k => f (.aL2Leaf ⟨i + 1, hi⟩ k) + q
  | .aL2Star ⟨0, _⟩ j => f (.aL2Star ⟨0, Nat.zero_lt_succ _⟩ j) + q
  | .aL2Star ⟨i + 1, hi⟩ j => f (.aL2Star ⟨i + 1, hi⟩ j) + q
  | .aL3Leaf ⟨0, _⟩ j k => f (.aL3Leaf ⟨0, Nat.zero_lt_succ _⟩ j k) + q
  | .aL3Leaf ⟨i + 1, hi⟩ j k => f (.aL3Leaf ⟨i + 1, hi⟩ j k) + q

private def inflateEmbed (b : BranchA) (T : RootedH3Tree) (q : Nat) :
    H3Vertex (prepend b T) → H3Vertex (prepend (inflateBranch b q) T)
  | .center => .center
  | .l1Leaf i => .l1Leaf i
  | .bRoot j => .bRoot j
  | .bLeaf j k => .bLeaf j k
  | .aRoot i => .aRoot i
  | .aL2Leaf ⟨0, _⟩ k => .aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨k.val, Nat.lt_add_right q k.isLt⟩
  | .aL2Leaf ⟨i + 1, hi⟩ k => .aL2Leaf ⟨i + 1, hi⟩ k
  | .aL2Star ⟨0, _⟩ j => .aL2Star ⟨0, Nat.zero_lt_succ _⟩ j
  | .aL2Star ⟨i + 1, hi⟩ j => .aL2Star ⟨i + 1, hi⟩ j
  | .aL3Leaf ⟨0, _⟩ j k => .aL3Leaf ⟨0, Nat.zero_lt_succ _⟩ j k
  | .aL3Leaf ⟨i + 1, hi⟩ j k => .aL3Leaf ⟨i + 1, hi⟩ j k

theorem inflate_numEdges (b : BranchA) (T : RootedH3Tree) (q : Nat) :
    (prepend (inflateBranch b q) T).numEdges = (prepend b T).numEdges + q := by
  simp [prepend, inflateBranch, RootedH3Tree.numEdges, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
  omega

private theorem inflateEmbed_parent (b : BranchA) (T : RootedH3Tree) (q : Nat)
    (v : H3Vertex (prepend b T)) :
    (inflateEmbed b T q v).parent = inflateEmbed b T q v.parent := by
  cases v with
  | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
    rcases i with ⟨_ | _, _⟩ <;> rfl
  | _ => rfl

private theorem inflateLabel_embed (b : BranchA) (T : RootedH3Tree)
    (f : H3Vertex (prepend b T) → Nat) (q : Nat) (v : H3Vertex (prepend b T)) :
    inflateLabel b T f q (inflateEmbed b T q v) = f v + q := by
  cases v with
  | aL2Leaf i k =>
    rcases i with ⟨_ | _, _⟩
    · have hk : k.val < b.p := k.isLt
      simp only [inflateEmbed, inflateLabel, hk, ↓reduceDIte]
    · rfl
  | aL2Star i _ | aL3Leaf i _ _ =>
    rcases i with ⟨_ | _, _⟩ <;> rfl
  | _ => rfl

/-- **Lemma 1.3 (`inflateHead_isThresholdAlpha`)**:
    When `.aRoot 0` carries the maximum label `(prepend b T).numEdges`, attaching `q ≥ 0`
    new `L₂`-leaves to `b` preserves `IsThresholdAlpha` with threshold `lam + q`. -/
theorem inflateHead_isThresholdAlpha (b : BranchA) (T : RootedH3Tree)
    {f : H3Vertex (prepend b T) → Nat} {lam : Nat}
    (hf : IsThresholdAlpha (prepend b T) f lam)
    (hmax : f (.aRoot ⟨0, Nat.zero_lt_succ _⟩) = (prepend b T).numEdges) (q : Nat) :
    IsThresholdAlpha (prepend (inflateBranch b q) T) (inflateLabel b T f q) (lam + q) where
  hit_v j hj := by
    rw [inflate_numEdges] at hj
    by_cases hjq : j < q
    · refine ⟨.aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨b.p + j, Nat.add_lt_add_left hjq b.p⟩, ?_⟩
      simp only [inflateLabel, show ¬ (b.p + j < b.p) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    · obtain ⟨v, hv⟩ := hf.hit_v (j - q) (by omega)
      exact ⟨inflateEmbed b T q v, by rw [inflateLabel_embed, hv]; omega⟩
  hit_w d hd := by
    rw [inflate_numEdges] at hd
    by_cases hdn : d ≤ (prepend b T).numEdges
    · obtain ⟨v, hv⟩ := hf.hit_w d hdn
      refine ⟨inflateEmbed b T q v, ?_⟩
      dsimp [weight] at hv ⊢
      rw [inflateEmbed_parent, inflateLabel_embed, inflateLabel_embed]
      unfold natDist at hv ⊢; split at hv <;> split <;> omega
    · let j := (prepend b T).numEdges + q - d
      have hjq : j < q := by dsimp [j]; omega
      refine ⟨.aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨b.p + j, Nat.add_lt_add_left hjq b.p⟩, ?_⟩
      change natDist (inflateLabel b T f q (.aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨b.p + j, _⟩))
        (inflateLabel b T f q (.aRoot ⟨0, Nat.zero_lt_succ _⟩)) = d
      simp only [inflateLabel, show ¬ (b.p + j < b.p) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hmax' : f (.aRoot ⟨0, Nat.zero_lt_succ _⟩) = (prepend b T).numEdges := hmax
      change natDist j (f (.aRoot ⟨0, Nat.zero_lt_succ _⟩) + q) = d
      rw [hmax', natDist_of_lt (by dsimp [j]; omega)]; dsimp [j]; omega
  center_eq := by simp [inflateLabel, hf.center_eq]
  low_even v hv := by
    cases v with
    | center => simp [inflateLabel, hf.center_eq]
    | l1Leaf _ | bRoot _ | aRoot _ | aL3Leaf _ _ _ => simp [H3Vertex.depth] at hv
    | bLeaf j k =>
      have := hf.low_even (.bLeaf j k) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
    | aL2Leaf i k =>
      rcases i with ⟨_ | i, hi⟩
      · dsimp [inflateLabel]; split
        · next hk =>
          have := hf.low_even (.aL2Leaf ⟨0, Nat.zero_lt_succ _⟩ ⟨k.val, hk⟩) (by simp [H3Vertex.depth]); omega
        · have hk : k.val < b.p + q := k.isLt; omega
      · have := hf.low_even (.aL2Leaf ⟨i + 1, hi⟩ k) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
    | aL2Star i j =>
      rcases i with ⟨_ | i, hi⟩
      · have := hf.low_even (.aL2Star ⟨0, Nat.zero_lt_succ _⟩ j) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
      · have := hf.low_even (.aL2Star ⟨i + 1, hi⟩ j) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
  high_odd v hv := by
    cases v with
    | center | bLeaf _ _ | aL2Leaf _ _ | aL2Star _ _ => simp [H3Vertex.depth] at hv
    | l1Leaf i =>
      have := hf.high_odd (.l1Leaf i) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
    | bRoot j =>
      have := hf.high_odd (.bRoot j) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
    | aRoot i =>
      have := hf.high_odd (.aRoot i) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
    | aL3Leaf i j k =>
      rcases i with ⟨_ | i, hi⟩
      · have := hf.high_odd (.aL3Leaf ⟨0, Nat.zero_lt_succ _⟩ j k) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega
      · have := hf.high_odd (.aL3Leaf ⟨i + 1, hi⟩ j k) (by simp [H3Vertex.depth]); simp [inflateLabel]; omega

/-! ## 4. Proved-Sound Kernel Checker & the 4 Constant-Size Caps -/

/-- Explicit labeled star `(w_label, z_labels)` inside a cap specification. -/
abbrev StarSpec := Nat × List Nat
/-- Explicit labeled deep arm `(a_label, l2_leaf_labels, l2_stars)`. -/
abbrev ArmASpec := Nat × List Nat × List StarSpec
/-- Explicit labeled shallow star `(b_root_label, b_leaf_labels)`. -/
abbrev ArmBSpec := Nat × List Nat

/-- Explicit finite threshold α-cap specification (`centerLeaves = 0`). -/
structure CapSpec where
  n : Nat
  lam : Nat
  armsA : List ArmASpec
  armsB : List ArmBSpec
  armsA_ok : ∀ a ∈ armsA, a.2.2 ≠ [] ∧ ∀ s ∈ a.2.2, 1 ≤ s.2.length
  armsB_ok : ∀ b ∈ armsB, 1 ≤ b.2.length

def mkCapBranchA (a : ArmASpec) (h : a.2.2 ≠ [] ∧ ∀ s ∈ a.2.2, 1 ≤ s.2.length) : BranchA where
  p := a.2.1.length
  stars := a.2.2.map (fun s => s.2.length)
  stars_ne := by
    intro he; apply h.1
    cases hs : a.2.2 with
    | nil => rfl
    | cons _ _ => simp [hs] at he
  stars_pos t ht := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact h.2 s hs

def CapSpec.toTree (S : CapSpec) : RootedH3Tree where
  branchesA := S.armsA.pmap mkCapBranchA (fun a ha => S.armsA_ok a ha)
  starsB := S.armsB.map (fun b => b.2.length)
  starsB_pos t ht := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact S.armsB_ok b hb
  centerLeaves := 0

private theorem lt_of_lt_map {α β : Type} {f : α → β} {xs : List α} {i : Nat}
    (h : i < (xs.map f).length) : i < xs.length := by
  rwa [List.length_map] at h

private theorem lt_of_lt_pmap {α β : Type} {p : α → Prop} {f : (a : α) → p a → β}
    {xs : List α} {H : ∀ a ∈ xs, p a} {i : Nat}
    (h : i < (xs.pmap f H).length) : i < xs.length := by
  rwa [List.length_pmap] at h

private theorem getElem_map_eq {α β : Type} (f : α → β) (xs : List α) (i : Nat)
    (h : i < (xs.map f).length) : (xs.map f)[i]'h = f (xs[i]'(lt_of_lt_map h)) := by
  simp

private theorem getElem_pmap_eq (S : CapSpec) (i : Nat) (h : i < S.toTree.branchesA.length) :
    S.toTree.branchesA[i]'h =
      mkCapBranchA (S.armsA[i]'(lt_of_lt_pmap h)) (S.armsA_ok _ (List.getElem_mem _)) :=
  @List.getElem_pmap _ _ _ mkCapBranchA S.armsA (fun a ha => S.armsA_ok a ha) i h

def CapSpec.label (S : CapSpec) : H3Vertex S.toTree → Nat
  | .center => S.lam
  | .l1Leaf i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | .bRoot j => (S.armsB[j.val]'(lt_of_lt_map j.isLt)).1
  | .bLeaf j k =>
      let hj := lt_of_lt_map j.isLt
      (S.armsB[j.val]'hj).2[k.val]'(Nat.lt_of_lt_of_eq k.isLt
        (getElem_map_eq (fun b : ArmBSpec => b.2.length) S.armsB j.val j.isLt))
  | .aRoot i => (S.armsA[i.val]'(lt_of_lt_pmap i.isLt)).1
  | .aL2Leaf i k =>
      let hi := lt_of_lt_pmap i.isLt
      (S.armsA[i.val]'hi).2.1[k.val]'(Nat.lt_of_lt_of_eq k.isLt
        (congrArg BranchA.p (getElem_pmap_eq S i.val i.isLt)))
  | .aL2Star i j =>
      let hi := lt_of_lt_pmap i.isLt
      let hj := lt_of_lt_map (Nat.lt_of_lt_of_eq j.isLt
        (congrArg (fun b : BranchA => b.stars.length) (getElem_pmap_eq S i.val i.isLt)))
      ((S.armsA[i.val]'hi).2.2[j.val]'hj).1
  | .aL3Leaf i j k =>
      let hi := lt_of_lt_pmap i.isLt
      let hpm := getElem_pmap_eq S i.val i.isLt
      let hj_map := Nat.lt_of_lt_of_eq j.isLt (congrArg (fun b : BranchA => b.stars.length) hpm)
      let hj := lt_of_lt_map hj_map
      let hk := Nat.lt_of_lt_of_eq (lt_stars_getElem_eq hpm j.isLt hj_map k.isLt)
        (getElem_map_eq (fun s : StarSpec => s.2.length) (S.armsA[i.val]'hi).2.2 j.val hj_map)
      ((S.armsA[i.val]'hi).2.2[j.val]'hj).2[k.val]'hk

/-- Decidable list of `(vertex_label, parent_label)` pairs for a `CapSpec`. -/
def CapSpec.pairs (S : CapSpec) : List (Nat × Nat) :=
  (S.lam, S.lam) ::
  ((S.armsB.flatMap fun b =>
      (b.1, S.lam) :: b.2.map (fun x => (x, b.1))) ++
   (S.armsA.flatMap fun a =>
      (a.1, S.lam) ::
      (a.2.1.map (fun w => (w, a.1)) ++
       a.2.2.flatMap (fun s => (s.1, a.1) :: s.2.map (fun z => (z, s.1))))))

def CapSpec.check (S : CapSpec) : Bool :=
  let ps := S.pairs
  let vs := ps.map Prod.fst
  let ws := ps.map (fun p => if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2)
  let okB := S.armsB.all fun b => decide (S.lam < b.1) && b.2.all (fun x => decide (x ≤ S.lam))
  let okA := S.armsA.all fun a =>
    decide (S.lam < a.1) &&
    a.2.1.all (fun w => decide (w ≤ S.lam)) &&
    a.2.2.all (fun s => decide (s.1 ≤ S.lam) && s.2.all (fun z => decide (S.lam < z)))
  let okEdges := ps.length == S.n + 1
  let okV := (List.range (S.n + 1)).all (fun j => vs.contains j)
  let okW := (List.range (S.n + 1)).all (fun d => ws.contains d)
  okB && okA && okEdges && okV && okW

private theorem natDist_eq_if (a b : Nat) :
    (if a ≤ b then b - a else a - b) = natDist a b := by
  unfold natDist; split <;> omega

private theorem capSpec_pair_at (S : CapSpec) (p : Nat × Nat) (hp : p ∈ S.pairs) :
    At S.label p.2 p.1 := by
  simp only [CapSpec.pairs, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_map] at hp
  rcases hp with rfl | ⟨b, hb, hbp⟩ | ⟨a, ha, hap⟩
  · exact ⟨.center, rfl, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hjT : j < S.toTree.starsB.length := by dsimp [CapSpec.toTree]; rwa [List.length_map]
    rcases hbp with rfl | ⟨x, hx, rfl⟩
    · exact ⟨.bRoot ⟨j, hjT⟩, rfl, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hkT : k < S.toTree.starsB[j]'hjT :=
        Nat.lt_of_lt_of_eq hk (getElem_map_eq (fun b : ArmBSpec => b.2.length) S.armsB j hjT).symm
      exact ⟨.bLeaf ⟨j, hjT⟩ ⟨k, hkT⟩, rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hiT : i < S.toTree.branchesA.length := by dsimp [CapSpec.toTree]; rwa [List.length_pmap]
    have hpm := getElem_pmap_eq S i hiT
    rcases hap with rfl | ⟨w, hw, rfl⟩ | ⟨s, hs, hsp⟩
    · exact ⟨.aRoot ⟨i, hiT⟩, rfl, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have hkT : k < (S.toTree.branchesA[i]'hiT).p :=
        Nat.lt_of_lt_of_eq hk (congrArg BranchA.p hpm).symm
      exact ⟨.aL2Leaf ⟨i, hiT⟩ ⟨k, hkT⟩, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have hj_map : j < ((S.armsA[i]'hi).2.2.map (fun s : StarSpec => s.2.length)).length := by
        rwa [List.length_map]
      have hjT : j < (S.toTree.branchesA[i]'hiT).stars.length :=
        Nat.lt_of_lt_of_eq hj_map (congrArg (fun b : BranchA => b.stars.length) hpm).symm
      rcases hsp with rfl | ⟨z, hz, rfl⟩
      · exact ⟨.aL2Star ⟨i, hiT⟩ ⟨j, hjT⟩, rfl, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
        have hk_map := Nat.lt_of_lt_of_eq hk
          (getElem_map_eq (fun s : StarSpec => s.2.length) (S.armsA[i]'hi).2.2 j hj_map).symm
        have hkT : k < (S.toTree.branchesA[i]'hiT).stars[j]'hjT :=
          lt_stars_getElem_eq hpm.symm hj_map hjT hk_map
        exact ⟨.aL3Leaf ⟨i, hiT⟩ ⟨j, hjT⟩ ⟨k, hkT⟩, rfl, rfl⟩

theorem capSpec_numEdges_eq (S : CapSpec) : S.toTree.numEdges + 1 = S.pairs.length := by
  have hB : ∀ bs : List ArmBSpec,
      (bs.flatMap fun b => (b.1, S.lam) :: b.2.map (fun x => (x, b.1))).length =
      ((bs.map fun b => b.2.length).map fun t => 1 + t).sum := by
    intro bs; induction bs with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons, ih]; omega
  have hS : ∀ (al : Nat) (ss : List StarSpec),
      (ss.flatMap fun s => (s.1, al) :: s.2.map (fun z => (z, s.1))).length =
      ss.length + (ss.map fun s => s.2.length).sum := by
    intro al ss; induction ss with
    | nil => rfl
    | cons s ss ih => simp [List.flatMap_cons, ih]; omega
  have hA : ∀ (as : List ArmASpec) (ha : ∀ a ∈ as, a.2.2 ≠ [] ∧ ∀ s ∈ a.2.2, 1 ≤ s.2.length),
      (as.flatMap fun a =>
        (a.1, S.lam) ::
        (a.2.1.map (fun w => (w, a.1)) ++
         a.2.2.flatMap (fun s => (s.1, a.1) :: s.2.map (fun z => (z, s.1))))).length =
      ((as.pmap mkCapBranchA ha).map BranchA.numEdges).sum := by
    intro as; induction as with
    | nil => intro _; rfl
    | cons a as ih =>
      intro ha
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_map, List.pmap, List.map_cons, List.sum_cons, mkCapBranchA,
        BranchA.numEdges, BranchA.numL2, BranchA.numL3]
      rw [hS a.1 a.2.2, ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
      omega
  dsimp [CapSpec.toTree, RootedH3Tree.numEdges, CapSpec.pairs]
  simp only [List.length_append]
  rw [hB, hA S.armsA S.armsA_ok]
  omega

/-- Generic soundness of `CapSpec.check`: `S.check = true` implies `IsThresholdAlpha`. -/
theorem capSpec_isThresholdAlpha (S : CapSpec) (hc : S.check = true) :
    IsThresholdAlpha S.toTree S.label S.lam := by
  dsimp [CapSpec.check] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_eq_mem,
    List.mem_range, beq_iff_eq, List.mem_map] at hc
  rcases hc with ⟨⟨⟨⟨hokB, hokA⟩, hlen⟩, hokV⟩, hokW⟩
  have hn : S.toTree.numEdges = S.n := by
    have := capSpec_numEdges_eq S; omega
  refine ⟨?_, ?_, by simp [CapSpec.label], ?_, ?_⟩
  · intro j hj
    rw [hn] at hj
    obtain ⟨p, hp, rfl⟩ := hokV j (by omega)
    exact (at_hits (capSpec_pair_at S p hp)).1
  · intro d hd
    rw [hn] at hd
    obtain ⟨p, hp, hpd⟩ := hokW d (by omega)
    rw [natDist_eq_if] at hpd
    rw [← hpd]
    exact (at_hits (capSpec_pair_at S p hp)).2
  · intro v hv
    cases v with
    | center => exact Nat.le_refl _
    | l1Leaf _ | bRoot _ | aRoot _ | aL3Leaf _ _ _ => simp [H3Vertex.depth] at hv
    | bLeaf j k =>
      exact (hokB _ (List.getElem_mem (lt_of_lt_map j.isLt))).2 _ (List.getElem_mem _)
    | aL2Leaf i k =>
      exact (hokA _ (List.getElem_mem (lt_of_lt_pmap i.isLt))).1.2 _ (List.getElem_mem _)
    | aL2Star i j =>
      exact ((hokA _ (List.getElem_mem (lt_of_lt_pmap i.isLt))).2 _ (List.getElem_mem _)).1
  · intro v hv
    cases v with
    | center | bLeaf _ _ | aL2Leaf _ _ | aL2Star _ _ => simp [H3Vertex.depth] at hv
    | l1Leaf i => exact False.elim (Nat.not_lt_zero i.val i.isLt)
    | bRoot j =>
      exact (hokB _ (List.getElem_mem (lt_of_lt_map j.isLt))).1
    | aRoot i =>
      exact (hokA _ (List.getElem_mem (lt_of_lt_pmap i.isLt))).1.1
    | aL3Leaf i j k =>
      exact ((hokA _ (List.getElem_mem (lt_of_lt_pmap i.isLt))).2 _ (List.getElem_mem _)).2 _
        (List.getElem_mem _)

private theorem capSpec_numEdges_of_check (S : CapSpec) (hc : S.check = true) :
    S.toTree.numEdges = S.n := by
  dsimp [CapSpec.check] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have := capSpec_numEdges_eq S; omega

/-- `U2_cap` (24 edges, `fc = 14`): `([1^2, 0^2], [1^4, 0^2]; [0^2], [0^2])`.
    Head arm `[1^2, 0^2]` is labeled `24 = n` to support `+q` inflation directly. -/
def u2CapSpec : CapSpec where
  n := 24
  lam := 14
  armsA := [
    (24, [5, 6], [(0, [21]), (1, [23])]),
    (18, [9, 11], [(2, [22]), (3, [20]), (4, [17]), (10, [16])])
  ]
  armsB := [(15, [12, 13]), (19, [7, 8])]
  armsA_ok := by decide
  armsB_ok := by decide

/-- `U2_3cap` (13 edges, `fc = 8`): `([1^2, 0^2]; [0^2], [0^2])`.
    Head arm `[1^2, 0^2]` is labeled `13 = n` to support `+q` inflation directly. -/
def u2_3CapSpec : CapSpec where
  n := 13
  lam := 8
  armsA := [(13, [3, 6], [(0, [12]), (2, [11])])]
  armsB := [(9, [1, 5]), (10, [4, 7])]
  armsA_ok := by decide
  armsB_ok := by decide

/-- `V_cap` (18 edges, `fc = 10`): `([1^4, 0^2], [1^2, 0^2])`. -/
def vCapSpec : CapSpec where
  n := 18
  lam := 10
  armsA := [
    (17, [3, 4], [(0, [18]), (1, [13]), (2, [12]), (6, [15])]),
    (11, [5, 7], [(8, [16]), (9, [14])])
  ]
  armsB := []
  armsA_ok := by decide
  armsB_ok := by decide

/-- `V_cap_eq4` (16 edges, `fc = 8`): `([1^2, 0^2], [1^4])`.
    Head arm `[1^2, 0^2]` is labeled `16 = n` to support `+q` inflation directly. -/
def vCapEq4Spec : CapSpec where
  n := 16
  lam := 8
  armsA := [
    (16, [3, 5], [(0, [14]), (1, [13])]),
    (9, [], [(2, [12]), (4, [10]), (6, [15]), (7, [11])])
  ]
  armsB := []
  armsA_ok := by decide
  armsB_ok := by decide

def u2Cap : RootedH3Tree := u2CapSpec.toTree
def u2_3Cap : RootedH3Tree := u2_3CapSpec.toTree
def vCap : RootedH3Tree := vCapSpec.toTree
def vCapEq4 : RootedH3Tree := vCapEq4Spec.toTree

private theorem u2Cap_check : u2CapSpec.check = true := by decide
private theorem u2_3Cap_check : u2_3CapSpec.check = true := by decide
private theorem vCap_check : vCapSpec.check = true := by decide
private theorem vCapEq4_check : vCapEq4Spec.check = true := by decide

theorem u2Cap_isThresholdAlpha : IsThresholdAlpha u2Cap u2CapSpec.label 14 :=
  capSpec_isThresholdAlpha u2CapSpec u2Cap_check

theorem u2_3Cap_isThresholdAlpha : IsThresholdAlpha u2_3Cap u2_3CapSpec.label 8 :=
  capSpec_isThresholdAlpha u2_3CapSpec u2_3Cap_check

theorem vCap_isThresholdAlpha : IsThresholdAlpha vCap vCapSpec.label 10 :=
  capSpec_isThresholdAlpha vCapSpec vCap_check

theorem vCapEq4_isThresholdAlpha : IsThresholdAlpha vCapEq4 vCapEq4Spec.label 8 :=
  capSpec_isThresholdAlpha vCapEq4Spec vCapEq4_check

theorem u2Cap_numEdges : u2Cap.numEdges = 24 := capSpec_numEdges_of_check u2CapSpec u2Cap_check
theorem u2_3Cap_numEdges : u2_3Cap.numEdges = 13 := capSpec_numEdges_of_check u2_3CapSpec u2_3Cap_check
theorem vCap_numEdges : vCap.numEdges = 18 := capSpec_numEdges_of_check vCapSpec vCap_check
theorem vCapEq4_numEdges : vCapEq4.numEdges = 16 := capSpec_numEdges_of_check vCapEq4Spec vCapEq4_check

/-- Head branch `(2, [1, 1])` of `u2Cap`, `u2_3Cap`, and `vCapEq4`. -/
def branch1100 : BranchA := ⟨2, [1, 1], by decide, by decide⟩
/-- Second branch `(2, [1, 1, 1, 1])` of `u2Cap` and `vCap`. -/
def branch111100 : BranchA := ⟨2, [1, 1, 1, 1], by decide, by decide⟩
/-- Second branch `(0, [1, 1, 1, 1])` of `vCapEq4`. -/
def branch1111 : BranchA := ⟨0, [1, 1, 1, 1], by decide, by decide⟩

def u2CapTail : RootedH3Tree := ⟨[branch111100], [2, 2], by decide, 0⟩
def u2_3CapTail : RootedH3Tree := ⟨[], [2, 2], by decide, 0⟩
def vCapEq4Tail : RootedH3Tree := ⟨[branch1111], [], by decide, 0⟩

/-- `U2_cap` inflated by `q ≥ 0` extra `L₂`-leaves on `[1, 1, 0^{2+q}]`. -/
def u2CapInfl (q : Nat) : RootedH3Tree := prepend (inflateBranch branch1100 q) u2CapTail
/-- `U2_3cap` inflated by `q ≥ 0` extra `L₂`-leaves on `[1, 1, 0^{2+q}]`. -/
def u2_3CapInfl (q : Nat) : RootedH3Tree := prepend (inflateBranch branch1100 q) u2_3CapTail
/-- `V_cap_eq4` inflated by `q ≥ 0` extra `L₂`-leaves on `[1, 1, 0^{2+q}]`. -/
def vCapEq4Infl (q : Nat) : RootedH3Tree := prepend (inflateBranch branch1100 q) vCapEq4Tail

private theorem branchA_eq {b1 b2 : BranchA} (hp : b1.p = b2.p) (hs : b1.stars = b2.stars) :
    b1 = b2 := by
  cases b1; cases b2; simp only at hp hs; subst hp; subst hs; rfl

private theorem rootedH3_eq {T1 T2 : RootedH3Tree}
    (ha : T1.branchesA = T2.branchesA) (hb : T1.starsB = T2.starsB)
    (hc : T1.centerLeaves = T2.centerLeaves) : T1 = T2 := by
  cases T1; cases T2; simp only at ha hb hc; subst ha; subst hb; subst hc; rfl

private theorem u2Cap_eq : u2CapSpec.toTree = prepend branch1100 u2CapTail := by
  apply rootedH3_eq
  · simp only [u2CapSpec, CapSpec.toTree, prepend, u2CapTail, List.pmap, List.cons.injEq, and_true]
    exact ⟨branchA_eq rfl rfl, branchA_eq rfl rfl⟩
  · rfl
  · rfl

private theorem u2_3Cap_eq : u2_3CapSpec.toTree = prepend branch1100 u2_3CapTail := by
  apply rootedH3_eq
  · simp only [u2_3CapSpec, CapSpec.toTree, prepend, u2_3CapTail, List.pmap, List.cons.injEq, and_true]
    exact branchA_eq rfl rfl
  · rfl
  · rfl

private theorem vCapEq4_eq : vCapEq4Spec.toTree = prepend branch1100 vCapEq4Tail := by
  apply rootedH3_eq
  · simp only [vCapEq4Spec, CapSpec.toTree, prepend, vCapEq4Tail, List.pmap, List.cons.injEq, and_true]
    exact ⟨branchA_eq rfl rfl, branchA_eq rfl rfl⟩
  · rfl
  · rfl

theorem u2CapInfl_isThresholdAlpha (q : Nat) :
    ∃ f, IsThresholdAlpha (u2CapInfl q) f (14 + q) := by
  have hhead : u2CapSpec.label (.aRoot ⟨0, by simp [u2CapSpec, CapSpec.toTree]⟩) = 24 := by
    simp [CapSpec.label, u2CapSpec]
  have hn := u2Cap_numEdges
  have hta := u2Cap_isThresholdAlpha
  have heq : u2Cap = prepend branch1100 u2CapTail := u2Cap_eq
  generalize hg : u2CapSpec.label = f at hta hhead
  cases heq
  exact ⟨inflateLabel branch1100 u2CapTail f q,
    inflateHead_isThresholdAlpha branch1100 u2CapTail hta (hhead.trans hn.symm) q⟩

theorem u2_3CapInfl_isThresholdAlpha (q : Nat) :
    ∃ f, IsThresholdAlpha (u2_3CapInfl q) f (8 + q) := by
  have hhead : u2_3CapSpec.label (.aRoot ⟨0, by simp [u2_3CapSpec, CapSpec.toTree]⟩) = 13 := by
    simp [CapSpec.label, u2_3CapSpec]
  have hn := u2_3Cap_numEdges
  have hta := u2_3Cap_isThresholdAlpha
  have heq : u2_3Cap = prepend branch1100 u2_3CapTail := u2_3Cap_eq
  generalize hg : u2_3CapSpec.label = f at hta hhead
  cases heq
  exact ⟨inflateLabel branch1100 u2_3CapTail f q,
    inflateHead_isThresholdAlpha branch1100 u2_3CapTail hta (hhead.trans hn.symm) q⟩

theorem vCapEq4Infl_isThresholdAlpha (q : Nat) :
    ∃ f, IsThresholdAlpha (vCapEq4Infl q) f (8 + q) := by
  have hhead : vCapEq4Spec.label (.aRoot ⟨0, by simp [vCapEq4Spec, CapSpec.toTree]⟩) = 16 := by
    simp [CapSpec.label, vCapEq4Spec]
  have hn := vCapEq4_numEdges
  have hta := vCapEq4_isThresholdAlpha
  have heq : vCapEq4 = prepend branch1100 vCapEq4Tail := vCapEq4_eq
  generalize hg : vCapEq4Spec.label = f at hta hhead
  cases heq
  exact ⟨inflateLabel branch1100 vCapEq4Tail f q,
    inflateHead_isThresholdAlpha branch1100 vCapEq4Tail hta (hhead.trans hn.symm) q⟩

/-! ## 5. `ShiftReflect` Gluing & Unconditional `V_m`, `U_{2,m}` (All `m ≥ 4`) -/

/-- **Theorem (`alphaGlue_shiftReflect_cap_graceful`)**:
    Gluing any threshold α-labeled cap `T1` (`f1 .center = lam`) onto any `ShiftReflect`
    `SRPart a (b0 :: bs) 0` core (with `2h` `L₂`-leaves on `b0` and `r ≥ 0` center leaves)
    gives a diameter-6 graceful tree whenever `2 ≤ T1.branchesA.length + (1 + bs.length + a.length)`. -/
theorem alphaGlue_shiftReflect_cap_graceful
    {T1 : RootedH3Tree} {f1 : H3Vertex T1 → Nat} {lam : Nat}
    (h1 : IsThresholdAlpha T1 f1 lam)
    (a : List Nat) (b0 : Nat) (bs : List Nat) (h r : Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb0 : 1 ≤ b0) (hbs : ∀ y ∈ bs, 1 ≤ y)
    (hlen : 1 + bs.length = a.length ∨ 1 + bs.length = a.length + 1)
    (hD : 2 ≤ T1.branchesA.length + (addCenterLeaves (srEvenTree a b0 bs h) r).branchesA.length)
    (S : SRPart a (b0 :: bs) 0) :
    let T := glueAtCenterDiam6 T1 (addCenterLeaves (srEvenTree a b0 bs h) r) hD
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    ∃ f : H3Vertex T.toRootedH3Tree → Fin (T.toRootedH3Tree.numEdges + 1),
      IsGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph f ∧ (f .center).val = lam := by
  let T := glueAtCenterDiam6 T1 (addCenterLeaves (srEvenTree a b0 bs h) r) hD
  refine ⟨T.hasDiameter6, ?_⟩
  obtain ⟨f0, hf0, _, hc0, _, _⟩ := sr_even_shift_graceful a b0 bs h ha hb0 hbs hlen S
  exact alphaGlue_center_graceful h1 ⟨f0, hf0, hc0⟩ r

/-- Alternating split of the `count` descending even integers `top, top - 2, ..., top - 2*(count - 1)`
    into `(b, a)` with `b₀ ≥ a₀ ≥ b₁ ≥ a₁ ≥ ...`. -/
def descEvenSplit (top : Nat) : Nat → List Nat × List Nat
  | 0 => ([], [])
  | 1 => ([top], [])
  | c + 2 =>
      let p := descEvenSplit (top - 4) c
      (top :: p.1, (top - 2) :: p.2)

private theorem descEvenSplit_head_le (top c : Nat) :
    ∀ y ∈ (descEvenSplit top c).1.head?, y ≤ top := by
  cases c with
  | zero => simp [descEvenSplit]
  | succ c =>
    cases c with
    | zero => simp [descEvenSplit]
    | succ c => simp [descEvenSplit]

private theorem descEvenSplit_interleaved (top : Nat) :
    ∀ c, top % 2 = 0 → 2 * c ≤ top →
      InterleavedEven (descEvenSplit top c).1 (descEvenSplit top c).2
  | 0, _, _ => InterleavedEven.nil
  | 1, hev, _ => InterleavedEven.single top hev
  | c + 2, hev, hle => by
    dsimp [descEvenSplit]
    apply InterleavedEven.cons top (top - 2) _ _ hev (by omega) (by omega)
    · intro y hy; have := descEvenSplit_head_le (top - 4) c y hy; omega
    · exact descEvenSplit_interleaved (top - 4) c (by omega) (by omega)

private theorem descEvenSplit_len (top : Nat) :
    ∀ c, (descEvenSplit top c).1.length + (descEvenSplit top c).2.length = c ∧
      ((descEvenSplit top c).1.length = (descEvenSplit top c).2.length ∨
       (descEvenSplit top c).1.length = (descEvenSplit top c).2.length + 1)
  | 0 => by simp [descEvenSplit]
  | 1 => by simp [descEvenSplit]
  | c + 2 => by
    have ⟨hs, hd⟩ := descEvenSplit_len (top - 4) c
    simp only [descEvenSplit, List.length_cons]; omega

private theorem descEvenSplit_mem_iff (top : Nat) :
    ∀ c, top % 2 = 0 → 2 * c ≤ top + 2 →
      ∀ x, (x ∈ (descEvenSplit top c).1 ∨ x ∈ (descEvenSplit top c).2) ↔
        x % 2 = 0 ∧ top + 2 ≤ x + 2 * c ∧ x ≤ top
  | 0, _, _, x => by simp [descEvenSplit]; omega
  | 1, hev, _, x => by simp [descEvenSplit]; omega
  | c + 2, hev, hle, x => by
    have ih := descEvenSplit_mem_iff (top - 4) c (by omega) (by omega) x
    simp only [descEvenSplit, List.mem_cons]
    constructor
    · intro h
      rcases h with (rfl | hb) | (rfl | ha)
      · omega
      · have := ih.mp (Or.inl hb); omega
      · omega
      · have := ih.mp (Or.inr ha); omega
    · intro ⟨hxe, hlo, hhi⟩
      by_cases h1 : x = top
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : x = top - 2
        · exact Or.inr (Or.inl h2)
        · rcases ih.mpr ⟨hxe, by omega, by omega⟩ with hb | ha
          · exact Or.inl (Or.inr hb)
          · exact Or.inr (Or.inr ha)

private theorem descEvenSplit_pos (top c : Nat) (hev : top % 2 = 0) (hlo : 2 * c ≤ top) :
    (∀ x ∈ (descEvenSplit top c).1, 1 ≤ x) ∧ (∀ x ∈ (descEvenSplit top c).2, 1 ≤ x) := by
  have hiff := descEvenSplit_mem_iff top c hev (by omega)
  constructor
  · intro x hx; have := (hiff x).mp (Or.inl hx); omega
  · intro x hx; have := (hiff x).mp (Or.inr hx); omega

/-- Pure-`s=1` staircase core `T_0(m) = ([1]^4, [1]^6, ..., [1]^{2m-2})` for `m ≥ 4`,
    ordered as `srEvenTree` of `descEvenSplit (2*(m-1)) (m-2)`. -/
def staircaseCore (m : Nat) : RootedH3Tree :=
  let p := descEvenSplit (2 * (m - 1) - 4) (m - 4)
  srEvenTree ((2 * (m - 1) - 2) :: p.2) (2 * (m - 1)) p.1 0

theorem staircaseCore_zeroCentered (m : Nat) (hm : 4 ≤ m) :
    HasZeroCenteredGraceful (staircaseCore m).numEdges (staircaseCore m).toGraph .center := by
  let top := 2 * (m - 1)
  have hev : top % 2 = 0 := by dsimp [top]; omega
  have hle : 2 * ((m - 4) + 2) ≤ top := by dsimp [top]; omega
  have hint := descEvenSplit_interleaved top ((m - 4) + 2) hev hle
  have ⟨_, hlen⟩ := descEvenSplit_len top ((m - 4) + 2)
  have ⟨hpb, hpa⟩ := descEvenSplit_pos top ((m - 4) + 2) hev hle
  dsimp [descEvenSplit] at hint hlen hpb hpa
  have hb0 : 1 ≤ top := hpb top List.mem_cons_self
  have hbs : ∀ y ∈ (descEvenSplit (top - 4) (m - 4)).1, 1 ≤ y :=
    fun y hy => hpb y (List.mem_cons_of_mem _ hy)
  have hlen' : 1 + (descEvenSplit (top - 4) (m - 4)).1.length =
        ((top - 2) :: (descEvenSplit (top - 4) (m - 4)).2).length ∨
      1 + (descEvenSplit (top - 4) (m - 4)).1.length =
        ((top - 2) :: (descEvenSplit (top - 4) (m - 4)).2).length + 1 := by
    simp only [List.length_cons] at hlen ⊢; omega
  have S := peel_even_d0 ((top - 2) :: (descEvenSplit (top - 4) (m - 4)).2)
    (top :: (descEvenSplit (top - 4) (m - 4)).1) hint
  obtain ⟨f0, hf0, _, hc0, _, _⟩ :=
    sr_even_shift_graceful _ top _ 0 hpa hb0 hbs hlen' S
  exact ⟨f0, hf0, hc0⟩

theorem staircaseCore_arms_mem (m : Nat) (hm : 4 ≤ m) (x : Nat) :
    let top := 2 * (m - 1)
    let p := descEvenSplit (top - 4) (m - 4)
    (x ∈ top :: p.1 ∨ x ∈ (top - 2) :: p.2) ↔ (x % 2 = 0 ∧ 4 ≤ x ∧ x ≤ 2 * (m - 1)) := by
  dsimp only
  have h := descEvenSplit_mem_iff (2 * (m - 1)) ((m - 4) + 2) (by omega) (by omega) x
  dsimp [descEvenSplit] at h
  rw [h]; omega

theorem staircaseCore_arms_count (m : Nat) (hm : 4 ≤ m) :
    let top := 2 * (m - 1)
    let p := descEvenSplit (top - 4) (m - 4)
    (top :: p.1).length + ((top - 2) :: p.2).length = m - 2 := by
  dsimp only
  have ⟨hs, _⟩ := descEvenSplit_len (2 * (m - 1) - 4) (m - 4)
  simp only [List.length_cons]; omega

/-- Witness tree `V_m` (`m ≥ 4`, even or odd) with `r ≥ 0` center leaves:
    `([1^4, 0^2], [1^2, 0^2])` glued onto `([1]^4, [1]^6, ..., [1]^{2m-2})`. -/
def vmDiam6 (m r : Nat) : Diam6Tree :=
  glueAtCenterDiam6 vCap (addCenterLeaves (staircaseCore m) r) (by
    have hv : vCap.branchesA.length = 2 := by dsimp [vCap, CapSpec.toTree]; rw [List.length_pmap]; rfl
    omega)

/-- Witness tree `U_{2,m}(q)` (`m ≥ 4`, even or odd) with `q ≥ 0` extra `L₂`-leaves on
    `[1, 1, 0^{2+q}]` and `r ≥ 0` center leaves (`q = r = 0` gives standard `U_{2,m}`). -/
def u2mDiam6 (m q r : Nat) : Diam6Tree :=
  glueAtCenterDiam6 (u2CapInfl q) (addCenterLeaves (staircaseCore m) r) (by
    dsimp [u2CapInfl, u2CapTail, prepend]; simp)

/-- **Headline Theorem (`alphaGlue_Vm_graceful`)**:
    For **every** integer `m ≥ 4` (even and odd) and every `r ≥ 0`, `V_m + r` center leaves
    has exact diameter 6 and admits a graceful labeling (with center label `10`). -/
theorem alphaGlue_Vm_graceful (m r : Nat) (hm : 4 ≤ m) :
    HasDiameter6 (vmDiam6 m r).toRootedH3Tree.toGraph ∧
    ∃ f : H3Vertex (vmDiam6 m r).toRootedH3Tree → Fin ((vmDiam6 m r).toRootedH3Tree.numEdges + 1),
      IsGraceful (vmDiam6 m r).toRootedH3Tree.numEdges (vmDiam6 m r).toRootedH3Tree.toGraph f ∧
      (f .center).val = 10 :=
  ⟨(vmDiam6 m r).hasDiameter6,
   alphaGlue_center_graceful vCap_isThresholdAlpha (staircaseCore_zeroCentered m hm) r⟩

/-- **Headline Theorem (`alphaGlue_U2m_graceful`)**:
    For **every** integer `m ≥ 4` (even and odd, including `m = 4` and all odd `m` at `r = 0`)
    and all `q, r ≥ 0`, `U_{2,m}(q) + r` center leaves has exact diameter 6 and admits a
    graceful labeling (with center label `14 + q`). -/
theorem alphaGlue_U2m_graceful (m q r : Nat) (hm : 4 ≤ m) :
    HasDiameter6 (u2mDiam6 m q r).toRootedH3Tree.toGraph ∧
    ∃ f : H3Vertex (u2mDiam6 m q r).toRootedH3Tree → Fin ((u2mDiam6 m q r).toRootedH3Tree.numEdges + 1),
      IsGraceful (u2mDiam6 m q r).toRootedH3Tree.numEdges (u2mDiam6 m q r).toRootedH3Tree.toGraph f ∧
      (f .center).val = 14 + q := by
  obtain ⟨fc, hfc⟩ := u2CapInfl_isThresholdAlpha q
  exact ⟨(u2mDiam6 m q r).hasDiameter6,
    alphaGlue_center_graceful hfc (staircaseCore_zeroCentered m hm) r⟩

/-- Generalized `U2_3cap(q)` theorem over any `0`-centered core `T0` with `≥ 1` deep arm. -/
theorem alphaGlue_U2_3cap_graceful {T0 : RootedH3Tree} (q r : Nat)
    (hD : 1 ≤ T0.branchesA.length)
    (h0 : HasZeroCenteredGraceful T0.numEdges T0.toGraph .center) :
    let T := glueAtCenterDiam6 (u2_3CapInfl q) (addCenterLeaves T0 r) (by
      have : (u2_3CapInfl q).branchesA.length = 1 := rfl
      have : (addCenterLeaves T0 r).branchesA.length = T0.branchesA.length := rfl
      omega)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    ∃ f : H3Vertex T.toRootedH3Tree → Fin (T.toRootedH3Tree.numEdges + 1),
      IsGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph f ∧ (f .center).val = 8 + q := by
  obtain ⟨fc, hfc⟩ := u2_3CapInfl_isThresholdAlpha q
  exact ⟨Diam6Tree.hasDiameter6 _, alphaGlue_center_graceful hfc h0 r⟩

/-- Generalized `V_cap_eq4(q)` theorem over any `0`-centered core `T0`. -/
theorem alphaGlue_VcapEq4_graceful {T0 : RootedH3Tree} (q r : Nat)
    (h0 : HasZeroCenteredGraceful T0.numEdges T0.toGraph .center) :
    let T := glueAtCenterDiam6 (vCapEq4Infl q) (addCenterLeaves T0 r) (by
      dsimp [vCapEq4Infl, vCapEq4Tail, prepend]; simp)
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    ∃ f : H3Vertex T.toRootedH3Tree → Fin (T.toRootedH3Tree.numEdges + 1),
      IsGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph f ∧ (f .center).val = 8 + q := by
  obtain ⟨fc, hfc⟩ := vCapEq4Infl_isThresholdAlpha q
  exact ⟨Diam6Tree.hasDiameter6 _, alphaGlue_center_graceful hfc h0 r⟩

end AlphaGlue
end GracefulDiam6
