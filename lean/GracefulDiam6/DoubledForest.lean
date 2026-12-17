/-
  GracefulDiam6.DoubledForest
  ===========================
  Pure Lean 4.36.0 formalization (zero external dependencies) of Method Group 2:

  1. Universal Diameter-≤-4 Graceful & Zero-at-Any-Star Theorems (`mkDiam4Tree`,
     `diam4_odd_sorted`, `diam4_zero_center`, `diam4_max_center`, `diam4_zero_bRoot`,
     `diam4_max_bRoot`, `diam4_graceful`), combining `Stage2.stage2Right` with
     `KCutClosure` endpoint promotions (`extAtCenter`, `extAtBRootHead`, `extAtL1Leaf`).
  2. Parity-Doubled / Reflected Arithmetic & Master Multi-Arm Doubled-Forest
     Superposition Theorem (`doubled_forest_graceful`), covering even doubled arms
     `2g(v)`, odd reflected arms `cs - 2g(v)`, odd translated arms `2(g(v) + t) + 1`,
     and bipartite cross-parity odd-difference completions.
  3. Closed-form Broersma-Hoede (`bh_odd_contree_graceful`, `n = 2m_c + 1`) and
     Generalized Burzio-Ferrarese (`bh_even_contree_graceful`, `n = 2m_c`) contree
     theorems via the diagonal odd-weight bijection `bh_diag_odd_hit`.
  4. Inductive Two-End Peeling + Shifted Corona Odd-Completion (`PeelCorona`,
     `peel_corona_sound`, `peel_corona_graceful`) with unconditional `[L, R]` and
     `[L + 1, R + 1]` shifted-corona bijections (`corona_shift0_odd_hit`,
     `corona_shift1_odd_hit`).
  5. Three unconditional infinite sparse Diameter-6 families (`coronaDiam4_graceful`,
     `nearCoronaCenter_graceful`, `nearCoronaBRoot_graceful`).
-/

import GracefulDiam6.Stage2
import GracefulDiam6.KCutClosure

namespace GracefulDiam6
namespace DoubledForest

open IntervalCover

private theorem cast_graceful {V : Type} {n₁ n₂ : Nat} (hn : n₁ = n₂)
    {G : SimpleGraph V} {f : V → Fin (n₂ + 1)} (hf : IsGraceful n₂ G f) :
    ∃ f' : V → Fin (n₁ + 1), IsGraceful n₁ G f' ∧ ∀ v : V, (f' v).val = (f v).val := by
  subst hn
  exact ⟨f, hf, fun _ => rfl⟩

/-! ## 1. Universal Diameter-≤-4 Graceful & Zero-at-Any-Star Theorems -/

/-- Canonical diameter-≤-4 tree `(c; B_1, ..., B_k; l_1, ..., l_r)` represented as a
    `RootedH3Tree` with `branchesA = []`. -/
def mkDiam4Tree (r : Nat) (stars : List Nat) (hpos : ∀ s ∈ stars, 1 ≤ s) : RootedH3Tree where
  branchesA := []
  starsB := stars
  starsB_pos := hpos
  centerLeaves := r

private theorem list_map_one_add_sum :
    ∀ (l : List Nat), (l.map (fun t => 1 + t)).sum = l.length + l.sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ih := list_map_one_add_sum xs
    omega

theorem mkDiam4Tree_numEdges (r : Nat) (stars : List Nat) (hpos : ∀ s ∈ stars, 1 ≤ s) :
    (mkDiam4Tree r stars hpos).numEdges = r + stars.length + stars.sum := by
  unfold mkDiam4Tree RootedH3Tree.numEdges
  simp [list_map_one_add_sum]
  omega

/-- Direct `IsGraceful` version of `RootedH3Tree.iso_of_parentTree`: returns `IsGraceful`
    on `φ` itself so exact vertex values of `φ` are preserved definitionally. -/
private theorem isGraceful_of_parentTree (T : RootedH3Tree)
    (G : GracefulParentTree T.numEdges) (φ : H3Vertex T → Fin (T.numEdges + 1))
    (hroot : φ .center = G.root)
    (hneroot : ∀ v : H3Vertex T, v ≠ .center → φ v ≠ G.root)
    (hpar : ∀ v : H3Vertex T, v ≠ .center → G.par (φ v) = φ v.parent)
    (hsib : ∀ u v : H3Vertex T, u ≠ .center → v ≠ .center →
      u.parent = v.parent → φ u = φ v → u = v) :
    IsGraceful T.numEdges T.toGraph φ := by
  have hinj : Function.Injective φ :=
    H3Vertex.injective_of_sibling_injective G φ hroot hneroot hpar hsib
  have hbij : Bijective φ := bijective_of_injective_equiv T.vertexEquiv hinj
  let eqv : Equiv (H3Vertex T) (Fin (T.numEdges + 1)) :=
    { toFun := φ
      invFun := fun y => Classical.choose (hbij.2 y)
      left_inv := fun x => hbij.1 (Classical.choose_spec (hbij.2 (φ x)))
      right_inv := fun y => Classical.choose_spec (hbij.2 y) }
  let iso : GraphIso T.toGraph G.toParentTree.toGraph :=
    { equiv := eqv
      map_adj := fun u v => by
        constructor
        · intro hadj
          rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
          · exact Or.inl ⟨hneroot u hu, hpar u hu⟩
          · exact Or.inr ⟨hneroot v hv, hpar v hv⟩
        · intro hadj
          dsimp [eqv] at hadj
          rcases hadj with ⟨hu, hpeq⟩ | ⟨hv, hpeq⟩
          · have hu' : u ≠ .center := fun h => hu (by rw [h, hroot])
            exact Or.inl ⟨hu', hinj ((hpar u hu').symm.trans hpeq)⟩
          · have hv' : v ≠ .center := fun h => hv (by rw [h, hroot])
            exact Or.inr ⟨hv', hinj ((hpar v hv').symm.trans hpeq)⟩ }
  exact iso.preserves_isGraceful G.isGraceful_id

/-- Pure star `K_{1, r}` (`stars = []`): `.center` has label `0` and leaf `idx` has `idx + 1`. -/
theorem diam4_pure_star (r : Nat) :
    let T := mkDiam4Tree r [] (by simp)
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (f .center).val = 0 ∧
      (∀ idx : Fin r, (f (.l1Leaf idx)).val = idx.val + 1) := by
  let T := mkDiam4Tree r [] (by simp)
  have hn : T.numEdges = r := by rw [mkDiam4Tree_numEdges]; simp
  let fRaw : H3Vertex T → Nat
    | .center => 0
    | .l1Leaf idx => idx.val + 1
    | .bRoot j => absurd j.isLt (Nat.not_lt_zero _)
    | .bLeaf j _ => absurd j.isLt (Nat.not_lt_zero _)
    | .aRoot i => absurd i.isLt (Nat.not_lt_zero _)
    | .aL2Leaf i _ => absurd i.isLt (Nat.not_lt_zero _)
    | .aL2Star i _ => absurd i.isLt (Nat.not_lt_zero _)
    | .aL3Leaf i _ _ => absurd i.isLt (Nat.not_lt_zero _)
  have hf : ∀ x, x ≤ T.numEdges → Hit fRaw x := by
    intro x hx; rw [hn] at hx
    cases x with
    | zero => exact ⟨.center, rfl⟩
    | succ x' =>
      refine ⟨.l1Leaf ⟨x', by dsimp [T, mkDiam4Tree]; omega⟩, ?_⟩
      dsimp [fRaw]
  have hw : ∀ d, d ≤ T.numEdges → Hit (weight fRaw) d := by
    intro d hd; rw [hn] at hd
    cases d with
    | zero => exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self]⟩
    | succ d' =>
      refine ⟨.l1Leaf ⟨d', by dsimp [T, mkDiam4Tree]; omega⟩, ?_⟩
      dsimp [weight, H3Vertex.parent, fRaw, natDist]
  exact ⟨KCutClosure.mkGracefulFin fRaw hf, KCutClosure.isGraceful_of_hits hf hw, rfl, fun _ => rfl⟩

private theorem altChainR_head_val (n wL0 wR0 k : Nat) (hk : 1 ≤ k) (hL hR) :
    ((altChainR n wL0 wR0 k hL hR)[0]'(by rw [altChainR_length]; exact hk)).val = wR0 := by
  cases k with
  | zero => omega
  | succ _ => rfl

/-- Core odd-degree sorted diameter-≤-4 construction (`(r + stars.length) % 2 = 1`, `1 ≤ stars.length`)
    via `BagState.initStar` + `Stage2.stage2Right`: simultaneously places `.center` at `0` AND
    head star `.bRoot 0` at `T.numEdges`. -/
theorem diam4_odd_sorted (r : Nat) (stars : List Nat) (hpos : ∀ s ∈ stars, 1 ≤ s)
    (hk : 1 ≤ stars.length) (hodd_deg : (r + stars.length) % 2 = 1)
    (o : Nat) (ho_le : o ≤ stars.length)
    (hodd_pre : ∀ j (_ : j < o), 1 ≤ stars[j]'(by omega) ∧ (stars[j]'(by omega)) % 2 = 1)
    (heven_suf : ∀ j, o ≤ j → (hj : j < stars.length) → 2 ≤ stars[j]'hj ∧ (stars[j]'hj) % 2 = 0) :
    let T := mkDiam4Tree r stars hpos
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (f .center).val = 0 ∧
      (f (.bRoot ⟨0, hk⟩)).val = T.numEdges := by
  let T := mkDiam4Tree r stars hpos
  let n := T.numEdges
  let k := stars.length
  let m1 := r + k
  have hstars_ge : k ≤ stars.sum := by
    have hgen : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hl a List.mem_cons_self
        have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp; omega
    exact hgen stars hpos
  have hn_eq : n = m1 + stars.sum :=
    mkDiam4Tree_numEdges r stars hpos
  let p0 := (m1 - 1) / 2
  let q0 := (m1 + 1) / 2
  let st1 := BagState.initStar n ⟨n, by omega⟩ p0 q0
    (by dsimp [p0, q0]; omega) (by dsimp [p0, q0]; omega) (Or.inr (by dsimp [q0]; omega))
  have hst1 := BagState.initStar_props n ⟨n, by omega⟩ p0 q0
    (by dsimp [p0, q0]; omega) (by dsimp [p0, q0]; omega) (Or.inr (by dsimp [q0]; omega))
  let Cfull := altChainR n 1 n m1 (by omega) (by omega)
  have hCfull_nd : Cfull.Nodup :=
    altChainR_nodup n 1 n m1 (by omega) (by omega) (by omega) (by omega)
  let bStars := altChainR n 1 n k (by omega) (by omega)
  let bLeaves := Cfull.drop k
  have hbStars_eq : Cfull.take k = bStars :=
    altChainR_take n 1 n m1 k (by omega) (by omega) (by omega)
  have hbStars_len : bStars.length = k := altChainR_length _ _ _ _ _ _
  have hbStars_nd : bStars.Nodup :=
    altChainR_nodup n 1 n k (by omega) (by omega) (by omega) (by omega)
  have hC_split : bStars ++ bLeaves = Cfull := by rw [← hbStars_eq]; exact List.take_append_drop _ _
  have hC_nd_split : (bStars ++ bLeaves).Nodup := hC_split ▸ hCfull_nd
  have hbLeaves_nd : bLeaves.Nodup := (List.nodup_append.mp hC_nd_split).2.1
  have hb_disj : ∀ x, x ∈ bLeaves → x ∉ bStars := fun x hx1 hx2 =>
    (List.nodup_append.mp hC_nd_split).2.2 x hx2 x hx1 rfl
  have hbLeaves_len : bLeaves.length = r := by
    have h1 := congrArg List.length hC_split
    rw [List.length_append, hbStars_len, altChainR_length] at h1
    omega
  have hbStars_zero : (bStars[0]'(by rw [hbStars_len]; exact hk)).val = n :=
    altChainR_head_val n 1 n k hk _ _
  let sFun := assignList bStars stars
  have hodd_s : ∀ w ∈ bStars.take o, 1 ≤ sFun w ∧ sFun w % 2 = 1 := by
    intro w hw; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
    have hidx_o : idx < o := by rw [List.length_take, hbStars_len] at hidx; omega
    have hidx_len : idx < bStars.length := by omega
    rw [List.getElem_take]; dsimp [sFun]
    rw [assignList_getElem bStars stars hbStars_nd hbStars_len idx hidx_len]
    exact hodd_pre idx hidx_o
  have heven_s : ∀ w ∈ bStars.drop o, 2 ≤ sFun w ∧ sFun w % 2 = 0 := by
    intro w hw; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
    rw [List.length_drop, hbStars_len] at hidx; rw [List.getElem_drop]
    have hidx_len : o + idx < bStars.length := by omega
    dsimp [sFun]
    rw [assignList_getElem bStars stars hbStars_nd hbStars_len (o + idx) hidx_len]
    exact heven_suf (o + idx) (by omega) (by omega)
  have hsum_s : (bStars.map sFun).sum = stars.sum :=
    assignList_sum bStars stars hbStars_nd hbStars_len
  obtain ⟨G, hext1G, hbKids_all⟩ :=
    stage2Right st1 1 n k o sFun hk ho_le
      (by rw [hst1.2.2.1]; dsimp [p0]; omega)
      (by rw [hst1.2.2.2.1]; dsimp [q0]; omega)
      (Nat.le_refl n)
      (by rw [hst1.2.1])
      (by rw [hst1.2.2.1, hst1.2.2.2.1]; dsimp [p0, q0]; omega)
      hodd_s heven_s
      (by
        change st1.R - st1.L + 1 = (bStars.map sFun).sum
        rw [hsum_s, hst1.2.2.1, hst1.2.2.2.1]; dsimp [p0, q0]; omega)
  have hrootG : G.root.val = 0 := by rw [hext1G.root_eq]; exact hst1.1
  have hC_par : ∀ x ∈ Cfull, x ≠ G.root ∧ G.par x = G.root := by
    intro x hx
    rw [mem_altChainR n 1 n m1 _ _ (by omega)] at hx
    have hne : x ≠ G.root := by intro h; have := congrArg Fin.val h; rw [hrootG] at this; omega
    refine ⟨hne, ?_⟩
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hout : x.val < st1.L ∨ st1.R < x.val := Or.inl (by rw [hst1.2.2.1]; dsimp [p0]; omega)
      rw [hext1G.par_out x hout, hext1G.root_eq]
      exact hst1.2.2.2.2.2.1 x h1 (by dsimp [p0]; omega)
    · have hout : x.val < st1.L ∨ st1.R < x.val := Or.inr (by rw [hst1.2.2.2.1]; dsimp [q0]; omega)
      rw [hext1G.par_out x hout, hext1G.root_eq]
      exact hst1.2.2.2.2.2.2 x (by dsimp [q0]; omega) h2
  have hbKids : ∀ j : Fin T.starsB.length, HasChildren G (bStars[j.val]'(by rw [hbStars_len]; exact j.isLt)) T.starsB[j] := by
    intro j
    have hjlt : j.val < bStars.length := by rw [hbStars_len]; exact j.isLt
    obtain ⟨ls, hlen, hnd, hpar⟩ := hbKids_all (bStars[j.val]'hjlt) (List.getElem_mem hjlt)
    refine ⟨ls, ?_, hnd, fun x hx => ⟨(hpar x hx).2.2.1, (hpar x hx).2.2.2⟩⟩
    rw [hlen]; dsimp [sFun, T, mkDiam4Tree]
    exact assignList_getElem bStars stars hbStars_nd hbStars_len j.val hjlt
  let bList : ∀ j : Fin T.starsB.length, List (Fin (n + 1)) :=
    fun j => Classical.choose (hbKids j)
  have hbList_spec : ∀ j, (bList j).length = T.starsB[j] ∧ (bList j).Nodup ∧
      ∀ x ∈ bList j, x ≠ G.root ∧ G.par x = bStars[j.val]'(by rw [hbStars_len]; exact j.isLt) :=
    fun j => Classical.choose_spec (hbKids j)
  let φ : H3Vertex T → Fin (n + 1)
    | .center => G.root
    | .l1Leaf idx => bLeaves[idx.val]'(by rw [hbLeaves_len]; exact idx.isLt)
    | .bRoot j => bStars[j.val]'(by rw [hbStars_len]; exact j.isLt)
    | .bLeaf j m => (bList j)[m.val]'(by rw [(hbList_spec j).1]; exact m.isLt)
    | .aRoot i => absurd i.isLt (Nat.not_lt_zero _)
    | .aL2Leaf i _ => absurd i.isLt (Nat.not_lt_zero _)
    | .aL2Star i _ => absurd i.isLt (Nat.not_lt_zero _)
    | .aL3Leaf i _ _ => absurd i.isLt (Nat.not_lt_zero _)
  have hφ_graceful : IsGraceful T.numEdges T.toGraph φ := by
    apply isGraceful_of_parentTree T G φ rfl
    · intro v hv
      cases v with
      | center => exact absurd rfl hv
      | l1Leaf _ => exact (hC_par _ (hC_split ▸ List.mem_append_right _ (List.getElem_mem _))).1
      | bRoot _ => exact (hC_par _ (hC_split ▸ List.mem_append_left _ (List.getElem_mem _))).1
      | bLeaf j _ => exact ((hbList_spec j).2.2 _ (List.getElem_mem _)).1
      | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
        exact absurd i.isLt (Nat.not_lt_zero _)
    · intro v hv
      cases v with
      | center => exact absurd rfl hv
      | l1Leaf _ => exact (hC_par _ (hC_split ▸ List.mem_append_right _ (List.getElem_mem _))).2
      | bRoot _ => exact (hC_par _ (hC_split ▸ List.mem_append_left _ (List.getElem_mem _))).2
      | bLeaf j _ => exact ((hbList_spec j).2.2 _ (List.getElem_mem _)).2
      | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
        exact absurd i.isLt (Nat.not_lt_zero _)
    · intro u v hu hv hpar hφ
      cases u with
      | center => exact absurd rfl hu
      | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
        exact absurd i.isLt (Nat.not_lt_zero _)
      | l1Leaf _ =>
        cases v with
        | center => exact absurd rfl hv
        | l1Leaf _ =>
          exact congrArg H3Vertex.l1Leaf (Fin.ext (list_nodup_getElem_inj hbLeaves_nd _ _ hφ))
        | bRoot j2 =>
          have hm := List.getElem_mem (l := bStars) (n := j2.val) (by rw [hbStars_len]; exact j2.isLt)
          dsimp [φ] at hφ
          rw [← hφ] at hm
          exact absurd hm (hb_disj _ (List.getElem_mem _))
        | bLeaf _ _ => cases hpar
        | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
          exact absurd i.isLt (Nat.not_lt_zero _)
      | bRoot j1 =>
        cases v with
        | center => exact absurd rfl hv
        | bRoot _ =>
          exact congrArg H3Vertex.bRoot (Fin.ext (list_nodup_getElem_inj hbStars_nd _ _ hφ))
        | l1Leaf _ =>
          have hm := List.getElem_mem (l := bStars) (n := j1.val) (by rw [hbStars_len]; exact j1.isLt)
          dsimp [φ] at hφ
          rw [hφ] at hm
          exact absurd hm (hb_disj _ (List.getElem_mem _))
        | bLeaf _ _ => cases hpar
        | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
          exact absurd i.isLt (Nat.not_lt_zero _)
      | bLeaf j1 _ =>
        cases v with
        | bLeaf _ _ =>
          injection hpar with hj; subst hj
          congr 1; exact Fin.ext (list_nodup_getElem_inj (hbList_spec j1).2.1 _ _ hφ)
        | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
          exact absurd i.isLt (Nat.not_lt_zero _)
        | _ => cases hpar
  refine ⟨φ, hφ_graceful, hrootG, hbStars_zero⟩

private theorem reindexB_graceful (T₁ T₂ : RootedH3Tree)
    (eB : Equiv (Fin T₁.starsB.length) (Fin T₂.starsB.length))
    (hB : ∀ j, T₂.starsB[eB.toFun j] = T₁.starsB[j])
    (hA : T₁.branchesA = T₂.branchesA)
    (hL : T₁.centerLeaves = T₂.centerLeaves)
    (hn : T₁.numEdges = T₂.numEdges)
    {f₂ : H3Vertex T₂ → Fin (T₂.numEdges + 1)}
    (hf₂ : IsGraceful T₂.numEdges T₂.toGraph f₂) :
    ∃ f₁ : H3Vertex T₁ → Fin (T₁.numEdges + 1),
      IsGraceful T₁.numEdges T₁.toGraph f₁ ∧
      (f₁ .center).val = (f₂ .center).val ∧
      (∀ j : Fin T₁.starsB.length, (f₁ (.bRoot j)).val = (f₂ (.bRoot (eB.toFun j))).val) := by
  let iso := (RootedH3Tree.isoOfReindexB T₁ T₂ eB hB hA hL).1
  have hg := iso.preserves_isGraceful hf₂
  obtain ⟨f₁, hf₁, hval⟩ := cast_graceful hn hg
  refine ⟨f₁, hf₁, ?_, ?_⟩
  · rw [hval .center]; rfl
  · intro j; rw [hval (.bRoot j)]; rfl

private theorem pure_star_graceful (T : RootedH3Tree) (hA : T.branchesA = [])
    (hk0 : T.starsB.length = 0) :
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f .center).val = 0 := by
  have hnil : T.starsB = [] := List.eq_nil_of_length_eq_zero hk0
  let T₀ := mkDiam4Tree T.centerLeaves [] (by simp)
  obtain ⟨f₀, hf₀, hc₀, _⟩ := diam4_pure_star T.centerLeaves
  have eB : Equiv (Fin T.starsB.length) (Fin T₀.starsB.length) :=
    { toFun := fun ⟨_, hj⟩ => absurd hj (by omega)
      invFun := fun j => absurd j.isLt (Nat.not_lt_zero _)
      left_inv := fun ⟨_, hj⟩ => absurd hj (by omega)
      right_inv := fun j => absurd j.isLt (Nat.not_lt_zero _) }
  have hn : T.numEdges = T₀.numEdges := by
    unfold RootedH3Tree.numEdges; dsimp [T₀, mkDiam4Tree]; rw [hA, hnil]
  obtain ⟨f, hf, hc, _⟩ := reindexB_graceful T T₀ eB
    (fun ⟨_, hj⟩ => absurd hj (by omega)) hA rfl hn hf₀
  exact ⟨f, hf, hc.trans hc₀⟩

/-- Odd center degree `(r + stars.length) % 2 = 1` always admits a 0-centered graceful labeling. -/
theorem diam4_odd_zero_center (T : RootedH3Tree) (hA : T.branchesA = [])
    (hodd_deg : (T.centerLeaves + T.starsB.length) % 2 = 1) :
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f .center).val = 0 := by
  by_cases hk0 : T.starsB.length = 0
  · exact pure_star_graceful T hA hk0
  · let isOdd : Nat → Bool := fun x => x % 2 == 1
    let stars' := listFilterPartition T.starsB isOdd
    have hlen : stars'.length = T.starsB.length := listFilterPartition_length T.starsB isOdd
    have hsum : stars'.sum = T.starsB.sum := by
      have h := listFilterPartition_sum T.starsB isOdd id; simpa [List.map_id] using h
    let ⟨eS, heS⟩ := listFilterPartitionEquiv T.starsB isOdd
    have hpos' : ∀ s ∈ stars', 1 ≤ s := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have hback := heS (eS.invFun ⟨j, hj⟩)
      simp only [eS.right_inv] at hback
      change 1 ≤ stars'[j]'hj
      rw [show stars'[j]'hj = T.starsB[eS.invFun ⟨j, hj⟩] from hback]
      exact T.starsB_pos _ (List.getElem_mem _)
    let o := (T.starsB.filter isOdd).length
    have ho_le : o ≤ stars'.length := by dsimp [stars', listFilterPartition, o]; simp
    obtain ⟨f_s, hf_s, hc_s, _⟩ :=
      diam4_odd_sorted T.centerLeaves stars' hpos' (by omega) (by omega) o ho_le
        (fun j hj => by
          have hlt_f : j < (T.starsB.filter isOdd).length := hj
          simp only [stars', listFilterPartition, List.getElem_append_left hlt_f]
          have hmem_f := List.getElem_mem (l := T.starsB.filter isOdd) (n := j) hlt_f
          rw [List.mem_filter] at hmem_f
          exact ⟨T.starsB_pos _ hmem_f.1, beq_iff_eq.mp hmem_f.2⟩)
        (fun j hge hj => by
          have hge_f : (T.starsB.filter isOdd).length ≤ j := hge
          simp only [stars', listFilterPartition, List.getElem_append_right hge_f]
          have hflen : (T.starsB.filter isOdd).length +
              (T.starsB.filter (fun x => !isOdd x)).length = stars'.length := by
            dsimp [stars', listFilterPartition]; simp
          have hmem_f := List.getElem_mem (l := T.starsB.filter (fun x => !isOdd x))
            (n := j - (T.starsB.filter isOdd).length) (by dsimp [o] at hge; omega)
          rw [List.mem_filter] at hmem_f
          have hp := T.starsB_pos _ hmem_f.1
          have hmod : (T.starsB.filter (fun x => !isOdd x))[j - (T.starsB.filter isOdd).length] % 2 = 0 := by
            have := hmem_f.2; dsimp [isOdd] at this; simp at this; omega
          exact ⟨by omega, hmod⟩)
    let T_s := mkDiam4Tree T.centerLeaves stars' hpos'
    have hn : T.numEdges = T_s.numEdges := by
      unfold RootedH3Tree.numEdges; dsimp [T_s, mkDiam4Tree]
      rw [hA, list_map_one_add_sum, list_map_one_add_sum, hlen, hsum]
    obtain ⟨f, hf, hc, _⟩ := reindexB_graceful T T_s eS heS hA rfl hn hf_s
    exact ⟨f, hf, hc.trans hc_s⟩

/-- Any diameter-≤-4 tree with `(r + k) % 2 = 1` OR `1 ≤ r` admits `.center` labeled `0`. -/
theorem diam4_zero_center (T : RootedH3Tree) (hA : T.branchesA = [])
    (hcond : (T.centerLeaves + T.starsB.length) % 2 = 1 ∨ 1 ≤ T.centerLeaves) :
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f .center).val = 0 := by
  by_cases hodd : (T.centerLeaves + T.starsB.length) % 2 = 1
  · exact diam4_odd_zero_center T hA hodd
  · have hr1 : 1 ≤ T.centerLeaves := by rcases hcond with h | h; exact absurd h hodd; exact h
    let T' : RootedH3Tree :=
      { branchesA := []
        starsB := T.starsB
        starsB_pos := T.starsB_pos
        centerLeaves := T.centerLeaves - 1 }
    obtain ⟨f', hf', hc'⟩ := diam4_odd_zero_center T' rfl (by dsimp [T']; omega)
    let E := KCutClosure.extAtCenter T' 1
    obtain ⟨f₁, hf₁, hemb, _⟩ :=
      E.kCut_graceful hf' (KCutClosure.isKCut_top T' f') (Or.inl (by omega))
    have hc₁ : (f₁ .center).val = 0 := by
      change (f₁ (E.embed .center)).val = 0
      rw [hemb .center, hc', KCutClosure.shiftAt_lt (by omega)]
    let T₁ := KCutClosure.addCenterLeaves T' 1
    have hL : T.centerLeaves = T₁.centerLeaves := by
      dsimp [T₁, KCutClosure.addCenterLeaves, T']; omega
    have hn : T.numEdges = T₁.numEdges := by
      unfold RootedH3Tree.numEdges; dsimp [T₁, KCutClosure.addCenterLeaves, T']
      rw [hA]; omega
    let eId : Equiv (Fin T.starsB.length) (Fin T₁.starsB.length) :=
      { toFun := fun j => j, invFun := fun j => j, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    obtain ⟨f, hf, hc, _⟩ := reindexB_graceful T T₁ eId (fun _ => rfl) hA hL hn hf₁
    exact ⟨f, hf, hc.trans hc₁⟩

/-- Any diameter-≤-4 tree with `(r + k) % 2 = 1` OR `1 ≤ r` admits `.center` labeled `numEdges`. -/
theorem diam4_max_center (T : RootedH3Tree) (hA : T.branchesA = [])
    (hcond : (T.centerLeaves + T.starsB.length) % 2 = 1 ∨ 1 ≤ T.centerLeaves) :
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f .center).val = T.numEdges := by
  obtain ⟨f₀, hf₀, hc₀⟩ := diam4_zero_center T hA hcond
  refine ⟨complementLabel T.numEdges f₀, isGraceful_complement hf₀, ?_⟩
  dsimp [complementLabel]; rw [hc₀]; omega

private def consEquiv {m₁ m₂ : Nat} (e : Equiv (Fin m₁) (Fin m₂)) :
    Equiv (Fin (m₁ + 1)) (Fin (m₂ + 1)) where
  toFun
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨i + 1, hi⟩ => (e.toFun ⟨i, Nat.lt_of_succ_lt_succ hi⟩).succ
  invFun
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨j + 1, hj⟩ => (e.invFun ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ
  left_inv
    | ⟨0, _⟩ => rfl
    | ⟨i + 1, hi⟩ => by
      apply Fin.ext; dsimp
      exact congrArg (· + 1) (congrArg Fin.val (e.left_inv ⟨i, Nat.lt_of_succ_lt_succ hi⟩))
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨j + 1, hj⟩ => by
      apply Fin.ext; dsimp
      exact congrArg (· + 1) (congrArg Fin.val (e.right_inv ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

/-- Unconditional head-star zero theorem: for EVERY `r ≥ 0`, `t₀ ≥ 1`, and `tail`,
    `mkDiam4Tree r (t₀ :: tail)` admits a graceful labeling with `.bRoot 0` labeled `0`. -/
theorem diam4_zero_bRootHead (r t₀ : Nat) (ht₀ : 1 ≤ t₀)
    (tail : List Nat) (htail : ∀ s ∈ tail, 1 ≤ s) :
    let hpos : ∀ s ∈ t₀ :: tail, 1 ≤ s := fun s hs => by
      rcases List.mem_cons.mp hs with rfl | h; exact ht₀; exact htail s h
    let T := mkDiam4Tree r (t₀ :: tail) hpos
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧
      (f (.bRoot ⟨0, Nat.zero_lt_succ _⟩)).val = 0 := by
  let hpos : ∀ s ∈ t₀ :: tail, 1 ≤ s := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | h; exact ht₀; exact htail s h
  let T := mkDiam4Tree r (t₀ :: tail) hpos
  let T_base := mkDiam4Tree r tail htail
  by_cases hodd : (r + (1 + tail.length)) % 2 = 1
  · let isOdd : Nat → Bool := fun x => x % 2 == 1
    let tail' := listFilterPartition tail isOdd
    have hlen' : tail'.length = tail.length := listFilterPartition_length tail isOdd
    have hsum' : tail'.sum = tail.sum := by
      have h := listFilterPartition_sum tail isOdd id; simpa [List.map_id] using h
    let ⟨eTail, heTail⟩ := listFilterPartitionEquiv tail isOdd
    have hpos_s : ∀ s ∈ 1 :: tail', 1 ≤ s := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact Nat.le_refl 1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
        have hback := heTail (eTail.invFun ⟨j, hj⟩)
        simp only [eTail.right_inv] at hback
        change 1 ≤ tail'[j]'hj
        rw [show tail'[j]'hj = tail[eTail.invFun ⟨j, hj⟩] from hback]
        exact htail _ (List.getElem_mem _)
    let o := 1 + (tail.filter isOdd).length
    have ho_le : o ≤ (1 :: tail').length := by
      dsimp [tail', listFilterPartition, o]; simp; omega
    obtain ⟨f_s, hf_s, _, hb_s⟩ :=
      diam4_odd_sorted r (1 :: tail') hpos_s (by simp)
        (by simp [hlen']; omega) o ho_le
        (fun j hj => by
          cases j with
          | zero => simp
          | succ j' =>
            have hlt_f : j' < (tail.filter isOdd).length := by dsimp [o] at hj; omega
            simp only [List.getElem_cons_succ, tail', listFilterPartition,
              List.getElem_append_left hlt_f]
            have hmem_f := List.getElem_mem (l := tail.filter isOdd) (n := j') hlt_f
            rw [List.mem_filter] at hmem_f
            exact ⟨htail _ hmem_f.1, beq_iff_eq.mp hmem_f.2⟩)
        (fun j hge hj => by
          cases j with
          | zero => dsimp [o] at hge; omega
          | succ j' =>
            have hge_f : (tail.filter isOdd).length ≤ j' := by dsimp [o] at hge; omega
            simp only [List.getElem_cons_succ, tail', listFilterPartition,
              List.getElem_append_right hge_f]
            have hflen : (tail.filter isOdd).length +
                (tail.filter (fun x => !isOdd x)).length = tail'.length := by
              dsimp [tail', listFilterPartition]; simp
            have hidx_f : j' - (tail.filter isOdd).length <
                (tail.filter (fun x => !isOdd x)).length := by
              simp only [List.length_cons] at hj; omega
            have hmem_f := List.getElem_mem (l := tail.filter (fun x => !isOdd x))
              (n := j' - (tail.filter isOdd).length) hidx_f
            rw [List.mem_filter] at hmem_f
            have hp := htail _ hmem_f.1
            have hmod : ((tail.filter (fun x => !isOdd x))[j' - (tail.filter isOdd).length]'hidx_f) % 2 = 0 := by
              have := hmem_f.2; dsimp [isOdd] at this; simp at this; omega
            exact ⟨by omega, hmod⟩)
    let T_s := mkDiam4Tree r (1 :: tail') hpos_s
    let T_1 := T_base.wrapStarB 1 (Nat.le_refl 1) 0
    have hn_1s : T_1.numEdges = T_s.numEdges := by
      rw [T_base.wrapStarB_numEdges, mkDiam4Tree_numEdges, mkDiam4Tree_numEdges]
      simp [hlen', hsum']; omega
    let eCons : Equiv (Fin T_1.starsB.length) (Fin T_s.starsB.length) := consEquiv eTail
    obtain ⟨f_1max, hf_1max, _, hb_1max⟩ := reindexB_graceful T_1 T_s eCons
      (fun j => by
        rcases j with ⟨_ | j', hj'⟩
        · rfl
        · exact heTail ⟨j', Nat.lt_of_succ_lt_succ hj'⟩)
      rfl rfl hn_1s hf_s
    let z1 : Fin T_1.starsB.length := ⟨0, Nat.zero_lt_succ _⟩
    have hz_s : eCons.toFun z1 = ⟨0, Nat.zero_lt_succ _⟩ := rfl
    have hb_1eq : (f_1max (.bRoot z1)).val = T_1.numEdges := by
      rw [hb_1max z1, hz_s, hb_s, hn_1s]
    let f_1zero := complementLabel T_1.numEdges f_1max
    have hf_1zero : IsGraceful T_1.numEdges T_1.toGraph f_1zero := isGraceful_complement hf_1max
    have hb_1zero : (f_1zero (.bRoot z1)).val = 0 := by
      dsimp [f_1zero, complementLabel]; rw [hb_1eq]; omega
    let E := KCutClosure.extAtBRootHead 1 (Nat.le_refl 1) T_base (t₀ - 1)
    obtain ⟨f_ext, hf_ext, hemb, _⟩ :=
      E.kCut_graceful hf_1zero (KCutClosure.isKCut_top T_1 f_1zero)
        (Or.inl (by change (f_1zero (.bRoot z1)).val + _ = _; rw [hb_1zero]; omega))
    let T_ext := T_base.wrapStarB (1 + (t₀ - 1)) (by omega) 0
    let z_ext : Fin T_ext.starsB.length := ⟨0, Nat.zero_lt_succ _⟩
    have hb_ext : (f_ext (.bRoot z_ext)).val = 0 := by
      change (f_ext (E.embed (.bRoot z1))).val = 0
      rw [hemb, hb_1zero, KCutClosure.shiftAt_lt (by omega)]
    have hn_Te : T.numEdges = T_ext.numEdges := by
      dsimp [T, T_ext]; rw [T_base.wrapStarB_numEdges, mkDiam4Tree_numEdges, mkDiam4Tree_numEdges]
      simp; omega
    let eId : Equiv (Fin T.starsB.length) (Fin T_ext.starsB.length) :=
      { toFun := fun ⟨i, hi⟩ => ⟨i, hi⟩
        invFun := fun ⟨i, hi⟩ => ⟨i, hi⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    obtain ⟨f, hf, _, hb⟩ := reindexB_graceful T T_ext eId
      (fun j => by
        rcases j with ⟨_ | j', _⟩
        · simp [eId, T, T_ext, mkDiam4Tree, RootedH3Tree.wrapStarB]; omega
        · rfl)
      rfl rfl hn_Te hf_ext
    refine ⟨f, hf, ?_⟩
    rw [hb ⟨0, Nat.zero_lt_succ _⟩]; exact hb_ext
  · obtain ⟨f_bmax, hf_bmax, hc_bmax⟩ :=
      diam4_max_center T_base rfl (Or.inl (by dsimp [T_base, mkDiam4Tree]; omega))
    let E1 := KCutClosure.extAtCenter T_base 1
    obtain ⟨f_mid, hf_mid, _, hnew₁⟩ :=
      E1.kCut_graceful hf_bmax (KCutClosure.isKCut_bot T_base f_bmax)
        (Or.inr ⟨Nat.zero_le _, by rw [hc_bmax]; omega⟩)
    let T_mid := KCutClosure.addCenterLeaves T_base 1
    have hleaf_zero : (f_mid (.l1Leaf ⟨T_base.centerLeaves, Nat.lt_succ_self _⟩)).val = 0 := by
      have h := hnew₁ ⟨0, Nat.zero_lt_succ 0⟩
      dsimp [E1, KCutClosure.extAtCenter] at h
      simpa using h
    let E2 := KCutClosure.extAtL1Leaf T_base t₀ ht₀
    obtain ⟨f_p, hf_p, hemb₂, _⟩ :=
      E2.kCut_graceful hf_mid (KCutClosure.isKCut_top T_mid f_mid)
        (Or.inl (by rw [hleaf_zero]; omega))
    have hb_p : (f_p (.bRoot ⟨0, by simp [KCutClosure.promoteL1LeafTree, RootedH3Tree.wrapStarB]⟩)).val = 0 := by
      have hemb_eq : E2.embed (.l1Leaf ⟨T_base.centerLeaves, Nat.lt_succ_self _⟩) =
          .bRoot ⟨0, by simp [KCutClosure.promoteL1LeafTree, RootedH3Tree.wrapStarB]⟩ := by
        dsimp [E2, KCutClosure.extAtL1Leaf]
        have hn : ¬(T_base.centerLeaves < T_base.centerLeaves) := Nat.lt_irrefl _
        simp [hn]
      rw [← hemb_eq, hemb₂, hleaf_zero, KCutClosure.shiftAt_lt (by omega)]
    exact ⟨f_p, hf_p, hb_p⟩

/-- **Universal Zero-at-Any-Star Theorem**: Every diameter-≤-4 tree `T` (`T.branchesA = []`)
    and EVERY star index `j : Fin T.starsB.length` admits `(f (.bRoot j)).val = 0`. -/
theorem diam4_zero_bRoot (T : RootedH3Tree) (hA : T.branchesA = [])
    (j : Fin T.starsB.length) :
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f (.bRoot j)).val = 0 := by
  let eF := listMoveToFrontEquiv T.starsB j
  let t₀ := T.starsB[j]
  have ht₀ : 1 ≤ t₀ := T.starsB_pos _ (List.getElem_mem _)
  let tail := T.starsB.take j.val ++ T.starsB.drop (j.val + 1)
  have htail : ∀ s ∈ tail, 1 ≤ s := by
    intro s hs
    rw [List.mem_append] at hs
    rcases hs with h1 | h2
    · exact T.starsB_pos s (List.mem_of_mem_take h1)
    · exact T.starsB_pos s (List.mem_of_mem_drop h2)
  obtain ⟨f_h, hf_h, hb_h⟩ := diam4_zero_bRootHead T.centerLeaves t₀ ht₀ tail htail
  have hpos_h : ∀ s ∈ t₀ :: tail, 1 ≤ s := fun s hs => by
    rcases List.mem_cons.mp hs with rfl | h; exact ht₀; exact htail s h
  let T_h := mkDiam4Tree T.centerLeaves (t₀ :: tail) hpos_h
  have hsum_eq : (t₀ :: tail).sum = T.starsB.sum := by
    have h := listMoveToFront_sum T.starsB j id
    simpa [listMoveToFront, t₀, tail, List.map_id] using h
  have hlen_eq : (t₀ :: tail).length = T.starsB.length :=
    listMoveToFront_length T.starsB j
  have hn : T.numEdges = T_h.numEdges := by
    unfold RootedH3Tree.numEdges; dsimp [T_h, mkDiam4Tree]
    rw [hA, list_map_one_add_sum, list_map_one_add_sum, hlen_eq, hsum_eq]
  obtain ⟨f, hf, _, hb⟩ := reindexB_graceful T T_h eF
    (fun i => listMoveToFront_getElem T.starsB j i) hA rfl hn hf_h
  refine ⟨f, hf, ?_⟩
  rw [hb j]
  have hj0 : eF.toFun j = ⟨0, Nat.zero_lt_succ _⟩ := by
    apply Fin.ext; simp [eF, listMoveToFrontEquiv]
  rw [hj0]; exact hb_h

/-- **Universal Max-at-Any-Star Theorem**: Every diameter-≤-4 tree `T` (`T.branchesA = []`)
    and EVERY star index `j : Fin T.starsB.length` admits `(f (.bRoot j)).val = T.numEdges`. -/
theorem diam4_max_bRoot (T : RootedH3Tree) (hA : T.branchesA = [])
    (j : Fin T.starsB.length) :
    ∃ f : H3Vertex T → Fin (T.numEdges + 1),
      IsGraceful T.numEdges T.toGraph f ∧ (f (.bRoot j)).val = T.numEdges := by
  obtain ⟨f₀, hf₀, hz⟩ := diam4_zero_bRoot T hA j
  refine ⟨complementLabel T.numEdges f₀, isGraceful_complement hf₀, ?_⟩
  dsimp [complementLabel]; rw [hz]; omega

/-- **Zhao's Theorem (1989)**: Every tree of diameter `≤ 4` (`T.branchesA = []`) is graceful. -/
theorem diam4_graceful (T : RootedH3Tree) (hA : T.branchesA = []) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  by_cases hk : T.starsB.length = 0
  · obtain ⟨f, hf, _⟩ := pure_star_graceful T hA hk
    exact ⟨f, hf⟩
  · obtain ⟨f, hf, _⟩ := diam4_zero_bRoot T hA ⟨0, by omega⟩
    exact ⟨f, hf⟩

/-! ## 2. Parity-Doubled Arithmetic & Master Multi-Arm Doubled-Forest Superposition -/

theorem natDist_double (x y : Nat) : natDist (2 * x) (2 * y) = 2 * natDist x y := by
  unfold natDist; split <;> split <;> omega

theorem natDist_refl_double (cs x y : Nat) (hx : 2 * x ≤ cs) (hy : 2 * y ≤ cs) :
    natDist (cs - 2 * x) (cs - 2 * y) = 2 * natDist x y := by
  unfold natDist; split <;> split <;> omega

theorem natDist_shift_odd (t x y : Nat) :
    natDist (2 * (x + t) + 1) (2 * (y + t) + 1) = 2 * natDist x y := by
  unfold natDist; split <;> split <;> omega

/-- Decompose vertex-label coverage `{0, ..., n}` into even labels `2x` (`x < n / 2 + 1`)
    and odd labels `2k + 1` (`k < (n + 1) / 2`). -/
theorem hit_of_parity_hits {T : RootedH3Tree} {f : H3Vertex T → Nat}
    (heven : ∀ x, x < T.numEdges / 2 + 1 → Hit f (2 * x))
    (hodd : ∀ k, k < (T.numEdges + 1) / 2 → Hit f (2 * k + 1)) :
    ∀ j, j ≤ T.numEdges → Hit f j := by
  intro j hj
  by_cases hpar : j % 2 = 0
  · obtain ⟨v, hv⟩ := heven (j / 2) (by omega)
    exact ⟨v, by omega⟩
  · obtain ⟨v, hv⟩ := hodd (j / 2) (by omega)
    exact ⟨v, by omega⟩

/-- Decompose edge-weight coverage `{0, ..., n}` into `0` (via `.center`), positive even
    weights `2d` (`1 ≤ d ≤ n / 2`), and odd weights `2w + 1` (`w < (n + 1) / 2`). -/
theorem weight_of_parity_hits {T : RootedH3Tree} {f : H3Vertex T → Nat}
    (heven : ∀ d, 1 ≤ d → d ≤ T.numEdges / 2 → Hit (weight f) (2 * d))
    (hodd : ∀ w, w < (T.numEdges + 1) / 2 → Hit (weight f) (2 * w + 1)) :
    ∀ j, j ≤ T.numEdges → Hit (weight f) j := by
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self]⟩
  · by_cases hpar : j % 2 = 0
    · obtain ⟨v, hv⟩ := heven (j / 2) (by omega) (by omega)
      exact ⟨v, by omega⟩
    · obtain ⟨v, hv⟩ := hodd (j / 2) (by omega)
      exact ⟨v, by omega⟩

/-- Parity-preserving realization of a contree edge `{u_c, v_c}` (with labels `xu < xv`)
    along a parent edge `{v, v.parent}` of `T`:
    - `evenArm`: doubled embedding `2 * g` in `T_0`,
    - `reflArm cs`: reflected odd-arm embedding `cs - 2 * g` in `T_j` (`j ∈ S_flip`),
    - `shiftArm t`: translated odd-copy embedding `2 * (g + t) + 1`. -/
inductive ArmEdgeEmbed {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (xu xv : Nat) (v : H3Vertex T) : Prop where
  | evenArm :
      ((f v = 2 * xu ∧ f v.parent = 2 * xv) ∨
       (f v = 2 * xv ∧ f v.parent = 2 * xu)) → ArmEdgeEmbed f xu xv v
  | reflArm (cs : Nat) (hcs_u : 2 * xu ≤ cs) (hcs_v : 2 * xv ≤ cs) :
      ((f v = cs - 2 * xu ∧ f v.parent = cs - 2 * xv) ∨
       (f v = cs - 2 * xv ∧ f v.parent = cs - 2 * xu)) → ArmEdgeEmbed f xu xv v
  | shiftArm (t : Nat) :
      ((f v = 2 * (xu + t) + 1 ∧ f v.parent = 2 * (xv + t) + 1) ∨
       (f v = 2 * (xv + t) + 1 ∧ f v.parent = 2 * (xu + t) + 1)) → ArmEdgeEmbed f xu xv v

private theorem ArmEdgeEmbed.weight_eq {T : RootedH3Tree} {f : H3Vertex T → Nat}
    {xu xv : Nat} {v : H3Vertex T} (h : ArmEdgeEmbed f xu xv v) :
    weight f v = 2 * natDist xu xv := by
  unfold weight
  rcases h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨cs, hcu, hcv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rw [h1, h2, natDist_double]
  · rw [h1, h2, natDist_symm, natDist_double]
  · rw [h1, h2, natDist_refl_double cs xu xv hcu hcv]
  · rw [h1, h2, natDist_symm, natDist_refl_double cs xu xv hcu hcv]
  · rw [h1, h2, natDist_shift_odd]
  · rw [h1, h2, natDist_symm, natDist_shift_odd]

/-- **Master Multi-Arm Doubled-Forest Superposition Theorem**:
    Given `T : RootedH3Tree` and ANY graceful contree `(G_C, g)` on `T.numEdges / 2` edges,
    if `f : H3Vertex T → Nat` covers all even labels `2x`, all odd labels `2k + 1`, realizes
    every contree edge via `ArmEdgeEmbed`, and covers all odd edge weights `2w + 1`, then
    `mkGracefulFin f` is a valid graceful labeling of `T`. -/
theorem doubled_forest_graceful {T : RootedH3Tree} {V_C : Type}
    (G_C : SimpleGraph V_C) (g : V_C → Fin (T.numEdges / 2 + 1))
    (hg : IsGraceful (T.numEdges / 2) G_C g)
    (f : H3Vertex T → Nat)
    (hf_even : ∀ x, x < T.numEdges / 2 + 1 → Hit f (2 * x))
    (hf_odd : ∀ k, k < (T.numEdges + 1) / 2 → Hit f (2 * k + 1))
    (heven_edges : ∀ u_c v_c : V_C, G_C.adj u_c v_c → (g u_c).val < (g v_c).val →
      ∃ v : H3Vertex T, ArmEdgeEmbed f (g u_c).val (g v_c).val v)
    (hodd_weights : ∀ w, w < (T.numEdges + 1) / 2 → Hit (weight f) (2 * w + 1)) :
    IsGraceful T.numEdges T.toGraph (KCutClosure.mkGracefulFin f (hit_of_parity_hits hf_even hf_odd)) := by
  have hf := hit_of_parity_hits hf_even hf_odd
  have heven_w : ∀ d, 1 ≤ d → d ≤ T.numEdges / 2 → Hit (weight f) (2 * d) := by
    intro d hd1 hde
    obtain ⟨u_c, v_c, hadj, hlt, hdiff, _⟩ := hg.2 d hd1 hde
    obtain ⟨v, hemb⟩ := heven_edges u_c v_c hadj hlt
    refine ⟨v, ?_⟩
    rw [hemb.weight_eq, natDist_of_lt hlt, hdiff]
  exact KCutClosure.isGraceful_of_hits hf (weight_of_parity_hits heven_w hodd_weights)

/-! ## 3. Closed-Form Broersma-Hoede & Generalized Burzio-Ferrarese Contree Theorems -/

/-- **Broersma-Hoede Diagonal Odd-Weight Bijection**:
    As `x` ranges over `{0, ..., o - 1}`, the cross-parity difference
    `|2x - (2o - 1 - 2x)| = |2o - 1 - 4x|` hits EVERY odd weight `2w + 1` (`w < o`). -/
theorem bh_diag_odd_hit (o w : Nat) (hw : w < o) :
    ∃ x, x < o ∧ natDist (2 * x) (2 * o - 1 - 2 * x) = 2 * w + 1 := by
  by_cases hpar : (o + w) % 2 = 0
  · refine ⟨(o + w) / 2, by omega, ?_⟩
    unfold natDist; split <;> omega
  · refine ⟨(o - 1 - w) / 2, by omega, ?_⟩
    unfold natDist; split <;> omega

/-- **Broersma-Hoede Odd-Size Contree Theorem (`n = 2m_c + 1`)**:
    If `T` decomposes into an embedded copy `embC` of a graceful contree `(G_C, g)` on `m_c`
    edges with one pendant leaf `leafC u` attached to every `embC u`, assigning `2 * g(u)` to
    `embC u` and `(2m_c + 1) - 2 * g(u)` to `leafC u` yields a graceful labeling of `T`. -/
theorem bh_odd_contree_graceful {T : RootedH3Tree} {V_C : Type} {m_c : Nat}
    (hn : T.numEdges = 2 * m_c + 1)
    (G_C : SimpleGraph V_C) (g : V_C → Fin (m_c + 1)) (hg : IsGraceful m_c G_C g)
    (embC : V_C → H3Vertex T) (leafC : V_C → H3Vertex T)
    (hleaf_par : ∀ u : V_C, (leafC u).parent = embC u)
    (hemb_adj : ∀ u_c v_c : V_C, G_C.adj u_c v_c → (g u_c).val < (g v_c).val →
      (embC u_c).parent = embC v_c ∨ (embC v_c).parent = embC u_c)
    (f : H3Vertex T → Nat)
    (hf_emb : ∀ u : V_C, f (embC u) = 2 * (g u).val)
    (hf_leaf : ∀ u : V_C, f (leafC u) = (2 * m_c + 1) - 2 * (g u).val) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  have hdiv : T.numEdges / 2 = m_c := by omega
  have hodd_cnt : (T.numEdges + 1) / 2 = m_c + 1 := by omega
  obtain ⟨g', hg', hg'_val⟩ := cast_graceful hdiv hg
  have hf_even : ∀ x, x < T.numEdges / 2 + 1 → Hit f (2 * x) := by
    intro x hx
    obtain ⟨u, hu⟩ := hg.1.2 ⟨x, by omega⟩
    exact ⟨embC u, by rw [hf_emb u, hu]⟩
  have hf_odd : ∀ k, k < (T.numEdges + 1) / 2 → Hit f (2 * k + 1) := by
    intro k hk
    obtain ⟨u, hu⟩ := hg.1.2 ⟨m_c - k, by omega⟩
    have hval : (g u).val = m_c - k := congrArg Fin.val hu
    refine ⟨leafC u, ?_⟩
    rw [hf_leaf u, hval]; omega
  have heven_edges : ∀ u_c v_c : V_C, G_C.adj u_c v_c → (g' u_c).val < (g' v_c).val →
      ∃ v : H3Vertex T, ArmEdgeEmbed f (g' u_c).val (g' v_c).val v := by
    intro u_c v_c hadj hlt
    rw [hg'_val u_c, hg'_val v_c] at hlt ⊢
    rcases hemb_adj u_c v_c hadj hlt with hp1 | hp2
    · exact ⟨embC u_c, ArmEdgeEmbed.evenArm (Or.inl ⟨hf_emb u_c, by rw [hp1, hf_emb v_c]⟩)⟩
    · exact ⟨embC v_c, ArmEdgeEmbed.evenArm (Or.inr ⟨hf_emb v_c, by rw [hp2, hf_emb u_c]⟩)⟩
  have hodd_weights : ∀ w, w < (T.numEdges + 1) / 2 → Hit (weight f) (2 * w + 1) := by
    intro w hw
    obtain ⟨x, hxo, hdist⟩ := bh_diag_odd_hit (m_c + 1) w (by omega)
    obtain ⟨u, hu⟩ := hg.1.2 ⟨x, hxo⟩
    have hval : (g u).val = x := congrArg Fin.val hu
    refine ⟨leafC u, ?_⟩
    unfold weight
    rw [hleaf_par u, hf_leaf u, hf_emb u, hval, natDist_symm]
    have h2 : 2 * (m_c + 1) - 1 = 2 * m_c + 1 := by omega
    rw [← h2]; exact hdist
  exact ⟨_, doubled_forest_graceful G_C g' hg' f hf_even hf_odd heven_edges hodd_weights⟩

/-- **Generalized Burzio-Ferrarese Even-Size Contree Theorem (`n = 2m_c`)**:
    If `T` decomposes into an embedded copy `embC` of a graceful contree `(G_C, g)` on `m_c`
    edges where `g(c_top) = m_c`, and every vertex `u ≠ c_top` has a pendant leaf `leafC u`,
    assigning `2 * g(u)` to `embC u` and `(2m_c - 1) - 2 * g(u)` to `leafC u` is graceful. -/
theorem bh_even_contree_graceful {T : RootedH3Tree} {V_C : Type} {m_c : Nat}
    (hn : T.numEdges = 2 * m_c)
    (G_C : SimpleGraph V_C) (g : V_C → Fin (m_c + 1)) (hg : IsGraceful m_c G_C g)
    (c_top : V_C) (htop : (g c_top).val = m_c)
    (embC : V_C → H3Vertex T)
    (leafC : (u : V_C) → u ≠ c_top → H3Vertex T)
    (hleaf_par : ∀ u (hu : u ≠ c_top), (leafC u hu).parent = embC u)
    (hemb_adj : ∀ u_c v_c : V_C, G_C.adj u_c v_c → (g u_c).val < (g v_c).val →
      (embC u_c).parent = embC v_c ∨ (embC v_c).parent = embC u_c)
    (f : H3Vertex T → Nat)
    (hf_emb : ∀ u : V_C, f (embC u) = 2 * (g u).val)
    (hf_leaf : ∀ u (hu : u ≠ c_top), f (leafC u hu) = (2 * m_c - 1) - 2 * (g u).val) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  have hdiv : T.numEdges / 2 = m_c := by omega
  have hodd_cnt : (T.numEdges + 1) / 2 = m_c := by omega
  obtain ⟨g', hg', hg'_val⟩ := cast_graceful hdiv hg
  have hf_even : ∀ x, x < T.numEdges / 2 + 1 → Hit f (2 * x) := by
    intro x hx
    obtain ⟨u, hu⟩ := hg.1.2 ⟨x, by omega⟩
    exact ⟨embC u, by rw [hf_emb u, hu]⟩
  have hf_odd : ∀ k, k < (T.numEdges + 1) / 2 → Hit f (2 * k + 1) := by
    intro k hk
    obtain ⟨u, hu⟩ := hg.1.2 ⟨m_c - 1 - k, by omega⟩
    have hval : (g u).val = m_c - 1 - k := congrArg Fin.val hu
    have hne : u ≠ c_top := fun heq => by subst heq; omega
    refine ⟨leafC u hne, ?_⟩
    rw [hf_leaf u hne, hval]; omega
  have heven_edges : ∀ u_c v_c : V_C, G_C.adj u_c v_c → (g' u_c).val < (g' v_c).val →
      ∃ v : H3Vertex T, ArmEdgeEmbed f (g' u_c).val (g' v_c).val v := by
    intro u_c v_c hadj hlt
    rw [hg'_val u_c, hg'_val v_c] at hlt ⊢
    rcases hemb_adj u_c v_c hadj hlt with hp1 | hp2
    · exact ⟨embC u_c, ArmEdgeEmbed.evenArm (Or.inl ⟨hf_emb u_c, by rw [hp1, hf_emb v_c]⟩)⟩
    · exact ⟨embC v_c, ArmEdgeEmbed.evenArm (Or.inr ⟨hf_emb v_c, by rw [hp2, hf_emb u_c]⟩)⟩
  have hodd_weights : ∀ w, w < (T.numEdges + 1) / 2 → Hit (weight f) (2 * w + 1) := by
    intro w hw
    obtain ⟨x, hxo, hdist⟩ := bh_diag_odd_hit m_c w (by omega)
    obtain ⟨u, hu⟩ := hg.1.2 ⟨x, by omega⟩
    have hval : (g u).val = x := congrArg Fin.val hu
    have hne : u ≠ c_top := fun heq => by subst heq; omega
    refine ⟨leafC u hne, ?_⟩
    unfold weight
    rw [hleaf_par u hne, hf_leaf u hne, hf_emb u, hval, natDist_symm]
    exact hdist
  exact ⟨_, doubled_forest_graceful G_C g' hg' f hf_even hf_odd heven_edges hodd_weights⟩

/-! ## 4. Inductive Two-End Peeling + Shifted Corona Odd-Completion -/

/-- Shifted `[L, R]` corona odd-weight bijection: pairing `2a` (`a ∈ [L, R]`) with
    `2(L + R - a) + 1` hits every odd weight `2w + 1` (`0 ≤ w ≤ R - L`). -/
theorem corona_shift0_odd_hit (L R w : Nat) (hLR : L ≤ R) (hw : w ≤ R - L) :
    ∃ a, L ≤ a ∧ a ≤ R ∧ natDist (2 * a) (2 * (L + R - a) + 1) = 2 * w + 1 := by
  let m := R - L + 1
  obtain ⟨x, hxm, hdist⟩ := bh_diag_odd_hit m w (by dsimp [m]; omega)
  refine ⟨L + x, by omega, by dsimp [m] at hxm; omega, ?_⟩
  have heq : natDist (2 * (L + x)) (2 * (L + R - (L + x)) + 1) =
      natDist (2 * x) (2 * m - 1 - 2 * x) := by
    dsimp [m]; unfold natDist; split <;> split <;> omega
  rw [heq]; exact hdist

/-- Shifted `[L + 1, R + 1]` corona odd-weight bijection: pairing `2a` (`a ∈ [L + 1, R + 1]`)
    with `2(L + R + 1 - a) + 1` (`k ∈ [L, R]`) ALSO unconditionally hits every odd weight
    `2w + 1` (`0 ≤ w ≤ R - L`). -/
theorem corona_shift1_odd_hit (L R w : Nat) (hLR : L ≤ R) (hw : w ≤ R - L) :
    ∃ a, L + 1 ≤ a ∧ a ≤ R + 1 ∧ natDist (2 * a) (2 * (L + R + 1 - a) + 1) = 2 * w + 1 := by
  let m := R - L + 1
  by_cases hpar : (m - 1 + w) % 2 = 0
  · let x := (m - 1 + w) / 2
    refine ⟨L + 1 + x, by omega, by dsimp [x, m]; omega, ?_⟩
    dsimp [x, m]; unfold natDist; split <;> omega
  · let x := (m - 2 - w) / 2
    refine ⟨L + 1 + x, by omega, by dsimp [x, m]; omega, ?_⟩
    dsimp [x, m]; unfold natDist; split <;> omega

/-- Inductive certificate for Two-End Peeling + Shifted Corona odd-difference completion
    (`odd_completion.solve_peel_corona`) on `[L, R]`:
    - `base0`: shifted corona on `a ∈ [L, R]` (`k = L + R - a`),
    - `base1`: shifted corona on `a ∈ [L + 1, R + 1]` (`k = L + R + 1 - a`),
    - `peelL`: boundary peel at `a = L` with `k = R` (hitting weight `2(R - L) + 1`),
    - `peelR`: boundary peel at `a = R + 1` with `k = L` (hitting weight `2(R - L) + 1`). -/
inductive PeelCorona {T : RootedH3Tree} (f : H3Vertex T → Nat) : Nat → Nat → Prop where
  | base0 {L R : Nat} (hLR : L ≤ R)
      (hcov : ∀ a, L ≤ a → a ≤ R → At f (2 * a) (2 * (L + R - a) + 1)) :
      PeelCorona f L R
  | base1 {L R : Nat} (hLR : L ≤ R)
      (hcov : ∀ a, L + 1 ≤ a → a ≤ R + 1 → At f (2 * a) (2 * (L + R + 1 - a) + 1)) :
      PeelCorona f L R
  | peelL {L R : Nat} (hlt : L < R)
      (hstep : At f (2 * L) (2 * R + 1))
      (hrest : PeelCorona f L (R - 1)) :
      PeelCorona f L R
  | peelR {L R : Nat} (hlt : L < R)
      (hstep : At f (2 * (R + 1)) (2 * L + 1))
      (hrest : PeelCorona f (L + 1) R) :
      PeelCorona f L R

/-- Soundness of `PeelCorona`: any `PeelCorona f L R` derivation covers all odd vertex labels
    `{2k + 1 : L ≤ k ≤ R}` and all odd edge weights `{2w + 1 : 0 ≤ w ≤ R - L}`. -/
theorem peel_corona_sound {T : RootedH3Tree} {f : H3Vertex T → Nat} {L R : Nat}
    (hpc : PeelCorona f L R) :
    (∀ k, L ≤ k → k ≤ R → Hit f (2 * k + 1)) ∧
    (∀ w, w ≤ R - L → Hit (weight f) (2 * w + 1)) := by
  induction hpc with
  | @base0 L R hLR hcov =>
    constructor
    · intro k hkL hkR
      have ha := (at_hits (hcov (L + R - k) (by omega) (by omega))).1
      have heq : L + R - (L + R - k) = k := by omega
      rw [heq] at ha; exact ha
    · intro w hw
      obtain ⟨a, haL, haR, hdist⟩ := corona_shift0_odd_hit L R w hLR hw
      have hwt := (at_hits (hcov a haL haR)).2
      rw [natDist_symm, hdist] at hwt; exact hwt
  | @base1 L R hLR hcov =>
    constructor
    · intro k hkL hkR
      have ha := (at_hits (hcov (L + R + 1 - k) (by omega) (by omega))).1
      have heq : L + R + 1 - (L + R + 1 - k) = k := by omega
      rw [heq] at ha; exact ha
    · intro w hw
      obtain ⟨a, haL, haR, hdist⟩ := corona_shift1_odd_hit L R w hLR hw
      have hwt := (at_hits (hcov a haL haR)).2
      rw [natDist_symm, hdist] at hwt; exact hwt
  | @peelL L R hlt hstep _ ih =>
    constructor
    · intro k hkL hkR
      by_cases hk : k = R
      · subst hk; exact (at_hits hstep).1
      · exact ih.1 k hkL (by omega)
    · intro w hw
      by_cases htop : w = R - L
      · subst htop
        have hwt := (at_hits hstep).2
        have hd : natDist (2 * R + 1) (2 * L) = 2 * (R - L) + 1 := by
          unfold natDist; split <;> omega
        rw [hd] at hwt; exact hwt
      · exact ih.2 w (by omega)
  | @peelR L R hlt hstep _ ih =>
    constructor
    · intro k hkL hkR
      by_cases hk : k = L
      · subst hk; exact (at_hits hstep).1
      · exact ih.1 k (by omega) hkR
    · intro w hw
      by_cases htop : w = R - L
      · subst htop
        have hwt := (at_hits hstep).2
        have hd : natDist (2 * L + 1) (2 * (R + 1)) = 2 * (R - L) + 1 := by
          unfold natDist; split <;> omega
        rw [hd] at hwt; exact hwt
      · exact ih.2 w (by omega)

/-- Closed-form Doubled-Forest + Peel-Corona Graceful Theorem (`1 ≤ T.numEdges`). -/
theorem peel_corona_graceful {T : RootedH3Tree} (hn_pos : 1 ≤ T.numEdges) {V_C : Type}
    (G_C : SimpleGraph V_C) (g : V_C → Fin (T.numEdges / 2 + 1))
    (hg : IsGraceful (T.numEdges / 2) G_C g)
    (f : H3Vertex T → Nat)
    (hf_even : ∀ x, x < T.numEdges / 2 + 1 → Hit f (2 * x))
    (heven_edges : ∀ u_c v_c : V_C, G_C.adj u_c v_c → (g u_c).val < (g v_c).val →
      ∃ v : H3Vertex T, ArmEdgeEmbed f (g u_c).val (g v_c).val v)
    (hpc : PeelCorona f 0 ((T.numEdges + 1) / 2 - 1)) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  have ⟨hfo, hwo⟩ := peel_corona_sound hpc
  exact ⟨_, doubled_forest_graceful G_C g hg f hf_even
    (fun k hk => hfo k (Nat.zero_le _) (by omega))
    heven_edges
    (fun w hw => hwo w (by omega))⟩

/-! ## 5. Unconditional Infinite Sparse Diameter-6 Families via Corona & Near-Corona -/

/-- List of `k` ones `[1, ..., 1]` with zero stdlib lemma dependencies. -/
def repOnes : Nat → List Nat
  | 0 => []
  | k + 1 => 1 :: repOnes k

private theorem repOnes_length : ∀ k : Nat, (repOnes k).length = k
  | 0 => rfl
  | k + 1 => by simp [repOnes, repOnes_length k]

private theorem repOnes_sum : ∀ k : Nat, (repOnes k).sum = k
  | 0 => rfl
  | k + 1 => by simp [repOnes, repOnes_sum k]; omega

private theorem repOnes_pos : ∀ (k x : Nat), x ∈ repOnes k → 1 ≤ x
  | 0, _, h => by simp [repOnes] at h
  | k + 1, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_refl 1
    · exact repOnes_pos k x h'

private theorem repOnes_ne_nil {k : Nat} (hk : 1 ≤ k) : repOnes k ≠ [] := by
  cases k with
  | zero => omega
  | succ _ => simp [repOnes]

private theorem repOnes_getElem :
    ∀ (k i : Nat) (hi : i < (repOnes k).length), (repOnes k)[i]'hi = 1
  | 0, _, hi => by simp [repOnes] at hi
  | k + 1, 0, _ => rfl
  | k + 1, i + 1, hi =>
    repOnes_getElem k i (by simp [repOnes] at hi; exact hi)

/-- Sparse `{p}` height-3 branch `(p, [1, ..., 1])` with `max s 1` unit stars. -/
def mkCoronaBranch (p s : Nat) : BranchA where
  p := p
  stars := repOnes (max s 1)
  stars_ne := repOnes_ne_nil (by omega)
  stars_pos := repOnes_pos (max s 1)

private theorem mkCoronaBranch_numEdges (p s : Nat) (hs : 1 ≤ s) :
    (mkCoronaBranch p s).numEdges = 1 + p + 2 * s := by
  have hm : max s 1 = s := by omega
  unfold mkCoronaBranch BranchA.numEdges BranchA.numL2 BranchA.numL3
  dsimp
  rw [hm, repOnes_length, repOnes_sum]
  omega

private theorem map_coronaBranch1_sum :
    ∀ (stars : List Nat), (∀ s ∈ stars, 1 ≤ s) →
      ((stars.map (mkCoronaBranch 1)).map BranchA.numEdges).sum =
      2 * (stars.length + stars.sum)
  | [], _ => rfl
  | s :: ss, hpos => by
    have hs : 1 ≤ s := hpos s List.mem_cons_self
    have hss : ∀ x ∈ ss, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [mkCoronaBranch_numEdges 1 s hs, map_coronaBranch1_sum ss hss]
    omega

/-- **Family 1 (`coronaDiam4`)**: Full corona `(mkDiam4Tree r stars) ∘ K_1`, a height-3
    tree of odd size `n = 2(r + k + ∑ s_i) + 1` (exact diameter 6 whenever `stars.length ≥ 2`),
    with `centerLeaves = 1`, `r` unit shallow stars, and `k` sparse `(1, [1,...,1])` branches. -/
def coronaDiam4 (r : Nat) (stars : List Nat) : RootedH3Tree where
  branchesA := stars.map (mkCoronaBranch 1)
  starsB := repOnes r
  starsB_pos := repOnes_pos r
  centerLeaves := 1

theorem coronaDiam4_graceful (r : Nat) (stars : List Nat) (hpos : ∀ s ∈ stars, 1 ≤ s) :
    HasGracefulLabeling (coronaDiam4 r stars).numEdges (coronaDiam4 r stars).toGraph := by
  let C := mkDiam4Tree r stars hpos
  let T := coronaDiam4 r stars
  obtain ⟨g, hg⟩ := diam4_graceful C rfl
  have hC : C.numEdges = r + stars.length + stars.sum := mkDiam4Tree_numEdges r stars hpos
  have hn : T.numEdges = 2 * C.numEdges + 1 := by
    rw [hC]
    unfold T coronaDiam4 RootedH3Tree.numEdges
    dsimp
    rw [list_map_one_add_sum, repOnes_length, repOnes_sum, map_coronaBranch1_sum stars hpos]
    omega
  have hb_len : ∀ (iv : Nat) (hiv : iv < stars.length),
      (T.branchesA[iv]'(by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv)).stars.length =
      stars[iv]'hiv := by
    intro iv hiv
    have hs : 1 ≤ stars[iv]'hiv := hpos _ (List.getElem_mem hiv)
    dsimp [T, coronaDiam4]
    simp only [List.getElem_map]
    dsimp [mkCoronaBranch]
    rw [repOnes_length]
    omega
  have hb_p_pos : ∀ (iv : Nat) (hiv : iv < stars.length),
      0 < (T.branchesA[iv]'(by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv)).p := by
    intro iv hiv
    dsimp [T, coronaDiam4, mkCoronaBranch]
    simp only [List.getElem_map]
    exact Nat.zero_lt_succ 0
  have hb_s_pos : ∀ (iv : Nat) (hiv : iv < stars.length) (jv : Nat) (hjv : jv < stars[iv]'hiv),
      0 < (T.branchesA[iv]'(by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv)).stars[jv]'(by
        rw [hb_len iv hiv]; exact hjv) := by
    intro iv hiv jv hjv
    have hs : 1 ≤ stars[iv]'hiv := hpos _ (List.getElem_mem hiv)
    have h1 : (T.branchesA[iv]'(by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv)).stars[jv]'(by
        rw [hb_len iv hiv]; exact hjv) = 1 := by
      dsimp [T, coronaDiam4, mkCoronaBranch]
      simp only [List.getElem_map]
      exact repOnes_getElem (max (stars[iv]'hiv) 1) jv (by rw [repOnes_length]; omega)
    omega
  have hl1_pos : ∀ (idxv : Nat) (hidx : idxv < r),
      0 < T.starsB[idxv]'(by dsimp [T, coronaDiam4]; rw [repOnes_length]; exact hidx) := by
    intro idxv hidx
    have h1 : T.starsB[idxv]'(by dsimp [T, coronaDiam4]; rw [repOnes_length]; exact hidx) = 1 :=
      repOnes_getElem r idxv (by rw [repOnes_length]; exact hidx)
    omega
  let embC : H3Vertex C → H3Vertex T
    | .center => .center
    | .l1Leaf ⟨idxv, hidx⟩ =>
        .bRoot ⟨idxv, by dsimp [T, coronaDiam4]; rw [repOnes_length]; exact hidx⟩
    | .bRoot ⟨iv, hiv⟩ =>
        .aRoot ⟨iv, by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv⟩
    | .bLeaf ⟨iv, hiv⟩ ⟨jv, hjv⟩ =>
        .aL2Star ⟨iv, by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv⟩
          ⟨jv, by
            have hj : jv < stars[iv]'hiv := hjv
            change jv < (T.branchesA[iv]'(by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv)).stars.length
            rw [hb_len iv hiv]; exact hj⟩
    | .aRoot i | .aL2Leaf i _ | .aL2Star i _ | .aL3Leaf i _ _ =>
        absurd i.isLt (Nat.not_lt_zero _)
  let leafC : H3Vertex C → H3Vertex T
    | .center => .l1Leaf ⟨0, Nat.zero_lt_succ 0⟩
    | .l1Leaf ⟨idxv, hidx⟩ =>
        .bLeaf ⟨idxv, by dsimp [T, coronaDiam4]; rw [repOnes_length]; exact hidx⟩
          ⟨0, hl1_pos idxv hidx⟩
    | .bRoot ⟨iv, hiv⟩ =>
        .aL2Leaf ⟨iv, by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv⟩
          ⟨0, hb_p_pos iv hiv⟩
    | .bLeaf ⟨iv, hiv⟩ ⟨jv, hjv⟩ =>
        have hj : jv < stars[iv]'hiv := hjv
        .aL3Leaf ⟨iv, by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv⟩
          ⟨jv, by
            change jv < (T.branchesA[iv]'(by dsimp [T, coronaDiam4]; rw [List.length_map]; exact hiv)).stars.length
            rw [hb_len iv hiv]; exact hj⟩
          ⟨0, hb_s_pos iv hiv jv hj⟩
    | .aRoot i | .aL2Leaf i _ | .aL2Star i _ | .aL3Leaf i _ _ =>
        absurd i.isLt (Nat.not_lt_zero _)
  let f : H3Vertex T → Nat
    | .center => 2 * (g .center).val
    | .l1Leaf _ => (2 * C.numEdges + 1) - 2 * (g .center).val
    | .bRoot ⟨idxv, hidx⟩ =>
        2 * (g (.l1Leaf ⟨idxv, by dsimp [T, coronaDiam4] at hidx; rw [repOnes_length] at hidx; exact hidx⟩)).val
    | .bLeaf ⟨idxv, hidx⟩ _ =>
        (2 * C.numEdges + 1) - 2 * (g (.l1Leaf ⟨idxv, by
          dsimp [T, coronaDiam4] at hidx; rw [repOnes_length] at hidx; exact hidx⟩)).val
    | .aRoot ⟨iv, hiv⟩ =>
        2 * (g (.bRoot ⟨iv, by dsimp [T, coronaDiam4] at hiv; rw [List.length_map] at hiv; exact hiv⟩)).val
    | .aL2Leaf ⟨iv, hiv⟩ _ =>
        (2 * C.numEdges + 1) - 2 * (g (.bRoot ⟨iv, by
          dsimp [T, coronaDiam4] at hiv; rw [List.length_map] at hiv; exact hiv⟩)).val
    | .aL2Star ⟨iv, hiv⟩ ⟨jv, hjv⟩ =>
        have hi : iv < stars.length := by
          dsimp [T, coronaDiam4] at hiv; rw [List.length_map] at hiv; exact hiv
        have hj : jv < stars[iv]'hi := by
          change jv < (T.branchesA[iv]'hiv).stars.length at hjv
          rw [hb_len iv hi] at hjv; exact hjv
        2 * (g (.bLeaf ⟨iv, hi⟩ ⟨jv, hj⟩)).val
    | .aL3Leaf ⟨iv, hiv⟩ ⟨jv, hjv⟩ _ =>
        have hi : iv < stars.length := by
          dsimp [T, coronaDiam4] at hiv; rw [List.length_map] at hiv; exact hiv
        have hj : jv < stars[iv]'hi := by
          change jv < (T.branchesA[iv]'hiv).stars.length at hjv
          rw [hb_len iv hi] at hjv; exact hjv
        (2 * C.numEdges + 1) - 2 * (g (.bLeaf ⟨iv, hi⟩ ⟨jv, hj⟩)).val
  have hemb_par : ∀ u : H3Vertex C, u ≠ .center → (embC u).parent = embC u.parent := by
    intro u hu
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  refine bh_odd_contree_graceful hn C.toGraph g hg embC leafC ?_ ?_ f ?_ ?_
  · intro u
    cases u with
    | center => rfl
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  · intro u_c v_c hadj _
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inl (hemb_par u_c hu)
    · exact Or.inr (hemb_par v_c hv)
  · intro u
    cases u with
    | center => rfl
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  · intro u
    cases u with
    | center => rfl
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)

/-- **Family 2 (`nearCoronaCenter`)**: Near-corona omitting only the center leaf (`centerLeaves = 0`),
    an even-size height-3 tree `n = 2(r + k + ∑ s_i)` (including `r = 0`, odd `k ≥ 3`, pure
    `(1, [1,...,1])` branches with zero center leaves and zero shallow stars!). -/
def nearCoronaCenter (r : Nat) (stars : List Nat) : RootedH3Tree where
  branchesA := stars.map (mkCoronaBranch 1)
  starsB := repOnes r
  starsB_pos := repOnes_pos r
  centerLeaves := 0

theorem nearCoronaCenter_graceful (r : Nat) (stars : List Nat) (hpos : ∀ s ∈ stars, 1 ≤ s)
    (hcond : (r + stars.length) % 2 = 1 ∨ 1 ≤ r) :
    HasGracefulLabeling (nearCoronaCenter r stars).numEdges (nearCoronaCenter r stars).toGraph := by
  let C := mkDiam4Tree r stars hpos
  let T := nearCoronaCenter r stars
  obtain ⟨g, hg, htop⟩ := diam4_max_center C rfl hcond
  have hC : C.numEdges = r + stars.length + stars.sum := mkDiam4Tree_numEdges r stars hpos
  have hn : T.numEdges = 2 * C.numEdges := by
    rw [hC]
    unfold T nearCoronaCenter RootedH3Tree.numEdges
    dsimp
    rw [list_map_one_add_sum, repOnes_length, repOnes_sum, map_coronaBranch1_sum stars hpos]
    omega
  have hb_len : ∀ (iv : Nat) (hiv : iv < stars.length),
      (T.branchesA[iv]'(by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv)).stars.length =
      stars[iv]'hiv := by
    intro iv hiv
    have hs : 1 ≤ stars[iv]'hiv := hpos _ (List.getElem_mem hiv)
    dsimp [T, nearCoronaCenter]
    simp only [List.getElem_map]
    dsimp [mkCoronaBranch]
    rw [repOnes_length]
    omega
  have hb_p_pos : ∀ (iv : Nat) (hiv : iv < stars.length),
      0 < (T.branchesA[iv]'(by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv)).p := by
    intro iv hiv
    dsimp [T, nearCoronaCenter, mkCoronaBranch]
    simp only [List.getElem_map]
    exact Nat.zero_lt_succ 0
  have hb_s_pos : ∀ (iv : Nat) (hiv : iv < stars.length) (jv : Nat) (hjv : jv < stars[iv]'hiv),
      0 < (T.branchesA[iv]'(by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv)).stars[jv]'(by
        rw [hb_len iv hiv]; exact hjv) := by
    intro iv hiv jv hjv
    have hs : 1 ≤ stars[iv]'hiv := hpos _ (List.getElem_mem hiv)
    have h1 : (T.branchesA[iv]'(by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv)).stars[jv]'(by
        rw [hb_len iv hiv]; exact hjv) = 1 := by
      dsimp [T, nearCoronaCenter, mkCoronaBranch]
      simp only [List.getElem_map]
      exact repOnes_getElem (max (stars[iv]'hiv) 1) jv (by rw [repOnes_length]; omega)
    omega
  have hl1_pos : ∀ (idxv : Nat) (hidx : idxv < r),
      0 < T.starsB[idxv]'(by dsimp [T, nearCoronaCenter]; rw [repOnes_length]; exact hidx) := by
    intro idxv hidx
    have h1 : T.starsB[idxv]'(by dsimp [T, nearCoronaCenter]; rw [repOnes_length]; exact hidx) = 1 :=
      repOnes_getElem r idxv (by rw [repOnes_length]; exact hidx)
    omega
  let embC : H3Vertex C → H3Vertex T
    | .center => .center
    | .l1Leaf ⟨idxv, hidx⟩ =>
        .bRoot ⟨idxv, by dsimp [T, nearCoronaCenter]; rw [repOnes_length]; exact hidx⟩
    | .bRoot ⟨iv, hiv⟩ =>
        .aRoot ⟨iv, by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv⟩
    | .bLeaf ⟨iv, hiv⟩ ⟨jv, hjv⟩ =>
        .aL2Star ⟨iv, by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv⟩
          ⟨jv, by
            have hj : jv < stars[iv]'hiv := hjv
            change jv < (T.branchesA[iv]'(by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv)).stars.length
            rw [hb_len iv hiv]; exact hj⟩
    | .aRoot i | .aL2Leaf i _ | .aL2Star i _ | .aL3Leaf i _ _ =>
        absurd i.isLt (Nat.not_lt_zero _)
  let leafC : (u : H3Vertex C) → u ≠ .center → H3Vertex T
    | .center, hu => absurd rfl hu
    | .l1Leaf ⟨idxv, hidx⟩, _ =>
        .bLeaf ⟨idxv, by dsimp [T, nearCoronaCenter]; rw [repOnes_length]; exact hidx⟩
          ⟨0, hl1_pos idxv hidx⟩
    | .bRoot ⟨iv, hiv⟩, _ =>
        .aL2Leaf ⟨iv, by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv⟩
          ⟨0, hb_p_pos iv hiv⟩
    | .bLeaf ⟨iv, hiv⟩ ⟨jv, hjv⟩, _ =>
        have hj : jv < stars[iv]'hiv := hjv
        .aL3Leaf ⟨iv, by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv⟩
          ⟨jv, by
            change jv < (T.branchesA[iv]'(by dsimp [T, nearCoronaCenter]; rw [List.length_map]; exact hiv)).stars.length
            rw [hb_len iv hiv]; exact hj⟩
          ⟨0, hb_s_pos iv hiv jv hj⟩
    | .aRoot i, _ | .aL2Leaf i _, _ | .aL2Star i _, _ | .aL3Leaf i _ _, _ =>
        absurd i.isLt (Nat.not_lt_zero _)
  let f : H3Vertex T → Nat
    | .center => 2 * (g .center).val
    | .l1Leaf idx => absurd idx.isLt (Nat.not_lt_zero _)
    | .bRoot ⟨idxv, hidx⟩ =>
        2 * (g (.l1Leaf ⟨idxv, by dsimp [T, nearCoronaCenter] at hidx; rw [repOnes_length] at hidx; exact hidx⟩)).val
    | .bLeaf ⟨idxv, hidx⟩ _ =>
        (2 * C.numEdges - 1) - 2 * (g (.l1Leaf ⟨idxv, by
          dsimp [T, nearCoronaCenter] at hidx; rw [repOnes_length] at hidx; exact hidx⟩)).val
    | .aRoot ⟨iv, hiv⟩ =>
        2 * (g (.bRoot ⟨iv, by dsimp [T, nearCoronaCenter] at hiv; rw [List.length_map] at hiv; exact hiv⟩)).val
    | .aL2Leaf ⟨iv, hiv⟩ _ =>
        (2 * C.numEdges - 1) - 2 * (g (.bRoot ⟨iv, by
          dsimp [T, nearCoronaCenter] at hiv; rw [List.length_map] at hiv; exact hiv⟩)).val
    | .aL2Star ⟨iv, hiv⟩ ⟨jv, hjv⟩ =>
        have hi : iv < stars.length := by
          dsimp [T, nearCoronaCenter] at hiv; rw [List.length_map] at hiv; exact hiv
        have hj : jv < stars[iv]'hi := by
          change jv < (T.branchesA[iv]'hiv).stars.length at hjv
          rw [hb_len iv hi] at hjv; exact hjv
        2 * (g (.bLeaf ⟨iv, hi⟩ ⟨jv, hj⟩)).val
    | .aL3Leaf ⟨iv, hiv⟩ ⟨jv, hjv⟩ _ =>
        have hi : iv < stars.length := by
          dsimp [T, nearCoronaCenter] at hiv; rw [List.length_map] at hiv; exact hiv
        have hj : jv < stars[iv]'hi := by
          change jv < (T.branchesA[iv]'hiv).stars.length at hjv
          rw [hb_len iv hi] at hjv; exact hjv
        (2 * C.numEdges - 1) - 2 * (g (.bLeaf ⟨iv, hi⟩ ⟨jv, hj⟩)).val
  have hemb_par : ∀ u : H3Vertex C, u ≠ .center → (embC u).parent = embC u.parent := by
    intro u hu
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  refine bh_even_contree_graceful hn C.toGraph g hg .center htop embC leafC ?_ ?_ f ?_ ?_
  · intro u hu
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  · intro u_c v_c hadj _
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inl (hemb_par u_c hu)
    · exact Or.inr (hemb_par v_c hv)
  · intro u
    cases u with
    | center => rfl
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  · intro u hu
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)

/-- Branches list for `nearCoronaBRoot`: branch `i₀` has `p = 0` (`(0, [1,...,1])`),
    all other branches have `p = 1` (`(1, [1,...,1])`). -/
def mkNearBranches : List Nat → Nat → List BranchA
  | [], _ => []
  | s :: ss, 0 => mkCoronaBranch 0 s :: ss.map (mkCoronaBranch 1)
  | s :: ss, idx + 1 => mkCoronaBranch 1 s :: mkNearBranches ss idx

private theorem mkNearBranches_length :
    ∀ (stars : List Nat) (idx : Nat), (mkNearBranches stars idx).length = stars.length
  | [], _ => rfl
  | _ :: ss, 0 => by simp [mkNearBranches]
  | _ :: ss, idx + 1 => by simp [mkNearBranches, mkNearBranches_length ss idx]

private theorem mkNearBranches_getElem :
    ∀ (stars : List Nat) (idx i : Nat) (hi : i < (mkNearBranches stars idx).length),
      (mkNearBranches stars idx)[i]'hi =
      mkCoronaBranch (if i = idx then 0 else 1) (stars[i]'(by rw [← mkNearBranches_length stars idx]; exact hi))
  | [], _, _, hi => by simp [mkNearBranches] at hi
  | s :: _, 0, 0, _ => rfl
  | _ :: ss, 0, i + 1, hi => by
    simp only [mkNearBranches, List.getElem_cons_succ, List.getElem_map]
    simp
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: ss, idx + 1, i + 1, hi => by
    simp only [mkNearBranches, List.getElem_cons_succ]
    have ih := mkNearBranches_getElem ss idx i (by simp [mkNearBranches] at hi; exact hi)
    rw [ih]
    by_cases h : i = idx <;> simp [h]

private theorem mkNearBranches_numEdges :
    ∀ (stars : List Nat) (idx : Nat), idx < stars.length → (∀ s ∈ stars, 1 ≤ s) →
      ((mkNearBranches stars idx).map BranchA.numEdges).sum + 1 =
      2 * (stars.length + stars.sum)
  | [], _, hlt, _ => by simp at hlt
  | s :: ss, 0, _, hpos => by
    have hs : 1 ≤ s := hpos s List.mem_cons_self
    have hss : ∀ x ∈ ss, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [mkNearBranches, List.map_cons, List.sum_cons, List.length_cons]
    rw [mkCoronaBranch_numEdges 0 s hs, map_coronaBranch1_sum ss hss]
    omega
  | s :: ss, idx + 1, hlt, hpos => by
    have hs : 1 ≤ s := hpos s List.mem_cons_self
    have hss : ∀ x ∈ ss, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [mkNearBranches, List.map_cons, List.sum_cons, List.length_cons]
    have ih := mkNearBranches_numEdges ss idx (by simp at hlt; omega) hss
    rw [mkCoronaBranch_numEdges 1 s hs]
    omega

/-- **Family 3 (`nearCoronaBRoot`)**: Near-corona omitting the `L_2`-leaf on branch `i₀`
    (`p_{i₀} = 0`, `p_i = 1` for `i ≠ i₀`, `centerLeaves = 1`), an even-size height-3 tree
    `n = 2(r + k + ∑ s_i)` that is **unconditionally graceful for ALL `r`, ALL `stars`
    (even or odd `k`), and ALL `i₀ : Fin stars.length`** via `diam4_max_bRoot`! -/
def nearCoronaBRoot (r : Nat) (stars : List Nat) (i₀ : Nat) : RootedH3Tree where
  branchesA := mkNearBranches stars i₀
  starsB := repOnes r
  starsB_pos := repOnes_pos r
  centerLeaves := 1

theorem nearCoronaBRoot_graceful (r : Nat) (stars : List Nat) (hpos : ∀ s ∈ stars, 1 ≤ s)
    (i₀ : Fin stars.length) :
    HasGracefulLabeling (nearCoronaBRoot r stars i₀.val).numEdges
      (nearCoronaBRoot r stars i₀.val).toGraph := by
  let C := mkDiam4Tree r stars hpos
  let T := nearCoronaBRoot r stars i₀.val
  obtain ⟨g, hg, htop⟩ := diam4_max_bRoot C rfl i₀
  have hC : C.numEdges = r + stars.length + stars.sum := mkDiam4Tree_numEdges r stars hpos
  have hn : T.numEdges = 2 * C.numEdges := by
    rw [hC]
    unfold T nearCoronaBRoot RootedH3Tree.numEdges
    dsimp
    have hnb := mkNearBranches_numEdges stars i₀.val i₀.isLt hpos
    rw [list_map_one_add_sum, repOnes_length, repOnes_sum]
    omega
  have hb_len : ∀ (iv : Nat) (hiv : iv < stars.length),
      (T.branchesA[iv]'(by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv)).stars.length =
      stars[iv]'hiv := by
    intro iv hiv
    have hs : 1 ≤ stars[iv]'hiv := hpos _ (List.getElem_mem hiv)
    dsimp [T, nearCoronaBRoot]
    rw [mkNearBranches_getElem]
    dsimp [mkCoronaBranch]
    rw [repOnes_length]
    omega
  have hb_p_pos : ∀ (iv : Nat) (hiv : iv < stars.length), iv ≠ i₀.val →
      0 < (T.branchesA[iv]'(by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv)).p := by
    intro iv hiv hne
    dsimp [T, nearCoronaBRoot]
    rw [mkNearBranches_getElem]
    simp [mkCoronaBranch, hne]
  have hb_s_pos : ∀ (iv : Nat) (hiv : iv < stars.length) (jv : Nat) (hjv : jv < stars[iv]'hiv),
      0 < (T.branchesA[iv]'(by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv)).stars[jv]'(by
        rw [hb_len iv hiv]; exact hjv) := by
    intro iv hiv jv hjv
    have hs : 1 ≤ stars[iv]'hiv := hpos _ (List.getElem_mem hiv)
    have hge := mkNearBranches_getElem stars i₀.val iv
      (by rw [mkNearBranches_length]; exact hiv)
    have hstars : (T.branchesA[iv]'(by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv)).stars =
        repOnes (max (stars[iv]'hiv) 1) := congrArg BranchA.stars hge
    have hj' : jv < (repOnes (max (stars[iv]'hiv) 1)).length := by
      rw [repOnes_length]; omega
    have h1 : ((T.branchesA[iv]'(by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv)).stars)[jv]'(by
        rw [hb_len iv hiv]; exact hjv) = 1 := by
      simp only [hstars, repOnes_getElem _ _ hj']
    omega
  have hl1_pos : ∀ (idxv : Nat) (hidx : idxv < r),
      0 < T.starsB[idxv]'(by dsimp [T, nearCoronaBRoot]; rw [repOnes_length]; exact hidx) := by
    intro idxv hidx
    have h1 : T.starsB[idxv]'(by dsimp [T, nearCoronaBRoot]; rw [repOnes_length]; exact hidx) = 1 :=
      repOnes_getElem r idxv (by rw [repOnes_length]; exact hidx)
    omega
  let embC : H3Vertex C → H3Vertex T
    | .center => .center
    | .l1Leaf ⟨idxv, hidx⟩ =>
        .bRoot ⟨idxv, by dsimp [T, nearCoronaBRoot]; rw [repOnes_length]; exact hidx⟩
    | .bRoot ⟨iv, hiv⟩ =>
        .aRoot ⟨iv, by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv⟩
    | .bLeaf ⟨iv, hiv⟩ ⟨jv, hjv⟩ =>
        .aL2Star ⟨iv, by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv⟩
          ⟨jv, by
            have hj : jv < stars[iv]'hiv := hjv
            change jv < (T.branchesA[iv]'(by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv)).stars.length
            rw [hb_len iv hiv]; exact hj⟩
    | .aRoot i | .aL2Leaf i _ | .aL2Star i _ | .aL3Leaf i _ _ =>
        absurd i.isLt (Nat.not_lt_zero _)
  let leafC : (u : H3Vertex C) → u ≠ .bRoot i₀ → H3Vertex T
    | .center, _ => .l1Leaf ⟨0, Nat.zero_lt_succ 0⟩
    | .l1Leaf ⟨idxv, hidx⟩, _ =>
        .bLeaf ⟨idxv, by dsimp [T, nearCoronaBRoot]; rw [repOnes_length]; exact hidx⟩
          ⟨0, hl1_pos idxv hidx⟩
    | .bRoot ⟨iv, hiv⟩, hu =>
        .aL2Leaf ⟨iv, by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv⟩
          ⟨0, hb_p_pos iv hiv (fun h => hu (congrArg H3Vertex.bRoot (Fin.ext h)))⟩
    | .bLeaf ⟨iv, hiv⟩ ⟨jv, hjv⟩, _ =>
        have hj : jv < stars[iv]'hiv := hjv
        .aL3Leaf ⟨iv, by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv⟩
          ⟨jv, by
            change jv < (T.branchesA[iv]'(by dsimp [T, nearCoronaBRoot]; rw [mkNearBranches_length]; exact hiv)).stars.length
            rw [hb_len iv hiv]; exact hj⟩
          ⟨0, hb_s_pos iv hiv jv hj⟩
    | .aRoot i, _ | .aL2Leaf i _, _ | .aL2Star i _, _ | .aL3Leaf i _ _, _ =>
        absurd i.isLt (Nat.not_lt_zero _)
  let f : H3Vertex T → Nat
    | .center => 2 * (g .center).val
    | .l1Leaf _ => (2 * C.numEdges - 1) - 2 * (g .center).val
    | .bRoot ⟨idxv, hidx⟩ =>
        2 * (g (.l1Leaf ⟨idxv, by dsimp [T, nearCoronaBRoot] at hidx; rw [repOnes_length] at hidx; exact hidx⟩)).val
    | .bLeaf ⟨idxv, hidx⟩ _ =>
        (2 * C.numEdges - 1) - 2 * (g (.l1Leaf ⟨idxv, by
          dsimp [T, nearCoronaBRoot] at hidx; rw [repOnes_length] at hidx; exact hidx⟩)).val
    | .aRoot ⟨iv, hiv⟩ =>
        2 * (g (.bRoot ⟨iv, by dsimp [T, nearCoronaBRoot] at hiv; rw [mkNearBranches_length] at hiv; exact hiv⟩)).val
    | .aL2Leaf ⟨iv, hiv⟩ _ =>
        (2 * C.numEdges - 1) - 2 * (g (.bRoot ⟨iv, by
          dsimp [T, nearCoronaBRoot] at hiv; rw [mkNearBranches_length] at hiv; exact hiv⟩)).val
    | .aL2Star ⟨iv, hiv⟩ ⟨jv, hjv⟩ =>
        have hi : iv < stars.length := by
          dsimp [T, nearCoronaBRoot] at hiv; rw [mkNearBranches_length] at hiv; exact hiv
        have hj : jv < stars[iv]'hi := by
          change jv < (T.branchesA[iv]'hiv).stars.length at hjv
          rw [hb_len iv hi] at hjv; exact hjv
        2 * (g (.bLeaf ⟨iv, hi⟩ ⟨jv, hj⟩)).val
    | .aL3Leaf ⟨iv, hiv⟩ ⟨jv, hjv⟩ _ =>
        have hi : iv < stars.length := by
          dsimp [T, nearCoronaBRoot] at hiv; rw [mkNearBranches_length] at hiv; exact hiv
        have hj : jv < stars[iv]'hi := by
          change jv < (T.branchesA[iv]'hiv).stars.length at hjv
          rw [hb_len iv hi] at hjv; exact hjv
        (2 * C.numEdges - 1) - 2 * (g (.bLeaf ⟨iv, hi⟩ ⟨jv, hj⟩)).val
  have hemb_par : ∀ u : H3Vertex C, u ≠ .center → (embC u).parent = embC u.parent := by
    intro u hu
    cases u with
    | center => exact absurd rfl hu
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  refine bh_even_contree_graceful hn C.toGraph g hg (.bRoot i₀) htop embC leafC ?_ ?_ f ?_ ?_
  · intro u hu
    cases u with
    | center => rfl
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  · intro u_c v_c hadj _
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inl (hemb_par u_c hu)
    · exact Or.inr (hemb_par v_c hv)
  · intro u
    cases u with
    | center => rfl
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)
  · intro u hu
    cases u with
    | center => rfl
    | l1Leaf idx => rcases idx with ⟨_, _⟩; rfl
    | bRoot i => rcases i with ⟨_, _⟩; rfl
    | bLeaf i j => rcases i with ⟨_, _⟩; rcases j with ⟨_, _⟩; rfl
    | aRoot i | aL2Leaf i _ | aL2Star i _ | aL3Leaf i _ _ =>
      exact absurd i.isLt (Nat.not_lt_zero _)

end DoubledForest
end GracefulDiam6
