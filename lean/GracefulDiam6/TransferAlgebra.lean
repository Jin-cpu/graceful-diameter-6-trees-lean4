/-
  GracefulDiam6.TransferAlgebra
  =============================
  Zero-sorry Lean 4 formalization of Section 2 (Lemmas 1, 2, 3, 4) of `proofs/main_proof.md`,
  plus branch-permutation invariance for `RootedH3Tree`:
  - Lemma 1: General Type-1 Reflection Transfer (`GracefulParentTree.type1Transfer`),
    `BagState`, `BagState.stepRaw`, `BagState.step` (Exact Step-δ Equation), and
    `BagState.initStar` (Initial Star Step from `K_{1,n}`).
  - Lemma 2: Free Leaf Peeling for 0-centered trees (`lemma2_free_leaf_peeling`).
  - Lemma 3: General α-Wrapping Lemma for both caterpillar height-3 branches (Case 3a)
    and height-2 stars (Case 3b).
  - Lemma 4: 3-Step Even-Pair Gadgets (`evenPairRL`, `evenPairLR`) and 4-Vertex
    Period-2 Cancellation (`period2CancelRLLR`, `period2CancelLRRL`).
  - Reindexing / Permutation Invariance for `RootedH3Tree` (`iso_of_perm_branchesA`,
    `iso_of_perm_starsB`, `iso_of_branch_stars_perm`).
-/

import GracefulDiam6.Basic

namespace GracefulDiam6

/-! ## 1. Lemma 1: Type-1 Reflection Transfer & `BagState` -/

/-- **Lemma 1(1)–(2) (General Type-1 Reflection Transfer)**:
    Given a gracefully labeled rooted tree `G` on `Fin (n + 1)`, vertices `u, v`, and a
    decidable subset `S` of leaves attached to `u` avoiding `v` such that `u + v - S = S`,
    reattaching all `x ∈ S` from `u` to `v` yields a new `GracefulParentTree n` with the
    same root and identical edge-difference bijection. -/
def GracefulParentTree.type1Transfer {n : Nat} (G : GracefulParentTree n)
    (u v : Fin (n + 1)) (S : Fin (n + 1) → Prop) [DecidablePred S]
    (hleaf : ∀ x : Fin (n + 1), S x → x ≠ G.root ∧ G.par x = u ∧
      (∀ y : Fin (n + 1), y ≠ G.root → G.par y ≠ x))
    (hv_not : ¬ S v)
    (hsym : ∀ x : Fin (n + 1), S x →
      ∃ y : Fin (n + 1), x.val + y.val = u.val + v.val ∧ S y) :
    GracefulParentTree n := by
  let par' : Fin (n + 1) → Fin (n + 1) := fun x => if S x then v else G.par x
  let rank' : Fin (n + 1) → Nat := fun x => if S x then G.rank v + 1 else G.rank x
  have hroot_not : ¬ S G.root := fun h => (hleaf G.root h).1 rfl
  have hpar'_root : par' G.root = G.root := by
    dsimp [par']; rw [ite_eq_right hroot_not]; exact G.par_root
  have hrank'_lt : ∀ x : Fin (n + 1), x ≠ G.root → rank' (par' x) < rank' x := by
    intro x hx
    by_cases hsx : S x
    · dsimp [par', rank']
      rw [ite_eq_left hsx, ite_eq_right hv_not, ite_eq_left hsx]
      exact Nat.lt_succ_self _
    · dsimp [par', rank']
      rw [ite_eq_right hsx, ite_eq_right hsx]
      have hpar_not : ¬ S (G.par x) := fun hp => (hleaf (G.par x) hp).2.2 x hx rfl
      rw [ite_eq_right hpar_not]
      exact G.rank_lt x hx
  let ψ : Fin (n + 1) → Fin (n + 1) := fun x =>
    if hx : S x then
      ⟨u.val + v.val - x.val, by
        obtain ⟨y, hy, _⟩ := hsym x hx
        have := y.isLt
        omega⟩
    else x
  have hψ_val_pos : ∀ x, (hx : S x) → (ψ x).val = u.val + v.val - x.val := by
    intro x hx; dsimp [ψ]; rw [dite_eq_left hx]
  have hψ_mem : ∀ x, S x → S (ψ x) := by
    intro x hx
    obtain ⟨y, hy, hsy⟩ := hsym x hx
    have heq : ψ x = y := by
      apply Fin.ext
      rw [hψ_val_pos x hx]
      omega
    rw [heq]; exact hsy
  have hψ_not : ∀ x, ¬ S x → ψ x = x := by
    intro x hx; dsimp [ψ]; rw [dite_eq_right hx]
  have hψ_inv : ∀ x, ψ (ψ x) = x := by
    intro x
    by_cases hx : S x
    · have hSψ : S (ψ x) := hψ_mem x hx
      have h1 := hψ_val_pos x hx
      have h2 := hψ_val_pos (ψ x) hSψ
      obtain ⟨y, hy, _⟩ := hsym x hx
      exact Fin.ext (by omega)
    · rw [hψ_not x hx, hψ_not x hx]
  have hψ_ne_root : ∀ x, x ≠ G.root → ψ x ≠ G.root := by
    intro x hx heq
    by_cases hsx : S x
    · exact hroot_not (heq ▸ hψ_mem x hsx)
    · rw [hψ_not x hsx] at heq; exact hx heq
  have hψ_dist : ∀ x, x ≠ G.root →
      natDist (ψ x).val (par' (ψ x)).val = natDist x.val (G.par x).val := by
    intro x hx
    by_cases hsx : S x
    · have hSψ : S (ψ x) := hψ_mem x hsx
      have hparx : G.par x = u := (hleaf x hsx).2.1
      have hpar'ψ : par' (ψ x) = v := by dsimp [par']; rw [ite_eq_left hSψ]
      rw [hparx, hpar'ψ]
      obtain ⟨y, hy, _⟩ := hsym x hsx
      have h1 := hψ_val_pos x hsx
      have hsum : x.val + (ψ x).val = u.val + v.val := by omega
      rw [natDist_symm (ψ x).val v.val, natDist_symm x.val u.val]
      exact natDist_reflect hsum
    · rw [hψ_not x hsx]
      dsimp [par']; rw [ite_eq_right hsx]
  refine
    { root := G.root
      par := par'
      par_root := hpar'_root
      rank := rank'
      rank_lt := hrank'_lt
      edge_diff_bij := ?_ }
  intro d hd1 hdn
  obtain ⟨x, hx_ne, hx_dist, hx_uniq⟩ := G.edge_diff_bij d hd1 hdn
  refine ⟨ψ x, hψ_ne_root x hx_ne, ?_, ?_⟩
  · rw [hψ_dist x hx_ne]; exact hx_dist
  · intro y hy_ne hy_dist
    have hψy_ne : ψ y ≠ G.root := hψ_ne_root y hy_ne
    have hψy_dist : natDist (ψ y).val (G.par (ψ y)).val = d := by
      have := hψ_dist (ψ y) hψy_ne
      rw [hψ_inv] at this
      rw [← this]; exact hy_dist
    have heq : ψ y = x := hx_uniq (ψ y) hψy_ne hψy_dist
    have := congrArg ψ heq
    simpa [hψ_inv] using this

theorem GracefulParentTree.type1Transfer_root {n : Nat} (G : GracefulParentTree n)
    (u v : Fin (n + 1)) (S : Fin (n + 1) → Prop) [DecidablePred S]
    (hleaf : ∀ x, S x → x ≠ G.root ∧ G.par x = u ∧ (∀ y, y ≠ G.root → G.par y ≠ x))
    (hv_not : ¬ S v)
    (hsym : ∀ x, S x → ∃ y : Fin (n + 1), x.val + y.val = u.val + v.val ∧ S y) :
    (G.type1Transfer u v S hleaf hv_not hsym).root = G.root := rfl

theorem GracefulParentTree.type1Transfer_par {n : Nat} (G : GracefulParentTree n)
    (u v : Fin (n + 1)) (S : Fin (n + 1) → Prop) [DecidablePred S]
    (hleaf : ∀ x, S x → x ≠ G.root ∧ G.par x = u ∧ (∀ y, y ≠ G.root → G.par y ≠ x))
    (hv_not : ¬ S v)
    (hsym : ∀ x, S x → ∃ y : Fin (n + 1), x.val + y.val = u.val + v.val ∧ S y)
    (x : Fin (n + 1)) :
    (G.type1Transfer u v S hleaf hv_not hsym).par x = if S x then v else G.par x := rfl

theorem GracefulParentTree.type1Transfer_remains_leaf {n : Nat} (G : GracefulParentTree n)
    (u v : Fin (n + 1)) (S : Fin (n + 1) → Prop) [DecidablePred S]
    (hleaf : ∀ x, S x → x ≠ G.root ∧ G.par x = u ∧ (∀ y, y ≠ G.root → G.par y ≠ x))
    (hv_not : ¬ S v)
    (hsym : ∀ x, S x → ∃ y : Fin (n + 1), x.val + y.val = u.val + v.val ∧ S y)
    (x : Fin (n + 1)) (hx : S x) :
    let G' := G.type1Transfer u v S hleaf hv_not hsym
    x ≠ G'.root ∧ G'.par x = v ∧ (∀ y : Fin (n + 1), y ≠ G'.root → G'.par y ≠ x) := by
  dsimp only
  refine ⟨(hleaf x hx).1, ?_, ?_⟩
  · rw [type1Transfer_par, ite_eq_left hx]
  · intro y hy hpy
    rw [type1Transfer_par] at hpy
    by_cases hsy : S y
    · rw [ite_eq_left hsy] at hpy
      exact hv_not (hpy ▸ hx)
    · rw [ite_eq_right hsy] at hpy
      exact (hleaf x hx).2.2 y hy hpy

/-- A TransferBag state: a gracefully labeled rooted tree on `{0, ..., n}` together with
    an active vertex `cur` currently holding the contiguous interval `[L, R]` of leaves. -/
structure BagState (n : Nat) where
  tree : GracefulParentTree n
  cur : Fin (n + 1)
  L : Nat
  R : Nat
  hLR : L ≤ R
  hRn : R ≤ n
  hcur_out : cur.val < L ∨ R < cur.val
  hbag_leaf : ∀ x : Fin (n + 1), L ≤ x.val → x.val ≤ R →
    x ≠ tree.root ∧ tree.par x = cur ∧ (∀ y : Fin (n + 1), y ≠ tree.root → tree.par y ≠ x)

/-- Low-level contiguous-interval Type-1 transfer on a `BagState`: moves `[L', R'] ⊆ [L, R]`
    from `st.cur` to `v` whenever `L' + R' = st.cur + v` and `v ∉ [L', R']`. -/
def BagState.stepRaw {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val)
    (hv_out : v.val < L' ∨ R' < v.val) : BagState n :=
  let S : Fin (n + 1) → Prop := fun x => L' ≤ x.val ∧ x.val ≤ R'
  have hleaf : ∀ x : Fin (n + 1), S x →
      x ≠ st.tree.root ∧ st.tree.par x = st.cur ∧
      (∀ y, y ≠ st.tree.root → st.tree.par y ≠ x) := fun x ⟨h1, h2⟩ =>
    st.hbag_leaf x (Nat.le_trans hLL' h1) (Nat.le_trans h2 hR'R)
  have hv_not : ¬ S v := fun ⟨h1, h2⟩ => by omega
  have hsym : ∀ x : Fin (n + 1), S x →
      ∃ y : Fin (n + 1), x.val + y.val = st.cur.val + v.val ∧ S y := fun x ⟨h1, h2⟩ =>
    ⟨⟨L' + R' - x.val, by have := st.hRn; omega⟩, by dsimp; omega, by dsimp [S]; omega⟩
  let tree' := st.tree.type1Transfer st.cur v S hleaf hv_not hsym
  { tree := tree'
    cur := v
    L := L'
    R := R'
    hLR := hL'R'
    hRn := Nat.le_trans hR'R st.hRn
    hcur_out := hv_out
    hbag_leaf := fun x h1 h2 =>
      st.tree.type1Transfer_remains_leaf st.cur v S hleaf hv_not hsym x ⟨h1, h2⟩ }

theorem BagState.stepRaw_root {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val) (hv_out : v.val < L' ∨ R' < v.val) :
    (st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out).tree.root = st.tree.root := rfl

theorem BagState.stepRaw_par {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val) (hv_out : v.val < L' ∨ R' < v.val)
    (x : Fin (n + 1)) :
    (st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out).tree.par x =
      if L' ≤ x.val ∧ x.val ≤ R' then v else st.tree.par x := rfl

theorem BagState.stepRaw_par_outside {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val) (hv_out : v.val < L' ∨ R' < v.val)
    (x : Fin (n + 1)) (hx : x.val < L' ∨ R' < x.val) :
    (st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out).tree.par x = st.tree.par x := by
  rw [stepRaw_par]
  have hnot : ¬ (L' ≤ x.val ∧ x.val ≤ R') := fun ⟨h1, h2⟩ => by omega
  rw [ite_eq_right hnot]

theorem BagState.stepRaw_par_kept_left {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val) (hv_out : v.val < L' ∨ R' < v.val)
    (x : Fin (n + 1)) (h1 : st.L ≤ x.val) (h2 : x.val < L') :
    (st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out).tree.par x = st.cur := by
  rw [stepRaw_par_outside st v L' R' hLL' hL'R' hR'R hsum hv_out x (Or.inl h2)]
  exact (st.hbag_leaf x h1 (by omega)).2.1

theorem BagState.stepRaw_par_kept_right {n : Nat} (st : BagState n) (v : Fin (n + 1)) (L' R' : Nat)
    (hLL' : st.L ≤ L') (hL'R' : L' ≤ R') (hR'R : R' ≤ st.R)
    (hsum : L' + R' = st.cur.val + v.val) (hv_out : v.val < L' ∨ R' < v.val)
    (x : Fin (n + 1)) (h1 : R' < x.val) (h2 : x.val ≤ st.R) :
    (st.stepRaw v L' R' hLL' hL'R' hR'R hsum hv_out).tree.par x = st.cur := by
  rw [stepRaw_par_outside st v L' R' hLL' hL'R' hR'R hsum hv_out x (Or.inr h1)]
  exact (st.hbag_leaf x (by omega) h2).2.1

/-- **Lemma 1(3) (Contiguous Interval Step-δ Equation)**:
    Deposit `d` leaves on `st.cur` (`p` on the left, `q` on the right with `p + q = d` and
    `p - q = δ = (cur + v) - (L + R)`), moving `[L + p, R - q]` of size `(R - L + 1) - d`
    and endpoint sum `cur + v` to `v`. -/
def BagState.step {n : Nat} (st : BagState n) (v : Fin (n + 1)) (d : Nat)
    (hpar : ((d : Int) + ((st.cur.val : Int) + (v.val : Int) - ((st.L : Int) + (st.R : Int)))) % 2 = 0)
    (hge_lo : -((d : Int)) ≤ (st.cur.val : Int) + (v.val : Int) - ((st.L : Int) + (st.R : Int)))
    (hge_hi : (st.cur.val : Int) + (v.val : Int) - ((st.L : Int) + (st.R : Int)) ≤ (d : Int))
    (hlt : d < st.R - st.L + 1)
    (hv_out : v.val < st.L + (((d : Int) + ((st.cur.val : Int) + (v.val : Int) - ((st.L : Int) + (st.R : Int)))).toNat / 2) ∨
              st.R - (((d : Int) - ((st.cur.val : Int) + (v.val : Int) - ((st.L : Int) + (st.R : Int)))).toNat / 2) < v.val) :
    BagState n :=
  let δ : Int := (st.cur.val : Int) + (v.val : Int) - ((st.L : Int) + (st.R : Int))
  let p : Nat := ((d : Int) + δ).toNat / 2
  let q : Nat := ((d : Int) - δ).toNat / 2
  st.stepRaw v (st.L + p) (st.R - q)
    (Nat.le_add_right _ _)
    (by have hLR := st.hLR; dsimp [p, q, δ]; omega)
    (Nat.sub_le _ _)
    (by have hLR := st.hLR; dsimp [p, q, δ]; omega)
    hv_out

theorem BagState.step_eq_sum {n : Nat} (st : BagState n) (v : Fin (n + 1)) (d : Nat)
    (hpar hge_lo hge_hi hlt hv_out) :
    let st' := st.step v d hpar hge_lo hge_hi hlt hv_out
    st'.cur = v ∧
    st'.L + st'.R = st.cur.val + v.val ∧
    st'.R - st'.L + 1 = (st.R - st.L + 1) - d := by
  dsimp only [step, stepRaw]
  have hLR := st.hLR
  refine ⟨rfl, by omega, by omega⟩

/-- The initial `BagState` on `K_{1, n}` (`root = 0`, `cur = 0`, bag `[1, n]`). -/
def BagState.ofStar (n : Nat) (hn : 1 ≤ n) : BagState n where
  tree := GracefulParentTree.star n
  cur := ⟨0, Nat.zero_lt_succ n⟩
  L := 1
  R := n
  hLR := hn
  hRn := Nat.le_refl n
  hcur_out := Or.inl (by dsimp; omega)
  hbag_leaf x h1 _ := by
    refine ⟨?_, rfl, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [GracefulParentTree.star] at this; omega
    · intro y hy hpy
      have := congrArg Fin.val hpy
      dsimp [GracefulParentTree.star] at this
      omega

/-- **Lemma 1(4) (Initial Star Step from `K_{1, n}`)**:
    Transfer `[1 + p0, n - q0]` from `0` to `v` (where `p0 + q0 = d`, `q0 - p0 = n + 1 - v`),
    leaving exactly `d` children `[1, p0] ∪ [n - q0 + 1, n]` on `0` and placing bag
    `[1 + p0, n - q0]` of size `n - d` and sum `v` on `v`. -/
def BagState.initStar (n : Nat) (v : Fin (n + 1)) (p0 q0 : Nat)
    (hsum : (1 + p0) + (n - q0) = v.val)
    (hLR : 1 + p0 ≤ n - q0)
    (hv_out : v.val < 1 + p0 ∨ n - q0 < v.val) : BagState n :=
  (BagState.ofStar n (by omega)).stepRaw v (1 + p0) (n - q0)
    (by dsimp [ofStar]; omega)
    hLR
    (by dsimp [ofStar]; omega)
    (by dsimp [ofStar]; omega)
    hv_out

theorem BagState.initStar_props (n : Nat) (v : Fin (n + 1)) (p0 q0 : Nat)
    (hsum : (1 + p0) + (n - q0) = v.val) (hLR : 1 + p0 ≤ n - q0)
    (hv_out : v.val < 1 + p0 ∨ n - q0 < v.val) :
    let st := BagState.initStar n v p0 q0 hsum hLR hv_out
    st.tree.root.val = 0 ∧
    st.cur = v ∧
    st.L = 1 + p0 ∧
    st.R = n - q0 ∧
    st.L + st.R = v.val ∧
    (∀ x : Fin (n + 1), 1 ≤ x.val → x.val ≤ p0 → st.tree.par x = st.tree.root) ∧
    (∀ x : Fin (n + 1), n - q0 + 1 ≤ x.val → x.val ≤ n → st.tree.par x = st.tree.root) := by
  refine ⟨rfl, rfl, rfl, rfl, hsum, ?_, ?_⟩
  · intro x h1 h2
    dsimp only [initStar]
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by omega))]
    rfl
  · intro x h1 h2
    dsimp only [initStar]
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by omega))]
    rfl

/-! ## 2. Lemma 2: Free Leaf Peeling for 0-Centered Trees -/

/-- Strip all depth-1 center leaves from a `RootedH3Tree`. -/
def RootedH3Tree.stripCenterLeaves (T : RootedH3Tree) : RootedH3Tree where
  branchesA := T.branchesA
  starsB := T.starsB
  starsB_pos := T.starsB_pos
  centerLeaves := 0

theorem RootedH3Tree.numEdges_eq_strip_add (T : RootedH3Tree) :
    T.numEdges = T.stripCenterLeaves.numEdges + T.centerLeaves := by
  unfold numEdges stripCenterLeaves
  dsimp
  omega

/-- **Lemma 2 (Free Leaf Peeling for 0-Centered Trees)**:
    If `T.stripCenterLeaves` admits a 0-centered graceful labeling, then `T` admits a
    0-centered graceful labeling (assigning `n_0 + 1, ..., n_0 + r` to the `r` center leaves). -/
theorem lemma2_free_leaf_peeling (T : RootedH3Tree)
    (h0 : HasZeroCenteredGraceful T.stripCenterLeaves.numEdges T.stripCenterLeaves.toGraph .center) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  obtain ⟨f₀, ⟨⟨hf₀_inj, hf₀_surj⟩, hf₀_diff⟩, hf₀_c⟩ := h0
  have hn : T.numEdges = T.stripCenterLeaves.numEdges + T.centerLeaves := T.numEdges_eq_strip_add
  let toBase : (v : H3Vertex T) → (∀ idx, v ≠ .l1Leaf idx) → H3Vertex T.stripCenterLeaves
    | .center, _ => .center
    | .l1Leaf idx, h => absurd rfl (h idx)
    | .bRoot j, _ => .bRoot j
    | .bLeaf j k, _ => .bLeaf j k
    | .aRoot i, _ => .aRoot i
    | .aL2Leaf i k, _ => .aL2Leaf i k
    | .aL2Star i j, _ => .aL2Star i j
    | .aL3Leaf i j k, _ => .aL3Leaf i j k
  let fromBase : H3Vertex T.stripCenterLeaves → H3Vertex T
    | .center => .center
    | .l1Leaf idx => absurd idx.isLt (Nat.not_lt_zero _)
    | .bRoot j => .bRoot j
    | .bLeaf j k => .bLeaf j k
    | .aRoot i => .aRoot i
    | .aL2Leaf i k => .aL2Leaf i k
    | .aL2Star i j => .aL2Star i j
    | .aL3Leaf i j k => .aL3Leaf i j k
  have hfrom_to : ∀ v (hv : ∀ idx, v ≠ .l1Leaf idx), fromBase (toBase v hv) = v := by
    intro v hv; cases v <;> first | rfl | exact absurd rfl (hv _)
  have hto_from : ∀ v₀ : H3Vertex T.stripCenterLeaves, ∀ hv, toBase (fromBase v₀) hv = v₀ := by
    intro v₀ hv; cases v₀ with
    | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | _ => rfl
  have hfrom_ne_l1 : ∀ v₀ : H3Vertex T.stripCenterLeaves, ∀ idx, fromBase v₀ ≠ .l1Leaf idx := by
    intro v₀ idx h
    cases v₀ with
    | l1Leaf idx₀ => exact absurd idx₀.isLt (Nat.not_lt_zero _)
    | _ => cases h
  let f : H3Vertex T → Fin (T.numEdges + 1)
    | .l1Leaf idx => ⟨T.stripCenterLeaves.numEdges + 1 + idx.val, by have := idx.isLt; omega⟩
    | .center => ⟨(f₀ .center).val, by have := (f₀ .center).isLt; omega⟩
    | .bRoot j => ⟨(f₀ (.bRoot j)).val, by have := (f₀ (.bRoot j)).isLt; omega⟩
    | .bLeaf j k => ⟨(f₀ (.bLeaf j k)).val, by have := (f₀ (.bLeaf j k)).isLt; omega⟩
    | .aRoot i => ⟨(f₀ (.aRoot i)).val, by have := (f₀ (.aRoot i)).isLt; omega⟩
    | .aL2Leaf i k => ⟨(f₀ (.aL2Leaf i k)).val, by have := (f₀ (.aL2Leaf i k)).isLt; omega⟩
    | .aL2Star i j => ⟨(f₀ (.aL2Star i j)).val, by have := (f₀ (.aL2Star i j)).isLt; omega⟩
    | .aL3Leaf i j k => ⟨(f₀ (.aL3Leaf i j k)).val, by have := (f₀ (.aL3Leaf i j k)).isLt; omega⟩
  have hf_from : ∀ v₀ : H3Vertex T.stripCenterLeaves, (f (fromBase v₀)).val = (f₀ v₀).val := by
    intro v₀; cases v₀ with
    | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
    | _ => rfl
  have hf_to : ∀ v (hv : ∀ idx, v ≠ .l1Leaf idx), (f v).val = (f₀ (toBase v hv)).val := by
    intro v hv; cases v with
    | l1Leaf idx => exact absurd rfl (hv idx)
    | _ => rfl
  have hf_le_n0 : ∀ v (hv : ∀ idx, v ≠ .l1Leaf idx), (f v).val ≤ T.stripCenterLeaves.numEdges := by
    intro v hv; rw [hf_to v hv]; have := (f₀ (toBase v hv)).isLt; omega
  have hf_adj_base : ∀ u₀ v₀ : H3Vertex T.stripCenterLeaves,
      T.stripCenterLeaves.toGraph.adj u₀ v₀ ↔ T.toGraph.adj (fromBase u₀) (fromBase v₀) := by
    have hpar_eq : ∀ v₀ : H3Vertex T.stripCenterLeaves, (fromBase v₀).parent = fromBase v₀.parent := by
      intro v₀; cases v₀ with
      | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
      | _ => rfl
    have hfrom_inj : Function.Injective fromBase := by
      intro a b hab
      cases a with
      | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
      | _ =>
        cases b with
        | l1Leaf idx => exact absurd idx.isLt (Nat.not_lt_zero _)
        | _ => cases hab <;> rfl
    intro u₀ v₀
    constructor
    · intro h
      rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
      · exact Or.inl ⟨fun h' => hu (hfrom_inj h'), by change (fromBase u₀).parent = fromBase v₀; rw [hpar_eq u₀]; exact congrArg fromBase hp⟩
      · exact Or.inr ⟨fun h' => hv (hfrom_inj h'), by change (fromBase v₀).parent = fromBase u₀; rw [hpar_eq v₀]; exact congrArg fromBase hp⟩
    · intro h
      rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
      · change (fromBase u₀).parent = fromBase v₀ at hp
        rw [hpar_eq u₀] at hp
        exact Or.inl ⟨fun h' => hu (by rw [h']; rfl), hfrom_inj hp⟩
      · change (fromBase v₀).parent = fromBase u₀ at hp
        rw [hpar_eq v₀] at hp
        exact Or.inr ⟨fun h' => hv (by rw [h']; rfl), hfrom_inj hp⟩
  refine ⟨f, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u v huv
    have hv_eq : (f u).val = (f v).val := congrArg Fin.val huv
    by_cases hu : ∃ idx, u = .l1Leaf idx
    · obtain ⟨i1, rfl⟩ := hu
      by_cases hv : ∃ idx, v = .l1Leaf idx
      · obtain ⟨i2, rfl⟩ := hv
        have h1 : (f (.l1Leaf i1)).val = T.stripCenterLeaves.numEdges + 1 + i1.val := rfl
        have h2 : (f (.l1Leaf i2)).val = T.stripCenterLeaves.numEdges + 1 + i2.val := rfl
        exact congrArg H3Vertex.l1Leaf (Fin.ext (by omega))
      · have hle := hf_le_n0 v (fun idx h => hv ⟨idx, h⟩)
        have h1 : (f (.l1Leaf i1)).val = T.stripCenterLeaves.numEdges + 1 + i1.val := rfl
        omega
    · by_cases hv : ∃ idx, v = .l1Leaf idx
      · obtain ⟨i2, rfl⟩ := hv
        have hle := hf_le_n0 u (fun idx h => hu ⟨idx, h⟩)
        have h2 : (f (.l1Leaf i2)).val = T.stripCenterLeaves.numEdges + 1 + i2.val := rfl
        omega
      · have hu' : ∀ idx, u ≠ .l1Leaf idx := fun idx h => hu ⟨idx, h⟩
        have hv' : ∀ idx, v ≠ .l1Leaf idx := fun idx h => hv ⟨idx, h⟩
        rw [hf_to u hu', hf_to v hv'] at hv_eq
        have htb : toBase u hu' = toBase v hv' := hf₀_inj (Fin.ext hv_eq)
        rw [← hfrom_to u hu', ← hfrom_to v hv', htb]
  · intro y
    by_cases hy : y.val ≤ T.stripCenterLeaves.numEdges
    · obtain ⟨v₀, hv₀⟩ := hf₀_surj ⟨y.val, by omega⟩
      refine ⟨fromBase v₀, Fin.ext ?_⟩
      rw [hf_from v₀, hv₀]
    · have hylt := y.isLt
      refine ⟨.l1Leaf ⟨y.val - (T.stripCenterLeaves.numEdges + 1), by omega⟩, Fin.ext ?_⟩
      dsimp [f]; omega
  · intro d hd1 hdn
    by_cases hd0 : d ≤ T.stripCenterLeaves.numEdges
    · obtain ⟨u₀, v₀, hadj₀, hlt₀, heq₀, huniq₀⟩ := hf₀_diff d hd1 hd0
      refine ⟨fromBase u₀, fromBase v₀, (hf_adj_base u₀ v₀).1 hadj₀,
        by rw [hf_from, hf_from]; exact hlt₀,
        by rw [hf_from, hf_from]; exact heq₀, ?_⟩
      intro u' v' hadj' hlt' heq'
      have hu'_not : ∀ idx, u' ≠ .l1Leaf idx := by
        intro idx h; subst h
        have hpar : v' = .center := by
          rcases hadj' with ⟨_, rfl⟩ | ⟨_, hpv⟩
          · rfl
          · cases v' <;> simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpv
        subst hpar
        dsimp [f] at hlt'
        omega
      have hv'_not : ∀ idx, v' ≠ .l1Leaf idx := by
        intro idx h; subst h
        have hpar : u' = .center := by
          rcases hadj' with ⟨_, hpu⟩ | ⟨_, rfl⟩
          · cases u' <;> simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpu
          · rfl
        subst hpar
        dsimp [f] at heq'
        omega
      have hadj₀' : T.stripCenterLeaves.toGraph.adj (toBase u' hu'_not) (toBase v' hv'_not) := by
        rw [hf_adj_base, hfrom_to u' hu'_not, hfrom_to v' hv'_not]; exact hadj'
      have hlt₀' : (f₀ (toBase u' hu'_not)).val < (f₀ (toBase v' hv'_not)).val := by
        rw [← hf_to u' hu'_not, ← hf_to v' hv'_not]; exact hlt'
      have heq₀' : (f₀ (toBase v' hv'_not)).val - (f₀ (toBase u' hu'_not)).val = d := by
        rw [← hf_to u' hu'_not, ← hf_to v' hv'_not]; exact heq'
      have ⟨hu_eq, hv_eq⟩ := huniq₀ _ _ hadj₀' hlt₀' heq₀'
      exact ⟨by rw [← hfrom_to u' hu'_not, hu_eq], by rw [← hfrom_to v' hv'_not, hv_eq]⟩
    · let idx : Fin T.centerLeaves := ⟨d - (T.stripCenterLeaves.numEdges + 1), by omega⟩
      refine ⟨.center, .l1Leaf idx, Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
        by dsimp [f, idx]; omega, by dsimp [f, idx]; omega, ?_⟩
      intro u' v' hadj' hlt' heq'
      have hv'_is : ∃ idx', v' = .l1Leaf idx' := by
        cases v' with
        | l1Leaf idx' => exact ⟨idx', rfl⟩
        | center => have := hf_le_n0 .center (fun _ h => by cases h); omega
        | bRoot j => have := hf_le_n0 (.bRoot j) (fun _ h => by cases h); omega
        | bLeaf j k => have := hf_le_n0 (.bLeaf j k) (fun _ h => by cases h); omega
        | aRoot i => have := hf_le_n0 (.aRoot i) (fun _ h => by cases h); omega
        | aL2Leaf i k => have := hf_le_n0 (.aL2Leaf i k) (fun _ h => by cases h); omega
        | aL2Star i j => have := hf_le_n0 (.aL2Star i j) (fun _ h => by cases h); omega
        | aL3Leaf i j k => have := hf_le_n0 (.aL3Leaf i j k) (fun _ h => by cases h); omega
      obtain ⟨idx', rfl⟩ := hv'_is
      have hu'_is : u' = .center := by
        rcases hadj' with ⟨_, hpu⟩ | ⟨_, rfl⟩
        · cases u' <;> simp [RootedH3Tree.toParentTree, H3Vertex.parent] at hpu
        · rfl
      subst hu'_is
      dsimp [f] at heq'
      exact ⟨rfl, congrArg H3Vertex.l1Leaf (Fin.ext (by dsimp [idx]; omega))⟩
  · exact hf₀_c

/-! ## 3. Lemma 3: General α-Wrapping Lemma (Cases 3a & 3b) -/

/-- Prepend a single height-3 branch `A₀` and add `r` center leaves to a core `T'`. -/
def RootedH3Tree.wrapBranchA (T' : RootedH3Tree) (A₀ : BranchA) (r : Nat) : RootedH3Tree where
  branchesA := A₀ :: T'.branchesA
  starsB := T'.starsB
  starsB_pos := T'.starsB_pos
  centerLeaves := T'.centerLeaves + r

theorem RootedH3Tree.wrapBranchA_numEdges (T' : RootedH3Tree) (A₀ : BranchA) (r : Nat) :
    (T'.wrapBranchA A₀ r).numEdges = T'.numEdges + A₀.numEdges + r := by
  unfold wrapBranchA numEdges
  simp only [List.map_cons, List.sum_cons]
  omega

/-- Prepend a single height-2 star `t ≥ 1` and add `r` center leaves to a core `T'`. -/
def RootedH3Tree.wrapStarB (T' : RootedH3Tree) (t : Nat) (ht : t ≥ 1) (r : Nat) : RootedH3Tree where
  branchesA := T'.branchesA
  starsB := t :: T'.starsB
  starsB_pos := fun x hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ht
    · exact T'.starsB_pos x hx'
  centerLeaves := T'.centerLeaves + r

theorem RootedH3Tree.wrapStarB_numEdges (T' : RootedH3Tree) (t : Nat) (ht : t ≥ 1) (r : Nat) :
    (T'.wrapStarB t ht r).numEdges = T'.numEdges + (1 + t) + r := by
  unfold wrapStarB numEdges
  simp only [List.map_cons, List.sum_cons]
  omega

/-- **Lemma 3 Case 3(a) (General α-Wrapping of a Caterpillar Height-3 Branch)**:
    Given ANY 0-centered core `T'`, wrapping a caterpillar branch `A₀` (`p = ℓ ≥ 0`, `stars = [s]`
    with `s ≥ 1`) plus `r ≥ 0` new center leaves produces a graceful labeling of `T'.wrapBranchA A₀ r`. -/
theorem lemma3_alpha_wrap_caterpillar (T' : RootedH3Tree) (ℓ s r : Nat) (hs : s ≥ 1)
    (hcore : HasZeroCenteredGraceful T'.numEdges T'.toGraph .center) :
    let A₀ : BranchA := { p := ℓ, stars := [s], stars_ne := by simp,
                          stars_pos := fun x hx => by simp at hx; omega }
    HasGracefulLabeling (T'.wrapBranchA A₀ r).numEdges (T'.wrapBranchA A₀ r).toGraph := by
  dsimp only
  let A₀ : BranchA := { p := ℓ, stars := [s], stars_ne := by simp,
                        stars_pos := fun x hx => by simp at hx; omega }
  let T := T'.wrapBranchA A₀ r
  obtain ⟨f', ⟨⟨hf'_inj, hf'_surj⟩, hf'_diff⟩, hf'_c⟩ := hcore
  have hA0_e : A₀.numEdges = ℓ + s + 2 := by
    dsimp [A₀, BranchA.numEdges, BranchA.numL2, BranchA.numL3]; omega
  have hn : T.numEdges = T'.numEdges + ℓ + s + r + 2 := by
    have := T'.wrapBranchA_numEdges A₀ r
    dsimp [T] at this ⊢; omega
  let f : H3Vertex T → Fin (T.numEdges + 1)
    | .center => ⟨ℓ + 1, by omega⟩
    | .l1Leaf idx =>
      if h : idx.val < T'.centerLeaves then
        ⟨(f' (.l1Leaf ⟨idx.val, h⟩)).val + (ℓ + 1), by have := (f' (.l1Leaf ⟨idx.val, h⟩)).isLt; omega⟩
      else
        ⟨T'.numEdges + ℓ + r + 1 - (idx.val - T'.centerLeaves), by
          have := idx.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega⟩
    | .bRoot j => ⟨(f' (.bRoot j)).val + (ℓ + 1), by have := (f' (.bRoot j)).isLt; omega⟩
    | .bLeaf j k => ⟨(f' (.bLeaf j k)).val + (ℓ + 1), by have := (f' (.bLeaf j k)).isLt; omega⟩
    | .aRoot i =>
      if h0 : i.val = 0 then
        ⟨T'.numEdges + ℓ + r + 2, by omega⟩
      else
        ⟨(f' (.aRoot ⟨i.val - 1, by have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega⟩)).val + (ℓ + 1),
          by have := (f' (.aRoot ⟨i.val - 1, by have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega⟩)).isLt; omega⟩
    | .aL2Leaf i k =>
      if h0 : i.val = 0 then
        ⟨ℓ - k.val, by omega⟩
      else
        have hlt : i.val - 1 < T'.branchesA.length := by
          have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega
        have hk : k.val < (T'.branchesA[i.val - 1]'hlt).p := by
          have hge : T.branchesA[i] = T'.branchesA[i.val - 1]'hlt := by
            cases i with | mk iv hi => cases iv with | zero => exact absurd rfl h0 | succ iv' => rfl
          have hp := congrArg BranchA.p hge
          have := k.isLt
          omega
        ⟨(f' (.aL2Leaf ⟨i.val - 1, hlt⟩ ⟨k.val, hk⟩)).val + (ℓ + 1),
          by have := (f' (.aL2Leaf ⟨i.val - 1, hlt⟩ ⟨k.val, hk⟩)).isLt; omega⟩
    | .aL2Star i j =>
      if h0 : i.val = 0 then
        ⟨0, by omega⟩
      else
        have hlt : i.val - 1 < T'.branchesA.length := by
          have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega
        have hj : j.val < (T'.branchesA[i.val - 1]'hlt).stars.length := by
          have hge : T.branchesA[i] = T'.branchesA[i.val - 1]'hlt := by
            cases i with | mk iv hi => cases iv with | zero => exact absurd rfl h0 | succ iv' => rfl
          have hsl := congrArg (fun b => b.stars.length) hge
          have := j.isLt
          omega
        ⟨(f' (.aL2Star ⟨i.val - 1, hlt⟩ ⟨j.val, hj⟩)).val + (ℓ + 1),
          by have := (f' (.aL2Star ⟨i.val - 1, hlt⟩ ⟨j.val, hj⟩)).isLt; omega⟩
    | .aL3Leaf i j k =>
      if h0 : i.val = 0 then
        ⟨T'.numEdges + ℓ + s + r + 2 - k.val, by omega⟩
      else
        have hlt : i.val - 1 < T'.branchesA.length := by
          have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega
        have hge : T.branchesA[i] = T'.branchesA[i.val - 1]'hlt := by
          cases i with | mk iv hi => cases iv with | zero => exact absurd rfl h0 | succ iv' => rfl
        have hj : j.val < (T'.branchesA[i.val - 1]'hlt).stars.length := by
          have hsl := congrArg (fun b => b.stars.length) hge
          have := j.isLt
          omega
        have hk : k.val < (T'.branchesA[i.val - 1]'hlt).stars[j.val]'hj := by
          have hval : (T.branchesA[i]).stars[j] = (T'.branchesA[i.val - 1]'hlt).stars[j.val]'hj := by
            cases i with | mk iv hi => cases iv with | zero => exact absurd rfl h0 | succ iv' => rfl
          have := k.isLt
          omega
        ⟨(f' (.aL3Leaf ⟨i.val - 1, hlt⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩)).val + (ℓ + 1),
          by have := (f' (.aL3Leaf ⟨i.val - 1, hlt⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩)).isLt; omega⟩
  let emb : H3Vertex T' → H3Vertex T
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, by have := idx.isLt; dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩
    | .bRoot j => .bRoot j
    | .bLeaf j k => .bLeaf j k
    | .aRoot i => .aRoot ⟨i.val + 1, by have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩
    | .aL2Leaf i k => .aL2Leaf ⟨i.val + 1, by have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩ k
    | .aL2Star i j => .aL2Star ⟨i.val + 1, by have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩ j
    | .aL3Leaf i j k => .aL3Leaf ⟨i.val + 1, by have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩ j k
  have hemb_f : ∀ v' : H3Vertex T', (f (emb v')).val = (f' v').val + (ℓ + 1) := by
    intro v'
    cases v' with
    | center => dsimp [emb, f]; omega
    | l1Leaf idx => dsimp [emb, f]; rw [dite_eq_left idx.isLt]
    | _ => rfl
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    cases a with
    | center => cases b <;> cases hab; rfl
    | l1Leaf i1 =>
      cases b with
      | l1Leaf i2 => injection hab with h; have hv := congrArg Fin.val h; exact congrArg H3Vertex.l1Leaf (Fin.ext hv)
      | _ => cases hab
    | bRoot j1 => cases b <;> cases hab; rfl
    | bLeaf j1 k1 => cases b <;> cases hab; rfl
    | aRoot i1 =>
      cases b with
      | aRoot i2 =>
        injection hab with h; have hv := congrArg Fin.val h
        exact congrArg H3Vertex.aRoot (Fin.ext (by dsimp at hv; omega))
      | _ => cases hab
    | aL2Leaf i1 k1 =>
      cases b with
      | aL2Leaf i2 k2 =>
        injection hab with h1 h2; have hv := congrArg Fin.val h1
        have hi : i1 = i2 := Fin.ext (by dsimp at hv; omega)
        subst hi; cases h2; rfl
      | _ => cases hab
    | aL2Star i1 j1 =>
      cases b with
      | aL2Star i2 j2 =>
        injection hab with h1 h2; have hv := congrArg Fin.val h1
        have hi : i1 = i2 := Fin.ext (by dsimp at hv; omega)
        subst hi; cases h2; rfl
      | _ => cases hab
    | aL3Leaf i1 j1 k1 =>
      cases b with
      | aL3Leaf i2 j2 k2 =>
        injection hab with h1 h2 h3; have hv := congrArg Fin.val h1
        have hi : i1 = i2 := Fin.ext (by dsimp at hv; omega)
        subst hi; cases h2; cases h3; rfl
      | _ => cases hab
  have hemb_adj : ∀ u' v' : H3Vertex T', T'.toGraph.adj u' v' → T.toGraph.adj (emb u') (emb v') := by
    have hpar : ∀ v' : H3Vertex T', (emb v').parent = emb v'.parent := by
      intro v'; cases v' <;> rfl
    intro u' v' h
    rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · exact Or.inl ⟨fun h' => hu (hemb_inj h'), by change (emb u').parent = emb v'; rw [hpar u']; exact congrArg emb hp⟩
    · exact Or.inr ⟨fun h' => hv (hemb_inj h'), by change (emb v').parent = emb u'; rw [hpar v']; exact congrArg emb hp⟩
  let i0 : Fin T.branchesA.length := ⟨0, by dsimp [T, RootedH3Tree.wrapBranchA]; simp⟩
  have hA0_p : (T.branchesA[i0]).p = ℓ := rfl
  have hA0_slen : (T.branchesA[i0]).stars.length = 1 := rfl
  let j0 : Fin (T.branchesA[i0]).stars.length := ⟨0, by rw [hA0_slen]; omega⟩
  have hA0_s0 : (T.branchesA[i0]).stars[j0] = s := rfl
  have hclass : ∀ v : H3Vertex T,
      (∃ v' : H3Vertex T', v = emb v' ∧ ℓ + 1 ≤ (f v).val ∧ (f v).val ≤ T'.numEdges + (ℓ + 1)) ∨
      (v = .aL2Star i0 j0 ∧ (f v).val = 0) ∨
      (∃ k : Fin ℓ, v = .aL2Leaf i0 k ∧ (f v).val = ℓ - k.val ∧ 1 ≤ (f v).val ∧ (f v).val ≤ ℓ) ∨
      (∃ t : Fin r, v = .l1Leaf ⟨T'.centerLeaves + t.val, by dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩ ∧
        (f v).val = T'.numEdges + ℓ + r + 1 - t.val ∧
        T'.numEdges + ℓ + 2 ≤ (f v).val ∧ (f v).val ≤ T'.numEdges + ℓ + r + 1) ∨
      (v = .aRoot i0 ∧ (f v).val = T'.numEdges + ℓ + r + 2) ∨
      (∃ k : Fin s, v = .aL3Leaf i0 j0 k ∧
        (f v).val = T'.numEdges + ℓ + s + r + 2 - k.val ∧
        T'.numEdges + ℓ + r + 3 ≤ (f v).val ∧ (f v).val ≤ T'.numEdges + ℓ + s + r + 2) := by
    intro v
    cases v with
    | center => left; exact ⟨.center, rfl, by dsimp [f]; omega, by dsimp [f]; omega⟩
    | l1Leaf idx =>
      by_cases h : idx.val < T'.centerLeaves
      · left
        refine ⟨.l1Leaf ⟨idx.val, h⟩, by simp [emb], ?_, ?_⟩
        · dsimp [f]; rw [dite_eq_left h]; dsimp; omega
        · dsimp [f]; rw [dite_eq_left h]; dsimp; have := (f' (.l1Leaf ⟨idx.val, h⟩)).isLt; omega
      · right; right; right; left
        have hlt : idx.val - T'.centerLeaves < r := by
          have := idx.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega
        refine ⟨⟨idx.val - T'.centerLeaves, hlt⟩, by congr 1; exact Fin.ext (by dsimp; omega), ?_, ?_, ?_⟩
        · dsimp [f]; rw [dite_eq_right h]
        · dsimp [f]; rw [dite_eq_right h]; dsimp; omega
        · dsimp [f]; rw [dite_eq_right h]; dsimp; omega
    | bRoot j =>
      left; exact ⟨.bRoot j, rfl, by dsimp [f]; omega, by dsimp [f]; have := (f' (.bRoot j)).isLt; omega⟩
    | bLeaf j k =>
      left; exact ⟨.bLeaf j k, rfl, by dsimp [f]; omega, by dsimp [f]; have := (f' (.bLeaf j k)).isLt; omega⟩
    | aRoot i =>
      by_cases h0 : i.val = 0
      · right; right; right; right; left
        exact ⟨congrArg H3Vertex.aRoot (Fin.ext h0), by dsimp [f]; rw [dite_eq_left h0]⟩
      · left
        have hlt : i.val - 1 < T'.branchesA.length := by
          have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega
        refine ⟨.aRoot ⟨i.val - 1, hlt⟩, by dsimp [emb]; congr 1; exact Fin.ext (by dsimp; omega), ?_, ?_⟩
        · dsimp [f]; rw [dite_eq_right h0]; dsimp; omega
        · dsimp [f]; rw [dite_eq_right h0]; dsimp; have := (f' (.aRoot ⟨i.val - 1, hlt⟩)).isLt; omega
    | aL2Leaf i k =>
      cases i with
      | mk iv hi =>
        cases iv with
        | zero =>
          right; right; left
          have hklt : k.val < ℓ := k.isLt
          exact ⟨⟨k.val, hklt⟩, rfl, by dsimp [f, i0], by dsimp [f, i0]; omega, by dsimp [f, i0]; omega⟩
        | succ iv' =>
          left
          have hlt : iv' < T'.branchesA.length := by dsimp [T, RootedH3Tree.wrapBranchA] at hi; omega
          exact ⟨.aL2Leaf ⟨iv', hlt⟩ k, rfl, by dsimp [f]; omega,
            by dsimp [f]; have := (f' (.aL2Leaf ⟨iv', hlt⟩ k)).isLt; omega⟩
    | aL2Star i j =>
      cases i with
      | mk iv hi =>
        cases iv with
        | zero =>
          right; left
          have hj0 : j.val = 0 := by have := j.isLt; change j.val < (T.branchesA[i0]).stars.length at this; omega
          exact ⟨by congr 1; exact Fin.ext hj0, by dsimp [f]⟩
        | succ iv' =>
          left
          have hlt : iv' < T'.branchesA.length := by dsimp [T, RootedH3Tree.wrapBranchA] at hi; omega
          exact ⟨.aL2Star ⟨iv', hlt⟩ j, rfl, by dsimp [f]; omega,
            by dsimp [f]; have := (f' (.aL2Star ⟨iv', hlt⟩ j)).isLt; omega⟩
    | aL3Leaf i j k =>
      cases i with
      | mk iv hi =>
        cases iv with
        | zero =>
          right; right; right; right; right
          cases j with
          | mk jv hj =>
            have hj0 : jv = 0 := by change jv < (T.branchesA[i0]).stars.length at hj; omega
            subst hj0
            have hklt : k.val < s := k.isLt
            exact ⟨⟨k.val, hklt⟩, rfl, by dsimp [f, i0, j0], by dsimp [f, i0, j0]; omega, by dsimp [f, i0, j0]; omega⟩
        | succ iv' =>
          left
          have hlt : iv' < T'.branchesA.length := by dsimp [T, RootedH3Tree.wrapBranchA] at hi; omega
          exact ⟨.aL3Leaf ⟨iv', hlt⟩ j k, rfl, by dsimp [f]; omega,
            by dsimp [f]; have := (f' (.aL3Leaf ⟨iv', hlt⟩ j k)).isLt; omega⟩
  let inv : Fin (T.numEdges + 1) → H3Vertex T := fun y =>
    if h0 : y.val = 0 then .aL2Star i0 j0
    else if h1 : y.val ≤ ℓ then .aL2Leaf i0 ⟨ℓ - y.val, by rw [hA0_p]; omega⟩
    else if h2 : y.val ≤ T'.numEdges + ℓ + 1 then
      emb (Classical.choose (hf'_surj ⟨y.val - (ℓ + 1), by omega⟩))
    else if h3 : y.val ≤ T'.numEdges + ℓ + r + 1 then
      .l1Leaf ⟨T'.centerLeaves + (T'.numEdges + ℓ + r + 1 - y.val),
        by dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩
    else if h4 : y.val = T'.numEdges + ℓ + r + 2 then .aRoot i0
    else .aL3Leaf i0 j0 ⟨T'.numEdges + ℓ + s + r + 2 - y.val, by rw [hA0_s0]; have := y.isLt; omega⟩
  have hleft : ∀ v : H3Vertex T, inv (f v) = v := by
    intro v
    rcases hclass v with ⟨v', rfl, hv1, hv2⟩ | ⟨rfl, hv0⟩ | ⟨k, rfl, hkv, hv1, hv2⟩ |
      ⟨t, rfl, htv, hv1, hv2⟩ | ⟨rfl, hv0⟩ | ⟨k, rfl, hkv, hv1, hv2⟩
    · dsimp [inv]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1
      apply hf'_inj
      rw [Classical.choose_spec (hf'_surj _)]
      exact Fin.ext (by dsimp; rw [hemb_f v']; omega)
    · dsimp [inv]; rw [dite_eq_left hv0]
    · dsimp [inv]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; have := k.isLt; omega)
    · dsimp [inv]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by have := t.isLt; dsimp; omega)
    · dsimp [inv]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left hv0]
    · dsimp [inv]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1; exact Fin.ext (by dsimp; have := k.isLt; omega)
  have hinj : Function.Injective f := fun u v h => by rw [← hleft u, ← hleft v, h]
  have hbij : Bijective f := bijective_of_injective_equiv T.vertexEquiv hinj
  have hedge_class : ∀ u v : H3Vertex T, T.toGraph.adj u v → (f u).val < (f v).val →
      (∃ u' v' : H3Vertex T', u = emb u' ∧ v = emb v' ∧ T'.toGraph.adj u' v' ∧
        (f' u').val < (f' v').val ∧ (f v).val - (f u).val = (f' v').val - (f' u').val ∧
        (f v).val - (f u).val ≤ T'.numEdges) ∨
      (∃ t : Fin r, u = .center ∧
        v = .l1Leaf ⟨T'.centerLeaves + t.val, by dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩ ∧
        (f v).val - (f u).val = T'.numEdges + r - t.val) ∨
      (u = .center ∧ v = .aRoot i0 ∧ (f v).val - (f u).val = T'.numEdges + r + 1) ∨
      (∃ k : Fin ℓ, u = .aL2Leaf i0 k ∧ v = .aRoot i0 ∧
        (f v).val - (f u).val = T'.numEdges + r + 2 + k.val) ∨
      (u = .aL2Star i0 j0 ∧ v = .aRoot i0 ∧ (f v).val - (f u).val = T'.numEdges + r + ℓ + 2) ∨
      (∃ k : Fin s, u = .aL2Star i0 j0 ∧ v = .aL3Leaf i0 j0 k ∧
        (f v).val - (f u).val = T'.numEdges + r + ℓ + s + 2 - k.val) := by
    have hdir : ∀ x : H3Vertex T, x ≠ .center →
        (∃ x' : H3Vertex T', x' ≠ .center ∧ x = emb x' ∧ x.parent = emb x'.parent) ∨
        (∃ t : Fin r, x = .l1Leaf ⟨T'.centerLeaves + t.val, by dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩ ∧
          x.parent = .center ∧ (f .center).val < (f x).val ∧
          (f x).val - (f .center).val = T'.numEdges + r - t.val) ∨
        (x = .aRoot i0 ∧ x.parent = .center ∧ (f .center).val < (f x).val ∧
          (f x).val - (f .center).val = T'.numEdges + r + 1) ∨
        (∃ k : Fin ℓ, x = .aL2Leaf i0 k ∧ x.parent = .aRoot i0 ∧
          (f x).val < (f (.aRoot i0)).val ∧
          (f (.aRoot i0)).val - (f x).val = T'.numEdges + r + 2 + k.val) ∨
        (x = .aL2Star i0 j0 ∧ x.parent = .aRoot i0 ∧
          (f x).val < (f (.aRoot i0)).val ∧
          (f (.aRoot i0)).val - (f x).val = T'.numEdges + r + ℓ + 2) ∨
        (∃ k : Fin s, x = .aL3Leaf i0 j0 k ∧ x.parent = .aL2Star i0 j0 ∧
          (f (.aL2Star i0 j0)).val < (f x).val ∧
          (f x).val - (f (.aL2Star i0 j0)).val = T'.numEdges + r + ℓ + s + 2 - k.val) := by
      intro x hx
      cases x with
      | center => exact absurd rfl hx
      | l1Leaf idx =>
        by_cases h : idx.val < T'.centerLeaves
        · left; exact ⟨.l1Leaf ⟨idx.val, h⟩, (by intro hc; cases hc), by simp [emb], rfl⟩
        · right; left
          have hlt : idx.val - T'.centerLeaves < r := by
            have := idx.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega
          refine ⟨⟨idx.val - T'.centerLeaves, hlt⟩, by congr 1; exact Fin.ext (by dsimp; omega), rfl, ?_, ?_⟩
          · dsimp [f]; rw [dite_eq_right h]; dsimp; omega
          · dsimp [f]; rw [dite_eq_right h]; dsimp; omega
      | bRoot j => left; exact ⟨.bRoot j, (by intro hc; cases hc), rfl, rfl⟩
      | bLeaf j k => left; exact ⟨.bLeaf j k, (by intro hc; cases hc), rfl, rfl⟩
      | aRoot i =>
        by_cases h0 : i.val = 0
        · right; right; left
          have hi : i = i0 := Fin.ext h0
          subst hi
          refine ⟨rfl, rfl, by dsimp [f, i0]; omega, by dsimp [f, i0]; omega⟩
        · left
          have hlt : i.val - 1 < T'.branchesA.length := by
            have := i.isLt; dsimp [T, RootedH3Tree.wrapBranchA] at this; omega
          exact ⟨.aRoot ⟨i.val - 1, hlt⟩, (by intro hc; cases hc),
            by dsimp [emb]; congr 1; exact Fin.ext (by dsimp; omega), rfl⟩
      | aL2Leaf i k =>
        cases i with
        | mk iv hi =>
          cases iv with
          | zero =>
            right; right; right; left
            have hklt : k.val < ℓ := k.isLt
            refine ⟨k, rfl, rfl, ?_, ?_⟩
            · dsimp [f, i0]; omega
            · dsimp [f, i0]; omega
          | succ iv' =>
            left
            have hlt : iv' < T'.branchesA.length := by
              dsimp [T, RootedH3Tree.wrapBranchA] at hi; omega
            exact ⟨.aL2Leaf ⟨iv', hlt⟩ k, (by intro hc; cases hc), rfl, rfl⟩
      | aL2Star i j =>
        cases i with
        | mk iv hi =>
          cases iv with
          | zero =>
            right; right; right; right; left
            have hj0 : j = j0 := Fin.ext (by
              have := j.isLt; change j.val < (T.branchesA[i0]).stars.length at this; dsimp [j0]; omega)
            subst hj0
            refine ⟨rfl, rfl, by dsimp [f, i0, j0]; omega, by dsimp [f, i0, j0]; omega⟩
          | succ iv' =>
            left
            have hlt : iv' < T'.branchesA.length := by
              dsimp [T, RootedH3Tree.wrapBranchA] at hi; omega
            exact ⟨.aL2Star ⟨iv', hlt⟩ j, (by intro hc; cases hc), rfl, rfl⟩
      | aL3Leaf i j k =>
        cases i with
        | mk iv hi =>
          cases iv with
          | zero =>
            right; right; right; right; right
            cases j with
            | mk jv hj =>
              have hj0 : jv = 0 := by change jv < (T.branchesA[i0]).stars.length at hj; omega
              subst hj0
              have hklt : k.val < s := k.isLt
              refine ⟨k, rfl, rfl, ?_, ?_⟩
              · dsimp [f, i0, j0]; omega
              · dsimp [f, i0, j0]; omega
          | succ iv' =>
            left
            have hlt : iv' < T'.branchesA.length := by
              dsimp [T, RootedH3Tree.wrapBranchA] at hi; omega
            exact ⟨.aL3Leaf ⟨iv', hlt⟩ j k, (by intro hc; cases hc), rfl, rfl⟩
    intro u v hadj hlt
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
      rcases hdir u hu with ⟨u', hu', rfl, hp⟩ | ⟨t, rfl, hp, hlt', _⟩ |
        ⟨rfl, hp, hlt', _⟩ | ⟨k, rfl, hp, _, hdiff⟩ | ⟨rfl, hp, _, hdiff⟩ | ⟨k, rfl, hp, hlt', _⟩
      · left
        rw [hp] at hlt ⊢
        rw [hemb_f, hemb_f] at hlt ⊢
        have hlt_f' : (f' u').val < (f' u'.parent).val := by omega
        have hle_n' : (f' u'.parent).val - (f' u').val ≤ T'.numEdges := by have := (f' u'.parent).isLt; omega
        exact ⟨u', u'.parent, rfl, rfl, Or.inl ⟨hu', rfl⟩, hlt_f', by omega, by omega⟩
      · rw [hp] at hlt; omega
      · rw [hp] at hlt; omega
      · right; right; right; left; rw [hp]; exact ⟨k, rfl, rfl, hdiff⟩
      · right; right; right; right; left; rw [hp]; exact ⟨rfl, rfl, hdiff⟩
      · rw [hp] at hlt; omega
    · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
      rcases hdir v hv with ⟨v', hv', rfl, hp⟩ | ⟨t, rfl, hp, _, hdiff⟩ |
        ⟨rfl, hp, _, hdiff⟩ | ⟨k, rfl, hp, hlt', _⟩ | ⟨rfl, hp, hlt', _⟩ | ⟨k, rfl, hp, _, hdiff⟩
      · left
        rw [hp] at hlt ⊢
        rw [hemb_f, hemb_f] at hlt ⊢
        have hlt_f' : (f' v'.parent).val < (f' v').val := by omega
        have hle_n' : (f' v').val - (f' v'.parent).val ≤ T'.numEdges := by have := (f' v').isLt; omega
        exact ⟨v'.parent, v', rfl, rfl, Or.inr ⟨hv', rfl⟩, hlt_f', by omega, by omega⟩
      · right; left; rw [hp]; exact ⟨t, rfl, rfl, hdiff⟩
      · right; right; left; rw [hp]; exact ⟨rfl, rfl, hdiff⟩
      · rw [hp] at hlt; omega
      · rw [hp] at hlt; omega
      · right; right; right; right; right; rw [hp]; exact ⟨k, rfl, rfl, hdiff⟩
  refine ⟨f, hbij, ?_⟩
  intro d hd1 hdn
  change d ≤ T.numEdges at hdn
  by_cases h1 : d ≤ T'.numEdges
  · obtain ⟨u', v', hadj', hlt', heq', huniq'⟩ := hf'_diff d hd1 h1
    refine ⟨emb u', emb v', hemb_adj u' v' hadj',
      by rw [hemb_f, hemb_f]; omega, by rw [hemb_f, hemb_f]; omega, ?_⟩
    intro u v hadj hlt heq
    rcases hedge_class u v hadj hlt with
      ⟨u₁, v₁, rfl, rfl, hadj₁, hlt₁, hdiff₁, _⟩ | ⟨t, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ |
      ⟨k, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k, _, _, hdiff₁⟩
    · have ⟨hu, hv⟩ := huniq' u₁ v₁ hadj₁ hlt₁ (by omega)
      exact ⟨congrArg emb hu, congrArg emb hv⟩
    · have := t.isLt; omega
    · omega
    · omega
    · omega
    · have := k.isLt; omega
  · by_cases h2 : d ≤ T'.numEdges + r
    · let t : Fin r := ⟨T'.numEdges + r - d, by omega⟩
      let v : H3Vertex T := .l1Leaf ⟨T'.centerLeaves + t.val, by dsimp [T, RootedH3Tree.wrapBranchA]; omega⟩
      refine ⟨.center, v, Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, v] at h; cases h), rfl⟩,
        by dsimp [f, v, t]; rw [dite_eq_right (by omega)]; dsimp; omega,
        by dsimp [f, v, t]; rw [dite_eq_right (by omega)]; dsimp; omega, ?_⟩
      intro u₁ v₁ hadj₁ hlt₁ heq₁
      rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
        ⟨_, _, _, _, _, _, _, hle⟩ | ⟨t₁, rfl, rfl, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ |
        ⟨k, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k, _, _, hdiff₁⟩
      · omega
      · have ht1 := t₁.isLt; have ht := t.isLt
        exact ⟨rfl, by dsimp [v]; congr 1; exact Fin.ext (by dsimp [t]; omega)⟩
      · omega
      · omega
      · omega
      · have := k.isLt; omega
    · by_cases h3 : d = T'.numEdges + r + 1
      · refine ⟨.center, .aRoot i0, Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
          by dsimp [f, i0]; omega, by dsimp [f, i0]; omega, ?_⟩
        intro u₁ v₁ hadj₁ hlt₁ heq₁
        rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
          ⟨_, _, _, _, _, _, _, hle⟩ | ⟨t₁, _, _, hdiff₁⟩ | ⟨rfl, rfl, _⟩ |
          ⟨k, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k, _, _, hdiff₁⟩
        · omega
        · have := t₁.isLt; omega
        · exact ⟨rfl, rfl⟩
        · omega
        · omega
        · have := k.isLt; omega
      · by_cases h4 : d ≤ T'.numEdges + r + ℓ + 1
        · let k : Fin ℓ := ⟨d - (T'.numEdges + r + 2), by omega⟩
          refine ⟨.aL2Leaf i0 k, .aRoot i0, Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
            by dsimp [f, i0, k]; omega, by dsimp [f, i0, k]; omega, ?_⟩
          intro u₁ v₁ hadj₁ hlt₁ heq₁
          rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
            ⟨_, _, _, _, _, _, _, hle⟩ | ⟨t₁, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ |
            ⟨k₁, rfl, rfl, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k₁, _, _, hdiff₁⟩
          · omega
          · have := t₁.isLt; omega
          · omega
          · exact ⟨by congr 1; exact Fin.ext (by dsimp [k]; omega), rfl⟩
          · omega
          · have := k₁.isLt; omega
        · by_cases h5 : d = T'.numEdges + r + ℓ + 2
          · refine ⟨.aL2Star i0 j0, .aRoot i0, Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
              by dsimp [f, i0, j0]; omega, by dsimp [f, i0, j0]; omega, ?_⟩
            intro u₁ v₁ hadj₁ hlt₁ heq₁
            rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
              ⟨_, _, _, _, _, _, _, hle⟩ | ⟨t₁, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ |
              ⟨k₁, _, _, hdiff₁⟩ | ⟨rfl, rfl, _⟩ | ⟨k₁, _, _, hdiff₁⟩
            · omega
            · have := t₁.isLt; omega
            · omega
            · have := k₁.isLt; omega
            · exact ⟨rfl, rfl⟩
            · have := k₁.isLt; omega
          · let k : Fin s := ⟨T'.numEdges + r + ℓ + s + 2 - d, by omega⟩
            refine ⟨.aL2Star i0 j0, .aL3Leaf i0 j0 k, Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
              by dsimp [f, i0, j0, k]; omega, by dsimp [f, i0, j0, k]; omega, ?_⟩
            intro u₁ v₁ hadj₁ hlt₁ heq₁
            rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
              ⟨_, _, _, _, _, _, _, hle⟩ | ⟨t₁, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ |
              ⟨k₁, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k₁, rfl, rfl, hdiff₁⟩
            · omega
            · have := t₁.isLt; omega
            · omega
            · have := k₁.isLt; omega
            · omega
            · have hk1 := k₁.isLt; have hk := k.isLt
              exact ⟨rfl, by congr 1; exact Fin.ext (by dsimp [k]; omega)⟩

/-- **Lemma 3 Case 3(b) (General α-Wrapping of a Height-2 Star `B₀`)**:
    Given ANY 0-centered core `T'`, wrapping a height-2 star `t ≥ 1` plus `r ≥ 0` new
    center leaves produces a graceful labeling of `T'.wrapStarB t ht r`. -/
theorem lemma3_alpha_wrap_starB (T' : RootedH3Tree) (t r : Nat) (ht : t ≥ 1)
    (hcore : HasZeroCenteredGraceful T'.numEdges T'.toGraph .center) :
    HasGracefulLabeling (T'.wrapStarB t ht r).numEdges (T'.wrapStarB t ht r).toGraph := by
  let T := T'.wrapStarB t ht r
  obtain ⟨f', ⟨⟨hf'_inj, hf'_surj⟩, hf'_diff⟩, hf'_c⟩ := hcore
  have hn : T.numEdges = T'.numEdges + t + r + 1 := by
    have := T'.wrapStarB_numEdges t ht r; dsimp [T] at this ⊢; omega
  let f : H3Vertex T → Fin (T.numEdges + 1)
    | .center => ⟨t, by omega⟩
    | .l1Leaf idx =>
      if h : idx.val < T'.centerLeaves then
        ⟨(f' (.l1Leaf ⟨idx.val, h⟩)).val + t, by have := (f' (.l1Leaf ⟨idx.val, h⟩)).isLt; omega⟩
      else
        ⟨T'.numEdges + t + r - (idx.val - T'.centerLeaves), by
          have := idx.isLt; dsimp [T, RootedH3Tree.wrapStarB] at this; omega⟩
    | .bRoot j =>
      if h0 : j.val = 0 then
        ⟨T'.numEdges + t + r + 1, by omega⟩
      else
        have hlt : j.val - 1 < T'.starsB.length := by
          have := j.isLt; dsimp [T, RootedH3Tree.wrapStarB] at this; omega
        ⟨(f' (.bRoot ⟨j.val - 1, hlt⟩)).val + t, by have := (f' (.bRoot ⟨j.val - 1, hlt⟩)).isLt; omega⟩
    | .bLeaf j k =>
      if h0 : j.val = 0 then
        ⟨t - 1 - k.val, by omega⟩
      else
        have hlt : j.val - 1 < T'.starsB.length := by
          have := j.isLt; dsimp [T, RootedH3Tree.wrapStarB] at this; omega
        have hk : k.val < T'.starsB[j.val - 1]'hlt := by
          have hge : T.starsB[j] = T'.starsB[j.val - 1]'hlt := by
            cases j with | mk jv hj => cases jv with | zero => exact absurd rfl h0 | succ jv' => rfl
          have := k.isLt
          omega
        ⟨(f' (.bLeaf ⟨j.val - 1, hlt⟩ ⟨k.val, hk⟩)).val + t,
          by have := (f' (.bLeaf ⟨j.val - 1, hlt⟩ ⟨k.val, hk⟩)).isLt; omega⟩
    | .aRoot i => ⟨(f' (.aRoot i)).val + t, by have := (f' (.aRoot i)).isLt; omega⟩
    | .aL2Leaf i k => ⟨(f' (.aL2Leaf i k)).val + t, by have := (f' (.aL2Leaf i k)).isLt; omega⟩
    | .aL2Star i j => ⟨(f' (.aL2Star i j)).val + t, by have := (f' (.aL2Star i j)).isLt; omega⟩
    | .aL3Leaf i j k => ⟨(f' (.aL3Leaf i j k)).val + t, by have := (f' (.aL3Leaf i j k)).isLt; omega⟩
  let emb : H3Vertex T' → H3Vertex T
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, by have := idx.isLt; dsimp [T, RootedH3Tree.wrapStarB]; omega⟩
    | .bRoot j => .bRoot ⟨j.val + 1, by have := j.isLt; dsimp [T, RootedH3Tree.wrapStarB]; omega⟩
    | .bLeaf j k => .bLeaf ⟨j.val + 1, by have := j.isLt; dsimp [T, RootedH3Tree.wrapStarB]; omega⟩ k
    | .aRoot i => .aRoot i
    | .aL2Leaf i k => .aL2Leaf i k
    | .aL2Star i j => .aL2Star i j
    | .aL3Leaf i j k => .aL3Leaf i j k
  have hemb_f : ∀ v' : H3Vertex T', (f (emb v')).val = (f' v').val + t := by
    intro v'; cases v' with
    | center => dsimp [emb, f]; omega
    | l1Leaf idx => dsimp [emb, f]; rw [dite_eq_left idx.isLt]
    | _ => rfl
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    cases a with
    | center => cases b <;> cases hab; rfl
    | l1Leaf i1 =>
      cases b with
      | l1Leaf i2 => injection hab with h; have hv := congrArg Fin.val h; exact congrArg H3Vertex.l1Leaf (Fin.ext hv)
      | _ => cases hab
    | bRoot j1 =>
      cases b with
      | bRoot j2 =>
        injection hab with h; have hv := congrArg Fin.val h
        exact congrArg H3Vertex.bRoot (Fin.ext (by dsimp at hv; omega))
      | _ => cases hab
    | bLeaf j1 k1 =>
      cases b with
      | bLeaf j2 k2 =>
        injection hab with h1 h2; have hv := congrArg Fin.val h1
        have hj : j1 = j2 := Fin.ext (by dsimp at hv; omega)
        subst hj; cases h2; rfl
      | _ => cases hab
    | aRoot i1 => cases b <;> cases hab; rfl
    | aL2Leaf i1 k1 => cases b <;> cases hab; rfl
    | aL2Star i1 j1 => cases b <;> cases hab; rfl
    | aL3Leaf i1 j1 k1 => cases b <;> cases hab; rfl
  have hemb_adj : ∀ u' v' : H3Vertex T', T'.toGraph.adj u' v' → T.toGraph.adj (emb u') (emb v') := by
    have hpar : ∀ v' : H3Vertex T', (emb v').parent = emb v'.parent := by intro v'; cases v' <;> rfl
    intro u' v' h
    rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · exact Or.inl ⟨fun h' => hu (hemb_inj h'), by change (emb u').parent = emb v'; rw [hpar u']; exact congrArg emb hp⟩
    · exact Or.inr ⟨fun h' => hv (hemb_inj h'), by change (emb v').parent = emb u'; rw [hpar v']; exact congrArg emb hp⟩
  let j0 : Fin T.starsB.length := ⟨0, by dsimp [T, RootedH3Tree.wrapStarB]; simp⟩
  have hB0 : T.starsB[j0] = t := rfl
  have hclass : ∀ v : H3Vertex T,
      (∃ v' : H3Vertex T', v = emb v' ∧ t ≤ (f v).val ∧ (f v).val ≤ T'.numEdges + t) ∨
      (∃ k : Fin t, v = .bLeaf j0 k ∧ (f v).val = t - 1 - k.val ∧ (f v).val < t) ∨
      (∃ idx : Fin r, v = .l1Leaf ⟨T'.centerLeaves + idx.val, by dsimp [T, RootedH3Tree.wrapStarB]; omega⟩ ∧
        (f v).val = T'.numEdges + t + r - idx.val ∧
        T'.numEdges + t + 1 ≤ (f v).val ∧ (f v).val ≤ T'.numEdges + t + r) ∨
      (v = .bRoot j0 ∧ (f v).val = T'.numEdges + t + r + 1) := by
    intro v
    cases v with
    | center => left; exact ⟨.center, rfl, by dsimp [f]; omega, by dsimp [f]; omega⟩
    | l1Leaf idx =>
      by_cases h : idx.val < T'.centerLeaves
      · left; exact ⟨.l1Leaf ⟨idx.val, h⟩, by simp [emb],
          by dsimp [f]; rw [dite_eq_left h]; dsimp; omega,
          by dsimp [f]; rw [dite_eq_left h]; dsimp; have := (f' (.l1Leaf ⟨idx.val, h⟩)).isLt; omega⟩
      · right; right; left
        have hlt : idx.val - T'.centerLeaves < r := by
          have := idx.isLt; dsimp [T, RootedH3Tree.wrapStarB] at this; omega
        refine ⟨⟨idx.val - T'.centerLeaves, hlt⟩, by congr 1; exact Fin.ext (by dsimp; omega), ?_, ?_, ?_⟩
        · dsimp [f]; rw [dite_eq_right h]
        · dsimp [f]; rw [dite_eq_right h]; dsimp; omega
        · dsimp [f]; rw [dite_eq_right h]; dsimp; omega
    | bRoot j =>
      cases j with
      | mk jv hj =>
        cases jv with
        | zero => right; right; right; exact ⟨rfl, by dsimp [f, j0]⟩
        | succ jv' =>
          left
          have hlt : jv' < T'.starsB.length := by dsimp [T, RootedH3Tree.wrapStarB] at hj; omega
          exact ⟨.bRoot ⟨jv', hlt⟩, rfl, by dsimp [f]; omega,
            by dsimp [f]; have := (f' (.bRoot ⟨jv', hlt⟩)).isLt; omega⟩
    | bLeaf j k =>
      cases j with
      | mk jv hj =>
        cases jv with
        | zero =>
          right; left
          exact ⟨k, rfl, by dsimp [f, j0], by dsimp [f, j0]; have := k.isLt; omega⟩
        | succ jv' =>
          left
          have hlt : jv' < T'.starsB.length := by dsimp [T, RootedH3Tree.wrapStarB] at hj; omega
          exact ⟨.bLeaf ⟨jv', hlt⟩ k, rfl, by dsimp [f]; omega,
            by dsimp [f]; have := (f' (.bLeaf ⟨jv', hlt⟩ k)).isLt; omega⟩
    | aRoot i => left; exact ⟨.aRoot i, rfl, by dsimp [f]; omega, by dsimp [f]; have := (f' (.aRoot i)).isLt; omega⟩
    | aL2Leaf i k => left; exact ⟨.aL2Leaf i k, rfl, by dsimp [f]; omega, by dsimp [f]; have := (f' (.aL2Leaf i k)).isLt; omega⟩
    | aL2Star i j => left; exact ⟨.aL2Star i j, rfl, by dsimp [f]; omega, by dsimp [f]; have := (f' (.aL2Star i j)).isLt; omega⟩
    | aL3Leaf i j k => left; exact ⟨.aL3Leaf i j k, rfl, by dsimp [f]; omega, by dsimp [f]; have := (f' (.aL3Leaf i j k)).isLt; omega⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have hv_eq : (f u).val = (f v).val := congrArg Fin.val huv
    rcases hclass u with ⟨u', rfl, hu1, hu2⟩ | ⟨k1, rfl, hku, hu1⟩ |
      ⟨r1, rfl, hru, hu1, hu2⟩ | ⟨rfl, hu0⟩ <;>
    rcases hclass v with ⟨v', rfl, hv1, hv2⟩ | ⟨k2, rfl, hkv, hv1⟩ |
      ⟨r2, rfl, hrv, hv1, hv2⟩ | ⟨rfl, hv0⟩
    all_goals first
      | omega
      | rfl
      | (rw [hemb_f u', hemb_f v'] at hv_eq; exact congrArg emb (hf'_inj (Fin.ext (by omega))))
      | (have hk1 := k1.isLt; have hk2 := k2.isLt; congr 1; exact Fin.ext (by omega))
      | (have hr1 := r1.isLt; have hr2 := r2.isLt; congr 1; exact Fin.ext (by dsimp; omega))
  have hsurj : Function.Surjective f := by
    intro y
    have hy := y.isLt
    by_cases h1 : y.val < t
    · refine ⟨.bLeaf j0 ⟨t - 1 - y.val, by rw [hB0]; omega⟩, Fin.ext ?_⟩
      dsimp [f, j0]; omega
    · by_cases h2 : y.val ≤ T'.numEdges + t
      · obtain ⟨v', hv'⟩ := hf'_surj ⟨y.val - t, by omega⟩
        refine ⟨emb v', Fin.ext ?_⟩
        rw [hemb_f v', hv']; dsimp; omega
      · by_cases h3 : y.val ≤ T'.numEdges + t + r
        · let idx := T'.numEdges + t + r - y.val
          refine ⟨.l1Leaf ⟨T'.centerLeaves + idx, by dsimp [T, RootedH3Tree.wrapStarB, idx]; omega⟩, Fin.ext ?_⟩
          dsimp [f, idx]; rw [dite_eq_right (by omega)]; dsimp; omega
        · refine ⟨.bRoot j0, Fin.ext ?_⟩
          dsimp [f, j0]; omega
  have hedge_class : ∀ u v : H3Vertex T, T.toGraph.adj u v → (f u).val < (f v).val →
      (∃ u' v' : H3Vertex T', u = emb u' ∧ v = emb v' ∧ T'.toGraph.adj u' v' ∧
        (f' u').val < (f' v').val ∧ (f v).val - (f u).val = (f' v').val - (f' u').val ∧
        (f v).val - (f u).val ≤ T'.numEdges) ∨
      (∃ idx : Fin r, u = .center ∧
        v = .l1Leaf ⟨T'.centerLeaves + idx.val, by dsimp [T, RootedH3Tree.wrapStarB]; omega⟩ ∧
        (f v).val - (f u).val = T'.numEdges + r - idx.val) ∨
      (u = .center ∧ v = .bRoot j0 ∧ (f v).val - (f u).val = T'.numEdges + r + 1) ∨
      (∃ k : Fin t, u = .bLeaf j0 k ∧ v = .bRoot j0 ∧
        (f v).val - (f u).val = T'.numEdges + r + 2 + k.val) := by
    have hdir : ∀ x : H3Vertex T, x ≠ .center →
        (∃ x' : H3Vertex T', x' ≠ .center ∧ x = emb x' ∧ x.parent = emb x'.parent) ∨
        (∃ idx : Fin r, x = .l1Leaf ⟨T'.centerLeaves + idx.val, by dsimp [T, RootedH3Tree.wrapStarB]; omega⟩ ∧
          x.parent = .center ∧ (f .center).val < (f x).val ∧
          (f x).val - (f .center).val = T'.numEdges + r - idx.val) ∨
        (x = .bRoot j0 ∧ x.parent = .center ∧ (f .center).val < (f x).val ∧
          (f x).val - (f .center).val = T'.numEdges + r + 1) ∨
        (∃ k : Fin t, x = .bLeaf j0 k ∧ x.parent = .bRoot j0 ∧
          (f x).val < (f (.bRoot j0)).val ∧
          (f (.bRoot j0)).val - (f x).val = T'.numEdges + r + 2 + k.val) := by
      intro x hx
      cases x with
      | center => exact absurd rfl hx
      | l1Leaf idx =>
        by_cases h : idx.val < T'.centerLeaves
        · left; exact ⟨.l1Leaf ⟨idx.val, h⟩, (by intro hc; cases hc), by simp [emb], rfl⟩
        · right; left
          have hlt : idx.val - T'.centerLeaves < r := by
            have := idx.isLt; dsimp [T, RootedH3Tree.wrapStarB] at this; omega
          exact ⟨⟨idx.val - T'.centerLeaves, hlt⟩, by congr 1; exact Fin.ext (by dsimp; omega), rfl,
            by dsimp [f]; rw [dite_eq_right h]; dsimp; omega,
            by dsimp [f]; rw [dite_eq_right h]; dsimp; omega⟩
      | bRoot j =>
        cases j with
        | mk jv hj =>
          cases jv with
          | zero => right; right; left; exact ⟨rfl, rfl, by dsimp [f, j0]; omega, by dsimp [f, j0]; omega⟩
          | succ jv' =>
            left
            have hlt : jv' < T'.starsB.length := by dsimp [T, RootedH3Tree.wrapStarB] at hj; omega
            exact ⟨.bRoot ⟨jv', hlt⟩, (by intro hc; cases hc), rfl, rfl⟩
      | bLeaf j k =>
        cases j with
        | mk jv hj =>
          cases jv with
          | zero =>
            right; right; right
            have hklt : k.val < t := k.isLt
            exact ⟨k, rfl, rfl, by dsimp [f, j0]; omega, by dsimp [f, j0]; omega⟩
          | succ jv' =>
            left
            have hlt : jv' < T'.starsB.length := by dsimp [T, RootedH3Tree.wrapStarB] at hj; omega
            exact ⟨.bLeaf ⟨jv', hlt⟩ k, (by intro hc; cases hc), rfl, rfl⟩
      | aRoot i => left; exact ⟨.aRoot i, (by intro hc; cases hc), rfl, rfl⟩
      | aL2Leaf i k => left; exact ⟨.aL2Leaf i k, (by intro hc; cases hc), rfl, rfl⟩
      | aL2Star i j => left; exact ⟨.aL2Star i j, (by intro hc; cases hc), rfl, rfl⟩
      | aL3Leaf i j k => left; exact ⟨.aL3Leaf i j k, (by intro hc; cases hc), rfl, rfl⟩
    intro u v hadj hlt
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
      rcases hdir u hu with ⟨u', hu', rfl, hp⟩ | ⟨idx, rfl, hp, hlt', _⟩ |
        ⟨rfl, hp, hlt', _⟩ | ⟨k, rfl, hp, _, hdiff⟩
      · left
        rw [hp] at hlt ⊢; rw [hemb_f, hemb_f] at hlt ⊢
        have hlt_f' : (f' u').val < (f' u'.parent).val := by omega
        have hle_n' : (f' u'.parent).val - (f' u').val ≤ T'.numEdges := by have := (f' u'.parent).isLt; omega
        exact ⟨u', u'.parent, rfl, rfl, Or.inl ⟨hu', rfl⟩, hlt_f', by omega, by omega⟩
      · rw [hp] at hlt; omega
      · rw [hp] at hlt; omega
      · right; right; right; rw [hp]; exact ⟨k, rfl, rfl, hdiff⟩
    · dsimp only [RootedH3Tree.toParentTree] at hlt ⊢
      rcases hdir v hv with ⟨v', hv', rfl, hp⟩ | ⟨idx, rfl, hp, _, hdiff⟩ |
        ⟨rfl, hp, _, hdiff⟩ | ⟨k, rfl, hp, hlt', _⟩
      · left
        rw [hp] at hlt ⊢; rw [hemb_f, hemb_f] at hlt ⊢
        have hlt_f' : (f' v'.parent).val < (f' v').val := by omega
        have hle_n' : (f' v').val - (f' v'.parent).val ≤ T'.numEdges := by have := (f' v').isLt; omega
        exact ⟨v'.parent, v', rfl, rfl, Or.inr ⟨hv', rfl⟩, hlt_f', by omega, by omega⟩
      · right; left; rw [hp]; exact ⟨idx, rfl, rfl, hdiff⟩
      · right; right; left; rw [hp]; exact ⟨rfl, rfl, hdiff⟩
      · rw [hp] at hlt; omega
  refine ⟨f, ⟨hinj, hsurj⟩, ?_⟩
  intro d hd1 hdn
  change d ≤ T.numEdges at hdn
  by_cases h1 : d ≤ T'.numEdges
  · obtain ⟨u', v', hadj', hlt', heq', huniq'⟩ := hf'_diff d hd1 h1
    refine ⟨emb u', emb v', hemb_adj u' v' hadj',
      by rw [hemb_f, hemb_f]; omega, by rw [hemb_f, hemb_f]; omega, ?_⟩
    intro u v hadj hlt heq
    rcases hedge_class u v hadj hlt with
      ⟨u₁, v₁, rfl, rfl, hadj₁, hlt₁, hdiff₁, _⟩ | ⟨idx, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k, _, _, hdiff₁⟩
    · have ⟨hu, hv⟩ := huniq' u₁ v₁ hadj₁ hlt₁ (by omega)
      exact ⟨congrArg emb hu, congrArg emb hv⟩
    · have := idx.isLt; omega
    · omega
    · omega
  · by_cases h2 : d ≤ T'.numEdges + r
    · let idx : Fin r := ⟨T'.numEdges + r - d, by omega⟩
      let v : H3Vertex T := .l1Leaf ⟨T'.centerLeaves + idx.val, by dsimp [T, RootedH3Tree.wrapStarB]; omega⟩
      refine ⟨.center, v, Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, v] at h; cases h), rfl⟩,
        by dsimp [f, v, idx]; rw [dite_eq_right (by omega)]; dsimp; omega,
        by dsimp [f, v, idx]; rw [dite_eq_right (by omega)]; dsimp; omega, ?_⟩
      intro u₁ v₁ hadj₁ hlt₁ heq₁
      rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
        ⟨_, _, _, _, _, _, _, hle⟩ | ⟨idx₁, rfl, rfl, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k, _, _, hdiff₁⟩
      · omega
      · have h1' := idx₁.isLt; have h2' := idx.isLt
        exact ⟨rfl, by dsimp [v]; congr 1; exact Fin.ext (by dsimp [idx]; omega)⟩
      · omega
      · omega
    · by_cases h3 : d = T'.numEdges + r + 1
      · refine ⟨.center, .bRoot j0, Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
          by dsimp [f, j0]; omega, by dsimp [f, j0]; omega, ?_⟩
        intro u₁ v₁ hadj₁ hlt₁ heq₁
        rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
          ⟨_, _, _, _, _, _, _, hle⟩ | ⟨idx₁, _, _, hdiff₁⟩ | ⟨rfl, rfl, _⟩ | ⟨k, _, _, hdiff₁⟩
        · omega
        · have := idx₁.isLt; omega
        · exact ⟨rfl, rfl⟩
        · omega
      · let k : Fin t := ⟨d - (T'.numEdges + r + 2), by omega⟩
        refine ⟨.bLeaf j0 k, .bRoot j0, Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree] at h; cases h), rfl⟩,
          by dsimp [f, j0, k]; omega, by dsimp [f, j0, k]; omega, ?_⟩
        intro u₁ v₁ hadj₁ hlt₁ heq₁
        rcases hedge_class u₁ v₁ hadj₁ hlt₁ with
          ⟨_, _, _, _, _, _, _, hle⟩ | ⟨idx₁, _, _, hdiff₁⟩ | ⟨_, _, hdiff₁⟩ | ⟨k₁, rfl, rfl, hdiff₁⟩
        · omega
        · have := idx₁.isLt; omega
        · omega
        · exact ⟨by congr 1; exact Fin.ext (by dsimp [k]; omega), rfl⟩

/-! ## 4. Lemma 4: 3-Step Even-Pair Gadget & 4-Vertex Period-2 Cancellation -/

/-- **Lemma 4(1) (Right-to-Left Even Pair, δ = +1)**:
    Starting from `cur = u`, `L + R = S0`, `u + v = S0 + 1`, `u + z = S0 + 2`, executes:
      `u --(1)--> v`, `v --(d2)--> u`, `u --(d1 - 1)--> z`
    for even `d1, d2 ≥ 2` with `d1 + d2 < R - L + 1`. -/
def BagState.evenPairRL {n : Nat} (st : BagState n) (v z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (huv : st.cur.val + v.val = st.L + st.R + 1)
    (huz : st.cur.val + z.val = st.L + st.R + 2)
    (hv_out : v.val < st.L ∨ st.R < v.val)
    (hz_out : z.val < st.L ∨ st.R < z.val) : BagState n :=
  let u := st.cur
  let st1 := st.stepRaw v (st.L + 1) st.R
    (by omega) (by have := st.hLR; omega) (Nat.le_refl _) (by omega) (by omega)
  let st2 := st1.stepRaw u (st.L + 1 + d2 / 2) (st.R - d2 / 2)
    (by dsimp [st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hLR; omega)
    (by dsimp [st1, stepRaw]; have := st.hLR; omega)
    (by dsimp [st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hcur_out; have := st.hLR; omega)
  st2.stepRaw z (st.L + (d1 + d2) / 2 + 1) (st.R - (d1 + d2) / 2 + 1)
    (by dsimp [st2, st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hLR; omega)
    (by dsimp [st2, st1, stepRaw]; have := st.hLR; omega)
    (by dsimp [st2, st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hLR; omega)

theorem BagState.evenPairRL_props {n : Nat} (st : BagState n) (v z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (huv : st.cur.val + v.val = st.L + st.R + 1)
    (huz : st.cur.val + z.val = st.L + st.R + 2)
    (hv_out : v.val < st.L ∨ st.R < v.val)
    (hz_out : z.val < st.L ∨ st.R < z.val) :
    let st' := st.evenPairRL v z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit huv huz hv_out hz_out
    st'.tree.root = st.tree.root ∧
    st'.cur = z ∧
    st'.L = st.L + (d1 + d2) / 2 + 1 ∧
    st'.R = st.R - (d1 + d2) / 2 + 1 ∧
    st'.L + st'.R = st.L + st.R + 2 ∧
    (∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → st'.tree.par x = st.tree.par x) ∧
    (∀ x : Fin (n + 1), x.val = st.L → st'.tree.par x = st.cur) ∧
    (∀ x : Fin (n + 1), st.L + 1 ≤ x.val → x.val ≤ st.L + d2 / 2 → st'.tree.par x = v) ∧
    (∀ x : Fin (n + 1), st.L + d2 / 2 + 1 ≤ x.val → x.val ≤ st.L + (d1 + d2) / 2 → st'.tree.par x = st.cur) ∧
    (∀ x : Fin (n + 1), st.R - (d1 + d2) / 2 + 2 ≤ x.val → x.val ≤ st.R - d2 / 2 → st'.tree.par x = st.cur) ∧
    (∀ x : Fin (n + 1), st.R - d2 / 2 + 1 ≤ x.val → x.val ≤ st.R → st'.tree.par x = v) := by
  dsimp only [evenPairRL]
  refine ⟨rfl, rfl, rfl, rfl, by dsimp only [stepRaw]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega),
        stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega),
        stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega)]
  · intro x hx
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by omega)),
        stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by omega)),
        stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by omega) (by omega)]
  · intro x h1 h2
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by omega)),
        stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [stepRaw]; omega) (by omega)]
    rfl
  · intro x h1 h2
    rw [stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [stepRaw]; omega) (by omega)]
    rfl
  · intro x h1 h2
    rw [stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by omega) (by dsimp [stepRaw]; omega)]
    rfl
  · intro x h1 h2
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by omega)),
        stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by omega) (by dsimp [stepRaw]; omega)]
    rfl

/-- **Lemma 4(2) (Left-to-Right Mirror Even Pair, δ = -1)**:
    Starting from `cur = v`, `L + R = S0`, `v + u = S0 - 1`, `v + z = S0 - 2`, executes:
      `v --(1)--> u`, `u --(d2)--> v`, `v --(d1 - 1)--> z`
    for even `d1, d2 ≥ 2` with `d1 + d2 < R - L + 1`. -/
def BagState.evenPairLR {n : Nat} (st : BagState n) (u z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (hvu : st.cur.val + u.val + 1 = st.L + st.R)
    (hvz : st.cur.val + z.val + 2 = st.L + st.R)
    (hu_out : u.val < st.L ∨ st.R < u.val)
    (hz_out : z.val < st.L ∨ st.R < z.val) : BagState n :=
  let v := st.cur
  let st1 := st.stepRaw u st.L (st.R - 1)
    (Nat.le_refl _) (by have := st.hLR; omega) (by omega) (by have := st.hLR; omega) (by have := st.hLR; omega)
  let st2 := st1.stepRaw v (st.L + d2 / 2) (st.R - 1 - d2 / 2)
    (by dsimp [st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hLR; omega)
    (by dsimp [st1, stepRaw]; have := st.hLR; omega)
    (by dsimp [st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hcur_out; have := st.hLR; omega)
  st2.stepRaw z (st.L + (d1 + d2) / 2 - 1) (st.R - (d1 + d2) / 2 - 1)
    (by dsimp [st2, st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hLR; omega)
    (by dsimp [st2, st1, stepRaw]; have := st.hLR; omega)
    (by dsimp [st2, st1, stepRaw]; have := st.hLR; omega)
    (by have := st.hLR; omega)

theorem BagState.evenPairLR_props {n : Nat} (st : BagState n) (u z : Fin (n + 1)) (d1 d2 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hfit : d1 + d2 < st.R - st.L + 1)
    (hvu : st.cur.val + u.val + 1 = st.L + st.R)
    (hvz : st.cur.val + z.val + 2 = st.L + st.R)
    (hu_out : u.val < st.L ∨ st.R < u.val)
    (hz_out : z.val < st.L ∨ st.R < z.val) :
    let st' := st.evenPairLR u z d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev hfit hvu hvz hu_out hz_out
    st'.tree.root = st.tree.root ∧
    st'.cur = z ∧
    st'.L = st.L + (d1 + d2) / 2 - 1 ∧
    st'.R = st.R - (d1 + d2) / 2 - 1 ∧
    st'.L + st'.R + 2 = st.L + st.R ∧
    (∀ x : Fin (n + 1), (x.val < st.L ∨ st.R < x.val) → st'.tree.par x = st.tree.par x) ∧
    (∀ x : Fin (n + 1), st.L ≤ x.val → x.val ≤ st.L + d2 / 2 - 1 → st'.tree.par x = u) ∧
    (∀ x : Fin (n + 1), st.L + d2 / 2 ≤ x.val → x.val ≤ st.L + (d1 + d2) / 2 - 2 → st'.tree.par x = st.cur) ∧
    (∀ x : Fin (n + 1), st.R - (d1 + d2) / 2 ≤ x.val → x.val ≤ st.R - 1 - d2 / 2 → st'.tree.par x = st.cur) ∧
    (∀ x : Fin (n + 1), st.R - d2 / 2 ≤ x.val → x.val ≤ st.R - 1 → st'.tree.par x = u) ∧
    (∀ x : Fin (n + 1), x.val = st.R → st'.tree.par x = st.cur) := by
  dsimp only [evenPairLR]
  refine ⟨rfl, rfl, rfl, rfl, by dsimp only [stepRaw]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega),
        stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega),
        stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (by omega)]
  · intro x h1 h2
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inl (by omega)),
        stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [stepRaw]; omega) (by omega)]
    rfl
  · intro x h1 h2
    rw [stepRaw_par_kept_left _ _ _ _ _ _ _ _ _ x (by dsimp [stepRaw]; omega) (by omega)]
    rfl
  · intro x h1 h2
    rw [stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by omega) (by dsimp [stepRaw]; omega)]
    rfl
  · intro x h1 h2
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by omega)),
        stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by omega) (by dsimp [stepRaw]; omega)]
    rfl
  · intro x hx
    rw [stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by omega)),
        stepRaw_par_outside _ _ _ _ _ _ _ _ _ x (Or.inr (by omega)),
        stepRaw_par_kept_right _ _ _ _ _ _ _ _ _ x (by omega) (by omega)]

/-- **Lemma 4(3a) (4-Vertex Period-2 Cancellation, RL followed by LR)**. -/
def BagState.period2CancelRLLR {n : Nat} (st : BagState n)
    (v1 v2 u2 z : Fin (n + 1)) (d1 d2 d3 d4 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hd3_ge : 2 ≤ d3) (hd3_ev : d3 % 2 = 0)
    (hd4_ge : 2 ≤ d4) (hd4_ev : d4 % 2 = 0)
    (hfit : d1 + d2 + d3 + d4 < st.R - st.L + 1)
    (huv1 : st.cur.val + v1.val = st.L + st.R + 1)
    (huv2 : st.cur.val + v2.val = st.L + st.R + 2)
    (hv2u2 : v2.val + u2.val = st.L + st.R + 1)
    (hv2z : v2.val + z.val = st.L + st.R)
    (hv1_out : v1.val < st.L ∨ st.R < v1.val)
    (hv2_out : v2.val < st.L ∨ st.R < v2.val)
    (hu2_out : u2.val < st.L ∨ st.R < u2.val)
    (hz_out : z.val < st.L ∨ st.R < z.val) : BagState n :=
  let st1 := st.evenPairRL v1 v2 d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev (by omega) huv1 huv2 hv1_out hv2_out
  st1.evenPairLR u2 z d3 d4 hd3_ge hd3_ev hd4_ge hd4_ev
    (by dsimp [st1, evenPairRL, stepRaw]; omega)
    (by dsimp [st1, evenPairRL, stepRaw]; omega)
    (by dsimp [st1, evenPairRL, stepRaw]; omega)
    (by dsimp [st1, evenPairRL, stepRaw]; omega)
    (by dsimp [st1, evenPairRL, stepRaw]; omega)

theorem BagState.period2CancelRLLR_bounds {n : Nat} (st : BagState n)
    (v1 v2 u2 z : Fin (n + 1)) (d1 d2 d3 d4 : Nat)
    (hd1_ge hd1_ev hd2_ge hd2_ev hd3_ge hd3_ev hd4_ge hd4_ev hfit
     huv1 huv2 hv2u2 hv2z hv1_out hv2_out hu2_out hz_out) :
    let st' := st.period2CancelRLLR v1 v2 u2 z d1 d2 d3 d4
      hd1_ge hd1_ev hd2_ge hd2_ev hd3_ge hd3_ev hd4_ge hd4_ev hfit
      huv1 huv2 hv2u2 hv2z hv1_out hv2_out hu2_out hz_out
    st'.tree.root = st.tree.root ∧
    st'.cur = z ∧
    st'.L = st.L + (d1 + d2 + d3 + d4) / 2 ∧
    st'.R = st.R - (d1 + d2 + d3 + d4) / 2 ∧
    st'.L + st'.R = st.L + st.R := by
  dsimp only [period2CancelRLLR, evenPairRL, evenPairLR, stepRaw]
  exact ⟨rfl, rfl, by omega, by omega, by omega⟩

/-- **Lemma 4(3b) (4-Vertex Period-2 Cancellation, LR followed by RL)**. -/
def BagState.period2CancelLRRL {n : Nat} (st : BagState n)
    (u1 u2 v2 z : Fin (n + 1)) (d1 d2 d3 d4 : Nat)
    (hd1_ge : 2 ≤ d1) (hd1_ev : d1 % 2 = 0)
    (hd2_ge : 2 ≤ d2) (hd2_ev : d2 % 2 = 0)
    (hd3_ge : 2 ≤ d3) (hd3_ev : d3 % 2 = 0)
    (hd4_ge : 2 ≤ d4) (hd4_ev : d4 % 2 = 0)
    (hfit : d1 + d2 + d3 + d4 < st.R - st.L + 1)
    (hvu1 : st.cur.val + u1.val + 1 = st.L + st.R)
    (hvu2 : st.cur.val + u2.val + 2 = st.L + st.R)
    (hu2v2 : u2.val + v2.val + 1 = st.L + st.R)
    (hu2z : u2.val + z.val = st.L + st.R)
    (hu1_out : u1.val < st.L ∨ st.R < u1.val)
    (hu2_out : u2.val < st.L ∨ st.R < u2.val)
    (hv2_out : v2.val < st.L ∨ st.R < v2.val)
    (hz_out : z.val < st.L ∨ st.R < z.val) : BagState n :=
  let st1 := st.evenPairLR u1 u2 d1 d2 hd1_ge hd1_ev hd2_ge hd2_ev (by omega) hvu1 hvu2 hu1_out hu2_out
  st1.evenPairRL v2 z d3 d4 hd3_ge hd3_ev hd4_ge hd4_ev
    (by dsimp [st1, evenPairLR, stepRaw]; omega)
    (by dsimp [st1, evenPairLR, stepRaw]; omega)
    (by dsimp [st1, evenPairLR, stepRaw]; omega)
    (by dsimp [st1, evenPairLR, stepRaw]; omega)
    (by dsimp [st1, evenPairLR, stepRaw]; omega)

theorem BagState.period2CancelLRRL_bounds {n : Nat} (st : BagState n)
    (u1 u2 v2 z : Fin (n + 1)) (d1 d2 d3 d4 : Nat)
    (hd1_ge hd1_ev hd2_ge hd2_ev hd3_ge hd3_ev hd4_ge hd4_ev hfit
     hvu1 hvu2 hu2v2 hu2z hu1_out hu2_out hv2_out hz_out) :
    let st' := st.period2CancelLRRL u1 u2 v2 z d1 d2 d3 d4
      hd1_ge hd1_ev hd2_ge hd2_ev hd3_ge hd3_ev hd4_ge hd4_ev hfit
      hvu1 hvu2 hu2v2 hu2z hu1_out hu2_out hv2_out hz_out
    st'.tree.root = st.tree.root ∧
    st'.cur = z ∧
    st'.L = st.L + (d1 + d2 + d3 + d4) / 2 ∧
    st'.R = st.R - (d1 + d2 + d3 + d4) / 2 ∧
    st'.L + st'.R = st.L + st.R := by
  dsimp only [period2CancelLRRL, evenPairLR, evenPairRL, stepRaw]
  exact ⟨rfl, rfl, by omega, by omega, by omega⟩

/-! ## 5. Reindexing / Permutation Invariance for `RootedH3Tree` -/

private theorem h3_bLeaf_eq {T : RootedH3Tree} {j₁ j₂ : Fin T.starsB.length}
    (hj : j₁ = j₂) {k₁ : Fin (T.starsB[j₁])} {k₂ : Fin (T.starsB[j₂])}
    (hk : k₁.val = k₂.val) : H3Vertex.bLeaf j₁ k₁ = H3Vertex.bLeaf j₂ k₂ := by
  subst hj; congr 1; exact Fin.ext hk

private theorem h3_aL2Leaf_eq {T : RootedH3Tree} {i₁ i₂ : Fin T.branchesA.length}
    (hi : i₁ = i₂) {k₁ : Fin (T.branchesA[i₁]).p} {k₂ : Fin (T.branchesA[i₂]).p}
    (hk : k₁.val = k₂.val) : H3Vertex.aL2Leaf i₁ k₁ = H3Vertex.aL2Leaf i₂ k₂ := by
  subst hi; congr 1; exact Fin.ext hk

private theorem h3_aL2Star_eq {T : RootedH3Tree} {i₁ i₂ : Fin T.branchesA.length}
    (hi : i₁ = i₂) {j₁ : Fin (T.branchesA[i₁]).stars.length} {j₂ : Fin (T.branchesA[i₂]).stars.length}
    (hj : j₁.val = j₂.val) : H3Vertex.aL2Star i₁ j₁ = H3Vertex.aL2Star i₂ j₂ := by
  subst hi; congr 1; exact Fin.ext hj

private theorem h3_aL3Leaf_eq {T : RootedH3Tree} {i₁ i₂ : Fin T.branchesA.length}
    (hi : i₁ = i₂) {j₁ : Fin (T.branchesA[i₁]).stars.length} {j₂ : Fin (T.branchesA[i₂]).stars.length}
    (hj : j₁.val = j₂.val)
    {k₁ : Fin ((T.branchesA[i₁]).stars[j₁])} {k₂ : Fin ((T.branchesA[i₂]).stars[j₂])}
    (hk : k₁.val = k₂.val) : H3Vertex.aL3Leaf i₁ j₁ k₁ = H3Vertex.aL3Leaf i₂ j₂ k₂ := by
  subst hi
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  congr 1; exact Fin.ext hk

/-- Reindexing `branchesA` via an `Equiv` of index sets yields a center-preserving `GraphIso`. -/
def RootedH3Tree.isoOfReindexA (T₁ T₂ : RootedH3Tree)
    (eA : Equiv (Fin T₁.branchesA.length) (Fin T₂.branchesA.length))
    (hA : ∀ i, T₂.branchesA[eA.toFun i] = T₁.branchesA[i])
    (hB : T₁.starsB = T₂.starsB)
    (hL : T₁.centerLeaves = T₂.centerLeaves) :
    { iso : GraphIso T₁.toGraph T₂.toGraph // iso.equiv.toFun .center = .center } := by
  have hAinv : ∀ i, T₁.branchesA[eA.invFun i] = T₂.branchesA[i] := fun i => by
    simpa [eA.right_inv] using (hA (eA.invFun i)).symm
  let toF : H3Vertex T₁ → H3Vertex T₂
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, hL ▸ idx.isLt⟩
    | .bRoot j => .bRoot ⟨j.val, hB ▸ j.isLt⟩
    | .bLeaf j k => .bLeaf ⟨j.val, hB ▸ j.isLt⟩ ⟨k.val, by simp only [Fin.getElem_fin, ← hB]; exact k.isLt⟩
    | .aRoot i => .aRoot (eA.toFun i)
    | .aL2Leaf i k => .aL2Leaf (eA.toFun i) ⟨k.val, by rw [hA i]; exact k.isLt⟩
    | .aL2Star i j => .aL2Star (eA.toFun i) ⟨j.val, by rw [hA i]; exact j.isLt⟩
    | .aL3Leaf i j k => .aL3Leaf (eA.toFun i) ⟨j.val, by rw [hA i]; exact j.isLt⟩
        ⟨k.val, by have := hA i; simp only [Fin.getElem_fin, this]; exact k.isLt⟩
  let invF : H3Vertex T₂ → H3Vertex T₁
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, hL.symm ▸ idx.isLt⟩
    | .bRoot j => .bRoot ⟨j.val, hB.symm ▸ j.isLt⟩
    | .bLeaf j k => .bLeaf ⟨j.val, hB.symm ▸ j.isLt⟩ ⟨k.val, by simp only [Fin.getElem_fin, hB]; exact k.isLt⟩
    | .aRoot i => .aRoot (eA.invFun i)
    | .aL2Leaf i k => .aL2Leaf (eA.invFun i) ⟨k.val, by rw [hAinv i]; exact k.isLt⟩
    | .aL2Star i j => .aL2Star (eA.invFun i) ⟨j.val, by rw [hAinv i]; exact j.isLt⟩
    | .aL3Leaf i j k => .aL3Leaf (eA.invFun i) ⟨j.val, by rw [hAinv i]; exact j.isLt⟩
        ⟨k.val, by have := hAinv i; simp only [Fin.getElem_fin, this]; exact k.isLt⟩
  have hleft : ∀ v, invF (toF v) = v := by
    intro v; cases v with
    | center => rfl
    | l1Leaf _ => rfl
    | bRoot _ => rfl
    | bLeaf _ _ => rfl
    | aRoot i => dsimp [toF, invF]; rw [eA.left_inv]
    | aL2Leaf i _ => exact h3_aL2Leaf_eq (eA.left_inv i) rfl
    | aL2Star i _ => exact h3_aL2Star_eq (eA.left_inv i) rfl
    | aL3Leaf i _ _ => exact h3_aL3Leaf_eq (eA.left_inv i) rfl rfl
  have hright : ∀ v, toF (invF v) = v := by
    intro v; cases v with
    | center => rfl
    | l1Leaf _ => rfl
    | bRoot _ => rfl
    | bLeaf _ _ => rfl
    | aRoot i => dsimp [toF, invF]; rw [eA.right_inv]
    | aL2Leaf i _ => exact h3_aL2Leaf_eq (eA.right_inv i) rfl
    | aL2Star i _ => exact h3_aL2Star_eq (eA.right_inv i) rfl
    | aL3Leaf i _ _ => exact h3_aL3Leaf_eq (eA.right_inv i) rfl rfl
  let eqv : Equiv (H3Vertex T₁) (H3Vertex T₂) := ⟨toF, invF, hleft, hright⟩
  have hpar : ∀ v : H3Vertex T₁, (toF v).parent = toF v.parent := by intro v; cases v <;> rfl
  refine ⟨⟨eqv, ?_⟩, rfl⟩
  intro u v
  constructor
  · intro h
    rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · exact Or.inl ⟨fun h' => hu (eqv.bijective.1 h'), by change (toF u).parent = toF v; rw [hpar u]; exact congrArg toF hp⟩
    · exact Or.inr ⟨fun h' => hv (eqv.bijective.1 h'), by change (toF v).parent = toF u; rw [hpar v]; exact congrArg toF hp⟩
  · intro h
    rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · have hu' : u ≠ .center := fun h' => hu (by rw [h']; rfl)
      have hp' : invF (toF u).parent = invF (toF v) := congrArg invF hp
      rw [hpar u, hleft, hleft] at hp'
      exact Or.inl ⟨hu', hp'⟩
    · have hv' : v ≠ .center := fun h' => hv (by rw [h']; rfl)
      have hp' : invF (toF v).parent = invF (toF u) := congrArg invF hp
      rw [hpar v, hleft, hleft] at hp'
      exact Or.inr ⟨hv', hp'⟩

/-- Reindexing `starsB` via an `Equiv` of index sets yields a center-preserving `GraphIso`. -/
def RootedH3Tree.isoOfReindexB (T₁ T₂ : RootedH3Tree)
    (eB : Equiv (Fin T₁.starsB.length) (Fin T₂.starsB.length))
    (hB : ∀ j, T₂.starsB[eB.toFun j] = T₁.starsB[j])
    (hA : T₁.branchesA = T₂.branchesA)
    (hL : T₁.centerLeaves = T₂.centerLeaves) :
    { iso : GraphIso T₁.toGraph T₂.toGraph // iso.equiv.toFun .center = .center } := by
  have hBinv : ∀ j, T₁.starsB[eB.invFun j] = T₂.starsB[j] := fun j => by
    simpa [eB.right_inv] using (hB (eB.invFun j)).symm
  let toF : H3Vertex T₁ → H3Vertex T₂
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, hL ▸ idx.isLt⟩
    | .bRoot j => .bRoot (eB.toFun j)
    | .bLeaf j k => .bLeaf (eB.toFun j) ⟨k.val, by rw [hB j]; exact k.isLt⟩
    | .aRoot i => .aRoot ⟨i.val, hA ▸ i.isLt⟩
    | .aL2Leaf i k => .aL2Leaf ⟨i.val, hA ▸ i.isLt⟩ ⟨k.val, by simp only [Fin.getElem_fin, ← hA]; exact k.isLt⟩
    | .aL2Star i j => .aL2Star ⟨i.val, hA ▸ i.isLt⟩ ⟨j.val, by simp only [Fin.getElem_fin, ← hA]; exact j.isLt⟩
    | .aL3Leaf i j k => .aL3Leaf ⟨i.val, hA ▸ i.isLt⟩ ⟨j.val, by simp only [Fin.getElem_fin, ← hA]; exact j.isLt⟩
        ⟨k.val, by simp only [Fin.getElem_fin, ← hA]; exact k.isLt⟩
  let invF : H3Vertex T₂ → H3Vertex T₁
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, hL.symm ▸ idx.isLt⟩
    | .bRoot j => .bRoot (eB.invFun j)
    | .bLeaf j k => .bLeaf (eB.invFun j) ⟨k.val, by rw [hBinv j]; exact k.isLt⟩
    | .aRoot i => .aRoot ⟨i.val, hA.symm ▸ i.isLt⟩
    | .aL2Leaf i k => .aL2Leaf ⟨i.val, hA.symm ▸ i.isLt⟩ ⟨k.val, by simp only [Fin.getElem_fin, hA]; exact k.isLt⟩
    | .aL2Star i j => .aL2Star ⟨i.val, hA.symm ▸ i.isLt⟩ ⟨j.val, by simp only [Fin.getElem_fin, hA]; exact j.isLt⟩
    | .aL3Leaf i j k => .aL3Leaf ⟨i.val, hA.symm ▸ i.isLt⟩ ⟨j.val, by simp only [Fin.getElem_fin, hA]; exact j.isLt⟩
        ⟨k.val, by simp only [Fin.getElem_fin, hA]; exact k.isLt⟩
  have hleft : ∀ v, invF (toF v) = v := by
    intro v; cases v with
    | bRoot j => dsimp [toF, invF]; rw [eB.left_inv]
    | bLeaf j _ => exact h3_bLeaf_eq (eB.left_inv j) rfl
    | _ => rfl
  have hright : ∀ v, toF (invF v) = v := by
    intro v; cases v with
    | bRoot j => dsimp [toF, invF]; rw [eB.right_inv]
    | bLeaf j _ => exact h3_bLeaf_eq (eB.right_inv j) rfl
    | _ => rfl
  let eqv : Equiv (H3Vertex T₁) (H3Vertex T₂) := ⟨toF, invF, hleft, hright⟩
  have hpar : ∀ v : H3Vertex T₁, (toF v).parent = toF v.parent := by intro v; cases v <;> rfl
  refine ⟨⟨eqv, ?_⟩, rfl⟩
  intro u v
  constructor
  · intro h
    rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · exact Or.inl ⟨fun h' => hu (eqv.bijective.1 h'), by change (toF u).parent = toF v; rw [hpar u]; exact congrArg toF hp⟩
    · exact Or.inr ⟨fun h' => hv (eqv.bijective.1 h'), by change (toF v).parent = toF u; rw [hpar v]; exact congrArg toF hp⟩
  · intro h
    rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · have hu' : u ≠ .center := fun h' => hu (by rw [h']; rfl)
      have hp' : invF (toF u).parent = invF (toF v) := congrArg invF hp
      rw [hpar u, hleft, hleft] at hp'
      exact Or.inl ⟨hu', hp'⟩
    · have hv' : v ≠ .center := fun h' => hv (by rw [h']; rfl)
      have hp' : invF (toF v).parent = invF (toF u) := congrArg invF hp
      rw [hpar v, hleft, hleft] at hp'
      exact Or.inr ⟨hv', hp'⟩

/-- Reindexing the `stars` lists inside each `BranchA` (keeping branch order, `p`, `starsB`, and
    `centerLeaves` fixed) yields a center-preserving `GraphIso`. -/
def RootedH3Tree.isoOfReindexBranchStars (T₁ T₂ : RootedH3Tree)
    (hlen : T₁.branchesA.length = T₂.branchesA.length)
    (hp : ∀ i : Fin T₁.branchesA.length, (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).p = (T₁.branchesA[i]).p)
    (eS : ∀ i : Fin T₁.branchesA.length,
      Equiv (Fin (T₁.branchesA[i]).stars.length) (Fin (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).stars.length))
    (hS : ∀ (i : Fin T₁.branchesA.length) (j : Fin (T₁.branchesA[i]).stars.length),
      (T₂.branchesA[i.val]'(hlen ▸ i.isLt)).stars[(eS i).toFun j] = (T₁.branchesA[i]).stars[j])
    (hB : T₁.starsB = T₂.starsB)
    (hL : T₁.centerLeaves = T₂.centerLeaves) :
    { iso : GraphIso T₁.toGraph T₂.toGraph // iso.equiv.toFun .center = .center } := by
  have hSinv : ∀ (i : Fin T₂.branchesA.length) (j : Fin (T₂.branchesA[i]).stars.length),
      (T₁.branchesA[i.val]'(hlen.symm ▸ i.isLt)).stars[(eS ⟨i.val, hlen.symm ▸ i.isLt⟩).invFun j] =
      (T₂.branchesA[i]).stars[j] := fun i j => by
    have h := hS ⟨i.val, hlen.symm ▸ i.isLt⟩ ((eS ⟨i.val, hlen.symm ▸ i.isLt⟩).invFun j)
    simpa [(eS ⟨i.val, hlen.symm ▸ i.isLt⟩).right_inv] using h.symm
  let toF : H3Vertex T₁ → H3Vertex T₂
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, hL ▸ idx.isLt⟩
    | .bRoot j => .bRoot ⟨j.val, hB ▸ j.isLt⟩
    | .bLeaf j k => .bLeaf ⟨j.val, hB ▸ j.isLt⟩ ⟨k.val, by simp only [Fin.getElem_fin, ← hB]; exact k.isLt⟩
    | .aRoot i => .aRoot ⟨i.val, hlen ▸ i.isLt⟩
    | .aL2Leaf i k => .aL2Leaf ⟨i.val, hlen ▸ i.isLt⟩ ⟨k.val, by simp only [Fin.getElem_fin, hp i]; exact k.isLt⟩
    | .aL2Star i j => .aL2Star ⟨i.val, hlen ▸ i.isLt⟩ ((eS i).toFun j)
    | .aL3Leaf i j k => .aL3Leaf ⟨i.val, hlen ▸ i.isLt⟩ ((eS i).toFun j)
        ⟨k.val, by have hk := k.isLt; have h := hS i j; simp only [Fin.getElem_fin] at h hk ⊢; omega⟩
  let invF : H3Vertex T₂ → H3Vertex T₁
    | .center => .center
    | .l1Leaf idx => .l1Leaf ⟨idx.val, hL.symm ▸ idx.isLt⟩
    | .bRoot j => .bRoot ⟨j.val, hB.symm ▸ j.isLt⟩
    | .bLeaf j k => .bLeaf ⟨j.val, hB.symm ▸ j.isLt⟩ ⟨k.val, by simp only [Fin.getElem_fin, hB]; exact k.isLt⟩
    | .aRoot i => .aRoot ⟨i.val, hlen.symm ▸ i.isLt⟩
    | .aL2Leaf i k => .aL2Leaf ⟨i.val, hlen.symm ▸ i.isLt⟩
        ⟨k.val, by have h := hp ⟨i.val, hlen.symm ▸ i.isLt⟩; have hk := k.isLt; simp only [Fin.getElem_fin] at h hk ⊢; omega⟩
    | .aL2Star i j => .aL2Star ⟨i.val, hlen.symm ▸ i.isLt⟩ ((eS ⟨i.val, hlen.symm ▸ i.isLt⟩).invFun j)
    | .aL3Leaf i j k => .aL3Leaf ⟨i.val, hlen.symm ▸ i.isLt⟩ ((eS ⟨i.val, hlen.symm ▸ i.isLt⟩).invFun j)
        ⟨k.val, by have hk := k.isLt; have h := hSinv i j; simp only [Fin.getElem_fin] at h hk ⊢; omega⟩
  have hleft : ∀ v, invF (toF v) = v := by
    intro v; cases v with
    | aL2Star i j => exact h3_aL2Star_eq rfl (congrArg Fin.val ((eS i).left_inv j))
    | aL3Leaf i j _ => exact h3_aL3Leaf_eq rfl (congrArg Fin.val ((eS i).left_inv j)) rfl
    | _ => rfl
  have hright : ∀ v, toF (invF v) = v := by
    intro v; cases v with
    | aL2Star i j => exact h3_aL2Star_eq rfl (congrArg Fin.val ((eS ⟨i.val, hlen.symm ▸ i.isLt⟩).right_inv j))
    | aL3Leaf i j _ => exact h3_aL3Leaf_eq rfl (congrArg Fin.val ((eS ⟨i.val, hlen.symm ▸ i.isLt⟩).right_inv j)) rfl
    | _ => rfl
  let eqv : Equiv (H3Vertex T₁) (H3Vertex T₂) := ⟨toF, invF, hleft, hright⟩
  have hpar : ∀ v : H3Vertex T₁, (toF v).parent = toF v.parent := by intro v; cases v <;> rfl
  refine ⟨⟨eqv, ?_⟩, rfl⟩
  intro u v
  constructor
  · intro h
    rcases h with ⟨hu, hp'⟩ | ⟨hv, hp'⟩
    · exact Or.inl ⟨fun h' => hu (eqv.bijective.1 h'), by change (toF u).parent = toF v; rw [hpar u]; exact congrArg toF hp'⟩
    · exact Or.inr ⟨fun h' => hv (eqv.bijective.1 h'), by change (toF v).parent = toF u; rw [hpar v]; exact congrArg toF hp'⟩
  · intro h
    rcases h with ⟨hu, hp'⟩ | ⟨hv, hp'⟩
    · have hu' : u ≠ .center := fun h' => hu (by rw [h']; rfl)
      have hp'' : invF (toF u).parent = invF (toF v) := congrArg invF hp'
      rw [hpar u, hleft, hleft] at hp''
      exact Or.inl ⟨hu', hp''⟩
    · have hv' : v ≠ .center := fun h' => hv (by rw [h']; rfl)
      have hp'' : invF (toF v).parent = invF (toF u) := congrArg invF hp'
      rw [hpar v, hleft, hleft] at hp''
      exact Or.inr ⟨hv', hp''⟩

end GracefulDiam6
