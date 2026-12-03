import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Stage2
import GracefulDiam6.Theorems1
import GracefulDiam6.Automaton
import GracefulDiam6.Theorems2BHelpers

namespace GracefulDiam6

/-!
# Theorem 2B Chain Finisher & Dispatch (`Theorems2BFinish.lean`)

Modular assembly of the 4-group A-branch packing, alternating-chain prefix matching,
and Stage-2 left/right dispatch for Theorem 2B.
-/

def sumL2_2B (G : List BranchA) : Nat := (G.map (fun b => b.numL2)).sum
def sumStarsLen_2B (G : List BranchA) : Nat := (G.map (fun b => b.stars.length)).sum
def sumStarsSum_2B (G : List BranchA) : Nat := (G.map (fun b => b.stars.sum)).sum

structure Split4Hyp2B (T : RootedH3Tree) (G_odd G_mix G_even G_L2 : List BranchA) : Prop where
  hr : T.centerLeaves = 0
  hsplit : T.branchesA = G_odd ++ G_mix ++ G_even ++ G_L2
  hG1_p : ∀ b ∈ G_odd, b.p = 0 ∧ ∀ s ∈ b.stars, 1 ≤ s ∧ s % 2 = 1
  hG2_p : ∀ b ∈ G_mix, b.p = 0
  hG3_p : ∀ b ∈ G_even, b.p = 0 ∧ ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0
  hG2_le : G_mix.length ≤ 1
  hG4_le : G_L2.length ≤ 1
  hG4_ev : G_mix ≠ [] ∨ G_even ≠ [] → ∀ b ∈ G_L2, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0
  hstars_sorted : ∀ b ∈ T.branchesA, ∃ o : Nat, o ≤ b.stars.length ∧
    (∀ s ∈ b.stars.take o, 1 ≤ s ∧ s % 2 = 1) ∧
    (∀ s ∈ b.stars.drop o, 2 ≤ s ∧ s % 2 = 0)

structure Auto5Trace (T : RootedH3Tree) (q : Nat)
    (G_odd G_mix G_even G_L2 : List BranchA) where
  st0 : BagState T.numEdges
  st1 : BagState T.numEdges
  st2 : BagState T.numEdges
  st3 : BagState T.numEdges
  st4 : BagState T.numEdges
  st5 : BagState T.numEdges
  l1 : Nat
  r1 : Nat
  l2 : Nat
  r2 : Nat
  l3 : Nat
  r3 : Nat
  l4 : Nat
  r4 : Nat
  l5 : Nat
  r5 : Nat
  hst0_root : st0.tree.root.val = 0
  hL0 : st0.L = q + 1
  hR0 : st0.R = T.numEdges - q - 1
  hst0_parL : ∀ x : Fin (T.numEdges + 1), 1 ≤ x.val → x.val ≤ q → st0.tree.par x = st0.tree.root
  hst0_parR : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root
  hl01 : 1 ≤ l1
  hr01 : r1 ≤ T.numEdges
  hl12 : l1 ≤ l2
  hr12 : r2 ≤ r1
  hl23 : l2 ≤ l3
  hr23 : r3 ≤ r2
  hl34 : l3 ≤ l4
  hr34 : r4 ≤ r3
  hl45 : l4 ≤ l5
  hr45 : r5 ≤ r4
  hl5_eq : l5 = q + 1
  hr5_eq : r5 = T.numEdges - q - 1
  hqr : q + 1 ≤ T.numEdges - q - 1
  h1L : q + 1 ≤ st1.L
  h1R : st1.R ≤ T.numEdges - q - 1
  h2L : q + 1 ≤ st2.L
  h2R : st2.R ≤ T.numEdges - q - 1
  h3L : q + 1 ≤ st3.L
  h3R : st3.R ≤ T.numEdges - q - 1
  hsl1 : AssignedSlice st0 st1 (G_odd.map (fun b => b.numL2))
    (fun x => (1 ≤ x.val ∧ x.val < l1) ∨ (r1 < x.val ∧ x.val ≤ T.numEdges))
  hsl2 : AssignedSlice st1 st2 (G_mix.map (fun b => b.numL2))
    (fun x => (l1 ≤ x.val ∧ x.val < l2) ∨ (r2 < x.val ∧ x.val ≤ r1))
  hsl3 : AssignedSlice st2 st3 (G_even.map (fun b => b.numL2))
    (fun x => (l2 ≤ x.val ∧ x.val < l3) ∨ (r3 < x.val ∧ x.val ≤ r2))
  hsl4 : AssignedSlice st3 st4 (G_L2.map (fun b => b.numL2))
    (fun x => (l3 ≤ x.val ∧ x.val < l4) ∨ (r4 < x.val ∧ x.val ≤ r3))
  hsl5 : AssignedSlice st4 st5 T.starsB
    (fun x => (l4 ≤ x.val ∧ x.val < l5) ∨ (r5 < x.val ∧ x.val ≤ r4))

structure PrefixCountsL {n : Nat} (q M1 M2 M3 M4 : Nat)
    (st1 st2 st3 st4 : BagState n) : Prop where
  p1L : st1.L - (q + 1) = (M1 + 1) / 2
  p1R : (n - q - 1) - st1.R = M1 / 2
  p1Lg : q + 1 ≤ st1.L
  p1Rl : st1.R ≤ n - q - 1
  p2L : st2.L - (q + 1) = (M1 + M2 + 1) / 2
  p2R : (n - q - 1) - st2.R = (M1 + M2) / 2
  p2Lg : q + 1 ≤ st2.L
  p2Rl : st2.R ≤ n - q - 1
  p3L : st3.L - (q + 1) = (M1 + M2 + M3 + 1) / 2
  p3R : (n - q - 1) - st3.R = (M1 + M2 + M3) / 2
  p3Lg : q + 1 ≤ st3.L
  p3Rl : st3.R ≤ n - q - 1
  p4L : st4.L - (q + 1) = (M1 + M2 + M3 + M4 + 1) / 2
  p4R : (n - q - 1) - st4.R = (M1 + M2 + M3 + M4) / 2
  p4Lg : q + 1 ≤ st4.L
  p4Rl : st4.R ≤ n - q - 1

structure PrefixCountsR {n : Nat} (q M1 M2 M3 M4 : Nat)
    (st1 st2 st3 st4 : BagState n) : Prop where
  p1L : st1.L - (q + 1) = M1 / 2
  p1R : (n - q - 1) - st1.R = (M1 + 1) / 2
  p1Lg : q + 1 ≤ st1.L
  p1Rl : st1.R ≤ n - q - 1
  p2L : st2.L - (q + 1) = (M1 + M2) / 2
  p2R : (n - q - 1) - st2.R = (M1 + M2 + 1) / 2
  p2Lg : q + 1 ≤ st2.L
  p2Rl : st2.R ≤ n - q - 1
  p3L : st3.L - (q + 1) = (M1 + M2 + M3) / 2
  p3R : (n - q - 1) - st3.R = (M1 + M2 + M3 + 1) / 2
  p3Lg : q + 1 ≤ st3.L
  p3Rl : st3.R ≤ n - q - 1
  p4L : st4.L - (q + 1) = (M1 + M2 + M3 + M4) / 2
  p4R : (n - q - 1) - st4.R = (M1 + M2 + M3 + M4 + 1) / 2
  p4Lg : q + 1 ≤ st4.L
  p4Rl : st4.R ≤ n - q - 1

theorem autoInv_prefix_L {n q : Nat} {st : BagState n} {l r : Nat} {s : AutoState}
    (hinv : AutoInv q st l r s) (hb : autoBal s = 0 ∨ autoBal s = 1)
    {k : Nat} (hk : (st.L - (q + 1)) + ((n - q - 1) - st.R) = k) :
    st.L - (q + 1) = (k + 1) / 2 ∧ (n - q - 1) - st.R = k / 2 ∧
    q + 1 ≤ st.L ∧ st.R ≤ n - q - 1 := by
  have hL := hinv.2.2.2.2.1
  have hR := hinv.2.2.2.2.2.1
  cases s with
  | R0 => have hbal := hinv.2.2.2.2.2.2.2.2.2; exact ⟨by omega, by omega, hL, hR⟩
  | L0 => have hbal := hinv.2.2.2.2.2.2.2.2.2; exact ⟨by omega, by omega, hL, hR⟩
  | L1 => have hbal := hinv.2.2.2.2.2.2.2.2.2; exact ⟨by omega, by omega, hL, hR⟩
  | Rm1 => simp [autoBal] at hb

theorem autoInv_prefix_R {n q : Nat} {st : BagState n} {l r : Nat} {s : AutoState}
    (hinv : AutoInv q st l r s) (hb : autoBal s = -1 ∨ autoBal s = 0)
    {k : Nat} (hk : (st.L - (q + 1)) + ((n - q - 1) - st.R) = k) :
    st.L - (q + 1) = k / 2 ∧ (n - q - 1) - st.R = (k + 1) / 2 ∧
    q + 1 ≤ st.L ∧ st.R ≤ n - q - 1 := by
  have hL := hinv.2.2.2.2.1
  have hR := hinv.2.2.2.2.2.1
  cases s with
  | R0 => have hbal := hinv.2.2.2.2.2.2.2.2.2; exact ⟨by omega, by omega, hL, hR⟩
  | L0 => have hbal := hinv.2.2.2.2.2.2.2.2.2; exact ⟨by omega, by omega, hL, hR⟩
  | Rm1 => have hbal := hinv.2.2.2.2.2.2.2.2.2; exact ⟨by omega, by omega, hL, hR⟩
  | L1 => simp [autoBal] at hb

private theorem mem_altChainL_of_counts {n q M_A k : Nat} {st : BagState n}
    (hL_b : q + 1 + (M_A + 1) / 2 ≤ n + 1) (hR_b : n - q - 1 ≤ n)
    (hdisj_MA : q + 1 + (M_A + 1) / 2 ≤ (n - q - 1) + 1 - M_A / 2)
    (hsep_MA : M_A / 2 ≤ n - q - 1)
    (hk_le : k ≤ M_A)
    (hL_eq : st.L - (q + 1) = (k + 1) / 2) (hR_eq : (n - q - 1) - st.R = k / 2)
    (hL_ge : q + 1 ≤ st.L) (hR_le : st.R ≤ n - q - 1) (x : Fin (n + 1)) :
    x ∈ (altChainL n (q + 1) (n - q - 1) M_A hL_b hR_b).take k ↔
      (q + 1 ≤ x.val ∧ x.val < st.L) ∨ (st.R < x.val ∧ x.val ≤ n - q - 1) := by
  rw [altChainL_take n k M_A (q + 1) (n - q - 1) hk_le hL_b hR_b,
      mem_altChainL_iff n (q + 1) (n - q - 1) k (by omega) hR_b (by omega) (by omega)]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega

private theorem mem_altChainR_of_counts {n q M_A k : Nat} {st : BagState n}
    (hL_b : q + 1 + M_A / 2 ≤ n + 1) (hR_b : n - q - 1 ≤ n)
    (hdisj_MA : q + 1 + M_A / 2 ≤ (n - q - 1) + 1 - (M_A + 1) / 2)
    (hsep_MA : (M_A + 1) / 2 ≤ n - q - 1)
    (hk_le : k ≤ M_A)
    (hL_eq : st.L - (q + 1) = k / 2) (hR_eq : (n - q - 1) - st.R = (k + 1) / 2)
    (hL_ge : q + 1 ≤ st.L) (hR_le : st.R ≤ n - q - 1) (x : Fin (n + 1)) :
    x ∈ (altChainR n (q + 1) (n - q - 1) M_A hL_b hR_b).take k ↔
      (q + 1 ≤ x.val ∧ x.val < st.L) ∨ (st.R < x.val ∧ x.val ≤ n - q - 1) := by
  rw [altChainR_take n (q + 1) (n - q - 1) M_A k hk_le hL_b hR_b,
      mem_altChainR_iff n (q + 1) (n - q - 1) k (by omega) hR_b (by omega) (by omega)]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega

private theorem dispatchL_arith {n q M_A : Nat}
    (hqr : q + 1 ≤ n - q - 1) (hMA : M_A ≤ n - 2 * q - 1) :
    (q + 1 + (M_A + 1) / 2 ≤ n + 1) ∧
    (n - q - 1 ≤ n) ∧
    (q + 1 + (M_A + 1) / 2 ≤ (n - q - 1) + 1 - M_A / 2) ∧
    (M_A / 2 ≤ n - q - 1) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem dispatchL_stage2_arith {n q M_A M_act st4L st4R st5L st5R : Nat}
    (hqr : q + 1 ≤ n - q - 1) (hMA : M_A ≤ n - 2 * q - 1) (hle : M_act ≤ M_A)
    (h4L : st4L - (q + 1) = (M_A + 1) / 2) (h4R : (n - q - 1) - st4R = M_A / 2)
    (h4Lg : q + 1 ≤ st4L) (h4Rl : st4R ≤ n - q - 1)
    (hL45 : st4L ≤ st5L) (hR45 : st5R ≤ st4R)
    (hsum5 : st5L + st5R = n + 1) :
    (q + 1 + (M_act + 1) / 2 ≤ n + 1) ∧
    (q + 1 + (M_act + 1) / 2 ≤ st5L) ∧
    (st5R < (n - q - 1) + 1 - M_act / 2) ∧
    (st5L + st5R = (q + 1) + (n - q - 1) + 1) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem dispatchR_arith {n q M_A : Nat}
    (hqr : q + 1 ≤ n - q - 1) (hMA : M_A ≤ n - 2 * q - 1) :
    (q + 1 + M_A / 2 ≤ n + 1) ∧
    (n - q - 1 ≤ n) ∧
    (q + 1 + M_A / 2 ≤ (n - q - 1) + 1 - (M_A + 1) / 2) ∧
    ((M_A + 1) / 2 ≤ n - q - 1) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem dispatchR_stage2_arith {n q M_A M_act st4L st4R st5L st5R : Nat}
    (hqr : q + 1 ≤ n - q - 1) (hMA : M_A ≤ n - 2 * q - 1) (hle : M_act ≤ M_A)
    (h4L : st4L - (q + 1) = M_A / 2) (h4R : (n - q - 1) - st4R = (M_A + 1) / 2)
    (h4Lg : q + 1 ≤ st4L) (h4Rl : st4R ≤ n - q - 1)
    (hL45 : st4L ≤ st5L) (hR45 : st5R ≤ st4R)
    (hsum5 : st5L + st5R + 1 = n) :
    (q + 1 + M_act / 2 ≤ n + 1) ∧
    (q + 1 + M_act / 2 ≤ st5L) ∧
    (st5R < (n - q - 1) + 1 - (M_act + 1) / 2) ∧
    (st5L + st5R + 1 = (q + 1) + (n - q - 1)) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## 1. Compositional 4-Group Final Assembly -/

private theorem theorem2B_pack_4groups (T : RootedH3Tree) (q : Nat)
    (G_odd G_mix G_even G_L2 : List BranchA)
    (hr : T.centerLeaves = 0)
    (hsplit : T.branchesA = G_odd ++ G_mix ++ G_even ++ G_L2)
    (tr : Auto5Trace T q G_odd G_mix G_even G_L2)
    (G : GracefulParentTree T.numEdges) (hext5G : TreeExtendsBag tr.st5 G)
    (g1 : GroupPack T.numEdges G G_odd (fun x => (1 ≤ x.val ∧ x.val < tr.l1) ∨ (tr.r1 < x.val ∧ x.val ≤ T.numEdges)))
    (g2 : GroupPack T.numEdges G G_mix (fun x => (tr.l1 ≤ x.val ∧ x.val < tr.l2) ∨ (tr.r2 < x.val ∧ x.val ≤ tr.r1)))
    (g3 : GroupPack T.numEdges G G_even (fun x => (tr.l2 ≤ x.val ∧ x.val < tr.l3) ∨ (tr.r3 < x.val ∧ x.val ≤ tr.r2)))
    (g4 : GroupPack T.numEdges G G_L2 (fun x => (tr.l3 ≤ x.val ∧ x.val < tr.l4) ∨ (tr.r4 < x.val ∧ x.val ≤ tr.r3))) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  obtain ⟨_, bLbl, bKids, hb_inj, hb_P, hb_len, hb_nd, hb_par⟩ := tr.hsl5
  have hext05 : BagExtends tr.st0 tr.st5 :=
    tr.hsl1.1.trans (tr.hsl2.1.trans (tr.hsl3.1.trans (tr.hsl4.1.trans tr.hsl5.1)))
  have hl13 := Nat.le_trans tr.hl12 tr.hl23
  have hl14 := Nat.le_trans hl13 tr.hl34
  have hl15 := Nat.le_trans hl14 tr.hl45
  have hl24 := Nat.le_trans tr.hl23 tr.hl34
  have hl25 := Nat.le_trans hl24 tr.hl45
  have hl35 := Nat.le_trans tr.hl34 tr.hl45
  have hr31 := Nat.le_trans tr.hr23 tr.hr12
  have hr41 := Nat.le_trans tr.hr34 hr31
  have hr51 := Nat.le_trans tr.hr45 hr41
  have hr42 := Nat.le_trans tr.hr34 tr.hr23
  have hr52 := Nat.le_trans tr.hr45 hr42
  have hr53 := Nat.le_trans tr.hr45 tr.hr34
  have h1l2 := Nat.le_trans tr.hl01 tr.hl12
  have h1l3 := Nat.le_trans h1l2 tr.hl23
  have h1l4 := Nat.le_trans h1l3 tr.hl34
  have hl5_r5 : tr.l5 ≤ tr.r5 + 1 :=
    Nat.le_trans (tr.hl5_eq.symm ▸ tr.hqr) (tr.hr5_eq ▸ Nat.le_succ _)
  have hl1_r5 := Nat.le_trans hl15 hl5_r5
  have hl2_r5 := Nat.le_trans hl25 hl5_r5
  have hl3_r5 := Nat.le_trans hl35 hl5_r5
  have hl4_r5 := Nat.le_trans tr.hl45 hl5_r5
  have hr5_r4s := Nat.succ_le_succ tr.hr45
  have hr5_r3s := Nat.succ_le_succ hr53
  have hr5_r2s := Nat.succ_le_succ hr52
  have hr5_r1s := Nat.succ_le_succ hr51
  have g12 := g1.append g2
    (auto_slice_disj (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans hl1_r5 hr5_r2s) (Nat.le_trans hl2_r5 hr5_r1s))
  have g123 := g12.append g3 (fun x hx => hx.elim
    (auto_slice_disj tr.hl12 tr.hr12 (Nat.le_trans hl1_r5 hr5_r3s) (Nat.le_trans hl3_r5 hr5_r1s) x)
    (auto_slice_disj (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans hl2_r5 hr5_r3s) (Nat.le_trans hl3_r5 hr5_r2s) x))
  have gA := (g123.append g4 (fun x hx => hx.elim (fun h12 => h12.elim
    (auto_slice_disj hl13 hr31 (Nat.le_trans hl1_r5 hr5_r4s) (Nat.le_trans hl4_r5 hr5_r1s) x)
    (auto_slice_disj tr.hl23 tr.hr23 (Nat.le_trans hl2_r5 hr5_r4s) (Nat.le_trans hl4_r5 hr5_r2s) x))
    (auto_slice_disj (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans hl3_r5 hr5_r4s) (Nat.le_trans hl4_r5 hr5_r3s) x))).castList hsplit.symm
  have hqn : q + 1 ≤ T.numEdges :=
    Nat.le_trans tr.hqr (Nat.le_trans (Nat.sub_le _ 1) (Nat.sub_le _ q))
  let P_B : Fin (T.numEdges + 1) → Prop :=
    fun x => (tr.l4 ≤ x.val ∧ x.val < tr.l5) ∨ (tr.r5 < x.val ∧ x.val ≤ tr.r4)
  exact GroupPack.toZeroCentered T q hr hqn tr.st0 tr.st5 G
    tr.hst0_root tr.hL0 tr.hR0 tr.hst0_parL tr.hst0_parR hext05 hext5G _ P_B
    (fun x hx => by
      rcases hx with (((h | h) | h) | h) | h
      · exact auto_range_in_L1 (Nat.le_refl 1) (tr.hl5_eq ▸ hl15) (tr.hr5_eq ▸ hr51) x h
      · exact auto_range_in_L1 tr.hl01 (tr.hl5_eq ▸ hl25) (tr.hr5_eq ▸ hr52) x h
      · exact auto_range_in_L1 h1l2 (tr.hl5_eq ▸ hl35) (tr.hr5_eq ▸ hr53) x h
      · exact auto_range_in_L1 h1l3 (tr.hl5_eq ▸ tr.hl45) (tr.hr5_eq ▸ tr.hr45) x h
      · exact auto_range_in_L1 h1l4 (tr.hl5_eq ▸ Nat.le_refl _) (tr.hr5_eq ▸ Nat.le_refl _) x h)
    (fun x hx => by
      rcases hx with ((h | h) | h) | h
      · exact auto_slice_disj hl14 hr41 hl1_r5 (Nat.le_trans hl5_r5 hr5_r1s) x h
      · exact auto_slice_disj hl24 hr42 hl2_r5 (Nat.le_trans hl5_r5 hr5_r2s) x h
      · exact auto_slice_disj tr.hl34 tr.hr34 hl3_r5 (Nat.le_trans hl5_r5 hr5_r3s) x h
      · exact auto_slice_disj (Nat.le_refl _) (Nat.le_refl _) hl4_r5 (Nat.le_trans hl5_r5 hr5_r4s) x h)
    gA bLbl bKids hb_inj hb_P hb_len hb_nd
    (fun j x hx => let p := hb_par j x hx; ⟨by rw [hext5G.root_eq]; exact p.2.2.2.1, by rw [hext5G.par_out x p.2.2.1]; exact p.2.2.2.2⟩)

/-! ## 2. Unified Chain Finisher (Parameterized by Canonical Chain `C`) -/

private theorem theorem2B_finish_on_chain (T : RootedH3Tree) (q : Nat)
    (G_odd G_mix G_even G_L2 : List BranchA)
    (hs : Split4Hyp2B T G_odd G_mix G_even G_L2)
    (tr : Auto5Trace T q G_odd G_mix G_even G_L2)
    (C : List (Fin (T.numEdges + 1))) (hC_nd : C.Nodup)
    (hC_len : C.length = sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2)
    (hpref0 : ∀ x : Fin (T.numEdges + 1), x ∈ C.take 0 ↔
      (q + 1 ≤ x.val ∧ x.val < tr.st0.L) ∨ (tr.st0.R < x.val ∧ x.val ≤ T.numEdges - q - 1))
    (hpref1 : ∀ x : Fin (T.numEdges + 1), x ∈ C.take (sumL2_2B G_odd) ↔
      (q + 1 ≤ x.val ∧ x.val < tr.st1.L) ∨ (tr.st1.R < x.val ∧ x.val ≤ T.numEdges - q - 1))
    (hpref2 : ∀ x : Fin (T.numEdges + 1), x ∈ C.take (sumL2_2B G_odd + sumL2_2B G_mix) ↔
      (q + 1 ≤ x.val ∧ x.val < tr.st2.L) ∨ (tr.st2.R < x.val ∧ x.val ≤ T.numEdges - q - 1))
    (hpref3 : ∀ x : Fin (T.numEdges + 1), x ∈ C.take (sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even) ↔
      (q + 1 ≤ x.val ∧ x.val < tr.st3.L) ∨ (tr.st3.R < x.val ∧ x.val ≤ T.numEdges - q - 1))
    (hpref4 : ∀ x : Fin (T.numEdges + 1), x ∈ C.take (sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2) ↔
      (q + 1 ≤ x.val ∧ x.val < tr.st4.L) ∨ (tr.st4.R < x.val ∧ x.val ≤ T.numEdges - q - 1))
    (hstage2 :
      let M_act := sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumStarsLen_2B G_L2
      ∀ (o : Nat) (sFun : Fin (T.numEdges + 1) → Nat),
        o ≤ M_act →
        (∀ w ∈ (C.take M_act).take o, 1 ≤ sFun w ∧ sFun w % 2 = 1) →
        (∀ w ∈ (C.take M_act).drop o, 2 ≤ sFun w ∧ sFun w % 2 = 0) →
        ((C.take M_act).map sFun).sum = sumStarsSum_2B T.branchesA →
        Stage2Spec tr.st5 (C.take M_act) sFun) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let M1 := sumL2_2B G_odd
  let M2 := sumL2_2B G_mix
  let M3 := sumL2_2B G_even
  let M4 := sumL2_2B G_L2
  let M_A := M1 + M2 + M3 + M4
  let sL2_cnt := sumStarsLen_2B G_L2
  let M_act := M1 + M2 + M3 + sL2_cnt
  have hM1_stars : M1 = sumStarsLen_2B G_odd := by
    dsimp [M1, sumL2_2B, sumStarsLen_2B]; congr 1
    exact List.map_congr_left (fun b hb => by unfold BranchA.numL2; rw [(hs.hG1_p b hb).1, Nat.zero_add])
  have hM2_stars : M2 = sumStarsLen_2B G_mix := by
    dsimp [M2, sumL2_2B, sumStarsLen_2B]; congr 1
    exact List.map_congr_left (fun b hb => by unfold BranchA.numL2; rw [hs.hG2_p b hb, Nat.zero_add])
  have hM3_stars : M3 = sumStarsLen_2B G_even := by
    dsimp [M3, sumL2_2B, sumStarsLen_2B]; congr 1
    exact List.map_congr_left (fun b hb => by unfold BranchA.numL2; rw [(hs.hG3_p b hb).1, Nat.zero_add])
  have hsL2_le_M4 : sL2_cnt ≤ M4 := list_stars_len_le_numL2 G_L2
  have hSA_sum : sumStarsSum_2B T.branchesA =
      sumStarsSum_2B G_odd + sumStarsSum_2B G_mix + sumStarsSum_2B G_even + sumStarsSum_2B G_L2 := by
    dsimp [sumStarsSum_2B]; rw [hs.hsplit]; simp [List.map_append, List.sum_append]; omega
  have hseg_sub : ∀ (stA stB : BagState T.numEdges) (a b : Nat),
      a ≤ b → b ≤ M_A →
      (∀ x : Fin (T.numEdges + 1), x ∈ C.take a ↔ (q + 1 ≤ x.val ∧ x.val < stA.L) ∨ (stA.R < x.val ∧ x.val ≤ T.numEdges - q - 1)) →
      (∀ x : Fin (T.numEdges + 1), x ∈ C.take b ↔ (q + 1 ≤ x.val ∧ x.val < stB.L) ∨ (stB.R < x.val ∧ x.val ≤ T.numEdges - q - 1)) →
      q + 1 ≤ stA.L → stA.R ≤ T.numEdges - q - 1 → stA.L ≤ stB.L → stB.R ≤ stA.R →
      ∀ x : Fin (T.numEdges + 1), stA.L ≤ x.val → x.val ≤ stA.R → (x.val < stB.L ∨ stB.R < x.val) →
        x ∈ (C.drop a).take (b - a) := by
    intro stA stB a b hab hb ha hb_iff hLA hRA hLAB hRAB x hxL hxR hout
    rw [mem_slice_iff_of_nodup C a b hC_nd hab (hC_len ▸ hb)]
    refine ⟨(hb_iff x).mpr (by omega), fun hxa => by have := (ha x).mp hxa; omega⟩
  let C1 := C.take M1
  let C2 := (C.drop M1).take M2
  let C3 := (C.drop (M1 + M2)).take M3
  let C4 := (C.drop (M1 + M2 + M3)).take M4
  have hC1_len : C1.length = M1 := by dsimp [C1]; rw [List.length_take, hC_len]; dsimp [M1, M2, M3, M4]; omega
  have hC2_len : C2.length = M2 := by dsimp [C2]; rw [List.length_take, List.length_drop, hC_len]; dsimp [M1, M2, M3, M4]; omega
  have hC3_len : C3.length = M3 := by dsimp [C3]; rw [List.length_take, List.length_drop, hC_len]; dsimp [M1, M2, M3, M4]; omega
  have hC4_len : C4.length = M4 := by dsimp [C4]; rw [List.length_take, List.length_drop, hC_len]; dsimp [M1, M2, M3, M4]; omega
  have hC1_nd : C1.Nodup := hC_nd.sublist (List.take_sublist _ _)
  have hC2_nd : C2.Nodup := (hC_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hC3_nd : C3.Nodup := (hC_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hC4_nd : C4.Nodup := (hC_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hC_sp4 : C = C1 ++ C2 ++ C3 ++ C4 := by
    have h12 : C.take (M1 + M2) = C1 ++ C2 := by
      have h := List.take_append_drop M1 (C.take (M1 + M2))
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take] at h
      simpa [C1, C2] using h.symm
    have h123 : C.take (M1 + M2 + M3) = C1 ++ C2 ++ C3 := by
      have h := List.take_append_drop (M1 + M2) (C.take (M1 + M2 + M3))
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, h12] at h
      simpa [C3] using h.symm
    have h1234 : C.take M_A = C1 ++ C2 ++ C3 ++ C4 := by
      have h := List.take_append_drop (M1 + M2 + M3) (C.take M_A)
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, h123] at h
      simpa [C4, M_A] using h.symm
    have hCA : C.length = M_A := hC_len
    rw [← h1234, ← hCA, List.take_length]
  have hCact_sp : C.take M_act = C1 ++ C2 ++ C3 ++ C4.take sL2_cnt := by
    have h123_len : (C1 ++ C2 ++ C3).length = M1 + M2 + M3 := by simp [hC1_len, hC2_len, hC3_len]; omega
    rw [hC_sp4, List.take_append, List.take_of_length_le (by dsimp [M_act]; omega), h123_len]
    have hsub_eq : M_act - (M1 + M2 + M3) = sL2_cnt := by dsimp [M_act]; omega
    rw [hsub_eq]
  have hnd_act : (C1 ++ C2 ++ C3 ++ C4.take sL2_cnt).Nodup := by
    rw [← hCact_sp]; exact hC_nd.sublist (List.take_sublist _ _)
  have hext45 := tr.hsl5.1
  have hext35 := tr.hsl4.1.trans hext45
  have hext25 := tr.hsl3.1.trans hext35
  have hext15 := tr.hsl2.1.trans hext25
  obtain ⟨l1_f, k1_f, s1_f, hl1_inj, hl1_P, hk1_len, hk1_nd, hk1_par, hs1_sum, hs1_P, hs1_get⟩ :=
    pureGroup_assign_on_chain G_odd tr.st0 tr.st1 tr.st5 _ C1 (fun b hb => (hs.hG1_p b hb).1) tr.hsl1 hext15 hC1_nd
      (by rw [hC1_len, hM1_stars]; rfl)
      (fun x hxL hxR hout => by
        have h := hseg_sub tr.st0 tr.st1 0 M1 (Nat.zero_le _) (by dsimp [M_A]; omega)
          hpref0 hpref1 (tr.hL0 ▸ Nat.le_refl _) (tr.hR0 ▸ Nat.le_refl _) tr.hsl1.1.L_le tr.hsl1.1.R_le x hxL hxR hout
        simpa only [List.drop_zero, Nat.sub_zero] using h)
  obtain ⟨l2_f, k2_f, s2_f, hl2_inj, hl2_P, hk2_len, hk2_nd, hk2_par, hs2_sum, hs2_C, hs2_get⟩ :=
    mixGroup_assign_on_chain G_mix tr.st1 tr.st2 tr.st5 _ C2 hs.hG2_le hs.hG2_p tr.hsl2 hext25 hC2_nd
      (by rw [hC2_len, hM2_stars]; rfl)
      (fun x hxL hxR hout => by
        have h := hseg_sub tr.st1 tr.st2 M1 (M1 + M2) (Nat.le_add_right _ _) (by dsimp [M_A]; omega)
          hpref1 hpref2 tr.h1L tr.h1R tr.hsl2.1.L_le tr.hsl2.1.R_le x hxL hxR hout
        simpa only [Nat.add_sub_cancel_left] using h)
  obtain ⟨l3_f, k3_f, s3_f, hl3_inj, hl3_P, hk3_len, hk3_nd, hk3_par, hs3_sum, hs3_P, hs3_get⟩ :=
    pureGroup_assign_on_chain G_even tr.st2 tr.st3 tr.st5 _ C3 (fun b hb => (hs.hG3_p b hb).1) tr.hsl3 hext35 hC3_nd
      (by rw [hC3_len, hM3_stars]; rfl)
      (fun x hxL hxR hout => by
        have h := hseg_sub tr.st2 tr.st3 (M1 + M2) (M1 + M2 + M3) (Nat.le_add_right _ _) (by dsimp [M_A]; omega)
          hpref2 hpref3 tr.h2L tr.h2R tr.hsl3.1.L_le tr.hsl3.1.R_le x hxL hxR hout
        simpa only [Nat.add_sub_cancel_left] using h)
  obtain ⟨l4_f, k4L_f, k4S_f, s4_f, hl4_inj, hl4_P, hk4L_len, hk4L_nd, hk4L_par, hk4S_len, hk4S_nd, hk4S_par, hk4_disj, hs4_sum, hs4_C, hs4_get⟩ :=
    l2Group_assign_on_chain G_L2 tr.st3 tr.st4 tr.st5 _ C4 hs.hG4_le tr.hsl4 hext45 hC4_nd hC4_len
      (fun x hxL hxR hout => by
        have h := hseg_sub tr.st3 tr.st4 (M1 + M2 + M3) M_A (Nat.le_add_right _ _) (Nat.le_refl _)
          hpref3 hpref4 tr.h3L tr.h3R tr.hsl4.1.L_le tr.hsl4.1.R_le x hxL hxR hout
        simpa only [M_A, Nat.add_sub_cancel_left] using h)
  let C4S := C4.take sL2_cnt
  let sFun : Fin (T.numEdges + 1) → Nat := fun w =>
    if w ∈ C1 then s1_f w else if w ∈ C2 then s2_f w else if w ∈ C3 then s3_f w else s4_f w
  have hdisj_1234 : (∀ x ∈ C1, x ∉ C2 ∧ x ∉ C3 ∧ x ∉ C4S) ∧
      (∀ x ∈ C2, x ∉ C3 ∧ x ∉ C4S) ∧ (∀ x ∈ C3, x ∉ C4S) := by
    have h := hnd_act
    rw [List.nodup_append] at h; obtain ⟨h123, _, hd123_4⟩ := h
    rw [List.nodup_append] at h123; obtain ⟨h12, _, hd12_3⟩ := h123
    rw [List.nodup_append] at h12; obtain ⟨_, _, hd1_2⟩ := h12
    exact ⟨fun x hx => ⟨fun h2 => hd1_2 x hx x h2 rfl,
        fun h3 => hd12_3 x (List.mem_append_left _ hx) x h3 rfl,
        fun h4 => hd123_4 x (List.mem_append_left _ (List.mem_append_left _ hx)) x h4 rfl⟩,
      fun x hx => ⟨fun h3 => hd12_3 x (List.mem_append_right _ hx) x h3 rfl,
        fun h4 => hd123_4 x (List.mem_append_left _ (List.mem_append_right _ hx)) x h4 rfl⟩,
      fun x hx h4 => hd123_4 x (List.mem_append_right _ hx) x h4 rfl⟩
  have hsFun1 : ∀ w ∈ C1, sFun w = s1_f w := fun w hw => by dsimp [sFun]; rw [ite_eq_left hw]
  have hsFun2 : ∀ w ∈ C2, sFun w = s2_f w := fun w hw => by
    dsimp [sFun]; rw [ite_eq_right (fun h1 => (hdisj_1234.1 w h1).1 hw), ite_eq_left hw]
  have hsFun3 : ∀ w ∈ C3, sFun w = s3_f w := fun w hw => by
    dsimp [sFun]; rw [ite_eq_right (fun h1 => (hdisj_1234.1 w h1).2.1 hw),
      ite_eq_right (fun h2 => (hdisj_1234.2.1 w h2).1 hw), ite_eq_left hw]
  have hsFun4 : ∀ w ∈ C4S, sFun w = s4_f w := fun w hw => by
    dsimp [sFun]; rw [ite_eq_right (fun h1 => (hdisj_1234.1 w h1).2.2 hw),
      ite_eq_right (fun h2 => (hdisj_1234.2.1 w h2).2 hw), ite_eq_right (fun h3 => hdisj_1234.2.2 w h3 hw)]
  have hsFun_sum : ((C.take M_act).map sFun).sum = sumStarsSum_2B T.branchesA := by
    rw [hCact_sp]; simp only [List.map_append, List.sum_append]
    rw [List.map_congr_left hsFun1, List.map_congr_left hsFun2,
        List.map_congr_left hsFun3, List.map_congr_left hsFun4]
    dsimp only [C4S, sL2_cnt, sumStarsLen_2B, sumStarsSum_2B] at hSA_sum ⊢
    rw [hs1_sum, hs2_sum, hs3_sum, hs4_sum, hSA_sum]
  obtain ⟨o, ho_le', ho_odd, ho_ev⟩ :=
    theorem2B_find_split G_odd G_mix G_even G_L2 (C.take M_act) C1 C2 C3 C4 s1_f s2_f s3_f s4_f sFun
      hs.hG1_p hs.hG3_p hs.hG2_le hs.hG4_le hs.hG4_ev (by rw [← hs.hsplit]; exact hs.hstars_sorted)
      (by rw [hC1_len, hM1_stars]; rfl) (by rw [hC2_len, hM2_stars]; rfl) (by rw [hC3_len, hM3_stars]; rfl) hC4_len
      hCact_sp hsFun1 hsFun2 hsFun3 hsFun4 hs1_P hs2_C hs3_P hs4_C
  have hCact_len : (C.take M_act).length = M_act := by
    rw [List.length_take, hC_len]; exact Nat.min_eq_left (Nat.add_le_add_left hsL2_le_M4 _)
  obtain ⟨G, hext5G, hch_act⟩ := hstage2 o sFun (by change o ≤ M_act; rw [← hCact_len]; exact ho_le') ho_odd ho_ev hsFun_sum
  exact theorem2B_pack_4groups T q G_odd G_mix G_even G_L2 hs.hr hs.hsplit tr G hext5G
    (GroupPack.ofPure (fun b hb => (hs.hG1_p b hb).1) l1_f k1_f hl1_inj hl1_P hk1_len hk1_nd
      (fun i x hx => let p := hk1_par i x hx; ⟨by rw [hext5G.root_eq]; exact p.2.1, by rw [hext5G.par_out x p.2.2.2]; exact p.2.2.1⟩)
      (fun i j hj => by
        have p := hk1_par i _ (List.getElem_mem hj)
        have hmem : (k1_f i)[j.val]'hj ∈ C.take M_act := by rw [hCact_sp]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ p.1))
        obtain ⟨ls, hln, hnd, hpr⟩ := hch_act _ hmem
        exact hasChildren_congr2B rfl (by rw [hsFun1 _ p.1]; exact hs1_get i j hj) ⟨ls, hln, hnd, fun x hx => ⟨(hpr x hx).2.2.1, (hpr x hx).2.2.2⟩⟩))
    (GroupPack.ofPure hs.hG2_p l2_f k2_f hl2_inj hl2_P hk2_len hk2_nd
      (fun i x hx => let p := hk2_par i x hx; ⟨by rw [hext5G.root_eq]; exact p.2.1, by rw [hext5G.par_out x p.2.2.2]; exact p.2.2.1⟩)
      (fun i j hj => by
        have p := hk2_par i _ (List.getElem_mem hj)
        have hmem : (k2_f i)[j.val]'hj ∈ C.take M_act := by rw [hCact_sp]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ p.1))
        obtain ⟨ls, hln, hnd, hpr⟩ := hch_act _ hmem
        exact hasChildren_congr2B rfl (by rw [hsFun2 _ p.1]; exact hs2_get i j hj) ⟨ls, hln, hnd, fun x hx => ⟨(hpr x hx).2.2.1, (hpr x hx).2.2.2⟩⟩))
    (GroupPack.ofPure (fun b hb => (hs.hG3_p b hb).1) l3_f k3_f hl3_inj hl3_P hk3_len hk3_nd
      (fun i x hx => let p := hk3_par i x hx; ⟨by rw [hext5G.root_eq]; exact p.2.1, by rw [hext5G.par_out x p.2.2.2]; exact p.2.2.1⟩)
      (fun i j hj => by
        have p := hk3_par i _ (List.getElem_mem hj)
        have hmem : (k3_f i)[j.val]'hj ∈ C.take M_act := by rw [hCact_sp]; exact List.mem_append_left _ (List.mem_append_right _ p.1)
        obtain ⟨ls, hln, hnd, hpr⟩ := hch_act _ hmem
        exact hasChildren_congr2B rfl (by rw [hsFun3 _ p.1]; exact hs3_get i j hj) ⟨ls, hln, hnd, fun x hx => ⟨(hpr x hx).2.2.1, (hpr x hx).2.2.2⟩⟩))
    { lbl := l4_f, kL := k4L_f, kS := k4S_f, inj := hl4_inj, inP := hl4_P,
      kL_len := hk4L_len, kL_nd := hk4L_nd,
      kL_par := fun i x hx => let p := hk4L_par i x hx; ⟨by rw [hext5G.root_eq]; exact p.1, by rw [hext5G.par_out x p.2.2]; exact p.2.1⟩,
      kS_len := hk4S_len, kS_nd := hk4S_nd,
      kS_par := fun i x hx => let p := hk4S_par i x hx; ⟨by rw [hext5G.root_eq]; exact p.2.1, by rw [hext5G.par_out x p.2.2.2]; exact p.2.2.1⟩,
      disj := hk4_disj,
      ch := fun i j hj => by
        have p := hk4S_par i _ (List.getElem_mem hj)
        have hmem : (k4S_f i)[j.val]'hj ∈ C.take M_act := by rw [hCact_sp]; exact List.mem_append_right _ p.1
        obtain ⟨ls, hln, hnd, hpr⟩ := hch_act _ hmem
        exact hasChildren_congr2B rfl (by rw [hsFun4 _ p.1]; exact hs4_get i j hj) ⟨ls, hln, hnd, fun x hx => ⟨(hpr x hx).2.2.1, (hpr x hx).2.2.2⟩⟩ }

/-! ## 3. Left (`L1`) and Right (`Rm1`) Stage-2 Dispatch -/

theorem theorem2B_dispatch_L1 (T : RootedH3Tree) (q : Nat)
    (G_odd G_mix G_even G_L2 : List BranchA)
    (hs : Split4Hyp2B T G_odd G_mix G_even G_L2)
    (tr : Auto5Trace T q G_odd G_mix G_even G_L2)
    (hMA_le_span : sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2 ≤ T.numEdges - 2 * q - 1)
    (hMact_pos : 1 ≤ sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumStarsLen_2B G_L2)
    (hbag5 : tr.st5.R - tr.st5.L + 1 = sumStarsSum_2B T.branchesA)
    (hcur5 : tr.st5.cur.val = q + 1)
    (hsum5_eq : tr.st5.L + tr.st5.R = T.numEdges + 1)
    (hp : PrefixCountsL q (sumL2_2B G_odd) (sumL2_2B G_mix) (sumL2_2B G_even) (sumL2_2B G_L2)
            tr.st1 tr.st2 tr.st3 tr.st4) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let M1 := sumL2_2B G_odd
  let M2 := sumL2_2B G_mix
  let M3 := sumL2_2B G_even
  let M4 := sumL2_2B G_L2
  let M_A := M1 + M2 + M3 + M4
  let M_act := M1 + M2 + M3 + sumStarsLen_2B G_L2
  have hMact_le_MA : M_act ≤ M_A := Nat.add_le_add_left (list_stars_len_le_numL2 G_L2) _
  obtain ⟨hL_b, hR_b, hC_disj, hC_sep⟩ := dispatchL_arith tr.hqr hMA_le_span
  let C := altChainL T.numEdges (q + 1) (T.numEdges - q - 1) M_A hL_b hR_b
  have hM1_le : M1 ≤ M_A := Nat.le_trans (Nat.le_add_right _ M2) (Nat.le_trans (Nat.le_add_right _ M3) (Nat.le_add_right _ M4))
  have hM12_le : M1 + M2 ≤ M_A := Nat.le_trans (Nat.le_add_right _ M3) (Nat.le_add_right _ M4)
  have hM123_le : M1 + M2 + M3 ≤ M_A := Nat.le_add_right _ M4
  refine theorem2B_finish_on_chain T q G_odd G_mix G_even G_L2 hs tr C
    (altChainL_nodup T.numEdges M_A (q + 1) (T.numEdges - q - 1) hL_b hR_b hC_disj hC_sep)
    (altChainL_length T.numEdges M_A _ _ _ _)
    (mem_altChainL_of_counts hL_b hR_b hC_disj hC_sep (Nat.zero_le _)
      (by rw [tr.hL0, Nat.sub_self]) (by rw [tr.hR0, Nat.sub_self])
      (tr.hL0 ▸ Nat.le_refl _) (tr.hR0 ▸ Nat.le_refl _))
    (mem_altChainL_of_counts hL_b hR_b hC_disj hC_sep hM1_le hp.p1L hp.p1R hp.p1Lg hp.p1Rl)
    (mem_altChainL_of_counts hL_b hR_b hC_disj hC_sep hM12_le hp.p2L hp.p2R hp.p2Lg hp.p2Rl)
    (mem_altChainL_of_counts hL_b hR_b hC_disj hC_sep hM123_le hp.p3L hp.p3R hp.p3Lg hp.p3Rl)
    (mem_altChainL_of_counts hL_b hR_b hC_disj hC_sep (Nat.le_refl _) hp.p4L hp.p4R hp.p4Lg hp.p4Rl) ?_
  intro _ o sFun ho_le ho_odd ho_ev hsum_act
  obtain ⟨hL_b_act, hL5_ge, hR5_lt, hsum5'⟩ :=
    dispatchL_stage2_arith tr.hqr hMA_le_span hMact_le_MA
      hp.p4L hp.p4R hp.p4Lg hp.p4Rl tr.hsl5.1.L_le tr.hsl5.1.R_le hsum5_eq
  have htk_eq : C.take M_act = altChainL T.numEdges (q + 1) (T.numEdges - q - 1) M_act hL_b_act hR_b :=
    altChainL_take T.numEdges M_act M_A (q + 1) (T.numEdges - q - 1) hMact_le_MA hL_b hR_b
  rw [htk_eq] at ho_odd ho_ev hsum_act ⊢
  exact stage2Left tr.st5 (q + 1) (T.numEdges - q - 1) M_act o sFun hMact_pos ho_le
    hL5_ge hR5_lt hR_b hcur5 hsum5' ho_odd ho_ev (hbag5.trans hsum_act.symm)

theorem theorem2B_dispatch_Rm1 (T : RootedH3Tree) (q : Nat)
    (G_odd G_mix G_even G_L2 : List BranchA)
    (hs : Split4Hyp2B T G_odd G_mix G_even G_L2)
    (tr : Auto5Trace T q G_odd G_mix G_even G_L2)
    (hMA_le_span : sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2 ≤ T.numEdges - 2 * q - 1)
    (hMact_pos : 1 ≤ sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumStarsLen_2B G_L2)
    (hbag5 : tr.st5.R - tr.st5.L + 1 = sumStarsSum_2B T.branchesA)
    (hcur5 : tr.st5.cur.val = T.numEdges - q - 1)
    (hsum5_eq : tr.st5.L + tr.st5.R + 1 = T.numEdges)
    (hp : PrefixCountsR q (sumL2_2B G_odd) (sumL2_2B G_mix) (sumL2_2B G_even) (sumL2_2B G_L2)
            tr.st1 tr.st2 tr.st3 tr.st4) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let M1 := sumL2_2B G_odd
  let M2 := sumL2_2B G_mix
  let M3 := sumL2_2B G_even
  let M4 := sumL2_2B G_L2
  let M_A := M1 + M2 + M3 + M4
  let M_act := M1 + M2 + M3 + sumStarsLen_2B G_L2
  have hMact_le_MA : M_act ≤ M_A := Nat.add_le_add_left (list_stars_len_le_numL2 G_L2) _
  obtain ⟨hL_b, hR_b, hC_disj, hC_sep⟩ := dispatchR_arith tr.hqr hMA_le_span
  let C := altChainR T.numEdges (q + 1) (T.numEdges - q - 1) M_A hL_b hR_b
  have hM1_le : M1 ≤ M_A := Nat.le_trans (Nat.le_add_right _ M2) (Nat.le_trans (Nat.le_add_right _ M3) (Nat.le_add_right _ M4))
  have hM12_le : M1 + M2 ≤ M_A := Nat.le_trans (Nat.le_add_right _ M3) (Nat.le_add_right _ M4)
  have hM123_le : M1 + M2 + M3 ≤ M_A := Nat.le_add_right _ M4
  refine theorem2B_finish_on_chain T q G_odd G_mix G_even G_L2 hs tr C
    (altChainR_nodup T.numEdges (q + 1) (T.numEdges - q - 1) M_A hL_b hR_b hC_disj hC_sep)
    (altChainR_length T.numEdges _ _ _ _ _)
    (mem_altChainR_of_counts hL_b hR_b hC_disj hC_sep (Nat.zero_le _)
      (by rw [tr.hL0, Nat.sub_self]) (by rw [tr.hR0, Nat.sub_self])
      (tr.hL0 ▸ Nat.le_refl _) (tr.hR0 ▸ Nat.le_refl _))
    (mem_altChainR_of_counts hL_b hR_b hC_disj hC_sep hM1_le hp.p1L hp.p1R hp.p1Lg hp.p1Rl)
    (mem_altChainR_of_counts hL_b hR_b hC_disj hC_sep hM12_le hp.p2L hp.p2R hp.p2Lg hp.p2Rl)
    (mem_altChainR_of_counts hL_b hR_b hC_disj hC_sep hM123_le hp.p3L hp.p3R hp.p3Lg hp.p3Rl)
    (mem_altChainR_of_counts hL_b hR_b hC_disj hC_sep (Nat.le_refl _) hp.p4L hp.p4R hp.p4Lg hp.p4Rl) ?_
  intro _ o sFun ho_le ho_odd ho_ev hsum_act
  obtain ⟨hL_b_act, hL5_ge, hR5_lt, hsum5'⟩ :=
    dispatchR_stage2_arith tr.hqr hMA_le_span hMact_le_MA
      hp.p4L hp.p4R hp.p4Lg hp.p4Rl tr.hsl5.1.L_le tr.hsl5.1.R_le hsum5_eq
  have htk_eq : C.take M_act = altChainR T.numEdges (q + 1) (T.numEdges - q - 1) M_act hL_b_act hR_b :=
    altChainR_take T.numEdges (q + 1) (T.numEdges - q - 1) M_A M_act hMact_le_MA hL_b hR_b
  rw [htk_eq] at ho_odd ho_ev hsum_act ⊢
  exact stage2Right tr.st5 (q + 1) (T.numEdges - q - 1) M_act o sFun hMact_pos ho_le
    hL5_ge hR5_lt hR_b hcur5 hsum5' ho_odd ho_ev (hbag5.trans hsum_act.symm)

end GracefulDiam6
