import GracefulDiam6.Basic
import GracefulDiam6.TransferAlgebra
import GracefulDiam6.Stage2
import GracefulDiam6.Theorems1
import GracefulDiam6.Automaton
import GracefulDiam6.Theorems2BHelpers
import GracefulDiam6.Theorems2BFinish

namespace GracefulDiam6

/-!
# Theorem 2B (Mixed-Parity Multi-Branch Odd-`D` Automaton Theorem)

Assembles Lemma 7 (`Automaton.lean`), Stage 2 (`Stage2.lean`), `GroupPack`
(`Theorems2BHelpers.lean`), and the chain dispatcher (`Theorems2BFinish.lean`)
into the full unordered `theorem2B_mixed_parity_automaton`.
-/

private theorem step_tot_add {L0 R0 L1 R1 L2 R2 a b : Nat}
    (h1 : L0 ≤ L1) (h2 : L1 ≤ L2) (h3 : R2 ≤ R1) (h4 : R1 ≤ R0)
    (hprev : (L1 - L0) + (R0 - R1) = a) (hstep : (L2 - L1) + (R1 - R2) = b) :
    (L2 - L0) + (R0 - R2) = a + b := by omega

private theorem rem_len_step {q n l1 r1 l2 r2 d rest : Nat}
    (h1 : l1 ≤ l2) (h2 : l2 ≤ q + 1) (h3 : n - q - 1 ≤ r2) (h4 : r2 ≤ r1)
    (hprev : (q + 1 - l1) + (r1 - (n - q - 1)) = d + rest)
    (hstep : (l2 - l1) + (r1 - r2) = d) :
    (q + 1 - l2) + (r2 - (n - q - 1)) = rest := by omega

private theorem bag_size_step {L1 R1 L2 R2 d rest : Nat}
    (hLR1 : L1 ≤ R1) (hLR2 : L2 ≤ R2) (hL : L1 ≤ L2) (hR : R2 ≤ R1)
    (hprev : R1 - L1 + 1 = d + rest) (hstep : (L2 - L1) + (R1 - R2) = d) :
    R2 - L2 + 1 = rest := by omega

private theorem zero_rem_eq {q n l r : Nat}
    (hl : l ≤ q + 1) (hr : n - q - 1 ≤ r) (hz : (q + 1 - l) + (r - (n - q - 1)) = 0) :
    l = q + 1 ∧ r = n - q - 1 := by omega

private theorem lt_add_pos {a b c : Nat} (heq : a = b + c) (hc : 1 ≤ c) : b < a := by omega

private theorem theorem2B_build_trace (T : RootedH3Tree)
    (G_odd G_mix G_even G_L2 : List BranchA)
    (hs : Split4Hyp2B T G_odd G_mix G_even G_L2)
    (hm_pos : 1 ≤ T.branchesA.length)
    (hD_ge3 : 3 ≤ T.branchesA.length + T.starsB.length)
    (hD_odd : (T.branchesA.length + T.starsB.length) % 2 = 1)
    (s1 s2 s3 s4 s5 : AutoState)
    (ht1 : autoTransition .R0 (groupOddCountA G_odd) (groupEvenCountA G_odd) = some s1)
    (ht2 : autoTransition s1  (groupOddCountA G_mix) (groupEvenCountA G_mix) = some s2)
    (ht3 : autoTransition s2  (groupOddCountA G_even) (groupEvenCountA G_even) = some s3)
    (ht4 : autoTransition s3  (groupOddCountA G_L2) (groupEvenCountA G_L2) = some s4)
    (ht5 : autoTransition s4  (groupOddCountB T.starsB) (groupEvenCountB T.starsB) = some s5) :
    let q := (T.branchesA.length + T.starsB.length) / 2
    ∃ tr : Auto5Trace T q G_odd G_mix G_even G_L2,
      sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2 ≤ T.numEdges - 2 * q - 1 ∧
      1 ≤ sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumStarsLen_2B G_L2 ∧
      tr.st5.R - tr.st5.L + 1 = sumStarsSum_2B T.branchesA ∧
      AutoInv q tr.st1 tr.l1 tr.r1 s1 ∧
      AutoInv q tr.st2 tr.l2 tr.r2 s2 ∧
      AutoInv q tr.st3 tr.l3 tr.r3 s3 ∧
      AutoInv q tr.st4 tr.l4 tr.r4 s4 ∧
      AutoInv q tr.st5 tr.l5 tr.r5 s5 ∧
      (tr.st1.L - (q + 1)) + ((T.numEdges - q - 1) - tr.st1.R) = sumL2_2B G_odd ∧
      (tr.st2.L - (q + 1)) + ((T.numEdges - q - 1) - tr.st2.R) = sumL2_2B G_odd + sumL2_2B G_mix ∧
      (tr.st3.L - (q + 1)) + ((T.numEdges - q - 1) - tr.st3.R) = sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even ∧
      (tr.st4.L - (q + 1)) + ((T.numEdges - q - 1) - tr.st4.R) =
        sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2 := by
  intro q
  have hD_eq : T.branchesA.length + T.starsB.length = 2 * q + 1 := by dsimp [q]; omega
  have hn_eq : T.numEdges = 2 * q + 1 + sumL2_2B T.branchesA + sumStarsSum_2B T.branchesA + T.starsB.sum := by
    have hA : ∀ (bs : List BranchA), (bs.map BranchA.numEdges).sum =
        bs.length + sumL2_2B bs + sumStarsSum_2B bs := by
      intro bs; induction bs with
      | nil => simp [sumL2_2B, sumStarsSum_2B]
      | cons b t ih => simp only [sumL2_2B, sumStarsSum_2B, List.map_cons, List.sum_cons, List.length_cons, BranchA.numEdges, BranchA.numL3] at ih ⊢; omega
    have hB : (T.starsB.map (fun t => 1 + t)).sum = T.starsB.length + T.starsB.sum := by
      induction T.starsB with
      | nil => simp
      | cons x t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    unfold RootedH3Tree.numEdges; rw [hs.hr, hA, hB]; omega
  have hMA_sum : sumL2_2B T.branchesA =
      sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2 := by
    dsimp [sumL2_2B]; rw [hs.hsplit]; simp [List.map_append, List.sum_append]; omega
  have hlen_sp : T.branchesA.length = G_odd.length + G_mix.length + G_even.length + G_L2.length := by
    rw [hs.hsplit]; simp [List.length_append]; omega
  have hS_pos : 1 ≤ sumStarsSum_2B T.branchesA := by
    have h1 : ∀ (bs : List BranchA), bs.length ≤ sumStarsSum_2B bs := by
      intro bs; induction bs with
      | nil => simp [sumStarsSum_2B]
      | cons b t ih =>
        have hb := list_sum_ge_mul 1 b.stars (fun s hs => b.stars_pos s hs)
        have hpos := list_length_pos_of_ne_nil b.stars_ne
        simp only [sumStarsSum_2B, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
    have := h1 T.branchesA; omega
  have hM_pos : 1 ≤ sumStarsLen_2B T.branchesA := by
    have h1 : ∀ (bs : List BranchA), bs.length ≤ sumStarsLen_2B bs := by
      intro bs; induction bs with
      | nil => simp [sumStarsLen_2B]
      | cons b t ih =>
        have hpos := list_length_pos_of_ne_nil b.stars_ne
        simp only [sumStarsLen_2B, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
    have := h1 T.branchesA; omega
  have hqr : q + 1 ≤ T.numEdges - q - 1 := by omega
  have hMA_span : sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2 ≤ T.numEdges - 2 * q - 1 := by omega
  let st0 := BagState.initStar T.numEdges ⟨T.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hst0 := BagState.initStar_props T.numEdges ⟨T.numEdges, by omega⟩ q (q + 1) (by dsimp; omega) (by omega) (Or.inr (by dsimp; omega))
  have hL0 : st0.L = q + 1 := by have := hst0.2.2.1; change st0.L = 1 + q at this; omega
  have hR0 : st0.R = T.numEdges - q - 1 := by have := hst0.2.2.2.1; change st0.R = T.numEdges - (q + 1) at this; omega
  have hcur0 : st0.cur.val = T.numEdges := by have := hst0.2.1; change st0.cur = ⟨T.numEdges, _⟩ at this; rw [this]
  have hinv0 : AutoInv q st0 1 T.numEdges .R0 :=
    ⟨Nat.le_refl _, by omega, by omega, Nat.le_refl _, by omega, by omega, hcur0, by omega, by omega, by omega⟩
  have hrem0 : (q + 1 - 1) + (T.numEdges - (T.numEdges - q - 1)) =
      G_odd.length + (G_mix.length + (G_even.length + (G_L2.length + T.starsB.length))) := by omega
  have hbag0 : st0.R - st0.L + 1 =
      sumL2_2B G_odd + (sumL2_2B G_mix + (sumL2_2B G_even + (sumL2_2B G_L2 + (T.starsB.sum + sumStarsSum_2B T.branchesA)))) := by omega
  have hnumL2_pos : ∀ (bs : List BranchA), ∀ d ∈ bs.map (fun b => b.numL2), 1 ≤ d := fun bs d hd => by
    rw [List.mem_map] at hd; obtain ⟨b, _, rfl⟩ := hd; unfold BranchA.numL2; have := list_length_pos_of_ne_nil b.stars_ne; omega
  have hparR0 : ∀ x : Fin (T.numEdges + 1), T.numEdges - q ≤ x.val → x.val ≤ T.numEdges → st0.tree.par x = st0.tree.root :=
    fun x h1 h2 => hst0.2.2.2.2.2.2 x (by omega) h2
  -- Step 1: G_odd
  obtain ⟨st1, l1, r1, hinv1, hl01, hr01, hlen1, hsum1, hsl1⟩ :=
    lemma7_runGroup q st0 1 T.numEdges .R0 s1 (G_odd.map (fun b => b.numL2)) hinv0 (hnumL2_pos G_odd)
      (by rw [List.length_map, hrem0]; exact Nat.le_add_right _ _)
      (lt_add_pos hbag0 (Nat.le_trans hS_pos (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))))))
      (by simpa only [groupOddCountA, groupEvenCountA, filter_map_length2B] using ht1)
  have hrem1 : (q + 1 - l1) + (r1 - (T.numEdges - q - 1)) =
      G_mix.length + (G_even.length + (G_L2.length + T.starsB.length)) :=
    rem_len_step hl01 hinv1.2.1 hinv1.2.2.1 hr01 hrem0 (by rw [List.length_map] at hlen1; exact hlen1)
  have hbag1 : st1.R - st1.L + 1 =
      sumL2_2B G_mix + (sumL2_2B G_even + (sumL2_2B G_L2 + (T.starsB.sum + sumStarsSum_2B T.branchesA))) :=
    bag_size_step st0.hLR st1.hLR hsl1.1.L_le hsl1.1.R_le hbag0 hsum1
  have hS1_tot : (st1.L - (q + 1)) + ((T.numEdges - q - 1) - st1.R) = sumL2_2B G_odd := by
    rw [← hL0, ← hR0]; exact hsum1
  -- Step 2: G_mix
  obtain ⟨st2, l2, r2, hinv2, hl12, hr12, hlen2, hsum2, hsl2⟩ :=
    lemma7_runGroup q st1 l1 r1 s1 s2 (G_mix.map (fun b => b.numL2)) hinv1 (hnumL2_pos G_mix)
      (by rw [List.length_map, hrem1]; exact Nat.le_add_right _ _)
      (lt_add_pos hbag1 (Nat.le_trans hS_pos (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))))
      (by simpa only [groupOddCountA, groupEvenCountA, filter_map_length2B] using ht2)
  have hrem2 : (q + 1 - l2) + (r2 - (T.numEdges - q - 1)) =
      G_even.length + (G_L2.length + T.starsB.length) :=
    rem_len_step hl12 hinv2.2.1 hinv2.2.2.1 hr12 hrem1 (by rw [List.length_map] at hlen2; exact hlen2)
  have hbag2 : st2.R - st2.L + 1 =
      sumL2_2B G_even + (sumL2_2B G_L2 + (T.starsB.sum + sumStarsSum_2B T.branchesA)) :=
    bag_size_step st1.hLR st2.hLR hsl2.1.L_le hsl2.1.R_le hbag1 hsum2
  have hS2_tot : (st2.L - (q + 1)) + ((T.numEdges - q - 1) - st2.R) = sumL2_2B G_odd + sumL2_2B G_mix :=
    step_tot_add hinv1.2.2.2.2.1 hsl2.1.L_le hsl2.1.R_le hinv1.2.2.2.2.2.1 hS1_tot hsum2
  -- Step 3: G_even
  obtain ⟨st3, l3, r3, hinv3, hl23, hr23, hlen3, hsum3, hsl3⟩ :=
    lemma7_runGroup q st2 l2 r2 s2 s3 (G_even.map (fun b => b.numL2)) hinv2 (hnumL2_pos G_even)
      (by rw [List.length_map, hrem2]; exact Nat.le_add_right _ _)
      (lt_add_pos hbag2 (Nat.le_trans hS_pos (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))))
      (by simpa only [groupOddCountA, groupEvenCountA, filter_map_length2B] using ht3)
  have hrem3 : (q + 1 - l3) + (r3 - (T.numEdges - q - 1)) = G_L2.length + T.starsB.length :=
    rem_len_step hl23 hinv3.2.1 hinv3.2.2.1 hr23 hrem2 (by rw [List.length_map] at hlen3; exact hlen3)
  have hbag3 : st3.R - st3.L + 1 = sumL2_2B G_L2 + (T.starsB.sum + sumStarsSum_2B T.branchesA) :=
    bag_size_step st2.hLR st3.hLR hsl3.1.L_le hsl3.1.R_le hbag2 hsum3
  have hS3_tot : (st3.L - (q + 1)) + ((T.numEdges - q - 1) - st3.R) =
      sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even :=
    step_tot_add hinv2.2.2.2.2.1 hsl3.1.L_le hsl3.1.R_le hinv2.2.2.2.2.2.1 hS2_tot hsum3
  -- Step 4: G_L2
  obtain ⟨st4, l4, r4, hinv4, hl34, hr34, hlen4, hsum4, hsl4⟩ :=
    lemma7_runGroup q st3 l3 r3 s3 s4 (G_L2.map (fun b => b.numL2)) hinv3 (hnumL2_pos G_L2)
      (by rw [List.length_map, hrem3]; exact Nat.le_add_right _ _)
      (lt_add_pos hbag3 (Nat.le_trans hS_pos (Nat.le_add_left _ _)))
      (by simpa only [groupOddCountA, groupEvenCountA, filter_map_length2B] using ht4)
  have hrem4 : (q + 1 - l4) + (r4 - (T.numEdges - q - 1)) = T.starsB.length :=
    rem_len_step hl34 hinv4.2.1 hinv4.2.2.1 hr34 hrem3 (by rw [List.length_map] at hlen4; exact hlen4)
  have hbag4 : st4.R - st4.L + 1 = T.starsB.sum + sumStarsSum_2B T.branchesA :=
    bag_size_step st3.hLR st4.hLR hsl4.1.L_le hsl4.1.R_le hbag3 hsum4
  have hS4_tot : (st4.L - (q + 1)) + ((T.numEdges - q - 1) - st4.R) =
      sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumL2_2B G_L2 :=
    step_tot_add hinv3.2.2.2.2.1 hsl4.1.L_le hsl4.1.R_le hinv3.2.2.2.2.2.1 hS3_tot hsum4
  -- Step 5: T.starsB
  obtain ⟨st5, l5, r5, hinv5, hl45, hr45, hlen5, hsum5, hsl5⟩ :=
    lemma7_runGroup q st4 l4 r4 s4 s5 T.starsB hinv4 T.starsB_pos
      (by rw [hrem4]; exact Nat.le_refl _)
      (lt_add_pos hbag4 hS_pos) ht5
  have hrem5 : (q + 1 - l5) + (r5 - (T.numEdges - q - 1)) = 0 :=
    rem_len_step hl45 hinv5.2.1 hinv5.2.2.1 hr45 (by rw [hrem4, Nat.add_zero]) hlen5
  have ⟨hl5_eq, hr5_eq⟩ := zero_rem_eq hinv5.2.1 hinv5.2.2.1 hrem5
  have hbag5 : st5.R - st5.L + 1 = sumStarsSum_2B T.branchesA :=
    bag_size_step st4.hLR st5.hLR hsl5.1.L_le hsl5.1.R_le hbag4 hsum5
  have hM1_stars : sumL2_2B G_odd = sumStarsLen_2B G_odd := by
    dsimp [sumL2_2B, sumStarsLen_2B]; congr 1
    exact List.map_congr_left (fun b hb => by unfold BranchA.numL2; rw [(hs.hG1_p b hb).1, Nat.zero_add])
  have hM2_stars : sumL2_2B G_mix = sumStarsLen_2B G_mix := by
    dsimp [sumL2_2B, sumStarsLen_2B]; congr 1
    exact List.map_congr_left (fun b hb => by unfold BranchA.numL2; rw [hs.hG2_p b hb, Nat.zero_add])
  have hM3_stars : sumL2_2B G_even = sumStarsLen_2B G_even := by
    dsimp [sumL2_2B, sumStarsLen_2B]; congr 1
    exact List.map_congr_left (fun b hb => by unfold BranchA.numL2; rw [(hs.hG3_p b hb).1, Nat.zero_add])
  have hMact_pos : 1 ≤ sumL2_2B G_odd + sumL2_2B G_mix + sumL2_2B G_even + sumStarsLen_2B G_L2 := by
    rw [hM1_stars, hM2_stars, hM3_stars]
    have hsp_s : sumStarsLen_2B T.branchesA =
        sumStarsLen_2B G_odd + sumStarsLen_2B G_mix + sumStarsLen_2B G_even + sumStarsLen_2B G_L2 := by
      dsimp [sumStarsLen_2B]; rw [hs.hsplit]; simp only [List.map_append, List.sum_append]
    rw [← hsp_s]; exact hM_pos
  let tr : Auto5Trace T q G_odd G_mix G_even G_L2 :=
    { st0 := st0, st1 := st1, st2 := st2, st3 := st3, st4 := st4, st5 := st5,
      l1 := l1, r1 := r1, l2 := l2, r2 := r2, l3 := l3, r3 := r3, l4 := l4, r4 := r4, l5 := l5, r5 := r5,
      hst0_root := hst0.1, hL0 := hL0, hR0 := hR0,
      hst0_parL := fun x h1 h2 => hst0.2.2.2.2.2.1 x h1 h2,
      hst0_parR := hparR0,
      hl01 := hl01, hr01 := hr01, hl12 := hl12, hr12 := hr12, hl23 := hl23, hr23 := hr23,
      hl34 := hl34, hr34 := hr34, hl45 := hl45, hr45 := hr45, hl5_eq := hl5_eq, hr5_eq := hr5_eq,
      hqr := hqr,
      h1L := hinv1.2.2.2.2.1, h1R := hinv1.2.2.2.2.2.1,
      h2L := hinv2.2.2.2.2.1, h2R := hinv2.2.2.2.2.2.1,
      h3L := hinv3.2.2.2.2.1, h3R := hinv3.2.2.2.2.2.1,
      hsl1 := hsl1, hsl2 := hsl2, hsl3 := hsl3, hsl4 := hsl4, hsl5 := hsl5 }
  exact ⟨tr, hMA_span, hMact_pos, hbag5, hinv1, hinv2, hinv3, hinv4, hinv5, hS1_tot, hS2_tot, hS3_tot, hS4_tot⟩

private theorem theorem2B_ordered_core (T : RootedH3Tree)
    (G_odd G_mix G_even G_L2 : List BranchA)
    (hs : Split4Hyp2B T G_odd G_mix G_even G_L2)
    (hm_pos : 1 ≤ T.branchesA.length)
    (hD_ge3 : 3 ≤ T.branchesA.length + T.starsB.length)
    (hD_odd : (T.branchesA.length + T.starsB.length) % 2 = 1)
    (s1 s2 s3 s4 s5 : AutoState)
    (ht1 : autoTransition .R0 (groupOddCountA G_odd) (groupEvenCountA G_odd) = some s1)
    (ht2 : autoTransition s1  (groupOddCountA G_mix) (groupEvenCountA G_mix) = some s2)
    (ht3 : autoTransition s2  (groupOddCountA G_even) (groupEvenCountA G_even) = some s3)
    (ht4 : autoTransition s3  (groupOddCountA G_L2) (groupEvenCountA G_L2) = some s4)
    (ht5 : autoTransition s4  (groupOddCountB T.starsB) (groupEvenCountB T.starsB) = some s5)
    (hbal_ok :
      (s5 = .L1 ∧ (autoBal s1 = 0 ∨ autoBal s1 = 1) ∧ (autoBal s2 = 0 ∨ autoBal s2 = 1) ∧
                  (autoBal s3 = 0 ∨ autoBal s3 = 1) ∧ (autoBal s4 = 0 ∨ autoBal s4 = 1)) ∨
      (s5 = .Rm1 ∧ (autoBal s1 = -1 ∨ autoBal s1 = 0) ∧ (autoBal s2 = -1 ∨ autoBal s2 = 0) ∧
                   (autoBal s3 = -1 ∨ autoBal s3 = 0) ∧ (autoBal s4 = -1 ∨ autoBal s4 = 0))) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  obtain ⟨tr, hMA, hMact, hbag5, hinv1, hinv2, hinv3, hinv4, hinv5, hS1, hS2, hS3, hS4⟩ :=
    theorem2B_build_trace T G_odd G_mix G_even G_L2 hs hm_pos hD_ge3 hD_odd
      s1 s2 s3 s4 s5 ht1 ht2 ht3 ht4 ht5
  rcases hbal_ok with ⟨hs5_L1, hb1, hb2, hb3, hb4⟩ | ⟨hs5_Rm1, hb1, hb2, hb3, hb4⟩
  · subst hs5_L1
    have p1 := autoInv_prefix_L hinv1 hb1 hS1
    have p2 := autoInv_prefix_L hinv2 hb2 hS2
    have p3 := autoInv_prefix_L hinv3 hb3 hS3
    have p4 := autoInv_prefix_L hinv4 hb4 hS4
    exact theorem2B_dispatch_L1 T _ G_odd G_mix G_even G_L2 hs tr hMA hMact hbag5
      (by rw [hinv5.2.2.2.2.2.2.1, tr.hl5_eq]) hinv5.2.2.2.2.2.2.2.2.1
      ⟨p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2,
       p3.1, p3.2.1, p3.2.2.1, p3.2.2.2, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2⟩
  · subst hs5_Rm1
    have p1 := autoInv_prefix_R hinv1 hb1 hS1
    have p2 := autoInv_prefix_R hinv2 hb2 hS2
    have p3 := autoInv_prefix_R hinv3 hb3 hS3
    have p4 := autoInv_prefix_R hinv4 hb4 hS4
    exact theorem2B_dispatch_Rm1 T _ G_odd G_mix G_even G_L2 hs tr hMA hMact hbag5
      (by rw [hinv5.2.2.2.2.2.2.1, tr.hr5_eq]) hinv5.2.2.2.2.2.2.2.2.1
      ⟨p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2,
       p3.1, p3.2.1, p3.2.2.1, p3.2.2.2, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2⟩

/-- **Theorem 2B (Mixed-Parity Multi-Branch Odd-`D` Theorem with Trailing `L_2`-Leaves and `B`-Stars)**:
    Handles ANY unordered `T : RootedH3Tree` with odd `D = m + k ≥ 3` and arbitrary `r ≥ 0`
    center leaves, automatically partitioning `T.branchesA` into `(G_odd, G_mix, G_even, G_L2)`
    and sorting each branch's stars odd-before-even. -/
theorem theorem2B_mixed_parity_automaton (T : RootedH3Tree)
    (hm_pos : 1 ≤ T.branchesA.length)
    (hD_ge3 : 3 ≤ T.branchesA.length + T.starsB.length)
    (hD_odd : (T.branchesA.length + T.starsB.length) % 2 = 1)
    (hG2_le : (T.branchesA.filter branchIsMix).length ≤ 1)
    (hG4_le : (T.branchesA.filter branchIsL2).length ≤ 1)
    (hG4_ev : T.branchesA.filter branchIsMix ≠ [] ∨ T.branchesA.filter branchIsEvenOnly ≠ [] →
      ∀ b ∈ T.branchesA.filter branchIsL2, ∀ s ∈ b.stars, 2 ≤ s ∧ s % 2 = 0)
    (s1 s2 s3 s4 s5 : AutoState)
    (ht1 : autoTransition .R0 (groupOddCountA (T.branchesA.filter branchIsOddOnly))
                              (groupEvenCountA (T.branchesA.filter branchIsOddOnly)) = some s1)
    (ht2 : autoTransition s1  (groupOddCountA (T.branchesA.filter branchIsMix))
                              (groupEvenCountA (T.branchesA.filter branchIsMix)) = some s2)
    (ht3 : autoTransition s2  (groupOddCountA (T.branchesA.filter branchIsEvenOnly))
                              (groupEvenCountA (T.branchesA.filter branchIsEvenOnly)) = some s3)
    (ht4 : autoTransition s3  (groupOddCountA (T.branchesA.filter branchIsL2))
                              (groupEvenCountA (T.branchesA.filter branchIsL2)) = some s4)
    (ht5 : autoTransition s4  (groupOddCountB T.starsB) (groupEvenCountB T.starsB) = some s5)
    (hbal_ok :
      (s5 = .L1 ∧ (autoBal s1 = 0 ∨ autoBal s1 = 1) ∧ (autoBal s2 = 0 ∨ autoBal s2 = 1) ∧
                  (autoBal s3 = 0 ∨ autoBal s3 = 1) ∧ (autoBal s4 = 0 ∨ autoBal s4 = 1)) ∨
      (s5 = .Rm1 ∧ (autoBal s1 = -1 ∨ autoBal s1 = 0) ∧ (autoBal s2 = -1 ∨ autoBal s2 = 0) ∧
                   (autoBal s3 = -1 ∨ autoBal s3 = 0) ∧ (autoBal s4 = -1 ∨ autoBal s4 = 0))) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  apply lemma2_free_leaf_peeling T
  let T0 := T.stripCenterLeaves
  apply T0.zeroCentered_of_sortAllBranchStars
  let T1 : RootedH3Tree :=
    { branchesA := T0.branchesA.map sortBranchStarsOddFirst,
      starsB := T0.starsB, starsB_pos := T0.starsB_pos, centerLeaves := 0 }
  let G1 := T1.branchesA.filter branchIsOddOnly
  let G2 := T1.branchesA.filter branchIsMix
  let G3 := T1.branchesA.filter branchIsEvenOnly
  let G4 := T1.branchesA.filter branchIsL2
  apply T1.zeroCentered_of_partitionA branchIsOddOnly
  let T2 : RootedH3Tree := { branchesA := listFilterPartition T1.branchesA branchIsOddOnly,
                             starsB := T1.starsB, starsB_pos := T1.starsB_pos, centerLeaves := 0 }
  apply T2.zeroCentered_of_partitionA (fun b => branchIsOddOnly b || branchIsMix b)
  let T3 : RootedH3Tree := { branchesA := listFilterPartition T2.branchesA (fun b => branchIsOddOnly b || branchIsMix b),
                             starsB := T2.starsB, starsB_pos := T2.starsB_pos, centerLeaves := 0 }
  apply T3.zeroCentered_of_partitionA (fun b => !branchIsL2 b)
  let T4 : RootedH3Tree := { branchesA := listFilterPartition T3.branchesA (fun b => !branchIsL2 b),
                             starsB := T3.starsB, starsB_pos := T3.starsB_pos, centerLeaves := 0 }
  have hT4_eq : T4.branchesA = G1 ++ G2 ++ G3 ++ G4 := partition4_branchesA T1.branchesA
  have hG1_map : G1 = (T.branchesA.filter branchIsOddOnly).map sortBranchStarsOddFirst := by
    dsimp [G1, T1, T0, RootedH3Tree.stripCenterLeaves]; rw [List.filter_map]; congr 1
    exact List.filter_congr (fun b _ => (branchClass_sortBranchStarsOddFirst b).2.1)
  have hG2_map : G2 = (T.branchesA.filter branchIsMix).map sortBranchStarsOddFirst := by
    dsimp [G2, T1, T0, RootedH3Tree.stripCenterLeaves]; rw [List.filter_map]; congr 1
    exact List.filter_congr (fun b _ => (branchClass_sortBranchStarsOddFirst b).2.2.2.1)
  have hG3_map : G3 = (T.branchesA.filter branchIsEvenOnly).map sortBranchStarsOddFirst := by
    dsimp [G3, T1, T0, RootedH3Tree.stripCenterLeaves]; rw [List.filter_map]; congr 1
    exact List.filter_congr (fun b _ => (branchClass_sortBranchStarsOddFirst b).2.2.1)
  have hG4_map : G4 = (T.branchesA.filter branchIsL2).map sortBranchStarsOddFirst := by
    dsimp [G4, T1, T0, RootedH3Tree.stripCenterLeaves]; rw [List.filter_map]; congr 1
  have hcnt_map : ∀ (L : List BranchA),
      groupOddCountA (L.map sortBranchStarsOddFirst) = groupOddCountA L ∧
      groupEvenCountA (L.map sortBranchStarsOddFirst) = groupEvenCountA L := fun L => by
    constructor
    · unfold groupOddCountA; rw [List.filter_map, List.length_map]; congr 1
      exact List.filter_congr (fun b _ => by simp [(branchClass_sortBranchStarsOddFirst b).2.2.2.2])
    · unfold groupEvenCountA; rw [List.filter_map, List.length_map]; congr 1
      exact List.filter_congr (fun b _ => by simp [(branchClass_sortBranchStarsOddFirst b).2.2.2.2])
  have hT4_len : T4.branchesA.length = T.branchesA.length := by
    dsimp [T4, T3, T2, T1, T0, RootedH3Tree.stripCenterLeaves]
    rw [listFilterPartition_length, listFilterPartition_length, listFilterPartition_length, List.length_map]
  have hT4_B : T4.starsB = T.starsB := rfl
  have hs4 : Split4Hyp2B T4 G1 G2 G3 G4 :=
    { hr := rfl, hsplit := hT4_eq,
      hG1_p := fun b hb => by
        have hf := (List.mem_filter.mp hb).2; dsimp [branchIsOddOnly] at hf; simp at hf
        exact ⟨hf.1, fun s hs => ⟨b.stars_pos s hs, hf.2 s hs⟩⟩,
      hG2_p := fun b hb => by
        have hf := (List.mem_filter.mp hb).2; dsimp [branchIsMix] at hf; simp at hf; exact hf.1.1,
      hG3_p := fun b hb => by
        have hf := (List.mem_filter.mp hb).2; dsimp [branchIsEvenOnly] at hf; simp at hf
        exact ⟨hf.1, fun s hs => ⟨by have := b.stars_pos s hs; have := hf.2 s hs; omega, hf.2 s hs⟩⟩,
      hG2_le := by rw [hG2_map, List.length_map]; exact hG2_le,
      hG4_le := by rw [hG4_map, List.length_map]; exact hG4_le,
      hG4_ev := fun h23 b hb s hs => by
        rw [hG4_map, List.mem_map] at hb; obtain ⟨b0, hb0, rfl⟩ := hb
        have h23' : T.branchesA.filter branchIsMix ≠ [] ∨ T.branchesA.filter branchIsEvenOnly ≠ [] := by
          rcases h23 with h | h
          · left; intro hn; exact h (by rw [hG2_map, hn]; rfl)
          · right; intro hn; exact h (by rw [hG3_map, hn]; rfl)
        exact hG4_ev h23' b0 hb0 s ((mem_sortBranchStarsOddFirst b0 s).mp hs),
      hstars_sorted := fun b hb => by
        have hb1 : b ∈ T1.branchesA := by
          rw [hT4_eq] at hb; simp only [List.mem_append] at hb
          rcases hb with ((h | h) | h) | h <;> exact (List.mem_filter.mp h).1
        dsimp [T1] at hb1; rw [List.mem_map] at hb1; obtain ⟨b0, _, rfl⟩ := hb1
        let odS := b0.stars.filter (fun s => !(s % 2 == 0))
        refine ⟨odS.length, by dsimp [odS, sortBranchStarsOddFirst, listFilterPartition]; rw [List.length_append]; omega, ?_, ?_⟩
        · intro s hs; dsimp [sortBranchStarsOddFirst, listFilterPartition] at hs
          rw [List.take_left] at hs; rw [List.mem_filter] at hs
          have hpos := b0.stars_pos s hs.1; simp at hs; exact ⟨hpos, hs.2⟩
        · intro s hs; dsimp [sortBranchStarsOddFirst, listFilterPartition] at hs
          rw [List.drop_left] at hs; rw [List.mem_filter] at hs
          have hpos := b0.stars_pos s hs.1; simp at hs; exact ⟨by omega, hs.2⟩ }
  exact theorem2B_ordered_core T4 G1 G2 G3 G4 hs4 (by omega) (by rw [hT4_B]; omega) (by rw [hT4_B]; omega)
    s1 s2 s3 s4 s5
    (by rw [hG1_map, (hcnt_map _).1, (hcnt_map _).2]; exact ht1)
    (by rw [hG2_map, (hcnt_map _).1, (hcnt_map _).2]; exact ht2)
    (by rw [hG3_map, (hcnt_map _).1, (hcnt_map _).2]; exact ht3)
    (by rw [hG4_map, (hcnt_map _).1, (hcnt_map _).2]; exact ht4)
    ht5 hbal_ok

end GracefulDiam6
