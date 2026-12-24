import GracefulDiam6.ShiftReflectGap
import GracefulDiam6.AttainableCalculus
import GracefulDiam6.Theorems2A

/-! The last A row is initially empty and is reserved for the shortest branch.
    Pinning it at the largest root label lets us restore a single deleted path
    after the parity-sensitive partition has been embedded. -/

namespace GracefulDiam6.ShiftReflect

open KCutClosure DoubledForest

private def pinA (t p : Nat) : Nat :=
  if p < t then 4 * t + 1 - p
  else if p = t then t + 2
  else 4 * t + 2 - p

private def pinB (t r : Nat) : Nat :=
  if r < t then r + 2
  else if r < 2 * t then r + 3
  else 1

private theorem pinU (t u : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 4*t+1) :
    (∃ p, p < 2*t ∧ pinA t p = u) ∨ (∃ r, r < 2*t+1 ∧ pinB t r = u) := by
  by_cases h1 : u = 1
  · exact Or.inr ⟨2*t, by omega, by unfold pinB; split <;> first | omega | split <;> omega⟩
  by_cases h2 : u ≤ t + 1
  · exact Or.inr ⟨u - 2, by omega, by unfold pinB; split <;> first | omega | split <;> omega⟩
  by_cases h3 : u = t + 2
  · exact Or.inl ⟨t, by omega, by unfold pinA; split <;> first | omega | split <;> omega⟩
  by_cases h4 : u ≤ 2*t + 2
  · exact Or.inr ⟨u - 3, by omega, by unfold pinB; split <;> first | omega | split <;> omega⟩
  by_cases h5 : u ≤ 3*t + 1
  · exact Or.inl ⟨4*t + 2 - u, by omega, by unfold pinA; split <;> first | omega | split <;> omega⟩
  exact Or.inl ⟨4*t + 1 - u, by omega, by unfold pinA; split <;> first | omega | split <;> omega⟩

private theorem pinD (t d : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 4*t+1) :
    (∃ p, p < 2*t ∧ 4*t+2+p-pinA t p = d) ∨ (∃ r, r < 2*t+1 ∧ r+pinB t r = d) := by
  by_cases hp : d % 2 = 1
  · by_cases h1 : d = 2*t + 1
    · exact Or.inr ⟨2*t, by omega, by unfold pinB; split <;> first | omega | split <;> omega⟩
    by_cases h2 : d < 2*t
    · exact Or.inl ⟨d / 2, by omega, by unfold pinA; split <;> first | omega | split <;> omega⟩
    exact Or.inr ⟨d / 2 - 1, by omega, by unfold pinB; split <;> first | omega | split <;> omega⟩
  · by_cases h1 : d ≤ 2*t
    · exact Or.inr ⟨d / 2 - 1, by omega, by unfold pinB; split <;> first | omega | split <;> omega⟩
    by_cases h2 : d = 4*t
    · exact Or.inl ⟨t, by omega, by unfold pinA; split <;> first | omega | split <;> omega⟩
    exact Or.inl ⟨d / 2, by omega, by unfold pinA; split <;> first | omega | split <;> omega⟩

private theorem pinOne (t p : Nat) (hp : p < 2*t) :
    ∃ h : p < (repOnes (2*t) ++ [0]).length, 0 < (repOnes (2*t) ++ [0])[p]'h := by
  have h : p < (repOnes (2*t)).length := by rwa [sr_repOnes_length]
  exact ⟨by simp; omega, by rw [List.getElem_append_left h, sr_repOnes_getElem]; omega⟩

/-- Seed for every t, including t = 0. The final A row has zero capacity. -/
def pinBase (t : Nat) : SRPart (repOnes (2*t) ++ [0]) (repOnes (2*t+1)) 0 where
  uA p _ := pinA t p
  uB r _ := pinB t r
  a_bound p hp j hj := by
    by_cases ht : t = 0
    · subst t
      have h : p = 0 := by simp [repOnes] at hp; omega
      subst p
      exact absurd hj (Nat.not_lt_zero j)
    simp only [List.length_append, sr_repOnes_length, List.length_singleton] at hp
    simp only [List.sum_append, List.sum_cons, List.sum_nil, sr_repOnes_sum]
    unfold pinA; split; · omega
    split <;> omega
  b_bound r hr _ _ := by
    rw [sr_repOnes_length] at hr
    simp only [List.sum_append, List.sum_cons, List.sum_nil, sr_repOnes_sum]
    unfold pinB; split; · omega
    split <;> omega
  u_hit u hu hu' := by
    simp only [List.sum_append, List.sum_cons, List.sum_nil, sr_repOnes_sum] at hu'
    rcases pinU t u hu (by omega) with ⟨p, hp, e⟩ | ⟨r, hr, e⟩
    · obtain ⟨h, hj⟩ := pinOne t p hp
      exact Or.inl ⟨p, h, 0, hj, e⟩
    · exact Or.inr ⟨r, by rwa [sr_repOnes_length], 0, by rw [sr_repOnes_getElem]; omega, e⟩
  d_hit d hd hd' := by
    simp only [List.sum_append, List.sum_cons, List.sum_nil, sr_repOnes_sum] at hd'
    rcases pinD t d hd (by omega) with ⟨p, hp, e⟩ | ⟨r, hr, e⟩
    · obtain ⟨h, hj⟩ := pinOne t p hp
      refine Or.inl ⟨p, h, 0, hj, ?_⟩
      simp only [List.sum_append, List.sum_cons, List.sum_nil, sr_repOnes_sum]
      omega
    · exact Or.inr ⟨r, by rwa [sr_repOnes_length], 0, by rw [sr_repOnes_getElem]; omega, e⟩

private def above (xs : List Nat) (h : Nat) := xs.countP (fun x => decide (h < x))

private def raised (xs base : List Nat) (h : Nat) :=
  List.zipWith (fun k v => v + 2 * min k h) xs base

private theorem raised_start (xs base : List Nat) (hl : xs.length = base.length) :
    raised xs base 0 = base := by
  induction xs generalizing base with
  | nil => simp at hl; simp [raised, List.eq_nil_of_length_eq_zero hl.symm]
  | cons x xs ih =>
    cases base with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simpa [raised] using congrArg (v :: ·) (ih vs hl)

private theorem raised_low (xs base : List Nat) (h : Nat) (hx : ∀ x ∈ xs, x ≤ h) :
    above xs h = 0 ∧ raised xs base (h+1) = raised xs base h := by
  induction xs generalizing base with
  | nil => simp [above, raised]
  | cons x xs ih =>
    have hx0 := hx x List.mem_cons_self
    have ht : ∀ y ∈ xs, y ≤ h := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    constructor
    · have hz := (ih [] ht).1
      unfold above at *
      simp [hz, show ¬ h < x by omega]
    · cases base with
      | nil => simp [raised]
      | cons v vs =>
        have e := (ih vs ht).2
        unfold raised at *
        simp [Nat.min_eq_left hx0, Nat.min_eq_left (show x ≤ h+1 by omega), e]

private theorem raised_step (xs base : List Nat) (h : Nat) (hs : xs.Pairwise (· ≥ ·)) :
    raised xs base (h+1) = add2Pre (above xs h) (raised xs base h) := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    by_cases hh : h < x
    · have cnt : above (x::xs) h = above xs h + 1 := by simp [above, hh]
      rw [cnt]
      cases base with
      | nil => rfl
      | cons v vs =>
        change (v+2*min x (h+1)) :: raised xs vs (h+1) =
            (v+2*min x h+2) :: add2Pre (above xs h) (raised xs vs h)
        rw [ih vs hxs, show v+2*min x (h+1) = v+2*min x h+2 by omega]
    · have lo : ∀ y ∈ x::xs, y ≤ h := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := hx y hy; omega
      obtain ⟨hz, eq⟩ := raised_low _ base _ lo
      rw [hz, eq]; rfl

/-- At every height the active rows form a prefix B,A,B,A,... .
    The seed itself need not have any parity pattern. -/
private def raisePart (a b u v : List Nat)
    (ha : a.length = u.length) (hb : b.length = v.length)
    (sa : a.Pairwise (· ≥ ·)) (sb : b.Pairwise (· ≥ ·))
    (bal : ∀ h, above a h ≤ above b h ∧ above b h ≤ above a h + 1)
    (S : SRPart u v 0) : (h : Nat) → SRPart (raised a u h) (raised b v h) 0
  | 0 => S.cast (raised_start _ _ ha).symm (raised_start _ _ hb).symm rfl
  | h+1 => by
    have I := raisePart a b u v ha hb sa sb bal S h
    rw [raised_step a u h sa, raised_step b v h sb]
    have ca : above a h ≤ (raised a u h).length := by
      simp [raised, ← ha, above, List.countP_le_length]
    have cb : above b h ≤ (raised b v h).length := by
      simp [raised, ← hb, above, List.countP_le_length]
    have bounds := bal h
    by_cases e : above b h = above a h
    · rw [e] at cb ⊢
      by_cases z : above a h = 0
      · rw [z]; exact I
      · exact shell_qq_d0 (by omega) ca cb I
    · have e' : above b h = above a h + 1 := by omega
      rw [e'] at cb ⊢
      by_cases z : above a h = 0
      · rw [z] at cb ⊢
        exact shell_01 cb I
      · exact shell_qq1_d0 (by omega) ca cb I

private def quota (k : Nat) := 2*k+1

private theorem reached (xs : List Nat) (h : Nat) (hx : xs.sum ≤ h) :
    raised xs (repOnes xs.length) h = xs.map quota := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons] at hx
    change (1 + 2 * min x h) :: raised xs (repOnes xs.length) h =
      quota x :: xs.map quota
    rw [ih (by omega), show 1 + 2 * min x h = quota x by unfold quota; omega]

private theorem quota_pos (xs : List Nat) : ∀ y ∈ xs.map quota, 1 ≤ y := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  unfold quota; omega

/-- After the two-edge deletion the final quota is 2k instead of 2k+1. -/
private def pinnedPart (t k : Nat) (as b : List Nat)
    (ha : as.length = 2*t) (hb : b.length = 2*t+1)
    (sa : (as ++ [k]).Pairwise (· ≥ ·)) (sb : b.Pairwise (· ≥ ·))
    (bal : ∀ h, above (as ++ [k]) h ≤ above b h ∧ above b h ≤ above (as ++ [k]) h + 1) :
    SRPart (as.map quota ++ [2*k]) (b.map quota) 0 := by
  let h := as.sum + b.sum + k
  have I := raisePart (as ++ [k]) b (repOnes (2*t) ++ [0]) (repOnes (2*t+1))
    (by simp [ha, sr_repOnes_length]) (by simp [hb, sr_repOnes_length]) sa sb bal (pinBase t) h
  refine I.cast ?_ ?_ rfl
  · have he : as.length = (repOnes (2*t)).length := by rw [sr_repOnes_length, ha]
    unfold raised
    rw [List.zipWith_append he]
    have e := reached as h (by dsimp [h]; omega)
    rw [ha] at e
    change raised as (repOnes (2*t)) h ++ [0+2*min k h] = _
    rw [e, show 0+2*min k h = 2*k by dsimp [h]; omega]
  · have e := reached b h (by dsimp [h]; omega)
    rwa [hb] at e

/-- An empty final row contributes no witness. It must be removed before
    representing the other rows by positive branches. -/
private def trimEmpty (a b : List Nat) (S : SRPart (a ++ [0]) b 0) : SRPart a b 0 := by
  have sm : (a ++ [0]).sum = a.sum := by simp
  have old (p : Nat) (hp : p < a.length) : p < (a ++ [0]).length := by simp; omega
  have back (p : Nat) (hp : p < (a ++ [0]).length) (j : Nat)
      (hj : j < (a ++ [0])[p]'hp) : ∃ h : p < a.length, j < a[p]'h := by
    by_cases h : p < a.length
    · exact ⟨h, by rwa [List.getElem_append_left h] at hj⟩
    rw [List.getElem_append_right (by omega)] at hj
    have e : p - a.length = 0 := by simp at hp; omega
    simp [e] at hj
  refine ⟨S.uA, S.uB, ?_, ?_, ?_, ?_⟩
  · intro p hp j hj
    have hh := S.a_bound p (old p hp) j (by rwa [List.getElem_append_left hp])
    rwa [sm] at hh
  · intro r hr j hj
    have hh := S.b_bound r hr j hj
    rwa [sm] at hh
  · intro u hu hu'
    rcases S.u_hit u hu (by rwa [sm]) with ⟨p,hp,j,hj,e⟩ | hb
    · obtain ⟨h,hj'⟩ := back p hp j hj
      exact Or.inl ⟨p,h,j,hj',e⟩
    · exact Or.inr hb
  · intro d hd hd'
    rcases S.d_hit d hd (by rwa [sm]) with ⟨p,hp,j,hj,e⟩ | hb
    · obtain ⟨h,hj'⟩ := back p hp j hj
      rw [sm] at e
      exact Or.inl ⟨p,h,j,hj',e⟩
    · exact Or.inr hb

/-- Half-quotas k represent 2k+1 unit stars. -/
private def unitTree (ks : List Nat) (r : Nat) : RootedH3Tree where
  branchesA := (ks.map quota).map (mkSRBranch 0)
  starsB := []
  starsB_pos := by simp
  centerLeaves := r

private theorem permWitness {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    Nonempty (LPerm xs ys) := by
  induction h with
  | nil => exact ⟨.nil⟩
  | cons x _ ih =>
    obtain ⟨p⟩ := ih
    exact ⟨.cons x p⟩
  | swap x y l => exact ⟨.swap x y l⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨p⟩ := ih₁
    obtain ⟨q⟩ := ih₂
    exact ⟨.trans p q⟩

private theorem unitPerm {xs ys : List Nat} (r : Nat) (p : xs.Perm ys)
    (h : HasGracefulLabeling (unitTree ys r).numEdges (unitTree ys r).toGraph) :
    HasGracefulLabeling (unitTree xs r).numEdges (unitTree xs r).toGraph := by
  obtain ⟨perm⟩ := permWitness ((p.map quota).map (mkSRBranch 0))
  obtain ⟨e, he⟩ := perm.toEquiv
  obtain ⟨iso, _⟩ := RootedH3Tree.isoOfReindexA (unitTree xs r) (unitTree ys r) e he rfl rfl
  have hn : (unitTree xs r).numEdges = (unitTree ys r).numEdges := by
    unfold RootedH3Tree.numEdges
    exact congrArg (fun s => r + 0 + s) (perm.sum_map_eq BranchA.numEdges)
  rw [hn]
  exact iso.preserves_hasGraceful h

private theorem lastRow (xs : List Nat) (hx : 0 < xs.length) :
    ∃ ys k, xs = ys ++ [k] := by
  induction xs with
  | nil => simp at hx
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      obtain ⟨zs, k, e⟩ := ih (by simp)
      exact ⟨x :: zs, k, by rw [List.cons_append, ← e]⟩

private theorem branchEq (a b : BranchA) (hp : a.p = b.p) (hs : a.stars = b.stars) : a = b := by
  cases a; cases b; simp_all

private theorem enlargeUnit (k : Nat) (hk : 0 < k) :
    mkSRBranch 0 (quota k) = EndpointLift.enlarge (mkSRBranch 0 (2*k)) 0 0 := by
  refine branchEq _ _ rfl ?_
  unfold quota
  dsimp [EndpointLift.enlarge, mkSRBranch]
  rw [Nat.max_eq_left (show 1 ≤ 2*k+1 by omega), Nat.max_eq_left (show 1 ≤ 2*k by omega)]
  rfl

/-- A zero last row is a center leaf. In that case use the odd-length core
    and attach the three-edge arm directly. -/
private theorem restorePath (k y : Nat) (as bs : List Nat)
    (hlen : bs.length = as.length)
    (S : SRPart (as.map quota ++ [2*k]) (quota y :: bs.map quota) 0) :
    HasGracefulLabeling (unitTree (k :: ((y::bs) ++ as)) 0).numEdges
      (unitTree (k :: ((y::bs) ++ as)) 0).toGraph := by
  let a := as.map quota
  let b := bs.map quota
  let U := srEvenTree a (quota y) b 0
  have hT : unitTree (k :: ((y::bs) ++ as)) 0 =
      EndpointLift.prepend (mkSRBranch 0 (quota k)) U := by
    simp [unitTree, U, srEvenTree, srEvenTailTree, EndpointLift.prepend, a, b]
  have he : 1 + b.length = a.length + 1 := by simp [a, b, hlen]; omega
  have hy : 1 ≤ quota y := by unfold quota; omega
  rw [hT]
  by_cases hz : k = 0
  · subst k
    have core : SRPart a (quota y :: b) 0 := trimEmpty _ _ S
    obtain ⟨f, hf, _, hc, _, _⟩ := sr_even_shift_graceful a (quota y) b 0
      (quota_pos as) hy (quota_pos bs) (Or.inr he) core
    exact lemma3_alpha_wrap_caterpillar U 0 1 0 (by omega) ⟨f, hf, hc⟩
  · rw [enlargeUnit k (by omega)]
    exact sr_e2_max_arm_lift_even a (2*k) (quota y) b 0 0 0
      (quota_pos as) (by omega) hy (quota_pos bs) he S

private theorem unitGap (ks : List Nat) (q r : Nat) (hlen : ks.length = 2*(q+1)) :
    HasZeroCenteredGraceful (unitTree ks (r+1)).numEdges (unitTree ks (r+1)).toGraph .center := by
  have hl : (ks.take (q+1)).length = q+1 := by simp [hlen]; omega
  have hr : (ks.drop (q+1)).length = q+1 := by simp [hlen]; omega
  obtain ⟨bs, l, hb⟩ := lastRow (ks.take (q+1)) (by omega)
  have eq := List.take_append_drop (q+1) ks
  rw [hb] at eq hl
  cases e : ks.drop (q+1) with
  | nil => rw [e] at hr; simp at hr
  | cons k as =>
    rw [e] at hr eq
    have lens : as.length = bs.length := by simp at hr hl; omega
    have ht : unitTree ks (r+1) =
        addCenterLeaves (oneGapTree (quota k :: as.map quota) (bs.map quota ++ [quota l])) r := by
      rw [← eq]
      simp [unitTree, oneGapTree, srEvenTailTree, addCenterLeaves, Nat.add_comm]
    rw [ht]
    exact oneGap_all_odd k l r as bs lens

private theorem unitList (xs : List Nat) (h : ∀ x ∈ xs, x = 1) : repOnes xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, repOnes, h x List.mem_cons_self, e]

private def halves (T : RootedH3Tree) := T.branchesA.map (fun b => b.stars.length / 2)

private theorem normalizeUnits (T : RootedH3Tree) (hk : T.starsB = [])
    (h : ∀ b ∈ T.branchesA, b.p = 0 ∧ b.stars.length % 2 = 1 ∧ ∀ s ∈ b.stars, s = 1) :
    unitTree (halves T) T.centerLeaves = T := by
  have he : (((halves T).map quota).map (mkSRBranch 0)) = T.branchesA := by
    unfold halves
    generalize T.branchesA = xs at h ⊢
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      have et := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      obtain ⟨hp, ho, hs⟩ := h b List.mem_cons_self
      simp only [List.map_cons, et]
      apply congrArg (· :: bs)
      refine branchEq _ _ hp.symm ?_
      change repOnes (max (quota (b.stars.length / 2)) 1) = b.stars
      rw [show max (quota (b.stars.length / 2)) 1 = b.stars.length by unfold quota; omega]
      exact unitList b.stars hs
  cases T with
  | mk bs stars hst r =>
    change stars = [] at hk
    subst stars
    unfold unitTree
    rw [he]

/-- No ordering, equal-size, or lower-bound assumption other than positivity.
    A single center leaf suffices for all even numbers of odd arms. -/
theorem sr_one_gap_zeroCentered (T : Diam6Tree)
    (hd : T.branchesA.length % 2 = 0) (hr : 1 ≤ T.centerLeaves) (hk : T.starsB = [])
    (h : ∀ b ∈ T.branchesA, b.p = 0 ∧ b.stars.length % 2 = 1 ∧ ∀ s ∈ b.stars, s = 1) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasZeroCenteredGraceful T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph .center := by
  refine ⟨T.hasDiameter6, ?_⟩
  let q := T.branchesA.length / 2 - 1
  have hl : (halves T.toRootedH3Tree).length = 2*(q+1) := by
    have := T.m_ge_two
    simp only [halves, List.length_map, q]
    omega
  have z := unitGap (halves T.toRootedH3Tree) q (T.centerLeaves-1) hl
  rwa [Nat.sub_add_cancel hr, normalizeUnits T.toRootedH3Tree hk h] at z

private theorem splitRows (q : Nat) (ks : List Nat) (hlen : ks.length = 2*q)
    (hs : ks.Pairwise (· ≥ ·)) :
    ∃ a b : List Nat, a.length = q ∧ b.length = q ∧ ks.Perm (b ++ a) ∧
      a.Pairwise (· ≥ ·) ∧ b.Pairwise (· ≥ ·) ∧
      ∀ h, above a h ≤ above b h ∧ above b h ≤ above a h + 1 := by
  have above_cons (z : Nat) (zs : List Nat) (h : Nat) :
      above (z :: zs) h = above zs h + if h < z then 1 else 0 := by
    by_cases hc : h < z <;> simp [above, hc]
  induction q generalizing ks with
  | zero =>
    cases ks with
    | nil =>
      exact ⟨[], [], rfl, rfl, List.Perm.nil, List.Pairwise.nil, List.Pairwise.nil,
        fun _ => ⟨Nat.le_refl _, Nat.le_succ _⟩⟩
    | cons _ _ =>
      rw [List.length_cons] at hlen
      omega
  | succ q ih =>
    cases ks with
    | nil =>
      rw [List.length_nil] at hlen
      omega
    | cons y ks =>
      cases ks with
      | nil =>
        rw [List.length_cons, List.length_nil] at hlen
        omega
      | cons x rest =>
        rw [List.length_cons, List.length_cons] at hlen
        have ⟨hy, hsx⟩ := List.pairwise_cons.mp hs
        have ⟨hx, hsr⟩ := List.pairwise_cons.mp hsx
        have hyx : x ≤ y := hy x (List.mem_cons.mpr (Or.inl rfl))
        have ⟨a, b, ha, hb, hperm, hpa, hpb, hab⟩ := ih rest (by omega) hsr
        have hb_sub : ∀ z ∈ b, z ∈ rest := fun z hz =>
          hperm.mem_iff.mpr (List.mem_append.mpr (Or.inl hz))
        refine ⟨x :: a, y :: b, by rw [List.length_cons, ha], by rw [List.length_cons, hb],
          List.Perm.cons y (List.perm_cons_append_cons x hperm),
          List.pairwise_cons.mpr ⟨fun z hz =>
            hx z (hperm.mem_iff.mpr (List.mem_append.mpr (Or.inr hz))), hpa⟩,
          List.pairwise_cons.mpr ⟨fun z hz => Nat.le_trans (hx z (hb_sub z hz)) hyx, hpb⟩,
          fun h => ?_⟩
        have ⟨hlo, hhi⟩ := hab h
        rw [above_cons, above_cons]
        by_cases h1 : h < x
        · have h2 : h < y := by omega
          simp only [ite_true_sr h1, ite_true_sr h2]
          omega
        · have hb0 : above b h = 0 :=
            (raised_low b [] h (fun z hz => Nat.le_trans (hx z (hb_sub z hz)) (by omega))).1
          rw [ite_false_sr h1]
          split <;> omega

private theorem orderedRows (q : Nat) (ks : List Nat) (hlen : ks.length = 2*q) :
    ∃ a b : List Nat, a.length = q ∧ b.length = q ∧ ks.Perm (b ++ a) ∧
      a.Pairwise (· ≥ ·) ∧ b.Pairwise (· ≥ ·) ∧
      ∀ h, above a h ≤ above b h ∧ above b h ≤ above a h + 1 := by
  let le : Nat → Nat → Bool := fun x y => decide (y ≤ x)
  let sorted := ks.mergeSort le
  have sp : sorted.Perm ks := List.mergeSort_perm ks le
  have hs : sorted.Pairwise (· ≥ ·) := by
    have h := List.pairwise_mergeSort (le := le)
      (by intro x y z; simp [le]; omega)
      (by intro x y; simp [le]; omega) ks
    exact h.imp (by intro x y e; simpa [le] using e)
  obtain ⟨a, b, ha, hb, p, ext⟩ := splitRows q sorted (by rw [sp.length_eq]; omega) hs
  exact ⟨a, b, ha, hb, sp.symm.trans p, ext⟩

private theorem unitNoLeaves (ks : List Nat) (t : Nat) (hl : ks.length = 4*t+2) :
    HasGracefulLabeling (unitTree ks 0).numEdges (unitTree ks 0).toGraph := by
  obtain ⟨a, b, ha, hb, p, sa, sb, bal⟩ := orderedRows (2*t+1) ks (by omega)
  obtain ⟨as, k, rfl⟩ := lastRow a (by omega)
  have hlen : as.length = 2*t := by simp at ha; omega
  have S := pinnedPart t k as b hlen hb sa sb bal
  have reorder : ks.Perm (k :: (b ++ as)) := by
    have pm : (k :: (b ++ as)).Perm ((b ++ as) ++ [k]) :=
      List.perm_cons_append_cons k (l₁ := b ++ as) (l₂ := []) (by simp)
    rw [List.append_assoc] at pm
    exact p.trans pm.symm
  apply unitPerm 0 reorder
  cases b with
  | nil => simp at hb
  | cons y bs =>
    exact restorePath k y as bs (by simp at hb; omega) S

/-- Frontier 3. Every complete tree with 4t+2 deep branches of arbitrary
    positive odd sizes and one leaf per second-level star is graceful.
    The input may carry any number of additional leaves at the center. -/
theorem pure_s1_D4t2_graceful (T : Diam6Tree)
    (hd : T.branchesA.length % 4 = 2) (hk : T.starsB = [])
    (h : ∀ b ∈ T.branchesA, b.p = 0 ∧ b.stars.length % 2 = 1 ∧ ∀ s ∈ b.stars, s = 1) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasGracefulLabeling T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph := by
  refine ⟨T.hasDiameter6, ?_⟩
  by_cases hr : T.centerLeaves = 0
  · let t := T.branchesA.length / 4
    have hl : (halves T.toRootedH3Tree).length = 4*t+2 := by
      simp only [halves, List.length_map, t]
      omega
    have eq := normalizeUnits T.toRootedH3Tree hk h
    rw [hr] at eq
    have g := unitNoLeaves _ t hl
    rwa [eq] at g
  · obtain ⟨f, hf, _⟩ :=
      (sr_one_gap_zeroCentered T (by omega) (by omega) hk h).2
    exact ⟨f, hf⟩

/-- The old 4t seed works with the same raising operation, without deleting a path. -/
private theorem unitFour (ks : List Nat) (t r : Nat) (ht : 1 ≤ t) (hl : ks.length = 4*t) :
    HasGracefulLabeling (unitTree ks r).numEdges (unitTree ks r).toGraph := by
  obtain ⟨a, b, ha, hb, p, sa, sb, bal⟩ := orderedRows (2*t) ks (by omega)
  let H := a.sum + b.sum
  have I := raisePart a b (repOnes (2*t)) (repOnes (2*t))
    (by rwa [sr_repOnes_length]) (by rwa [sr_repOnes_length]) sa sb bal (sr_E0_4t_base_part t ht) H
  have ea := reached a H (by dsimp [H]; omega)
  have eb := reached b H (by dsimp [H]; omega)
  rw [ha] at ea
  rw [hb] at eb
  have S : SRPart (a.map quota) (b.map quota) 0 := I.cast ea eb rfl
  apply unitPerm r p
  cases b with
  | nil => simp at hb; omega
  | cons y bs =>
    rw [List.length_cons] at hb
    have hD : 1 ≤ (bs.map quota).length + (a.map quota).length := by simp; omega
    have eq : unitTree ((y::bs) ++ a) r =
        (srEvenDiam6 (a.map quota) (quota y) (bs.map quota) 0 r hD).toRootedH3Tree := by
      simp [unitTree, srEvenDiam6, addCenterLeaves, srEvenTree, EndpointLift.prepend, srEvenTailTree]
    rw [eq]
    obtain ⟨f, hf, _⟩ := (sr_even_diam6_graceful (a.map quota) (quota y) (bs.map quota) 0 r
      (quota_pos a) (by unfold quota; omega) (quota_pos bs) hD (by left; simp; omega) S).2
    exact ⟨f, hf⟩

/-- All branch counts. Only the complete unit-star and odd arm-size conditions
    remain. The odd-D case is Theorem 2A. -/
theorem pure_s1_odd_arms_graceful (T : Diam6Tree) (hk : T.starsB = [])
    (h : ∀ b ∈ T.branchesA, b.p = 0 ∧ b.stars.length % 2 = 1 ∧ ∀ s ∈ b.stars, s = 1) :
    HasDiameter6 T.toRootedH3Tree.toGraph ∧
    HasGracefulLabeling T.toRootedH3Tree.numEdges T.toRootedH3Tree.toGraph := by
  by_cases hd : T.branchesA.length % 4 = 2
  · exact pure_s1_D4t2_graceful T hd hk h
  refine ⟨T.hasDiameter6, ?_⟩
  have hm := T.m_ge_two
  by_cases he : T.branchesA.length % 2 = 0
  · let t := T.branchesA.length / 4
    have hl : (halves T.toRootedH3Tree).length = 4*t := by
      simp only [halves, List.length_map, t]
      omega
    have g := unitFour _ t T.centerLeaves (by dsimp [t]; omega) hl
    rwa [normalizeUnits T.toRootedH3Tree hk h] at g
  · have noEven : (T.branchesA.filter (fun a => a.stars.length % 2 == 0)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      obtain ⟨mem, e⟩ := List.mem_filter.mp hb
      simp [(h b mem).2.1] at e
    have odd (b : BranchA) (hb : b ∈ T.branchesA) (s : Nat) (hs : s ∈ b.stars) :
        1 ≤ s ∧ s % 2 = 1 := by rw [(h b hb).2.2 s hs]; omega
    obtain ⟨f, hf, _⟩ := theorem2A_odd_s_even_pair T.toRootedH3Tree
      (fun b hb => (h b hb).1) odd (by omega) (by rw [hk]; simp; omega)
      (by rw [hk]; simp; omega) (by rw [noEven]; rfl) (Or.inl hk)
    exact ⟨f, hf⟩

end GracefulDiam6.ShiftReflect
