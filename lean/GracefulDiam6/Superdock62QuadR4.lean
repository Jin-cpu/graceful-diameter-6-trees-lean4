import GracefulDiam6.Superdock62QuadCut

/-! Unbounded Four-Quadrant `OpenCut` skeletons, `t = w + 1` shallow-pair pumping,
    and an unbounded-degree (`D = 4*m + 7`) mixed-parity `r = 4` family with
    `4*m + 1` odd pivot branches (`z = 0`) and two `(1, 0, 2)` branches. -/
namespace GracefulDiam6.SD62
open Ranks IntervalCover OpenCut List

namespace QuadR4

/-! ### 1. General `t = w + 1` shallow-odd-pair pumping on `OpenCut.Frame` -/

def pumpParent (F : Frame) (x : Nat) : Nat :=
  if x = F.cut ∨ x = F.edges + 2 then 0
  else
    let p := F.parent (if x < F.cut then x else x - 1)
    if p < F.cut then p else p + 1

private theorem pumpParent_lt (F : Frame) {x : Nat} (hx : x < F.cut) :
    pumpParent F x = if F.parent x < F.cut then F.parent x else F.parent x + 1 := by
  have hcl := F.cut_le
  unfold pumpParent
  rw [ite_eq_right (by omega), ite_eq_left hx]

private theorem pumpParent_ge (F : Frame) {x : Nat} (hx : ¬ x < F.cut) (hxe : x ≤ F.edges) :
    pumpParent F (x + 1) = if F.parent x < F.cut then F.parent x else F.parent x + 1 := by
  have h1 : (if x + 1 < F.cut then x + 1 else x + 1 - 1) = x := by
    rw [ite_eq_right (by omega)]; omega
  unfold pumpParent
  rw [ite_eq_right (by omega), h1]

/-- Lift any `OpenCut.Frame` with `cut = small + 1` by attaching two direct
    center roots at `cut` (low) and `edges + 2` (high), preserving `cut = small + 1`. -/
def pump (F : Frame) (ht : F.cut = F.small + 1) : Frame where
  edges := F.edges + 2
  cut := F.cut + 1
  small := F.small + 1
  parent := pumpParent F
  first := 0
  cut_pos := by omega
  cut_le := by have := F.cut_le; omega
  first_le := by omega
  first_ok := .inl (by omega)
  dist := by
    intro d hd
    have hcl := F.cut_le
    by_cases h0 : d = F.small + 1
    · refine ⟨F.cut, by omega, ?_, ?_⟩
      · unfold pumpParent natDist; repeat' first | omega | split
      · unfold pumpParent; repeat' first | omega | split
    by_cases htop : d = F.edges + 2
    · refine ⟨F.edges + 2, by omega, ?_, ?_⟩
      · unfold pumpParent natDist; repeat' first | omega | split
      · unfold pumpParent; repeat' first | omega | split
    by_cases hlow : d ≤ F.small
    · obtain ⟨x, hx, hdist, hside⟩ := F.dist d (by omega)
      have hsame : x < F.cut ↔ F.parent x < F.cut := hside.mpr hlow
      by_cases hxlt : x < F.cut
      · have hplt : F.parent x < F.cut := hsame.mp hxlt
        refine ⟨x, by omega, ?_, ?_⟩
        · rw [pumpParent_lt F hxlt, ite_eq_left hplt]; exact hdist
        · rw [pumpParent_lt F hxlt, ite_eq_left hplt]; omega
      · have hpge : ¬ F.parent x < F.cut := fun h => hxlt (hsame.mpr h)
        refine ⟨x + 1, by omega, ?_, ?_⟩
        · rw [pumpParent_ge F hxlt hx, ite_eq_right hpge]
          unfold natDist at hdist ⊢; split at hdist <;> split <;> omega
        · rw [pumpParent_ge F hxlt hx, ite_eq_right hpge]; omega
    · obtain ⟨x, hx, hdist, hside⟩ := F.dist (d - 1) (by omega)
      have hcross : ¬ (x < F.cut ↔ F.parent x < F.cut) := fun hs => by
        have := hside.mp hs; omega
      by_cases hxlt : x < F.cut
      · have hpge : ¬ F.parent x < F.cut := fun h => hcross ⟨fun _ => h, fun _ => hxlt⟩
        refine ⟨x, by omega, ?_, ?_⟩
        · rw [pumpParent_lt F hxlt, ite_eq_right hpge]
          unfold natDist at hdist ⊢; split at hdist <;> split <;> omega
        · rw [pumpParent_lt F hxlt, ite_eq_right hpge]; omega
      · have hplt : F.parent x < F.cut := by
          by_cases hp : F.parent x < F.cut
          · exact hp
          · exfalso; exact hcross ⟨fun h => absurd h hxlt, fun h => absurd h hp⟩
        refine ⟨x + 1, by omega, ?_, ?_⟩
        · rw [pumpParent_ge F hxlt hx, ite_eq_left hplt]
          unfold natDist at hdist ⊢; split at hdist <;> split <;> omega
        · rw [pumpParent_ge F hxlt hx, ite_eq_left hplt]; omega

theorem pump_cut_eq (F : Frame) (ht : F.cut = F.small + 1) :
    (pump F ht).cut = (pump F ht).small + 1 := by
  simp [pump, ht]

/-- Iterate `pump` arbitrarily many times on any `cut = small + 1` frame. -/
def pumpN : Nat → (F : Frame) → F.cut = F.small + 1 → Frame
  | 0, F, _ => F
  | m + 1, F, ht => pumpN m (pump F ht) (pump_cut_eq F ht)

/-! ### 2. Closed-form unbounded Stage-1 `OpenCut.Frame` families `stage1U` & `stage1D` -/

def parentU (h v : Nat) : Nat :=
  if v ≤ h then 0
  else if v ≤ 2*h + 1 then 5*h + 3 - v
  else if v ≤ 3*h + 1 then 3*h + 2 - v
  else 0

/-- Alternating `UR...U` active skeleton on `E = 4*h + 2` edges (`cut = 2*h + 2, small = h`). -/
def stage1U (h : Nat) : Frame where
  edges := 4*h + 2
  cut := 2*h + 2
  small := h
  parent := parentU h
  first := h + 1
  cut_pos := by omega
  cut_le := by omega
  first_le := by omega
  first_ok := .inl (by omega)
  dist := by
    intro d hd
    by_cases hlo : d ≤ h
    · refine ⟨d, by omega, ?_, ?_⟩
      · unfold parentU natDist; repeat' first | omega | split
      · unfold parentU; repeat' first | omega | split
    by_cases hhi : 3*h + 2 ≤ d
    · refine ⟨d, by omega, ?_, ?_⟩
      · unfold parentU natDist; repeat' first | omega | split
      · unfold parentU; repeat' first | omega | split
    by_cases hpar : (d - h) % 2 = 1
    · refine ⟨(5*h + 3 - d) / 2, by omega, ?_, ?_⟩
      · unfold parentU natDist; repeat' first | omega | split
      · unfold parentU; repeat' first | omega | split
    · refine ⟨(d + 3*h + 2) / 2, by omega, ?_, ?_⟩
      · unfold parentU natDist; repeat' first | omega | split
      · unfold parentU; repeat' first | omega | split

def parentD (h v : Nat) : Nat :=
  if v ≤ h then 0
  else if v ≤ 2*h then 5*h + 3 - v
  else if v = 2*h + 1 then 3*h + 2
  else if v ≤ 3*h + 1 then 3*h + 2 - v
  else 0

/-- Alternating `UR...D` active skeleton on `E = 4*h + 2` edges (`cut = 2*h + 1, small = h + 1`, `h ≥ 1`). -/
def stage1D (h : Nat) (hh : 1 ≤ h) : Frame where
  edges := 4*h + 2
  cut := 2*h + 1
  small := h + 1
  parent := parentD h
  first := h - 1
  cut_pos := by omega
  cut_le := by omega
  first_le := by omega
  first_ok := .inl (by omega)
  dist := by
    intro d hd
    by_cases hlo : d ≤ h
    · refine ⟨d, by omega, ?_, ?_⟩
      · unfold parentD natDist; repeat' first | omega | split
      · unfold parentD; repeat' first | omega | split
    by_cases hmid : d = h + 1
    · refine ⟨2*h + 1, by omega, ?_, ?_⟩
      · unfold parentD natDist; repeat' first | omega | split
      · unfold parentD; repeat' first | omega | split
    by_cases hhi : 3*h + 2 ≤ d
    · refine ⟨d, by omega, ?_, ?_⟩
      · unfold parentD natDist; repeat' first | omega | split
      · unfold parentD; repeat' first | omega | split
    by_cases hpar : (d - h) % 2 = 1
    · refine ⟨(5*h + 3 - d) / 2, by omega, ?_, ?_⟩
      · unfold parentD natDist; repeat' first | omega | split
      · unfold parentD; repeat' first | omega | split
    · refine ⟨(d + 3*h + 2) / 2, by omega, ?_, ?_⟩
      · unfold parentD natDist; repeat' first | omega | split
      · unfold parentD; repeat' first | omega | split

theorem stage1D_one_pumpable : (stage1D 1 (by omega)).cut = (stage1D 1 (by omega)).small + 1 := by
  decide

/-! ### 3. Unbounded-degree (`D = 4*m + 7`) mixed-parity `r = 4` `QuadCut` family -/

private theorem beq_nat_comm (a b : Nat) : (a == b) = decide (b = a) := by
  by_cases h : b = a
  · subst h; simp
  · have h' : a ≠ b := fun e => h e.symm
    simp [h, h']

private theorem twoUp {n x y a : Nat} {ps : List Nat}
    (walk : Reach n x (y + 2) ps) :
    Reach n x y (replicate (2*a + 2) x ++ ps) := by
  have h := (walk.u.u).low a
  rw [show x :: x :: ps = replicate 2 x ++ ps from rfl, ← append_assoc,
    replicate_append_replicate] at h
  exact h

private theorem twoDown {n x y a : Nat} {ps : List Nat}
    (walk : Reach n x y ps) :
    Reach n x (y + 2) (replicate (2*a + 2) x ++ ps) := by
  have h := (walk.d.d).low a
  rw [show x :: x :: ps = replicate 2 x ++ ps from rfl, ← append_assoc,
    replicate_append_replicate] at h
  exact h

private theorem twoRight {n x y a : Nat} {ps : List Nat}
    (walk : Reach n (x + 2) y ps) :
    Reach n x y (replicate (2*a + 2) (n - y) ++ ps) := by
  have h := (walk.r.r).high a
  rw [show (n - y) :: (n - y) :: ps = replicate 2 (n - y) ++ ps from rfl, ← append_assoc,
    replicate_append_replicate] at h
  exact h

private theorem twoLeft {n x y a : Nat} {ps : List Nat}
    (walk : Reach n x y ps) :
    Reach n (x + 2) y (replicate (2*a + 2) (n - y) ++ ps) := by
  have h := (walk.l.l).high a
  rw [show (n - y) :: (n - y) :: ps = replicate 2 (n - y) ++ ps from rfl, ← append_assoc,
    replicate_append_replicate] at h
  exact h

/-- Forward `(N N E E)^k` inductive block from `(x, y)` to `(x + 2*k, y + 2*k)`. -/
private def climbDemand (n x y : Nat) : Nat → (Nat → Nat) → (Nat → Nat) → List Nat
  | 0, _, _ => []
  | k + 1, fLow, fHigh =>
      replicate (2 * fLow 0 + 2) x ++
      replicate (2 * fHigh 0 + 2) (n - (y + 2)) ++
      climbDemand n (x + 2) (y + 2) k (fun i => fLow (i + 1)) (fun i => fHigh (i + 1))

private theorem climbReach (n x y : Nat) :
    ∀ (k : Nat) (fLow fHigh : Nat → Nat) {ps : List Nat},
      Reach n (x + 2*k) (y + 2*k) ps →
      Reach n x y (climbDemand n x y k fLow fHigh ++ ps)
  | 0, _, _, _, h => by simpa [climbDemand] using h
  | k + 1, fLow, fHigh, ps, h => by
      have h' : Reach n ((x + 2) + 2*k) ((y + 2) + 2*k) ps := by
        have hx : (x + 2) + 2*k = x + 2*(k + 1) := by omega
        have hy : (y + 2) + 2*k = y + 2*(k + 1) := by omega
        rwa [hx, hy]
      have ih := climbReach n (x + 2) (y + 2) k (fun i => fLow (i + 1)) (fun i => fHigh (i + 1)) h'
      have step : Reach n x y (replicate (2 * fLow 0 + 2) x ++
          (replicate (2 * fHigh 0 + 2) (n - (y + 2)) ++
            (climbDemand n (x + 2) (y + 2) k (fun i => fLow (i + 1)) (fun i => fHigh (i + 1)) ++ ps))) :=
        twoUp (twoRight ih)
      simpa [climbDemand, append_assoc] using step

/-- Return `(S S W W)^k` inductive block from `(x + 2*k, y + 2*k)` down to `(x, y)`. -/
private def returnDemand (n x y : Nat) : Nat → (Nat → Nat) → (Nat → Nat) → List Nat
  | 0, _, _ => []
  | k + 1, gLow, gHigh =>
      replicate (2 * gLow k + 2) (x + 2*k + 2) ++
      replicate (2 * gHigh k + 2) (n - (y + 2*k)) ++
      returnDemand n x y k gLow gHigh

private theorem returnReach (n x y : Nat) :
    ∀ (k : Nat) (gLow gHigh : Nat → Nat) {ps : List Nat},
      Reach n x y ps →
      Reach n (x + 2*k) (y + 2*k) (returnDemand n x y k gLow gHigh ++ ps)
  | 0, _, _, _, h => by simpa [returnDemand] using h
  | k + 1, gLow, gHigh, ps, h => by
      have ih := returnReach n x y k gLow gHigh h
      have step : Reach n ((x + 2*k) + 2) ((y + 2*k) + 2)
          (replicate (2 * gLow k + 2) ((x + 2*k) + 2) ++
            (replicate (2 * gHigh k + 2) (n - (y + 2*k)) ++
              (returnDemand n x y k gLow gHigh ++ ps))) :=
        twoDown (twoLeft ih)
      have hx : (x + 2*k) + 2 = x + 2*(k + 1) := by omega
      have hy : (y + 2*k) + 2 = y + 2*(k + 1) := by omega
      rw [hx, hy] at step
      simpa [returnDemand, append_assoc, Nat.mul_add, Nat.add_assoc] using step

/-- Unbounded mixed-parity `r = 4` family with `4*m + 1` odd pivot branches (`z = 0`),
    two `(1, 0, 2)` branches with arbitrary positive odd stars and positive even zero counts,
    and `direct` center leaves (`direct = 4` satisfies `Hyp` with center degree `4*m + 7`). -/
def family (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ : Nat) (direct : Nat := 4) : Diam6Tree where
  branchesA :=
    (List.finRange m).map (fun i => ⟨0, [2 * eLowEven i.val + 2], by simp, by simp⟩) ++
    (List.finRange (m + 1)).map (fun i => ⟨0, [2 * eLowOdd i.val + 2], by simp, by simp⟩) ++
    (List.finRange m).map (fun i => ⟨0, [2 * eHighOdd i.val + 2], by simp, by simp⟩) ++
    (List.finRange m).map (fun i => ⟨0, [2 * eHighEven i.val + 2], by simp, by simp⟩) ++
    [⟨2*z₁ + 2, [2*o₁ + 1], by simp, by simp⟩,
     ⟨2*z₂ + 2, [2*o₂ + 1], by simp, by simp⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := direct
  m_ge_two := by simp; omega

private theorem filter_even_family (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ direct : Nat) :
    ((family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ direct).branchesA.filter
      fun b => b.numL2 % 2 == 0) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro b hb
  simp only [family, mem_append, mem_map, mem_finRange, mem_cons, not_mem_nil, or_false] at hb
  rcases hb with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
  · simp [BranchA.numL2]
  · simp [BranchA.numL2]
  · simp [BranchA.numL2]
  · simp [BranchA.numL2]
  · simp [BranchA.numL2]; omega
  · simp [BranchA.numL2]; omega

theorem family_hyp (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ : Nat) :
    Hyp (family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 4) := by
  constructor
  · simp [degree, family, length_append, length_map, length_finRange]; omega
  · unfold evenRows
    change ((family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 4).branchesA.filter
      fun b => b.numL2 % 2 == 0).length + _ + _ = 4
    rw [filter_even_family]
    simp [family]

/-- Helper: exact Stage-2 walk `(N N E E)^m ++ (N E) ++ (S S W W)^(m+1) ++ (N N)` for `h = 2*m + 1`. -/
private theorem family_walk (m total : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ : Nat) :
    let h := 2*m + 1
    let gHigh : Nat → Nat := fun k => if k = 0 then z₁ else eHighEven (m - k)
    let gLow : Nat → Nat := fun k => eLowOdd k
    Reach total (h + 1) h
      (climbDemand total (h + 1) h m eLowEven eHighOdd ++
        (replicate (2*o₁ + 1) (2*h) ++
          (replicate (2*o₂ + 1) (total - 2*h) ++
            (returnDemand total h (h - 1) (m + 1) gLow gHigh ++
              replicate (2*z₂ + 2) h)))) := by
  intro h gHigh gLow
  have endNN : Reach total h (h - 1) (replicate (2*z₂ + 2) h) := by
    simpa [append_nil] using (twoUp (a := z₂) (Reach.stop (n := total) (x := h) (y := (h - 1) + 2)))
  have ret : Reach total (h + 2*(m + 1)) ((h - 1) + 2*(m + 1))
      (returnDemand total h (h - 1) (m + 1) gLow gHigh ++ replicate (2*z₂ + 2) h) :=
    returnReach total h (h - 1) (m + 1) gLow gHigh endNN
  have ret' : Reach total (2*h + 1) (2*h)
      (returnDemand total h (h - 1) (m + 1) gLow gHigh ++ replicate (2*z₂ + 2) h) := by
    have hx : h + 2*(m + 1) = 2*h + 1 := by omega
    have hy : (h - 1) + 2*(m + 1) = 2*h := by omega
    rwa [hx, hy] at ret
  have midE : Reach total (2*h) (2*h)
      (replicate (2*o₂ + 1) (total - 2*h) ++
        (returnDemand total h (h - 1) (m + 1) gLow gHigh ++ replicate (2*z₂ + 2) h)) :=
    Reach.oddR ret' (by omega)
  have midE' : Reach total (2*h) ((2*h - 1) + 1)
      (replicate (2*o₂ + 1) (total - 2*h) ++
        (returnDemand total h (h - 1) (m + 1) gLow gHigh ++ replicate (2*z₂ + 2) h)) := by
    have hy : (2*h - 1) + 1 = 2*h := by omega
    rwa [hy]
  have midNE : Reach total (2*h) (2*h - 1)
      (replicate (2*o₁ + 1) (2*h) ++
        (replicate (2*o₂ + 1) (total - 2*h) ++
          (returnDemand total h (h - 1) (m + 1) gLow gHigh ++ replicate (2*z₂ + 2) h))) :=
    Reach.oddU midE' (by omega)
  have midNE' : Reach total ((h + 1) + 2*m) (h + 2*m)
      (replicate (2*o₁ + 1) (2*h) ++
        (replicate (2*o₂ + 1) (total - 2*h) ++
          (returnDemand total h (h - 1) (m + 1) gLow gHigh ++ replicate (2*z₂ + 2) h))) := by
    have hx : (h + 1) + 2*m = 2*h := by omega
    have hy : h + 2*m = 2*h - 1 := by omega
    rwa [hx, hy]
  exact climbReach total (h + 1) h m eLowEven eHighOdd midNE'

private theorem roots_eq_aRoots {T : RootedH3Tree} (hb : T.starsB = []) :
    roots T = (List.finRange T.branchesA.length).map H3Vertex.aRoot := by
  unfold roots
  have hlen : T.starsB.length = 0 := by simp [hb]
  have hnil : (List.finRange T.starsB.length).map H3Vertex.bRoot = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [hlen]
  rw [hnil, List.nil_append]

private theorem active_aRoot_singleton {T : RootedH3Tree} (idx : Fin T.branchesA.length)
    (hlen : T.branchesA[idx].stars.length = 1) :
    active (.aRoot idx) = [.aL2Star idx ⟨0, by rw [hlen]; omega⟩] := by
  unfold active
  apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, hlen, List.length_singleton])
  intro i hi1 hi2
  have hi : i = 0 := by simp at hi2; exact hi2
  subst hi
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_singleton]
  rfl

private theorem flatMap_congr_local {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
      simp only [flatMap_cons]
      rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem sum_eq_zero_of_all {xs : List Nat} (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
      simp only [sum_cons]
      rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem family_num_branches (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ : Nat) :
    (family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 0).branchesA.length = 4*m + 3 := by
  simp [family, length_append, length_map, length_finRange]; omega

private theorem family_branch_get (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ : Nat) (k : Nat) (hk : k < 4*m + 3) :
    let F := family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 0
    (F.branchesA[k]'(by rw [family_num_branches]; exact hk)) =
      if k < m then ⟨0, [2 * eLowEven k + 2], by simp, by simp⟩
      else if k < 2*m + 1 then ⟨0, [2 * eLowOdd (k - m) + 2], by simp, by simp⟩
      else if k < 3*m + 1 then ⟨0, [2 * eHighOdd (k - (2*m + 1)) + 2], by simp, by simp⟩
      else if k < 4*m + 1 then ⟨0, [2 * eHighEven (k - (3*m + 1)) + 2], by simp, by simp⟩
      else if k = 4*m + 1 then ⟨2*z₁ + 2, [2*o₁ + 1], by simp, by simp⟩
      else ⟨2*z₂ + 2, [2*o₂ + 1], by simp, by simp⟩ := by
  intro F
  simp only [F, family]
  by_cases h1 : k < m
  · rw [ite_eq_left h1]
    simp only [append_assoc]
    rw [getElem_append_left (by simp [h1]), getElem_map, getElem_finRange]
    simp
  · rw [ite_eq_right h1]
    by_cases h2 : k < 2*m + 1
    · rw [ite_eq_left h2]
      simp only [append_assoc]
      rw [getElem_append_right (by simp; omega), getElem_append_left (by simp; omega),
        getElem_map, getElem_finRange]
      simp
    · rw [ite_eq_right h2]
      by_cases h3 : k < 3*m + 1
      · rw [ite_eq_left h3]
        simp only [append_assoc]
        rw [getElem_append_right (by simp; omega), getElem_append_right (by simp; omega),
          getElem_append_left (by simp; omega), getElem_map, getElem_finRange]
        have heq : k - m - (m + 1) = k - (2*m + 1) := by omega
        simp [heq]
      · rw [ite_eq_right h3]
        by_cases h4 : k < 4*m + 1
        · rw [ite_eq_left h4]
          simp only [append_assoc]
          rw [getElem_append_right (by simp; omega), getElem_append_right (by simp; omega),
            getElem_append_right (by simp; omega), getElem_append_left (by simp; omega),
            getElem_map, getElem_finRange]
          have heq : k - m - (m + 1) - m = k - (3*m + 1) := by omega
          simp [heq]
        · rw [ite_eq_right h4]
          by_cases h5 : k = 4*m + 1
          · rw [ite_eq_left h5]
            simp only [append_assoc]
            rw [getElem_append_right (by simp; omega), getElem_append_right (by simp; omega),
              getElem_append_right (by simp; omega), getElem_append_right (by simp; omega)]
            have heq : k - m - (m + 1) - m - m = 0 := by omega
            simp [heq]
          · rw [ite_eq_right h5]
            simp only [append_assoc]
            rw [getElem_append_right (by simp; omega), getElem_append_right (by simp; omega),
              getElem_append_right (by simp; omega), getElem_append_right (by simp; omega)]
            have heq : k - m - (m + 1) - m - m = 1 := by omega
            simp [heq]

private def rootRank (m k : Nat) : Nat :=
  if k < m then 4*(2*m + 1) + 2 - 2*k
  else if k < 2*m + 1 then 4*(2*m + 1) + 1 - 2*(k - m)
  else if k < 3*m + 1 then 2*(k - (2*m + 1)) + 2
  else if k < 4*m + 1 then 2*(m - 1 - (k - (3*m + 1))) + 1
  else if k = 4*m + 1 then 3*(2*m + 1) + 3
  else 2*m + 1

private def slotRank (m k : Nat) : Nat :=
  if k < m then (2*m + 1) + 1 + 2*k
  else if k < 2*m + 1 then (2*m + 1) + 2 + 2*(k - m)
  else if k < 3*m + 1 then 3*(2*m + 1) - 2*(k - (2*m + 1))
  else if k < 4*m + 1 then 2*(2*m + 1) + 4 + 2*(k - (3*m + 1))
  else if k = 4*m + 1 then 2*(2*m + 1)
  else 2*(2*m + 1) + 2

private theorem slot_parent_eq (m k : Nat) (hk : k < 4*m + 3) :
    parentU (2*m + 1) (slotRank m k) = rootRank m k := by
  unfold parentU slotRank rootRank
  repeat' first | omega | split

private theorem root_parent_eq (m k : Nat) (hk : k < 4*m + 3) :
    parentU (2*m + 1) (rootRank m k) = 0 := by
  unfold parentU rootRank
  repeat' first | omega | split

private theorem finRange_succ_last (n : Nat) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [⟨n, by omega⟩] := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  by_cases hlt : i < n
  · rw [getElem_append_left (by simp [hlt]), getElem_map, getElem_finRange, getElem_finRange]
    rfl
  · have heq : i = n := by simp at hi1; omega
    subst heq
    rw [getElem_append_right (by simp)]
    simp

private theorem count_climbDemand (n x y : Nat) :
    ∀ (k : Nat) (fLow fHigh : Nat → Nat) (v : Nat),
      count v (climbDemand n x y k fLow fHigh) =
        ((List.finRange k).map fun i =>
          (if v = x + 2*i.val then 2 * fLow i.val + 2 else 0) +
          (if v = n - (y + 2 + 2*i.val) then 2 * fHigh i.val + 2 else 0)).sum
  | 0, _, _, _ => by simp [climbDemand]
  | k + 1, fLow, fHigh, v => by
      simp only [climbDemand, count_append, count_replicate, List.finRange_succ,
        List.map_cons, List.sum_cons, List.map_map]
      rw [count_climbDemand n (x + 2) (y + 2) k (fun i => fLow (i + 1)) (fun i => fHigh (i + 1)) v]
      have hcongr :
          ((List.finRange k).map fun i =>
            (if v = x + 2 + 2*i.val then 2 * fLow (i.val + 1) + 2 else 0) +
            (if v = n - (y + 2 + 2 + 2*i.val) then 2 * fHigh (i.val + 1) + 2 else 0)) =
          ((List.finRange k).map fun i =>
            (if v = x + 2*(i.val + 1) then 2 * fLow (i.val + 1) + 2 else 0) +
            (if v = n - (y + 2 + 2*(i.val + 1)) then 2 * fHigh (i.val + 1) + 2 else 0)) := by
        apply List.map_congr_left
        intro i _
        have ha : x + 2 + 2*i.val = x + 2*(i.val + 1) := by omega
        have hb : y + 2 + 2 + 2*i.val = y + 2 + 2*(i.val + 1) := by omega
        rw [ha, hb]
      rw [hcongr]
      have h0 : x + 2 * 0 = x := by omega
      have h1 : y + 2 + 2 * 0 = y + 2 := by omega
      simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, h0, h1]
      rw [beq_nat_comm x v, beq_nat_comm (n - (y + 2)) v]
      by_cases hx : v = x <;> by_cases hy : v = n - (y + 2) <;> simp [hx, hy] <;> omega

private theorem count_returnDemand (n x y : Nat) :
    ∀ (k : Nat) (gLow gHigh : Nat → Nat) (v : Nat),
      count v (returnDemand n x y k gLow gHigh) =
        ((List.finRange k).map fun i =>
          (if v = x + 2*i.val + 2 then 2 * gLow i.val + 2 else 0) +
          (if v = n - (y + 2*i.val) then 2 * gHigh i.val + 2 else 0)).sum
  | 0, _, _, _ => by simp [returnDemand]
  | k + 1, gLow, gHigh, v => by
      simp only [returnDemand, count_append, count_replicate]
      rw [count_returnDemand n x y k gLow gHigh v, finRange_succ_last k,
        map_append, sum_append, map_map, List.map_singleton, List.sum_singleton]
      simp only [Function.comp_def, Fin.val_castSucc]
      rw [beq_nat_comm (x + 2*k + 2) v, beq_nat_comm (n - (y + 2*k)) v]
      by_cases hx : v = x + 2*k + 2 <;> by_cases hy : v = n - (y + 2*k) <;> simp [hx, hy] <;> omega

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem count_flatMap_replicate {α : Type} (xs : List α) (lenF valF : α → Nat) (v : Nat) :
    count v (xs.flatMap fun x => replicate (lenF x) (valF x)) =
      (xs.map fun x => if v = valF x then lenF x else 0).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
      simp only [flatMap_cons, count_append, count_replicate, map_cons, sum_cons, ih]
      rw [beq_nat_comm (valF a) v]
      simp only [decide_eq_true_eq]

private theorem sum_finRange_split (a b : Nat) (g : Nat → Nat) :
    ((List.finRange (a + b)).map (fun i => g i.val)).sum =
      ((List.finRange a).map (fun i => g i.val)).sum +
      ((List.finRange b).map (fun i => g (a + i.val))).sum := by
  induction b with
  | zero => simp
  | succ b ih =>
      have h1 : a + (b + 1) = (a + b) + 1 := by omega
      have hstep : ∀ n : Nat, ∀ q : Nat → Nat,
          ((List.finRange (n + 1)).map (fun i => q i.val)).sum =
            ((List.finRange n).map (fun i => q i.val)).sum + q n := by
        intro n q
        rw [finRange_succ_last n, map_append, sum_append, map_map, List.map_singleton, List.sum_singleton]
        rfl
      rw [h1, hstep (a + b) g, ih, hstep b (fun j => g (a + j))]
      omega

private theorem sum_finRange_cast {n1 n2 : Nat} (heq : n1 = n2) (f : Nat → Nat) :
    ((List.finRange n1).map (fun i => f i.val)).sum =
      ((List.finRange n2).map (fun i => f i.val)).sum := by
  subst heq; rfl

theorem familyZero (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ : Nat) :
    Zero (family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 0).toRootedH3Tree := by
  let h := 2*m + 1
  let F := stage1U h
  let base := (family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 0).toRootedH3Tree
  let gap := base.numEdges - F.edges
  let rs := roots base
  let slots := rs.flatMap active
  have hlenA : base.branchesA.length = 4*m + 3 :=
    family_num_branches m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂
  have hstarLen (idx : Fin base.branchesA.length) :
      base.branchesA[idx].stars.length = 1 := by
    have hget := family_branch_get m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ idx.val
      (by omega)
    change (base.branchesA[idx.val]'idx.isLt).stars.length = 1
    rw [hget]
    repeat' first | simp | split
  have hrsLen : rs.length = 4*m + 3 := by
    simp [rs, roots_eq_aRoots (show base.starsB = [] from rfl), hlenA]
  have hslotsEq : slots = (List.finRange base.branchesA.length).map
      (fun idx => H3Vertex.aL2Star idx ⟨0, by rw [hstarLen idx]; omega⟩) := by
    simp only [slots, rs, roots_eq_aRoots (show base.starsB = [] from rfl), flatMap_map]
    have hcongr : (List.finRange base.branchesA.length).flatMap (fun idx => active (.aRoot idx)) =
        (List.finRange base.branchesA.length).flatMap
          (fun idx => [H3Vertex.aL2Star idx ⟨0, by rw [hstarLen idx]; omega⟩]) := by
      apply flatMap_congr_local
      intro idx _
      exact active_aRoot_singleton idx (hstarLen idx)
    rw [hcongr]
    induction List.finRange base.branchesA.length with
    | nil => rfl
    | cons a t ih => simp [flatMap_cons, ih]
  have hslotsLen : slots.length = 4*m + 3 := by
    rw [hslotsEq, length_map, length_finRange, hlenA]
  have hFsize : F.edges = rs.length + slots.length := by
    rw [hrsLen, hslotsLen]; simp [F, stage1U, h]; omega
  have hbound : 4*h + 2 ≤ base.numEdges := by
    have full : (rs ++ slots ++ (rs.flatMap terminal ++ slots.flatMap third)).Perm base.nonRootVertices := by
      rw [← reassemble (show base.centerLeaves = 0 from rfl)]
      simpa only [append_assoc] using (group rs)
    have htot := full.length_eq
    rw [base.nonRootVertices_length, length_append, length_append] at htot
    change F.edges ≤ base.numEdges
    omega
  let lab : V base → Nat
    | .aRoot idx => widen F gap (rootRank m idx.val)
    | .aL2Star idx _ => widen F gap (slotRank m idx.val)
    | _ => 0
  refine QuadCut.realize F rs slots lab rfl (.refl _) (.refl _) hFsize
    (by simp [F, stage1U]; omega) (by simp [F, stage1U]; omega) rfl ?_ ?_
  · intro final zero same rank hrank
    change rank ≤ 4*h + 2 at hrank
    have hroot (k : Nat) (hk : k < 4*m + 3) :
        At final (widen F gap (F.parent (rootRank m k))) (widen F gap (rootRank m k)) := by
      let idx : Fin base.branchesA.length := ⟨k, by omega⟩
      have hmem : H3Vertex.aRoot idx ∈ rs ++ slots := by
        rw [mem_append]; left
        simp [rs, roots_eq_aRoots (show base.starsB = [] from rfl)]
      refine ⟨.aRoot idx, same _ hmem, ?_⟩
      change final .center = _
      rw [zero, show F.parent (rootRank m k) = 0 from root_parent_eq m k hk]
      simp [widen, F, stage1U]
    have hslot (k : Nat) (hk : k < 4*m + 3) :
        At final (widen F gap (F.parent (slotRank m k))) (widen F gap (slotRank m k)) := by
      let idx : Fin base.branchesA.length := ⟨k, by omega⟩
      let st : V base := .aL2Star idx ⟨0, by rw [hstarLen idx]; omega⟩
      have hmemS : st ∈ rs ++ slots := by
        rw [mem_append]; right
        rw [hslotsEq]
        exact mem_map.mpr ⟨idx, mem_finRange _, rfl⟩
      have hmemR : H3Vertex.aRoot idx ∈ rs ++ slots := by
        rw [mem_append]; left
        simp [rs, roots_eq_aRoots (show base.starsB = [] from rfl)]
      refine ⟨st, same _ hmemS, ?_⟩
      change final (.aRoot idx) = _
      rw [same _ hmemR]
      simp only [lab, F, stage1U]
      rw [slot_parent_eq m k hk]
    by_cases hr0 : rank = 0
    · subst hr0
      refine ⟨.center, ?_, ?_⟩
      · simp [zero, widen, F, stage1U]
      · change final .center = _
        simp [zero, widen, F, stage1U, parentU]
    by_cases hrLowR : rank ≤ h
    · by_cases hrh : rank = h
      · have hrr : rootRank m (4*m + 2) = rank := by
          unfold rootRank; repeat' first | omega | split
        rw [← hrr]; exact hroot (4*m + 2) (by omega)
      · by_cases hpar : rank % 2 = 0
        · let k := (2*m + 1) + (rank / 2 - 1)
          have hrr : rootRank m k = rank := by
            unfold rootRank; repeat' first | omega | split
          rw [← hrr]; exact hroot k (by omega)
        · let k := (3*m + 1) + (m - 1 - rank / 2)
          have hrr : rootRank m k = rank := by
            unfold rootRank; repeat' first | omega | split
          rw [← hrr]; exact hroot k (by omega)
    by_cases hrLowS : rank ≤ 2*h + 1
    · by_cases hr2h : rank = 2*h
      · have hsr : slotRank m (4*m + 1) = rank := by
          unfold slotRank; repeat' first | omega | split
        rw [← hsr]; exact hslot (4*m + 1) (by omega)
      · by_cases hpar : rank % 2 = 0
        · let k := (rank - (h + 1)) / 2
          have hsr : slotRank m k = rank := by
            unfold slotRank; repeat' first | omega | split
          rw [← hsr]; exact hslot k (by omega)
        · let k := m + (rank - (h + 2)) / 2
          have hsr : slotRank m k = rank := by
            unfold slotRank; repeat' first | omega | split
          rw [← hsr]; exact hslot k (by omega)
    by_cases hrHighS : rank ≤ 3*h + 1
    · by_cases hr2h2 : rank = 2*h + 2
      · have hsr : slotRank m (4*m + 2) = rank := by
          unfold slotRank; repeat' first | omega | split
        rw [← hsr]; exact hslot (4*m + 2) (by omega)
      · by_cases hpar : rank % 2 = 1
        · let k := (2*m + 1) + (3*h - rank) / 2
          have hsr : slotRank m k = rank := by
            unfold slotRank; repeat' first | omega | split
          rw [← hsr]; exact hslot k (by omega)
        · let k := (3*m + 1) + (rank - (2*h + 4)) / 2
          have hsr : slotRank m k = rank := by
            unfold slotRank; repeat' first | omega | split
          rw [← hsr]; exact hslot k (by omega)
    · by_cases hr3h3 : rank = 3*h + 3
      · have hrr : rootRank m (4*m + 1) = rank := by
          unfold rootRank; repeat' first | omega | split
        rw [← hrr]; exact hroot (4*m + 1) (by omega)
      · by_cases hpar : rank % 2 = 0
        · let k := (4*h + 2 - rank) / 2
          have hrr : rootRank m k = rank := by
            unfold rootRank; repeat' first | omega | split
          rw [← hrr]; exact hroot k (by omega)
        · let k := m + (4*h + 1 - rank) / 2
          have hrr : rootRank m k = rank := by
            unfold rootRank; repeat' first | omega | split
          rw [← hrr]; exact hroot k (by omega)
  · have hwalk := family_walk m base.numEdges eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂
    have hcx : F.cut - (F.small + 1) = h + 1 := by simp [F, stage1U]; omega
    have hcy : F.edges - (F.cut + F.small) = h := by simp [F, stage1U]; omega
    rw [hcx, hcy]
    apply hwalk.reorder
    apply perm_iff_count.mpr
    intro v
    simp only [count_append, count_replicate, count_climbDemand, count_returnDemand]
    rw [QuadCut.demand, QuadCut.demand, count_flatMap_replicate, count_flatMap_replicate]
    rw [show rs = (List.finRange base.branchesA.length).map H3Vertex.aRoot from
      roots_eq_aRoots (show base.starsB = [] from rfl)]
    rw [hslotsEq, map_map, map_map]
    have hfinEq (f : Nat → Nat) :
        ((List.finRange base.branchesA.length).map (fun idx => f idx.val)).sum =
        ((List.finRange m).map (fun i => f i.val)).sum +
        ((List.finRange (m + 1)).map (fun i => f (m + i.val))).sum +
        ((List.finRange m).map (fun i => f (2*m + 1 + i.val))).sum +
        ((List.finRange m).map (fun i => f (3*m + 1 + i.val))).sum +
        f (4*m + 1) + f (4*m + 2) := by
      rw [sum_finRange_cast hlenA f]
      have h4 : 4*m + 3 = ((((m + (m + 1)) + m) + m) + 1) + 1 := by omega
      rw [sum_finRange_cast h4 f]
      rw [sum_finRange_split ((((m + (m + 1)) + m) + m) + 1) 1 f]
      rw [sum_finRange_split (((m + (m + 1)) + m) + m) 1 f]
      rw [sum_finRange_split ((m + (m + 1)) + m) m f]
      rw [sum_finRange_split (m + (m + 1)) m f]
      rw [sum_finRange_split m (m + 1) f]
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Fin.val_zero]
      have h0 : ((List.finRange m).map (fun i => f (m + (m + 1) + i.val))).sum =
          ((List.finRange m).map (fun i => f (2*m + 1 + i.val))).sum := by
        congr 1; apply List.map_congr_left; intro i _; congr 1; omega
      have h1 : ((List.finRange m).map (fun i => f (m + (m + 1) + m + i.val))).sum =
          ((List.finRange m).map (fun i => f (3*m + 1 + i.val))).sum := by
        congr 1; apply List.map_congr_left; intro i _; congr 1; omega
      rw [h0, h1]
      have h41 : m + (m + 1) + m + m = 4*m + 1 := by omega
      have h42 : 4*m + 1 + 1 = 4*m + 2 := by omega
      rw [h41, h42]
    let fTerm (k : Nat) : Nat :=
      if k < 4*m + 1 then 0
      else if k = 4*m + 1 then (if v = widen F gap (3*h + 3) then 2*z₁ + 2 else 0)
      else (if v = widen F gap h then 2*z₂ + 2 else 0)
    let fThird (k : Nat) : Nat :=
      if k < m then (if v = widen F gap (h + 1 + 2*k) then 2 * eLowEven k + 2 else 0)
      else if k < 2*m + 1 then (if v = widen F gap (h + 2 + 2*(k - m)) then 2 * eLowOdd (k - m) + 2 else 0)
      else if k < 3*m + 1 then (if v = widen F gap (3*h - 2*(k - (2*m + 1))) then 2 * eHighOdd (k - (2*m + 1)) + 2 else 0)
      else if k < 4*m + 1 then (if v = widen F gap (2*h + 4 + 2*(k - (3*m + 1))) then 2 * eHighEven (k - (3*m + 1)) + 2 else 0)
      else if k = 4*m + 1 then (if v = widen F gap (2*h) then 2*o₁ + 1 else 0)
      else (if v = widen F gap (2*h + 2) then 2*o₂ + 1 else 0)
    have hTermCongr :
        ((List.finRange base.branchesA.length).map
          ((fun x => if v = lab x then (terminal x).length else 0) ∘ H3Vertex.aRoot)) =
        ((List.finRange base.branchesA.length).map fun idx => fTerm idx.val) := by
      apply List.map_congr_left
      intro idx _
      have hget : (base.branchesA[idx.val]'idx.isLt) =
          if idx.val < m then ⟨0, [2 * eLowEven idx.val + 2], by simp, by simp⟩
          else if idx.val < 2*m + 1 then ⟨0, [2 * eLowOdd (idx.val - m) + 2], by simp, by simp⟩
          else if idx.val < 3*m + 1 then ⟨0, [2 * eHighOdd (idx.val - (2*m + 1)) + 2], by simp, by simp⟩
          else if idx.val < 4*m + 1 then ⟨0, [2 * eHighEven (idx.val - (3*m + 1)) + 2], by simp, by simp⟩
          else if idx.val = 4*m + 1 then ⟨2*z₁ + 2, [2*o₁ + 1], by simp, by simp⟩
          else ⟨2*z₂ + 2, [2*o₂ + 1], by simp, by simp⟩ :=
        family_branch_get m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ idx.val (by omega)
      have hlenT : (terminal (.aRoot idx)).length = (base.branchesA[idx.val]'idx.isLt).p := by
        simp [terminal, length_map, length_finRange]
      have hval : (if v = lab (.aRoot idx) then (terminal (.aRoot idx)).length else 0) =
          if v = widen F gap (rootRank m idx.val) then (base.branchesA[idx.val]'idx.isLt).p else 0 := by
        rw [hlenT]
      simp only [Function.comp_apply, hval, fTerm]
      by_cases h1 : idx.val < m
      · rw [ite_eq_left h1] at hget
        simp [hget, show idx.val < 4*m + 1 by omega]
      · rw [ite_eq_right h1] at hget
        by_cases h2 : idx.val < 2*m + 1
        · rw [ite_eq_left h2] at hget
          simp [hget, show idx.val < 4*m + 1 by omega]
        · rw [ite_eq_right h2] at hget
          by_cases h3 : idx.val < 3*m + 1
          · rw [ite_eq_left h3] at hget
            simp [hget, show idx.val < 4*m + 1 by omega]
          · rw [ite_eq_right h3] at hget
            by_cases h4 : idx.val < 4*m + 1
            · rw [ite_eq_left h4] at hget
              simp [hget, h4]
            · rw [ite_eq_right h4] at hget
              by_cases h5 : idx.val = 4*m + 1
              · rw [ite_eq_left h5] at hget
                have hr : rootRank m idx.val = 3*h + 3 := by
                  unfold rootRank
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_left h5]
                rw [hget]
                simp only [hr, h4, ite_false]
                rw [ite_eq_left h5]
              · rw [ite_eq_right h5] at hget
                have hr : rootRank m idx.val = h := by
                  unfold rootRank
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right h5]
                rw [hget]
                simp only [hr, h4, h5, ite_false]
    have hThirdCongr :
        ((List.finRange base.branchesA.length).map
          ((fun x => if v = lab x then (third x).length else 0) ∘
            fun idx => H3Vertex.aL2Star idx ⟨0, by rw [hstarLen idx]; omega⟩)) =
        ((List.finRange base.branchesA.length).map fun idx => fThird idx.val) := by
      apply List.map_congr_left
      intro idx _
      have hget : (base.branchesA[idx.val]'idx.isLt) =
          if idx.val < m then ⟨0, [2 * eLowEven idx.val + 2], by simp, by simp⟩
          else if idx.val < 2*m + 1 then ⟨0, [2 * eLowOdd (idx.val - m) + 2], by simp, by simp⟩
          else if idx.val < 3*m + 1 then ⟨0, [2 * eHighOdd (idx.val - (2*m + 1)) + 2], by simp, by simp⟩
          else if idx.val < 4*m + 1 then ⟨0, [2 * eHighEven (idx.val - (3*m + 1)) + 2], by simp, by simp⟩
          else if idx.val = 4*m + 1 then ⟨2*z₁ + 2, [2*o₁ + 1], by simp, by simp⟩
          else ⟨2*z₂ + 2, [2*o₂ + 1], by simp, by simp⟩ :=
        family_branch_get m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ idx.val (by omega)
      have hlenTh : (third (.aL2Star idx ⟨0, by rw [hstarLen idx]; omega⟩)).length =
          ((base.branchesA[idx.val]'idx.isLt).stars[0]'(by change 0 < base.branchesA[idx].stars.length; rw [hstarLen idx]; omega)) := by
        simp [third, length_map, length_finRange]
      have hval : (if v = lab (.aL2Star idx ⟨0, by rw [hstarLen idx]; omega⟩) then
            (third (.aL2Star idx ⟨0, by rw [hstarLen idx]; omega⟩)).length else 0) =
          if v = widen F gap (slotRank m idx.val) then
            ((base.branchesA[idx.val]'idx.isLt).stars[0]'(by change 0 < base.branchesA[idx].stars.length; rw [hstarLen idx]; omega))
          else 0 := by
        rw [hlenTh]
      simp only [Function.comp_apply, hval, fThird]
      by_cases h1 : idx.val < m
      · rw [ite_eq_left h1] at hget
        have hs : slotRank m idx.val = h + 1 + 2*idx.val := by unfold slotRank; rw [ite_eq_left h1]
        simp only [hs, hget, h1, ite_true, List.getElem_cons_zero]
      · rw [ite_eq_right h1] at hget
        by_cases h2 : idx.val < 2*m + 1
        · rw [ite_eq_left h2] at hget
          have hs : slotRank m idx.val = h + 2 + 2*(idx.val - m) := by
            unfold slotRank; rw [ite_eq_right h1, ite_eq_left h2]
          simp only [hs, hget, h1, h2, ite_true, ite_false, List.getElem_cons_zero]
        · rw [ite_eq_right h2] at hget
          by_cases h3 : idx.val < 3*m + 1
          · rw [ite_eq_left h3] at hget
            have hs : slotRank m idx.val = 3*h - 2*(idx.val - (2*m + 1)) := by
              unfold slotRank; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            simp only [hs, hget, h1, h2, h3, ite_true, ite_false, List.getElem_cons_zero]
          · rw [ite_eq_right h3] at hget
            by_cases h4 : idx.val < 4*m + 1
            · rw [ite_eq_left h4] at hget
              have hs : slotRank m idx.val = 2*h + 4 + 2*(idx.val - (3*m + 1)) := by
                unfold slotRank; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
              simp only [hs, hget, h1, h2, h3, h4, ite_true, ite_false, List.getElem_cons_zero]
            · rw [ite_eq_right h4] at hget
              by_cases h5 : idx.val = 4*m + 1
              · rw [ite_eq_left h5] at hget
                have hs : slotRank m idx.val = 2*h := by
                  unfold slotRank
                  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
                simp only [hs, hget, h1, h2, h3, h4, ite_false, List.getElem_cons_zero]
                rw [ite_eq_left h5]
              · rw [ite_eq_right h5] at hget
                have hs : slotRank m idx.val = 2*h + 2 := by
                  unfold slotRank
                  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
                simp only [hs, hget, h1, h2, h3, h4, h5, ite_false, List.getElem_cons_zero]
    rw [hTermCongr, hThirdCongr, hfinEq fTerm, hfinEq fThird]
    have hZ1 : ((List.finRange m).map (fun i => fTerm i.val)).sum = 0 := by
      apply sum_eq_zero_of_all; intro x hx; obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      simp [fTerm, show i.val < 4*m + 1 by omega]
    have hZ2 : ((List.finRange (m + 1)).map (fun i => fTerm (m + i.val))).sum = 0 := by
      apply sum_eq_zero_of_all; intro x hx; obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      simp [fTerm, show m + i.val < 4*m + 1 by omega]
    have hZ3 : ((List.finRange m).map (fun i => fTerm (2*m + 1 + i.val))).sum = 0 := by
      apply sum_eq_zero_of_all; intro x hx; obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      simp [fTerm, show 2*m + 1 + i.val < 4*m + 1 by omega]
    have hZ4 : ((List.finRange m).map (fun i => fTerm (3*m + 1 + i.val))).sum = 0 := by
      apply sum_eq_zero_of_all; intro x hx; obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      simp [fTerm, show 3*m + 1 + i.val < 4*m + 1 by omega]
    rw [hZ1, hZ2, hZ3, hZ4]
    rw [sum_map_add, sum_map_add]
    have hWidenHigh : ∀ r : Nat, 2*h + 2 ≤ r → r ≤ 4*h + 2 →
        widen F gap r = base.numEdges - (4*h + 2 - r) := by
      intro r hr1 hr2
      unfold widen
      have hFc : F.cut = 2*h + 2 := rfl
      have hFe : F.edges = 4*h + 2 := rfl
      rw [ite_eq_right (by omega)]
      dsimp only [gap]
      omega
    have hWidenLow : ∀ r : Nat, r < 2*h + 2 → widen F gap r = r := by
      intro r hr
      unfold widen
      have hFc : F.cut = 2*h + 2 := rfl
      rw [ite_eq_left (by omega)]
    have hretHigh :
        ((List.finRange (m + 1)).map fun i =>
          if v = base.numEdges - ((h - 1) + 2*i.val) then
            2 * (if i.val = 0 then z₁ else eHighEven (m - i.val)) + 2 else 0).sum =
        ((List.finRange m).map fun i =>
          if v = widen F gap (2*h + 4 + 2*i.val) then 2 * eHighEven i.val + 2 else 0).sum +
        (if v = widen F gap (3*h + 3) then 2*z₁ + 2 else 0) := by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      have hwid0 : base.numEdges - (h - 1) = widen F gap (3*h + 3) := by
        have hh : h = 2*m + 1 := rfl
        rw [hWidenHigh (3*h + 3) (by omega) (by omega)]
        congr 1; omega
      have htail : ((List.finRange m).map ((fun i : Fin (m + 1) =>
          if v = base.numEdges - ((h - 1) + 2*i.val) then
            2 * (if i.val = 0 then z₁ else eHighEven (m - i.val)) + 2 else 0) ∘ Fin.succ)).sum =
          ((List.finRange m).map fun i =>
            if v = widen F gap (2*h + 4 + 2*i.val) then 2 * eHighEven i.val + 2 else 0).sum := by
        have hdrop : ((List.finRange m).map ((fun i : Fin (m + 1) =>
            if v = base.numEdges - ((h - 1) + 2*i.val) then
              2 * (if i.val = 0 then z₁ else eHighEven (m - i.val)) + 2 else 0) ∘ Fin.succ)) =
            ((List.finRange m).map fun i : Fin m =>
              if v = base.numEdges - ((h - 1) + 2*(i.val + 1)) then 2 * eHighEven (m - 1 - i.val) + 2 else 0) := by
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply, Fin.val_succ]
          have hsub : m - (i.val + 1) = m - 1 - i.val := by omega
          simp [hsub]
        have hrev : ((List.finRange m).map (fun i : Fin m =>
            if v = base.numEdges - ((h - 1) + 2*(i.val + 1)) then 2 * eHighEven (m - 1 - i.val) + 2 else 0)) =
            ((List.finRange m).map (fun i : Fin m =>
              if v = widen F gap (2*h + 4 + 2*i.val) then 2 * eHighEven i.val + 2 else 0)).reverse := by
          apply List.ext_getElem (by simp)
          intro k hk1 hk2
          have hkm : k < m := by simpa using hk1
          rw [getElem_reverse, getElem_map, getElem_map, getElem_finRange, getElem_finRange]
          simp only [length_map, length_finRange, Fin.val_cast]
          have hwid : base.numEdges - ((h - 1) + 2*(k + 1)) = widen F gap (2*h + 4 + 2*(m - 1 - k)) := by
            have hh : h = 2*m + 1 := rfl
            rw [hWidenHigh (2*h + 4 + 2*(m - 1 - k)) (by omega) (by omega)]
            congr 1; omega
          rw [hwid]
        rw [hdrop, hrev, List.sum_reverse]
      simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, ite_true, hwid0]
      rw [htail]
      omega
    rw [hretHigh]
    have hS1 : ((List.finRange m).map fun i => if v = h + 1 + 2*i.val then 2 * eLowEven i.val + 2 else 0) =
        ((List.finRange m).map fun i => fThird i.val) := by
      apply List.map_congr_left; intro i _
      dsimp only [fThird]
      rw [ite_eq_left (show i.val < m by omega), hWidenLow (h + 1 + 2*i.val) (by omega)]
    have hS2 : ((List.finRange (m + 1)).map fun i => if v = h + 2*i.val + 2 then 2 * eLowOdd i.val + 2 else 0) =
        ((List.finRange (m + 1)).map fun i => fThird (m + i.val)) := by
      apply List.map_congr_left; intro i _
      dsimp only [fThird]
      rw [ite_eq_right (show ¬ m + i.val < m by omega),
        ite_eq_left (show m + i.val < 2*m + 1 by omega),
        Nat.add_sub_cancel_left, hWidenLow (h + 2 + 2*i.val) (by omega)]
      have heq : h + 2*i.val + 2 = h + 2 + 2*i.val := by omega
      rw [heq]
    have hS3 : ((List.finRange m).map fun i => if v = base.numEdges - (h + 2 + 2*i.val) then 2 * eHighOdd i.val + 2 else 0) =
        ((List.finRange m).map fun i => fThird (2*m + 1 + i.val)) := by
      apply List.map_congr_left; intro i _
      dsimp only [fThird]
      rw [ite_eq_right (show ¬ 2*m + 1 + i.val < m by omega),
        ite_eq_right (show ¬ 2*m + 1 + i.val < 2*m + 1 by omega),
        ite_eq_left (show 2*m + 1 + i.val < 3*m + 1 by omega),
        Nat.add_sub_cancel_left, hWidenHigh (3*h - 2*i.val) (by omega) (by omega)]
      have heq : 4*h + 2 - (3*h - 2*i.val) = h + 2 + 2*i.val := by omega
      rw [heq]
    have hS4 : ((List.finRange m).map fun i => if v = widen F gap (2*h + 4 + 2*i.val) then 2 * eHighEven i.val + 2 else 0) =
        ((List.finRange m).map fun i => fThird (3*m + 1 + i.val)) := by
      apply List.map_congr_left; intro i _
      dsimp only [fThird]
      rw [ite_eq_right (show ¬ 3*m + 1 + i.val < m by omega),
        ite_eq_right (show ¬ 3*m + 1 + i.val < 2*m + 1 by omega),
        ite_eq_right (show ¬ 3*m + 1 + i.val < 3*m + 1 by omega),
        ite_eq_left (show 3*m + 1 + i.val < 4*m + 1 by omega),
        Nat.add_sub_cancel_left]
    rw [hS1, hS2, hS3, hS4]
    have hW2h : widen F gap (2*h) = 2*h := hWidenLow (2*h) (by omega)
    have hW2h2 : widen F gap (2*h + 2) = base.numEdges - 2*h := by
      rw [hWidenHigh (2*h + 2) (by omega) (by omega)]
      congr 1; omega
    have hWh : widen F gap h = h := hWidenLow h (by omega)
    have hFT1 : fTerm (4*m + 1) = (if v = widen F gap (3*h + 3) then 2*z₁ + 2 else 0) := by
      dsimp only [fTerm]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    have hFT2 : fTerm (4*m + 2) = (if v = h then 2*z₂ + 2 else 0) := by
      dsimp only [fTerm]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hWh]
    have hFTh1 : fThird (4*m + 1) = (if v = 2*h then 2*o₁ + 1 else 0) := by
      dsimp only [fThird]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl, hW2h]
    have hFTh2 : fThird (4*m + 2) = (if v = base.numEdges - 2*h then 2*o₂ + 1 else 0) := by
      dsimp only [fThird]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), hW2h2]
    rw [hFT1, hFT2, hFTh1, hFTh2,
      beq_nat_comm (2*h) v, beq_nat_comm (base.numEdges - 2*h) v, beq_nat_comm h v]
    simp only [decide_eq_true_eq]
    omega

/-- Unconditional unbounded-degree (`D = 4*m + 7`) mixed-parity `r = 4` theorem via `QuadCut.realize`,
    closing `4*m + 1` odd pivot branches (`z = 0`, arbitrary positive even stars) plus two `(1, 0, 2)`
    branches (arbitrary positive odd stars and positive even zero counts) and four direct center leaves. -/
theorem unbounded_family (m : Nat) (eLowEven eLowOdd eHighOdd eHighEven : Nat → Nat)
    (o₁ o₂ z₁ z₂ : Nat) :
    Hyp (family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 4) ∧
    Result (family m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂ 4) := by
  refine ⟨family_hyp m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂,
    Diam6Tree.hasDiameter6 _, ?_⟩
  exact add_leaves _ 4 (familyZero m eLowEven eLowOdd eHighOdd eHighEven o₁ o₂ z₁ z₂)

end QuadR4
end GracefulDiam6.SD62
