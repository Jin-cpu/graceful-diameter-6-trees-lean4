import GracefulDiam6.Superdock62OddGap

/-! A pinned third-level leaf for two deep branches, including the exceptional
    (1,8) shape in the K = 11 audit. No upper bound on the wide branch. -/
namespace GracefulDiam6.SD62
open IntervalCover OpenCut

structure TwoDeep where
  s : Nat
  pos : 0 < s
  q : Nat
  qOdd : q % 2 = 1
  wide : List Nat
  len : wide.length = 2*s
  allOdd : ∀ v ∈ wide, v % 2 = 1

namespace TwoDeep

def tree (p : TwoDeep) (r : Nat := 3) : Diam6Tree where
  branchesA := [
    ⟨0, [p.q+1], by simp, by simp⟩,
    ⟨0, p.wide, by
      have := p.pos
      intro e
      have h := p.len
      rw [e, List.length_nil] at h
      omega, by intro v hv; have := p.allOdd v hv; omega⟩]
  starsB := []
  starsB_pos := by simp
  centerLeaves := r
  m_ge_two := by simp

theorem satisfies (p : TwoDeep) : Hyp (p.tree 3) := by
  simp [Hyp, degree, evenRows, tree, BranchA.numL2, p.len]

private def par (s x : Nat) : Nat :=
  if x = 2 then 2*s+6 else if x = 2*s+4 then 2
  else if 3 ≤ x ∧ x ≤ 2*s+2 then 1 else 0

private def frame (s : Nat) (hs : 0 < s) : Frame where
  edges := 2*s+6
  cut := s+2
  small := s
  parent := par s
  first := 2*s+2
  cut_pos := by omega
  cut_le := by omega
  first_le := by omega
  first_ok := Or.inr (by omega)
  dist := by
    intro d hd
    by_cases e : 2 ≤ d ∧ d ≤ 2*s+1
    · refine ⟨d+1, by omega, ?_⟩
      have eq : par s (d+1) = 1 := by
        unfold par
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [eq]; unfold natDist; split <;> omega
    by_cases k : d = 2*s+2
    · refine ⟨2*s+4, by omega, ?_⟩
      have eq : par s (2*s+4) = 2 := by simp [par]
      rw [eq]; unfold natDist; split <;> omega
    by_cases j : d = 2*s+4
    · refine ⟨2, by omega, ?_⟩
      simp only [par, ite_true]; unfold natDist; split <;> omega
    refine ⟨d, hd, ?_⟩
    have eq : par s d = 0 := by
      unfold par
      rw [ite_eq_right (by omega), ite_eq_right j, ite_eq_right (by omega)]
    rw [eq]; unfold natDist; split <;> omega

variable (p : TwoDeep)

private abbrev base := (p.tree 2).toRootedH3Tree
private def gap := p.q + p.wide.sum
private def demand := costs p.s (p.q :: p.wide)
private def liftV := widen (frame p.s p.pos) p.gap

private def lab : H3Vertex p.base → Nat
  | .center => 0
  | .l1Leaf k => p.liftV (if k.val = 0 then 2*p.s+3 else 2*p.s+5)
  | .aRoot i => p.liftV (if i.val = 0 then 2*p.s+6 else 1)
  | .aL2Star i j => p.liftV (if i.val = 0 then 2 else j.val+3)
  | .aL3Leaf i j k =>
      if i.val = 0 then
        if k.val = 0 then p.liftV (2*p.s+4)
        else payment p.s p.gap p.demand (turn p.s 0) (k.val-1)
      else payment p.s p.gap p.demand (turn p.s (j.val+1)) k.val
  | _ => 0

private theorem size : p.base.numEdges = (frame p.s p.pos).edges+p.gap := by
  simp [base, RootedH3Tree.numEdges, BranchA.numEdges, BranchA.numL2, BranchA.numL3,
    tree, p.len, gap, frame]
  omega

private theorem liftZero : p.liftV 0 = 0 := by simp [liftV, widen, frame]

private theorem realized : Realized (frame p.s p.pos) p.gap p.lab := by
  intro x hx
  change x ≤ 2*p.s+6 at hx
  change At p.lab (p.liftV (par p.s x)) (p.liftV x)
  have hs := p.pos
  by_cases e : x = 2
  · subst x
    exact ⟨.aL2Star ⟨0, by simp [base, tree]⟩ ⟨0, by simp [base, tree]⟩, rfl, rfl⟩
  by_cases k : x = 2*p.s+4
  · subst x
    have eq : par p.s (2*p.s+4) = 2 := by simp [par]
    rw [eq]
    exact ⟨.aL3Leaf ⟨0, by simp [base, tree]⟩ ⟨0, by simp [base, tree]⟩
      ⟨0, by simp [base, tree]⟩, rfl, rfl⟩
  by_cases j : 3 ≤ x ∧ x ≤ 2*p.s+2
  · have eq : par p.s x = 1 := by simp [par, e, k, j]
    rw [eq]
    refine ⟨.aL2Star ⟨1, by simp [base, tree]⟩ ⟨x-3, by simp [base,tree,p.len]; omega⟩, ?_, rfl⟩
    change p.liftV (x-3+3) = p.liftV x
    rw [Nat.sub_add_cancel j.1]
  have eq : par p.s x = 0 := by simp [par, e, k, j]
  rw [eq, p.liftZero]
  have casesx : x = 0 ∨ x = 1 ∨ x = 2*p.s+3 ∨ x = 2*p.s+5 ∨ x = 2*p.s+6 := by omega
  rcases casesx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.center, p.liftZero.symm, rfl⟩
  · exact ⟨.aRoot ⟨1, by simp [base, tree]⟩, rfl, rfl⟩
  · exact ⟨.l1Leaf ⟨0, by simp [base, tree]⟩, rfl, rfl⟩
  · exact ⟨.l1Leaf ⟨1, by simp [base, tree]⟩, rfl, rfl⟩
  · exact ⟨.aRoot ⟨0, by simp [base, tree]⟩, rfl, rfl⟩

private theorem host_label (i : Nat) (h : i < 2*p.s+1) :
    host p.s p.gap i = p.liftV (slot p.s i+2) := by
  unfold host liftV widen slot
  change (if i % 2 = 0 then 2*p.s+2-i/2+p.gap else i/2+2) =
    (if (if i % 2 = 0 then 2*p.s-i/2 else i/2)+2 < p.s+2 then
      (if i % 2 = 0 then 2*p.s-i/2 else i/2)+2
     else (if i % 2 = 0 then 2*p.s-i/2 else i/2)+2+p.gap)
  split <;> split <;> omega

private theorem demand_odd (i : Nat) (h : i < 2*p.s+1) :
    p.demand i % 2 = 1 := by
  have lt : slot p.s i < (p.q :: p.wide).length := by
    rw [List.length_cons, p.len]
    exact slot_lt h
  unfold demand costs
  rw [List.getElem?_eq_getElem lt, Option.getD_some]
  have hm := List.getElem_mem lt
  rcases List.mem_cons.mp hm with he | hm
  · rw [he]; exact p.qOdd
  · exact p.allOdd _ hm

private theorem paid (i : Nat) (h : i < 2*p.s+1) (k : Nat) (hk : k < p.demand i) :
    At p.lab (host p.s p.gap i) (payment p.s p.gap p.demand i k) := by
  rw [p.host_label i h]
  have inv := turn_slot h
  have bound := slot_lt h
  unfold demand costs at hk
  cases he : slot p.s i with
  | zero =>
    rw [he] at inv
    simp [he] at hk
    rw [← inv]
    exact ⟨.aL3Leaf ⟨0, by simp [base, tree]⟩ ⟨0, by simp [base, tree]⟩
      ⟨k+1, by simp [base, tree]; omega⟩, rfl, rfl⟩
  | succ j =>
    rw [he] at inv bound
    have hj : j < p.wide.length := by rw [p.len]; omega
    simp [he, List.getElem?_eq_getElem hj] at hk
    rw [← inv]
    refine ⟨.aL3Leaf ⟨1, by simp [base, tree]⟩ ⟨j, by simp [base, tree, hj]⟩
      ⟨k, ?_⟩, rfl, rfl⟩
    exact hk

private theorem base_zero : Zero p.base := by
  apply close_cut (frame p.s p.pos) p.gap (f := p.lab) rfl p.size p.realized
  have len : (p.q :: p.wide).length = 2*p.s+1 := by rw [List.length_cons, p.len]
  have total : spent p.demand (2*p.s+1) = p.gap := by
    unfold demand gap
    rw [spent_costs len, List.sum_cons]
  have goal := odd_gap total p.demand_odd p.paid
  change Covers p.lab (p.liftV (2*p.s+2)) (p.s+2) (p.s+2+p.gap-1)
  have hh : p.liftV (2*p.s+2) = 2*p.s+2+p.gap := by
    unfold liftV widen
    change (if 2*p.s+2 < p.s+2 then _ else _) = _
    rw [ite_eq_right (by omega)]
  rw [hh, show p.s+2+p.gap-1 = p.s+1+p.gap by omega]
  exact goal

theorem zeroCentered (extra : Nat) : Result (p.tree (2+extra)) := by
  exact ⟨(p.tree (2+extra)).hasDiameter6, add_leaves p.base extra p.base_zero⟩

theorem superdock : Hyp (p.tree 3) ∧ Result (p.tree 3) :=
  ⟨p.satisfies, p.zeroCentered 1⟩

end TwoDeep

end GracefulDiam6.SD62
