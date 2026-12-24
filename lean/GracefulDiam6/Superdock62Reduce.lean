import GracefulDiam6.OddDegreeFull
import GracefulDiam6.Superdock62Partition

/-! Reduce full positive profiles with any fixed number of retained empty
ranks to a bounded number of odd rows. Sizes and multiplicities of stars
remain unbounded. -/

namespace GracefulDiam6.SD62.Partition
open List TwoLane TwoLane.OddDegree

variable {T : RootedH3Tree} {D : Diam6Tree} {r z n a : Nat}

/-- Row positivity excludes shallow branches as well as second-level leaves. -/
theorem positive_iff : (∀ x ∈ nonemptyRows T, Positive x) ↔
    T.starsB = [] ∧ ∀ b ∈ T.branchesA, b.p = 0 := by
  constructor
  · intro g
    have nozero (xs) (h : xs ∈ nonemptyRows T) (m : 0 ∈ xs) : False :=
      Nat.lt_irrefl _ (g xs h 0 m)
    constructor
    · apply Classical.byContradiction
      intro h
      obtain ⟨z,m⟩ := exists_mem_of_ne_nil _ h
      exact nozero _ (mem_append_left _ (mem_map_of_mem (f := fun k => replicate k 0) m))
        (mem_replicate.mpr ⟨Nat.ne_of_gt (T.starsB_pos _ m),rfl⟩)
    · intro b m
      apply Classical.byContradiction
      intro h
      exact nozero _ (mem_append_right _ (mem_map_of_mem (f := fun b : BranchA =>
        b.stars ++ replicate b.p 0) m)) (mem_append_right _ (mem_replicate.mpr ⟨h,rfl⟩))
  · rintro ⟨hb,hp⟩ x m
    simp only [nonemptyRows,hb,map_nil,nil_append] at m
    obtain ⟨b,h,rfl⟩ := mem_map.mp m
    simpa only [hp b h,replicate_zero,append_nil] using
      (show Positive b.stars from b.stars_pos)

/-- Restore all unused leaves after solving the profile with z empty ranks. -/
theorem restore_rows (keep : z ≤ D.centerLeaves)
    (s : Solved 0 false ((replicate z [] ++ even D.toRootedH3Tree) ++ odd D.toRootedH3Tree)) :
    Result D := by
  let T := { D.toRootedH3Tree with centerLeaves := z }
  apply TwoLane.restore (tree := T) (count := D.centerLeaves-z)
  · simp only [KCutClosure.addCenterLeaves,T,Nat.add_sub_of_le keep]
  apply Solved.zero
  apply s.reorder
  rw [append_assoc]
  exact profile_perm T

/-- The bounded tail problem. No restriction on positive row sizes. -/
def Last (z a n : Nat) : Prop :=
  ∀ {es os : Rows} {i : Bool}, (∀ x ∈ es, EvenRow x) → (∀ x ∈ os, OddRow x) →
    es.length = a → os.length = n → Allowed i (replicate z [] ++ es) os →
    ∀ k, Solved k i ((replicate z [] ++ es) ++ os)

theorem Last.apply (f : Last z a n) (g : Part D r) (keep : z ≤ r) (eq : a + r = 4)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (step : 3 ≤ n) (par : n%2 = 1) (size : a + n ≤ D.branchesA.length) : Result D := by
  obtain ⟨hc,le,lo⟩ := g
  have pos := (positive_iff (T := D.toRootedH3Tree)).mpr ⟨hb,hp⟩
  have L := Partition.size D.toRootedH3Tree
  simp only [degree,hb,length_nil] at L
  apply restore_rows (z := z) (by omega)
  apply reduce_pairs (n := n) _ step (by omega) (by omega) _ (by simp [Allowed])
  · exact fun x h => ⟨pos _ (mem_filter.mp h).1,odd_length h⟩
  · intro rs j b l
    exact f (fun x h => ⟨pos _ (mem_filter.mp h).1,even_length h⟩) b (by omega) l

/-- Both odd numbers of center leaves share the same strictly decreasing
paired prefix. Each remaining implication only asks for three odd rows. -/
theorem one_of_last (f : Last 1 3 3) (h : Hyp D) (hc : D.centerLeaves = 1)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (size : 6 ≤ D.branchesA.length) : Result D :=
  f.apply (part_iff.mpr ⟨h,hc⟩) (by decide) rfl hb hp (by decide) rfl size

theorem three_of_last (f : Last z 1 3) (keep : z ≤ 3) (h : Hyp D) (hc : D.centerLeaves = 3)
    (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (size : 4 ≤ D.branchesA.length) : Result D :=
  f.apply (part_iff.mpr ⟨h,hc⟩) keep rfl hb hp (by decide) rfl size

end GracefulDiam6.SD62.Partition

