import GracefulDiam6.Superdock62TwoLane

/-! Split the literal hypothesis by the number of empty rows. A shallow
row consists of zeros, and is never an empty row. -/

namespace GracefulDiam6.SD62
open List TwoLane
namespace Partition

def nonemptyRows (T : RootedH3Tree) : Rows :=
  T.starsB.map (fun z => replicate z 0) ++
  T.branchesA.map (fun a => a.stars ++ replicate a.p 0)

def even (T : RootedH3Tree) := (nonemptyRows T).filter fun r => r.length % 2 == 0
def odd (T : RootedH3Tree) := (nonemptyRows T).filter fun r => !(r.length % 2 == 0)

/-- This is an exact description of one of five disjoint cases. -/
def Part (T : Diam6Tree) (r : Nat) : Prop :=
  T.centerLeaves = r ∧ (even T.toRootedH3Tree).length + r = 4 ∧
    (odd T.toRootedH3Tree).length % 2 = 1

variable {T : RootedH3Tree} {D : Diam6Tree} {r : Nat}

theorem split (T : RootedH3Tree) : (even T ++ odd T).Perm (nonemptyRows T) :=
  filter_append_perm _ _

theorem profile_perm (T : RootedH3Tree) :
    (replicate T.centerLeaves [] ++ (even T ++ odd T)).Perm (profile T) :=
  (split T).append_left _

theorem positive_length (h : x ∈ nonemptyRows T) : 0 < x.length := by
  rcases mem_append.mp h with m|m
  · obtain ⟨z,mem,rfl⟩ := mem_map.mp m
    rw [length_replicate]
    exact T.starsB_pos _ mem
  · obtain ⟨b,_,rfl⟩ := mem_map.mp m
    have len := length_pos_iff.mpr b.stars_ne
    rw [length_append]
    omega

theorem even_length (h : x ∈ even T) : 0 < x.length ∧ x.length%2 = 0 := by
  obtain ⟨m,p⟩ := mem_filter.mp h
  exact ⟨positive_length m,beq_iff_eq.mp p⟩

theorem odd_length (h : x ∈ odd T) : x.length%2 = 1 := by
  have p := (mem_filter.mp h).2
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at p
  omega

theorem size (T : RootedH3Tree) :
    (even T).length + (odd T).length + T.centerLeaves = degree T := by
  have h := (split T).length_eq
  simp only [length_append,nonemptyRows,length_map] at h
  unfold degree
  omega

theorem count_even (T : RootedH3Tree) :
    (even T).length + T.centerLeaves = evenRows T := by
  simp only [even,nonemptyRows,filter_append,filter_map,length_append,length_map,
    Function.comp_def,length_replicate,evenRows,BranchA.numL2]
  simp only [Nat.add_comm _ (BranchA.p _)]
  omega

theorem part_iff : Part D r ↔ Hyp D ∧ D.centerLeaves = r := by
  have h := size D.toRootedH3Tree
  have e := count_even D.toRootedH3Tree
  unfold Part Hyp
  omega

theorem Part.bounds (g : Part D r) :
    r ≤ 4 ∧ (even D.toRootedH3Tree).length = 4-r ∧
    (nonemptyRows D.toRootedH3Tree).length%2 = (1+r)%2 := by
  have h := (split D.toRootedH3Tree).length_eq
  rw [length_append] at h
  obtain ⟨_,_,_⟩ := g
  omega

def Goal (r : Nat) := ∀ T : Diam6Tree, Part T r → Result T

theorem target_iff :
    (∀ T : Diam6Tree, Hyp T → Result T) ↔
      Goal 0 ∧ Goal 1 ∧ Goal 2 ∧ Goal 3 ∧ Goal 4 := by
  constructor
  · intro solve
    have all (k) : Goal k := fun T h => solve _ (part_iff.mp h).1
    exact ⟨all _,all _,all _,all _,all _⟩
  · rintro ⟨a,b,c,d,e⟩ X h
    have f := part_iff.mpr (show Hyp X ∧ X.centerLeaves = X.centerLeaves from ⟨h,rfl⟩)
    have u := f.bounds.1
    have cases : X.centerLeaves = 0 ∨ X.centerLeaves = 1 ∨ X.centerLeaves = 2 ∨
        X.centerLeaves = 3 ∨ X.centerLeaves = 4 := by omega
    rcases cases with l|l|l|l|l
    · exact a X (part_iff.mpr ⟨h,l⟩)
    · exact b X (part_iff.mpr ⟨h,l⟩)
    · exact c X (part_iff.mpr ⟨h,l⟩)
    · exact d X (part_iff.mpr ⟨h,l⟩)
    · exact e X (part_iff.mpr ⟨h,l⟩)

end Partition
end GracefulDiam6.SD62

