import GracefulDiam6.Superdock62PhaseRows

/-! An even number of odd stars and no positive even star can be
    placed in a closed excursion, after any compatible pivot schedule. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}

/-- Includes a shallow row when the odd-star count vanishes. -/
def FoldOdd (x : V T) : Prop :=
  (oddChildren x).length % 2 = 0 ∧ evenChildren x = [] ∧ (leafChildren x).length % 2 = 1

namespace CrossRow

private theorem ownerOdd (x : V T) (y : V T) (h : y ∈ oddChildren x) :
    y.parent = x := children_parent x y (List.mem_filter.mp h).1

private theorem ownerLeaf (x : V T) (y : V T) (h : y ∈ leafChildren x) :
    y.parent = x := children_parent x y (List.mem_filter.mp (List.mem_filter.mp h).1).1

/-- Use all but one visit going out and one visit per row coming back.
    Shallow rows are placed after all active rows. -/
theorem excursion (xs : List (V T)) (h : ∀ x ∈ xs, FoldOdd x) :
    ∃ fs ys : List (V T), fs.Perm xs ∧ ys.Perm (fs.flatMap oddChildren) ∧
      (∀ r k, Span r k fs → Run r k k (ys.map H3Vertex.parent)) := by
  let w := fun x : V T => (oddChildren x).length
  let pos := fun x : V T => decide (0 < w x)
  let left := xs.filter pos
  let right := xs.filter fun x => !pos x
  have good : ∀ x ∈ left, 0 < w x ∧ w x % 2 = 0 := by
    intro x hx
    obtain ⟨m, e⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true e, (h x m).1⟩
  have empty : right.flatMap oddChildren = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp hy
    have zero : ¬0 < w x := by simpa [pos] using (List.mem_filter.mp hx).2
    exact zero (List.length_pos_of_mem he)
  let word := pay left (fun x => w x - 1) ++ left.reverse
  have perm : word.Perm (((left ++ right).flatMap oddChildren).map H3Vertex.parent) := by
    rw [List.flatMap_append, empty, List.append_nil, parents ownerOdd]
    have p := pay_add left (fun x => w x-1) (fun _ => 1)
    rw [pay_one, pay_congr (w := fun x => w x - 1 + 1) (v := w)
      (by intro x hx; have := good x hx; omega)] at p
    exact ((List.reverse_perm left).append_left _).trans p
  obtain ⟨ys, py, eq⟩ := route perm
  refine ⟨left ++ right, ys, List.filter_append_perm pos xs, py, ?_⟩
  intro r k sr
  have s := (span_append.mp sr).1
  rw [eq]
  exact (sweep s (w := fun x => w x-1) (by intro x hx; have := good x hx; omega)).join
    (backtrack s)

private theorem folded_tail (fs ys : List (V T)) (h : ∀ x ∈ fs, FoldOdd x)
    (perm : ys.Perm (fs.flatMap oddChildren)) :
    ∀ off n k, 0 < k → Phase n k off (ys.map fun x => (third x).length) := by
  apply odd_suffix
  · rw [List.length_map, perm.length_eq]
    clear perm
    induction fs with
    | nil => rfl
    | cons x xs ih =>
      have hd := (h x (by simp)).1
      have rest := ih (fun y hy => h y (by simp [hy]))
      rw [List.flatMap_cons, List.length_append]
      omega
  · intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hy)
    exact (partition_children x).2.1 y hx

/-- The actual order inside the closed excursion may depend on the
    corner at the end of the pivot rows. -/
def Excursion (fs : List (V T)) (finish : V T → List (V T)) (off : Bool) : Prop :=
  ∃ ys : List (V T), (ys ++ fs.flatMap finish).Perm (fs.flatMap children) ∧
    (∀ r k, Span r k fs → Run r k k (ys.map H3Vertex.parent)) ∧
    (∀ n k, 0 < k → Phase n k off (ys.map fun x => (third x).length))

theorem zero_reordered (early late : List (CrossRow T)) (fs : List (V T)) (hc : T.centerLeaves = 0)
    (pr : ((early ++ late).map root ++ fs).Perm (roots T))
    (odd_rows : (roots T).length % 2 = 1)
    (he : ∀ b ∈ early, b.extra.length = 0) (hl : ∀ b ∈ late, 0 < b.extra.length)
    (ready : Ready (early ++ late)) (finish : V T → List (V T))
    (own : ∀ x, ∀ y ∈ finish x, y.parent = x)
    (leaves : ∀ x ∈ fs, ∀ y ∈ finish x, (third y).length = 0)
    (oddz : ∀ x ∈ fs, (finish x).length % 2 = 1)
    (tail : ∀ off, ∃ gs, List.Perm gs fs ∧ Excursion gs finish off) : Zero T := by
  let bs := early ++ late
  obtain ⟨vs, perm, parents, out, next⟩ := arrange_open bs ready
  obtain ⟨gs, pg, ys, last, walk, pay⟩ := tail out
  have chain := next _ pay
  replace pr := (pg.append_left (bs.map root)).trans pr
  replace oddz := fun x hx => oddz x (pg.mem_iff.mp hx)
  replace leaves := fun x hx => leaves x (pg.mem_iff.mp hx)
  refine MixedRow.zero_scheduled root extra extra_zero ?_ early late [] gs finish
    ?_ (fun b hb => ⟨hl b hb, b.extra_even⟩) ?_ hc (by simp) (by simp)
    oddz ?_ own pr odd_rows
  · intro b x hx
    exact children_parent b.root x (b.layout.mem_iff.mp (List.mem_append.mpr (.inr hx)))
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hy
    have := List.length_pos_of_mem hm
    have := he b hb
    omega
  · refine ⟨vs ++ ys, ?_, ?_, ?_⟩
    · have middle : (vs ++ bs.flatMap extra).Perm ((bs.map root).flatMap children) := by
        apply (perm.append_right _).trans
        apply (distribute slots extra bs).trans
        suffices ∀ rows : List (CrossRow T), (rows.flatMap (fun b => b.slots ++ b.extra)).Perm
            ((rows.map root).flatMap children) from this bs
        intro rows
        induction rows with
        | nil => exact .nil
        | cons b rows ih => exact b.layout.append ih
      rw [List.flatMap_append]
      have move := (List.perm_append_comm_assoc ys (bs.flatMap extra)
        (gs.flatMap finish)).append_left vs
      simpa only [bs, List.flatMap_append, List.append_assoc] using
        move.trans (by simpa only [List.append_assoc] using middle.append last)
    · intro r k sp
      obtain ⟨s, t⟩ := span_append.mp sp
      rw [List.length_map] at t
      rw [List.map_append, parents]
      exact (MixedRow.slot_sweep root slots odd bs s).join (walk r _ t)
    · intro n k hk
      rw [List.map_append]
      exact chain n k hk
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    exact leaves x hx y hy

theorem zero_tail (early late : List (CrossRow T)) (fs : List (V T)) (hc : T.centerLeaves = 0)
    (pr : ((early ++ late).map root ++ fs).Perm (roots T))
    (odd_rows : (roots T).length % 2 = 1)
    (he : ∀ b ∈ early, b.extra.length = 0) (hl : ∀ b ∈ late, 0 < b.extra.length)
    (ready : Ready (early ++ late)) (finish : V T → List (V T))
    (own : ∀ x, ∀ y ∈ finish x, y.parent = x)
    (leaves : ∀ x ∈ fs, ∀ y ∈ finish x, (third y).length = 0)
    (oddz : ∀ x ∈ fs, (finish x).length % 2 = 1)
    (tail : ∀ off, Excursion fs finish off) : Zero T := by
  exact zero_reordered early late fs hc pr odd_rows he hl ready finish own leaves oddz
    (fun off => ⟨fs, .refl _, tail off⟩)

theorem zero (early late : List (CrossRow T)) (folded : List (V T)) (hc : T.centerLeaves = 0)
    (pr : ((early ++ late).map root ++ folded).Perm (roots T))
    (odd_rows : (roots T).length % 2 = 1)
    (he : ∀ b ∈ early, b.extra.length = 0) (hl : ∀ b ∈ late, 0 < b.extra.length)
    (hf : ∀ x ∈ folded, FoldOdd x) (ready : Ready (early ++ late)) : Zero T := by
  obtain ⟨fs, ys, pf, py, walk⟩ := excursion folded hf
  have ok : ∀ x ∈ fs, FoldOdd x := fun x hx => hf x (pf.mem_iff.mp hx)
  let bs := early ++ late
  have rp : (bs.map root ++ fs).Perm (roots T) := (pf.append_left _).trans pr
  refine zero_tail early late fs hc rp odd_rows he hl ready leafChildren ownerLeaf
    (fun x _ => (partition_children x).2.2.2) (fun x hx => (ok x hx).2.2) ?_
  intro off
  refine ⟨ys, ?_, walk, folded_tail fs ys ok py off⟩
  apply (py.append_right _).trans
  apply (distribute oddChildren leafChildren fs).trans
  suffices ∀ xs : List (V T), (∀ x ∈ xs, FoldOdd x) →
      (xs.flatMap (fun x => oddChildren x ++ leafChildren x)).Perm
        (xs.flatMap children) from this fs ok
  intro xs
  induction xs with
  | nil => exact fun _ => .nil
  | cons x xs ih =>
    intro hx
    have p := (partition_children x).1
    rw [(hx x (by simp)).2.1, List.append_nil] at p
    exact p.append (ih (fun y hy => hx y (by simp [hy])))

end CrossRow
end GracefulDiam6.SD62
