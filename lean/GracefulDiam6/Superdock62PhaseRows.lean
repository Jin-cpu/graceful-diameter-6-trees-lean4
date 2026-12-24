import GracefulDiam6.Superdock62MixedRows
import GracefulDiam6.Superdock62Cross

/-! Rows with an odd number of odd stars. Reserve one odd star in each
    row and pair these stars across successive row boundaries. -/
namespace GracefulDiam6.SD62
open Ranks

variable {T : RootedH3Tree}

/-- No mod-four restriction. The last equality makes the row length odd. -/
def PhaseCounts (x : V T) : Prop :=
  (oddChildren x).length % 2 = 1 ∧
    (evenChildren x).length % 2 = (leafChildren x).length % 2

structure PhaseRow (T : RootedH3Tree) where
  root : V T
  slots : List (V T)
  extra : List (V T)
  layout : (slots ++ extra).Perm (children root)
  odd : slots.length % 2 = 1
  pivot : ∃ o us, (o :: us).Perm slots ∧ (third o).length % 2 = 1 ∧
    Flexible (fun x => (third x).length) us
  extra_even : extra.length % 2 = 0
  extra_zero : ∀ x ∈ extra, (third x).length = 0

namespace PhaseRow

/-- Choose a partner for the designated positive even star. If the
    remaining even stars are odd in number take one of them, otherwise
    take a terminal leaf. Every unused leaf goes into the closed return. -/
theorem partner (es zs : List (V T))
    (len : (es.length+1) % 2 = zs.length % 2)
    (he : ∀ y ∈ es, 0 < (third y).length ∧ (third y).length % 2 = 0)
    (hz : ∀ y ∈ zs, (third y).length = 0) :
    ∃ us u vs, (us ++ u :: vs).Perm (es ++ zs) ∧
      us.length % 2 = 0 ∧ (∀ y ∈ us, 0 < (third y).length ∧ (third y).length % 2 = 0) ∧
      (third u).length % 2 = 0 ∧ vs.length % 2 = 0 ∧ (vs.length = 0 ↔ zs.length < 2) ∧
      (∀ y ∈ vs, (third y).length = 0) := by
  by_cases even : es.length % 2 = 0
  · cases zs with
    | nil => simp only [List.length_nil] at len; omega
    | cons z zs =>
      simp only [List.length_cons] at len
      exact ⟨es, z, zs, .refl _, even, he, by rw [hz z (by simp)],
        by omega, by simp only [List.length_cons]; omega, fun y hy => hz y (by simp [hy])⟩
  · cases es with
    | nil => simp at even
    | cons u us =>
      simp only [List.length_cons] at len even
      exact ⟨us, u, zs, List.perm_middle, by omega, fun y hy => he y (by simp [hy]),
        (he u (by simp)).2, by omega, by omega, hz⟩

theorem exists_with_extra (x : V T) (h : PhaseCounts x) :
    ∃ b : PhaseRow T, b.root = x ∧ (b.extra.length = 0 ↔ (leafChildren x).length < 2) := by
  obtain ⟨partition, ho, he, hz⟩ := partition_children x
  obtain ⟨lo, lz⟩ := h
  generalize oddChildren x = odds at *
  generalize evenChildren x = evens at *
  cases odds with
  | nil => simp at lo
  | cons o os =>
    simp only [List.length_cons] at lo
    have po : Flexible (fun y => (third y).length) os := by
      apply Flexible.pairs os (c := 1) (by omega)
      intro y hy
      have := ho y (by simp [hy])
      exact ⟨by omega, this⟩
    cases evens with
    | nil =>
      exact ⟨{
        root := x
        slots := o :: os
        extra := leafChildren x
        layout := by simpa only [List.append_nil] using partition
        odd := by simpa only [List.length_cons] using lo
        pivot := ⟨o, os, .refl _, ho o (by simp), po⟩
        extra_even := lz.symm
        extra_zero := hz
      }, rfl, by change (leafChildren x).length = 0 ↔ _; simp only [List.length_nil] at lz; omega⟩
    | cons e es =>
      simp only [List.length_cons] at lz
      obtain ⟨us, u, vs, pu, lu, hu, size, lv, ev, hv⟩ := partner es _ lz
        (fun y hy => he y (by simp [hy])) hz
      have layout : ((os ++ us) ++ [o,e,u] ++ vs).Perm (children x) := by
        apply (select_three os us vs o e u).trans
        apply List.Perm.trans _ partition
        simp only [List.append_assoc, List.cons_append]
        exact ((pu.cons e).append_left os).cons o
      have pe : Flexible (fun y => (third y).length) us := Flexible.pairs us lu hu
      exact ⟨{
        root := x
        slots := (os ++ us) ++ [o,e,u]
        extra := vs
        layout := layout
        odd := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
        pivot := ⟨o, (os ++ us) ++ [e,u], List.perm_middle.symm, ho o (by simp),
          (po.append pe).append (Flexible.partner (he e (by simp)) size)⟩
        extra_even := lv
        extra_zero := hv
      }, rfl, ev⟩

theorem exists_of_counts (x : V T) (h : PhaseCounts x) :
    ∃ b : PhaseRow T, b.root = x := by
  obtain ⟨b, eq, _⟩ := exists_with_extra x h
  exact ⟨b, eq⟩

def toCross (b : PhaseRow T) : CrossRow T where
  root := b.root
  slots := b.slots
  extra := b.extra
  layout := b.layout
  odd := b.odd
  bit := 1
  pivot := by
    obtain ⟨o, us, perm, ho, rest⟩ := b.pivot
    exact ⟨o, us, perm, by omega, ho, rest⟩
  extra_even := b.extra_even
  extra_zero := b.extra_zero



/-- Start in the ordinary state. An unpaired first row pays its reserved
    star first. All remaining rows come in pairs. -/
theorem arrange (bs : List (PhaseRow T)) :
    ∃ vs : List (V T), vs.Perm (bs.flatMap slots) ∧
      vs.map H3Vertex.parent = bs.flatMap (fun b => List.replicate b.slots.length b.root) ∧
      ∀ n k, 0 < k → Chain n k (vs.map fun x => (third x).length) := by
  have ready := CrossRow.ready_of_odd (bs.map toCross) (by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    rfl)
  simpa only [List.flatMap_map, Function.comp_def, toCross, List.append_nil] using
    CrossRow.arrange _ ready [] (fun off n k _ => Phase.stop n k off)

end PhaseRow

def OddShallow (x : V T) : Prop :=
  (children x).length % 2 = 1 ∧ ∀ y ∈ children x, (third y).length = 0

def PhaseBranch (x : V T) : Prop := PhaseCounts x ∨ OddShallow x

namespace PhaseRow

theorem zero (bs : List (PhaseRow T)) (shallow : List (V T)) (hc : T.centerLeaves = 0)
    (so : ∀ x ∈ shallow, OddShallow x)
    (pr : (bs.map root ++ shallow).Perm (roots T))
    (odd_rows : (roots T).length % 2 = 1) : Zero T := by
  refine MixedRow.zero_with_ends root extra extra_even extra_zero ?_ ?_ bs [] shallow hc
    (by simp) (by simp) (fun x hx => (so x hx).1) ?_ pr odd_rows
  · intro b x hx
    exact children_parent b.root x (b.layout.mem_iff.mp (List.mem_append.mpr (.inr hx)))
  · intro rows
    obtain ⟨vs, perm, parents, walk⟩ := arrange rows
    refine ⟨vs, ?_, ?_, walk⟩
    · apply (perm.append_right _).trans
      apply (distribute slots extra rows).trans
      clear perm parents walk
      induction rows with
      | nil => exact .nil
      | cons b rows ih => exact b.layout.append ih
    · intro r k s
      rw [parents]
      exact MixedRow.slot_sweep root slots odd rows s
  · intro y hy
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hy
    exact (so x hx).2 y h

end PhaseRow

def PhaseRows (T : RootedH3Tree) : Prop :=
  (roots T).length % 2 = 1 ∧ ∀ x ∈ roots T, PhaseBranch x

private theorem split_rows (xs : List (V T)) (h : ∀ x ∈ xs, PhaseBranch x) :
    ∃ (bs : List (PhaseRow T)) (shallow : List (V T)),
      (∀ x ∈ shallow, OddShallow x) ∧ (bs.map PhaseRow.root ++ shallow).Perm xs := by
  induction xs with
  | nil => exact ⟨[], [], by simp, .nil⟩
  | cons x xs ih =>
    obtain ⟨bs, shallow, so, perm⟩ := ih (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with hm | hs
    · obtain ⟨b, hb⟩ := PhaseRow.exists_of_counts x hm
      exact ⟨b :: bs, shallow, so, by rw [List.map_cons, hb]; exact perm.cons x⟩
    · exact ⟨bs, x :: shallow, by simpa [hs] using so,
        List.perm_middle.trans (perm.cons x)⟩

theorem PhaseRows.zero (p : PhaseRows T) (hc : T.centerLeaves = 0) : Zero T := by
  obtain ⟨bs, shallow, so, pr⟩ := split_rows _ p.2
  exact PhaseRow.zero bs shallow hc so pr p.1

theorem PhaseRows.of_counts (hd : (roots T).length % 2 = 1)
    (h : ∀ x ∈ roots T, PhaseCounts x) : PhaseRows T :=
  ⟨hd, fun x hx => .inl (h x hx)⟩

/-- In particular both odd residue classes of the number of positive
    even stars may occur, in any order and with any multiplicities. -/
theorem PhaseRows.of_three_odd (hd : (roots T).length % 2 = 1)
    (h : ∀ x ∈ roots T, (oddChildren x).length % 2 = 1 ∧
      (evenChildren x).length % 2 = 1 ∧ (leafChildren x).length % 2 = 1) :
    PhaseRows T := by
  apply PhaseRows.of_counts hd
  intro x hx
  obtain ⟨ho, he, hz⟩ := h x hx
  exact ⟨ho, he.trans hz.symm⟩

/-- Every allowed branch has odd length. The four even rows in Hyp
    must therefore be exactly the four center leaves. -/
theorem PhaseRows.of_hyp {D : Diam6Tree} (h : Hyp D)
    (localRows : ∀ x ∈ roots {D.toRootedH3Tree with centerLeaves := 0}, PhaseBranch x) :
    D.centerLeaves = 4 ∧ PhaseRows {D.toRootedH3Tree with centerLeaves := 0} := by
  let S : RootedH3Tree := {D.toRootedH3Tree with centerLeaves := 0}
  have empty : ((roots S).filter fun x =>
      ((active x).length + (terminal x).length) % 2 == 0) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm, even⟩ := List.mem_filter.mp hx
    have odd : (children x).length % 2 = 1 := by
      rcases localRows x hm with hm | hs
      · have eq := (partition_children x).1.length_eq
        simp only [List.length_append] at eq
        unfold PhaseCounts at hm
        omega
      · exact hs.1
    simp only [children, List.length_append] at odd
    simp [odd] at even
  have count := core_count S
  rw [empty] at count
  obtain ⟨hd, he⟩ := h
  simp only [S, evenRows, List.length_nil] at count
  unfold degree at hd
  unfold evenRows at he
  refine ⟨by omega, ?_, localRows⟩
  simp only [roots, List.length_append, List.length_map, List.length_finRange]
  omega

theorem phase_rows (T : Diam6Tree)
    (p : PhaseRows {T.toRootedH3Tree with centerLeaves := 0}) : Result T := by
  let S : RootedH3Tree := {T.toRootedH3Tree with centerLeaves := 0}
  have h : Zero S := p.zero rfl
  have eq : KCutClosure.addCenterLeaves S T.centerLeaves = T.toRootedH3Tree := by
    simp [S, KCutClosure.addCenterLeaves]
  exact ⟨T.hasDiameter6, eq ▸ add_leaves S T.centerLeaves h⟩

end GracefulDiam6.SD62
