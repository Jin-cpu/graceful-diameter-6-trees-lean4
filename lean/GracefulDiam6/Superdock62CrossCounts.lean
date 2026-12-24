import GracefulDiam6.Superdock62Fold

/-! Test the pivot groups directly on the original rows. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}

def wantsPivot (x : V T) : Bool :=
  decide ((oddChildren x).length % 2 = 1 ∨ 0 < (evenChildren x).length)

def earlyRow (x : V T) : Bool := decide ((leafChildren x).length < 2)
def oddPivot (x : V T) : Bool := decide ((oddChildren x).length % 2 = 1)

/-- a,b count early odd and even pivots, c,d the corresponding late pivots.
    The last order splits the early odd pivots around the early even ones. -/
def JoinCounts (a b c d : Nat) : Prop :=
  (b = 0 ∧ d % 2 = 0) ∨
  ((b+d) % 2 = 0 ∧ c % 2 = 0) ∨
  (b % 2 = 0 ∧ d % 2 = 0 ∧ (a+c) % 2 = 0) ∨
  (b % 2 = 0 ∧ d % 2 = 0 ∧ 0 < a ∧ a % 2 = 0 ∧ c % 2 = 1)

/-- The parity obstruction and the one possible crossing at the cut. -/
theorem joinCounts_iff (a b c d : Nat) :
    JoinCounts a b c d ↔
      (b+d) % 2 = 0 ∧ (c % 2 = 0 ∨ b = 0 ∨ (b % 2 = 0 ∧ 0 < a)) := by
  unfold JoinCounts
  omega

def JoinTest (xs : List (V T)) : Prop :=
  let u := xs.filter earlyRow
  let v := xs.filter fun x => !earlyRow x
  JoinCounts (u.filter oddPivot).length (u.filter fun x => !oddPivot x).length
    (v.filter oddPivot).length (v.filter fun x => !oddPivot x).length

def CrossCounts (T : RootedH3Tree) : Prop := JoinTest ((roots T).filter wantsPivot)

/-- In particular an arbitrary number of rows with no positive even
    stars may be mixed into the earlier odd-pivot family. -/
theorem CrossCounts.of_odd_or_fold
    (rows : ∀ x ∈ roots T, (oddChildren x).length % 2 = 1 ∨ evenChildren x = []) :
    CrossCounts T := by
  let xs := (roots T).filter wantsPivot
  have none (q : V T → Bool) : ((xs.filter q).filter fun x => !oddPivot x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨mem, neg⟩ := List.mem_filter.mp hx
    obtain ⟨m, p⟩ := List.mem_filter.mp (List.mem_filter.mp mem).1
    have hn : (oddChildren x).length % 2 ≠ 1 := by simpa [oddPivot] using neg
    have pos := (of_decide_eq_true p).resolve_left hn
    rw [(rows x m).resolve_left hn] at pos
    simp at pos
  change JoinTest xs
  unfold JoinTest JoinCounts
  exact .inl ⟨by rw [none]; rfl, by rw [none]; rfl⟩

namespace CrossRow

private theorem even_row (x : V T) (oddLen : (children x).length % 2 = 1)
    (lo : (oddChildren x).length % 2 = 0) (pos : 0 < (evenChildren x).length) :
    ∃ b : CrossRow T, b.root = x ∧ b.bit = 0 ∧
      (b.extra.length = 0 ↔ (leafChildren x).length < 2) := by
  obtain ⟨part, ho, he, hz⟩ := partition_children x
  have eq := part.length_eq
  simp only [List.length_append] at eq
  have fs : Flexible (fun y => (third y).length) (oddChildren x) := by
    apply Flexible.pairs _ (c := 1) lo
    intro y hy
    have := ho y hy
    exact ⟨by omega, this⟩
  generalize evenChildren x = evens at *
  cases evens with
  | nil => simp at pos
  | cons e es =>
    have pe := he e (by simp)
    have layout : (e :: (oddChildren x ++ (es ++ leafChildren x))).Perm (children x) := by
      rw [List.append_assoc, List.cons_append] at part
      exact List.perm_middle.symm.trans part
    cases es with
    | nil =>
      simp only [List.length_cons, List.length_nil] at eq
      exact ⟨{
        root := x
        slots := e :: oddChildren x
        extra := leafChildren x
        layout := layout
        odd := by simp only [List.length_cons]; omega
        bit := 0
        pivot := ⟨e, _, .refl _, pe.1, pe.2, fs⟩
        extra_even := by omega
        extra_zero := hz
      }, rfl, rfl, by change (leafChildren x).length = 0 ↔ _; omega⟩
    | cons f rest =>
      simp only [List.length_cons] at eq
      obtain ⟨us, u, vs, pu, lu, hu, size, lv, ev, hv⟩ :=
        PhaseRow.partner rest (leafChildren x) (by omega)
          (fun y hy => he y (by simp [hy])) hz
      have move : ((us ++ [f,u]) ++ vs).Perm (f :: rest ++ leafChildren x) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          (List.perm_middle.trans (pu.cons f) :
            (us ++ f :: u :: vs).Perm (f :: (rest ++ leafChildren x)))
      have fl : Flexible (fun y => (third y).length) us := Flexible.pairs _ lu hu
      exact ⟨{
        root := x
        slots := e :: (oddChildren x ++ (us ++ [f,u]))
        extra := vs
        layout := by
          rw [List.cons_append, List.append_assoc]
          exact ((move.append_left _).cons e).trans layout
        odd := by simp only [List.length_cons, List.length_append, List.length_nil]; omega
        bit := 0
        pivot := ⟨e, _, .refl _, pe.1, pe.2,
          fs.append (fl.append (Flexible.partner (he f (by simp)) size))⟩
        extra_even := lv
        extra_zero := hv
      }, rfl, rfl, ev⟩

private def Aligned (b : CrossRow T) : Prop :=
  b.bit = (oddChildren b.root).length % 2 ∧
    (b.extra.length = 0 ↔ (leafChildren b.root).length < 2)

private theorem lift_rows (xs : List (V T))
    (h : ∀ x ∈ xs, (children x).length % 2 = 1 ∧ wantsPivot x = true) :
    ∃ bs : List (CrossRow T), bs.map root = xs ∧ ∀ b ∈ bs, Aligned b := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨len, pivot⟩ := h x (by simp)
    obtain ⟨bs, eq, all⟩ := ih (fun y hy => h y (by simp [hy]))
    suffices ∃ b : CrossRow T, b.root = x ∧ Aligned b by
      obtain ⟨b, hb, good⟩ := this
      exact ⟨b :: bs, by simp only [List.map_cons, hb, eq], by simpa [good] using all⟩
    by_cases odd : (oddChildren x).length % 2 = 1
    · have size := (partition_children x).1.length_eq
      simp only [List.length_append] at size
      obtain ⟨b, hb, extra⟩ := PhaseRow.exists_with_extra x ⟨odd, by omega⟩
      refine ⟨b.toCross, hb, ?_⟩
      simpa only [Aligned, PhaseRow.toCross, hb, odd, true_and] using extra
    · have pos := (of_decide_eq_true pivot).resolve_left odd
      obtain ⟨b, hb, bit, extra⟩ := even_row x len (by omega) pos
      refine ⟨b, hb, ?_⟩
      unfold Aligned
      rw [hb]
      exact ⟨by omega, extra⟩

def pivotOdd (x : CrossRow T) : Bool := decide (x.bit = 1)

def oddCount (xs : List (CrossRow T)) := (xs.filter pivotOdd).length
def evenCount (xs : List (CrossRow T)) := (xs.filter fun x => !pivotOdd x).length

private theorem counts_paired {xs : List (CrossRow T)} (h : Paired xs) :
    oddCount xs % 2 = 0 ∧ evenCount xs % 2 = 0 := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @pair x y xs eq _ ih =>
    by_cases hy : y.bit = 1 <;>
      simp [oddCount, evenCount, pivotOdd, eq, hy] at ih ⊢ <;> omega

/-- An odd number of late odd pivots forces a crossing odd pair.
    In that case every early even pivot has an early partner. -/
private theorem paired_cut (xs ys : List (CrossRow T)) (h : Paired (xs ++ ys)) :
    oddCount ys % 2 = 0 ∨ (evenCount xs % 2 = 0 ∧ 0 < oddCount xs) := by
  match xs with
  | [] => exact .inl (counts_paired h).1
  | [x] =>
    cases ys with
    | nil => exact .inl rfl
    | cons y ys =>
      cases h with
      | pair eq tail =>
        have ho := (counts_paired tail).1
        by_cases hy : y.bit = 1 <;>
          simp [oddCount, evenCount, pivotOdd, eq, hy] at ho ⊢ <;> omega
  | x :: y :: xs =>
    cases h with
    | pair eq tail =>
      rcases paired_cut xs ys tail with ho | ⟨he, pos⟩
      · exact .inl ho
      right
      constructor
      · by_cases hy : y.bit = 1 <;>
          simp [evenCount, pivotOdd, eq, hy] at he ⊢ <;> omega
      · by_cases hy : y.bit = 1
        · simp [oddCount, pivotOdd, eq, hy]
        · simpa [oddCount, pivotOdd, eq, hy] using pos

theorem Ready.counts {xs ys : List (CrossRow T)} (h : Ready (xs ++ ys)) :
    JoinCounts (oddCount xs) (evenCount xs) (oddCount ys) (evenCount ys) := by
  rw [joinCounts_iff]
  constructor
  · have he : evenCount (xs ++ ys) % 2 = 0 := by
      rcases h with hp | ⟨x, rest, eq, hx, hp⟩
      · exact (counts_paired hp).2
      · simpa [eq, evenCount, pivotOdd, hx] using (counts_paired hp).2
    simpa only [evenCount, List.filter_append, List.length_append] using he
  · rcases h with hp | ⟨x, rest, eq, hx, hp⟩
    · exact (paired_cut xs ys hp).imp_right Or.inr
    cases xs with
    | nil => exact .inr (.inl rfl)
    | cons y xs =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have bound := paired_cut xs ys hp
      simp [oddCount, evenCount, pivotOdd, hx] at bound ⊢
      omega

/-- Exact feasibility for independent permutations on either side of a
    fixed cut, with only an initial odd singleton allowed. -/
theorem schedule_iff (left right : List (CrossRow T)) :
    (∃ u v, u.Perm left ∧ v.Perm right ∧ Ready (u ++ v)) ↔
      JoinCounts (oddCount left) (evenCount left) (oddCount right) (evenCount right) := by
  constructor
  · rintro ⟨u, v, pu, pv, h⟩
    unfold oddCount evenCount
    rw [← (pu.filter pivotOdd).length_eq, ← (pu.filter (fun x => !pivotOdd x)).length_eq,
        ← (pv.filter pivotOdd).length_eq, ← (pv.filter (fun x => !pivotOdd x)).length_eq]
    exact h.counts
  intro key
  let q := pivotOdd (T := T)
  let a := left.filter q
  let b := left.filter fun x => !q x
  let c := right.filter q
  let d := right.filter fun x => !q x
  change JoinCounts a.length b.length c.length d.length at key
  have ab : (a ++ b).Perm left := List.filter_append_perm _ _
  have cd : (c ++ d).Perm right := List.filter_append_perm _ _
  have good (us : List (CrossRow T)) :
      (∀ x ∈ us.filter q, x.bit = 1) ∧ (∀ x ∈ us.filter (fun y => !q y), x.bit = 0) := by
    constructor
    · intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · intro x hx
      have hn : x.bit ≠ 1 := by simpa [q, pivotOdd] using (List.mem_filter.mp hx).2
      obtain ⟨o, _, _, _, he, _⟩ := x.pivot
      omega
  obtain ⟨ha, hb⟩ := good left
  obtain ⟨hc, hd⟩ := good right
  have combine {xs ys : List (CrossRow T)} {i : Nat}
      (fx : ∀ x ∈ xs, x.bit = i) (fy : ∀ y ∈ ys, y.bit = i) :
      ∀ z ∈ xs ++ ys, z.bit = i :=
    fun z hz => (List.mem_append.mp hz).elim (fx z) (fy z)
  rcases key with ⟨none, de⟩ | ⟨bd, ce⟩ | ⟨be, de, ac⟩ | ⟨be, de, pos, ae, co⟩
  · have an : a.Perm left := by
      rw [List.eq_nil_of_length_eq_zero none, List.append_nil] at ab
      exact ab
    refine ⟨a, c ++ d, an, cd, ?_⟩
    rw [← List.append_assoc]
    exact (ready_of_odd _ (combine ha hc)).append (paired_of_uniform d hd de)
  · refine ⟨a ++ b, d ++ c, ab, List.perm_append_comm.trans cd, ?_⟩
    have mid := paired_of_uniform (b ++ d) (combine hb hd) (by rw [List.length_append]; exact bd)
    simpa only [List.append_assoc] using
      ((ready_of_odd a ha).append mid).append (paired_of_uniform c hc ce)
  · refine ⟨b ++ a, c ++ d, List.perm_append_comm.trans ab, cd, .inl ?_⟩
    have mid := paired_of_uniform (a ++ c) (combine ha hc) (by rw [List.length_append]; exact ac)
    simpa only [List.append_assoc] using
      ((paired_of_uniform b hb be).append mid).append (paired_of_uniform d hd de)
  · -- A single initial odd pivot makes the remaining A and C match.
    change ∀ x ∈ a, x.bit = 1 at ha
    cases eq : a with
    | nil => simp [eq] at pos
    | cons x xs =>
      rw [eq] at ha ab ae
      have px : (x :: (b ++ xs)).Perm left := (List.perm_append_comm.cons x).trans ab
      refine ⟨x :: (b ++ xs), c ++ d, px, cd, .inr ⟨x, _, rfl, ha x (by simp), ?_⟩⟩
      change Paired ((b ++ xs) ++ (c ++ d))
      have hx : ∀ y ∈ xs, y.bit = 1 := fun y hy => ha y (by simp [hy])
      have mid := paired_of_uniform (xs ++ c) (combine hx hc) (by
        rw [List.length_append]
        rw [List.length_cons] at ae
        omega)
      simpa only [List.append_assoc] using
        ((paired_of_uniform b hb be).append mid).append (paired_of_uniform d hd de)

private theorem order_rows (bs : List (CrossRow T))
    (aligned : ∀ b ∈ bs, Aligned b) (test : JoinTest (bs.map root)) :
    ∃ early late : List (CrossRow T), (early ++ late).Perm bs ∧
      (∀ b ∈ early, b.extra.length = 0) ∧ (∀ b ∈ late, 0 < b.extra.length) ∧
      Ready (early ++ late) := by
  let p := earlyRow ∘ (root (T := T))
  let q := oddPivot ∘ (root (T := T))
  let left := bs.filter p
  let right := bs.filter fun x => !p x
  have split : (left ++ right).Perm bs := List.filter_append_perm _ _
  have convert (us : List (CrossRow T)) (incl : ∀ x ∈ us, x ∈ bs) :
      oddCount us = (us.filter q).length ∧
      evenCount us = (us.filter fun x => !q x).length := by
    constructor <;> apply congrArg List.length <;> apply List.filter_congr <;>
      intro x hx <;> simp only [pivotOdd, (aligned x (incl x hx)).1, q, Function.comp_apply, oddPivot]
  obtain ⟨al, bl⟩ := convert left (fun _ hx => (List.mem_filter.mp hx).1)
  obtain ⟨cr, dr⟩ := convert right (fun _ hx => (List.mem_filter.mp hx).1)
  have key : JoinCounts (oddCount left) (evenCount left) (oddCount right) (evenCount right) := by
    rw [al, bl, cr, dr]
    simpa only [JoinTest, List.filter_map, List.length_map, Function.comp_def,
      left, right, p, q] using test
  obtain ⟨u, v, pu, pv, ok⟩ := (schedule_iff left right).mpr key
  refine ⟨u, v, (pu.append pv).trans split, ?_, ?_, ok⟩
  · intro x hx
    obtain ⟨hm, h⟩ := List.mem_filter.mp (pu.mem_iff.mp hx)
    exact (aligned x hm).2.mpr (of_decide_eq_true h)
  · intro x hx
    obtain ⟨hm, h⟩ := List.mem_filter.mp (pv.mem_iff.mp hx)
    have hn : ¬ (leafChildren x.root).length < 2 := by simpa [p, earlyRow] using h
    exact Nat.pos_of_ne_zero (fun he => hn ((aligned x hm).2.mp he))

/-- Lift and order any selected list of pivot rows. -/
theorem plan (xs : List (V T))
    (h : ∀ x ∈ xs, (children x).length % 2 = 1 ∧ wantsPivot x = true)
    (test : JoinTest xs) :
    ∃ early late : List (CrossRow T), ((early ++ late).map root).Perm xs ∧
      (∀ b ∈ early, b.extra.length = 0) ∧ (∀ b ∈ late, 0 < b.extra.length) ∧
      Ready (early ++ late) := by
  obtain ⟨bs, eq, all⟩ := lift_rows xs h
  obtain ⟨early, late, perm, a, b, ready⟩ := order_rows bs all (by rw [eq]; exact test)
  exact ⟨early, late, by rw [← eq]; exact perm.map root, a, b, ready⟩

/-- Apply the count test without supplying an ordering or any vertex labels. -/
theorem of_counts (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (oddLen : ∀ x ∈ roots T, (children x).length % 2 = 1) (test : CrossCounts T) :
    Zero T := by
  let xs := (roots T).filter wantsPivot
  let fs := (roots T).filter fun x => !wantsPivot x
  obtain ⟨early, late, perm, a, b, ready⟩ := plan xs (by
    intro x hx
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
    exact ⟨oddLen x hm, hp⟩) test
  apply zero early late fs hc _ hd a b _ ready
  · exact (perm.append_right fs).trans (List.filter_append_perm _ _)
  · intro x hx
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
    have no : ¬ ((oddChildren x).length % 2 = 1 ∨ 0 < (evenChildren x).length) := by
      simpa [wantsPivot] using hn
    have len := oddLen x hm
    have eqn := (partition_children x).1.length_eq
    simp only [List.length_append] at eqn
    exact ⟨by omega, List.eq_nil_of_length_eq_zero (by omega), by omega⟩

end CrossRow

theorem four_odd_lengths (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4) :
    let S := {D.toRootedH3Tree with centerLeaves := 0}
    ∀ x ∈ roots S, (children x).length % 2 = 1 := by
  intro S
  have count := core_count S
  have no : evenRows S = 0 := by
    have he := h.2
    simp only [S, evenRows] at he ⊢
    omega
  rw [no] at count
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hm : x ∈ (roots S).filter fun v =>
      ((active v).length + (terminal v).length) % 2 == 0 := by
    apply List.mem_filter.mpr
    refine ⟨hx, ?_⟩
    simp only [children, List.length_append] at hn
    exact beq_iff_eq.mpr (by omega)
  have := List.length_pos_of_mem hm
  omega

/-- Remove the direct leaves, pass the odd lengths to a constructor and
    restore the direct leaves with the largest labels. -/
theorem four_core (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (make : let S := {D.toRootedH3Tree with centerLeaves := 0}
            S.centerLeaves = 0 → (roots S).length % 2 = 1 →
            (∀ x ∈ roots S, (children x).length % 2 = 1) → Zero S) : Result D := by
  let S : RootedH3Tree := {D.toRootedH3Tree with centerLeaves := 0}
  have zero : Zero S := by
    apply make rfl
    · have hd := h.1
      unfold degree at hd
      simp only [roots, List.length_append, List.length_map, List.length_finRange]
      omega
    · exact four_odd_lengths D h hc
  have eq : KCutClosure.addCenterLeaves S D.centerLeaves = D.toRootedH3Tree := by
    simp [S, KCutClosure.addCenterLeaves]
  exact ⟨D.hasDiameter6, eq ▸ add_leaves S D.centerLeaves zero⟩

/-- Four direct leaves force every other row to have odd length.
    Only the pivot counts need to be tested. -/
theorem cross_counts (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (test : CrossCounts {D.toRootedH3Tree with centerLeaves := 0}) : Result D := by
  exact four_core D h hc (fun h0 hd odd => CrossRow.of_counts h0 hd odd test)

end GracefulDiam6.SD62
