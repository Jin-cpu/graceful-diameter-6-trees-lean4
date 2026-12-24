import GracefulDiam6.Superdock62TwoLane

namespace GracefulDiam6.SD62.TwoLane
open List

def emptyTrace : Trace := ⟨[], []⟩

def horizontal (height width : Nat) : Trace :=
  ⟨replicate ((width+1)/2) (2*height), replicate (width/2) (2*height)⟩

def vertical (column width : Nat) : Trace :=
  ⟨replicate (width/2) (2*column-1), replicate ((width+1)/2) (2*column-1)⟩

private theorem pairInduction {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ width, motive width → motive (width+2)) : ∀ width, motive width
  | 0 => zero
  | 1 => one
  | width+2 => more width (pairInduction zero one more width)

theorem horizontal_walk (column height width : Nat) :
    Walk column height (column+width%2) height (horizontal height width) := by
  induction width using pairInduction with
  | zero => exact .nil
  | one => exact .right .nil
  | more width ih =>
    rw [show (width+2)%2 = width%2 by omega]
    unfold horizontal at *
    rw [show (width+2+1)/2 = (width+1)/2+1 by omega,
      show (width+2)/2 = width/2+1 by omega, replicate_succ, replicate_succ]
    exact .right (.left ih)

theorem vertical_walk (column height width : Nat) (pos : 0 < column) :
    Walk column height column (height+width%2) (vertical column width) := by
  cases column with
  | zero => omega
  | succ column =>
    unfold vertical
    rw [show 2*(column+1)-1 = 2*column+1 by omega]
    induction width using pairInduction with
    | zero => exact .nil
    | one => exact .up .nil
    | more width ih =>
      rw [show (width+2)%2 = width%2 by omega, show (width+2+1)/2 = (width+1)/2+1 by omega,
        show (width+2)/2 = width/2+1 by omega, replicate_succ, replicate_succ]
      exact .up (.down ih)

structure Band where
  base : Nat
  floor : Nat

namespace Band

def col (band : Band) (idx : Nat) := band.base + (idx+1)/2
def level (band : Band) (idx : Nat) := band.floor + idx/2

def Path (band : Band) (start finish : Nat) (out : Trace) :=
  Walk (band.col start) (band.level start) (band.col finish) (band.level finish) out

def step (band : Band) (idx width : Nat) :=
  if idx%2 = 0 then horizontal (band.level idx) width else vertical (band.col idx) width

def back (band : Band) (idx : Nat) : Trace :=
  if idx%2 = 0 then ⟨[], [2*band.level idx]⟩ else ⟨[2*band.col idx-1], []⟩

def cross (band : Band) (start : Nat) : List Nat → Trace
  | [] => emptyTrace
  | width :: rest => band.step start width ⋄ band.cross (start+1) rest

def retreat (band : Band) (start : Nat) : Nat → Trace
  | 0 => emptyTrace
  | count+1 => band.retreat (start+1) count ⋄ band.back start

variable {band : Band} {start mid finish width : Nat} {first second : Trace}

theorem Path.join (left : band.Path start mid first) (right : band.Path mid finish second) :
    band.Path start finish (first ⋄ second) := Walk.join left right

theorem Path.nil : band.Path start start emptyTrace := Walk.nil

theorem step_go (band : Band) (idx : Nat) (odd : Odd width) :
    band.Path idx (idx+1) (band.step idx width) := by
  unfold Path step
  split
  · rw [show band.col (idx+1) = band.col idx + width%2 by unfold col; unfold Odd at odd; omega,
      show band.level (idx+1) = band.level idx by unfold level; omega]
    exact horizontal_walk ..
  · rw [show band.level (idx+1) = band.level idx + width%2 by unfold level; unfold Odd at odd; omega,
      show band.col (idx+1) = band.col idx by unfold col; omega]
    exact vertical_walk _ _ _ (by unfold col; omega)

theorem step_stay (band : Band) (idx : Nat) (even : width%2 = 0) :
    band.Path idx idx (band.step idx width) := by
  unfold Path step
  split
  · simpa only [even, Nat.add_zero] using horizontal_walk (band.col idx) (band.level idx) width
  · simpa only [even, Nat.add_zero] using vertical_walk (band.col idx) (band.level idx) width
      (by unfold col; omega)

theorem back_path (band : Band) (idx : Nat) : band.Path (idx+1) idx (band.back idx) := by
  unfold Path back
  split
  · rw [show band.col (idx+1) = band.col idx+1 by unfold col; omega,
      show band.level (idx+1) = band.level idx by unfold level; omega]
    exact .left .nil
  · rw [show band.level (idx+1) = band.level idx+1 by unfold level; omega,
      show band.col (idx+1) = band.col idx by unfold col; omega,
      show 2*band.col idx-1 = 2*(band.col idx-1)+1 by unfold col; omega]
    have pos : 0 < band.col idx := by unfold col; omega
    exact (show Walk (band.col idx) (band.level idx+1) (band.col idx) (band.level idx)
      ⟨[2*(band.col idx-1)+1], []⟩ by
        generalize band.col idx = column at *
        cases column with
        | zero => omega
        | succ column => exact .down .nil)

theorem cross_path (band : Band) (start : Nat) {widths : List Nat}
    (odd : ∀ width ∈ widths, Odd width) : band.Path start (start+widths.length) (band.cross start widths) := by
  induction widths generalizing start with
  | nil => exact .nil
  | cons width rest ih =>
    rw [cross, length_cons, show start+(rest.length+1) = start+1+rest.length by omega]
    exact (band.step_go start (odd width (by simp))).join (ih (start+1) (fun value mem => odd value (mem_cons_of_mem _ mem)))

theorem retreat_path (band : Band) (start count : Nat) :
    band.Path (start+count) start (band.retreat start count) := by
  induction count generalizing start with
  | zero => exact .nil
  | succ count ih =>
    rw [retreat, show start+(count+1) = start+1+count by omega]
    exact (ih (start+1)).join (band.back_path start)

end Band

abbrev Strip := List Nat × Nat

structure Tail where
  front : Rows
  wet : List Strip
  folded : List Strip
  shallow : Rows

namespace Tail

def rows (tail : Tail) := tail.front ++ tail.wet.map Prod.fst ++ tail.folded.map Prod.fst ++ tail.shallow

structure Valid (tail : Tail) : Prop where
  front : ∀ row ∈ tail.front, Odd row.length
  wet : ∀ item ∈ tail.wet, Odd item.1.length ∧ Odd item.2 ∧ item.2 < item.1.length
  folded : ∀ item ∈ tail.folded, Odd item.1.length ∧ Even item.2 ∧ item.2 < item.1.length
  shallow : ∀ row ∈ tail.shallow, Odd row.length

def sweep (tail : Tail) (band : Band) (start : Nat) (back : Trace) :=
  let pivot := start + tail.wet.length
  band.cross start (tail.wet.map Prod.snd) ⋄
  band.cross pivot (tail.folded.map fun item => item.2-1) ⋄
  band.retreat pivot tail.folded.length ⋄ band.retreat start tail.wet.length ⋄ back ⋄
  band.cross start (tail.wet.map fun item => item.1.length-item.2-1) ⋄
  band.cross pivot (tail.folded.map fun item => item.1.length-item.2) ⋄
  band.cross (pivot+tail.folded.length) (tail.shallow.map List.length)

theorem front_path {tail : Tail} (valid : tail.Valid) (band : Band) (start : Nat) :
    band.Path start (start+tail.front.length) (band.cross start (tail.front.map List.length)) := by
  simpa only [length_map] using band.cross_path start (widths := tail.front.map List.length)
    (by simpa using valid.front)

theorem sweep_path {tail : Tail} (valid : tail.Valid) {band : Band} {start : Nat} {back : Trace}
    (loop : band.Path start start back) :
    band.Path start (start+tail.wet.length+tail.folded.length+tail.shallow.length)
      (tail.sweep band start back) := by
  let pivot := start + tail.wet.length
  have wet := band.cross_path start (widths := tail.wet.map Prod.snd) (by
    simp only [forall_mem_map]; exact fun item mem => (valid.wet item mem).2.1)
  have bend := band.cross_path pivot (widths := tail.folded.map fun item => item.2-1) (by
    simp only [forall_mem_map]; intro item mem
    have := valid.folded item mem
    unfold Odd Even at *; omega)
  have again := band.cross_path start (widths := tail.wet.map fun item => item.1.length-item.2-1) (by
    simp only [forall_mem_map]; intro item mem
    have := valid.wet item mem
    unfold Odd at *; omega)
  have extra := band.cross_path pivot (widths := tail.folded.map fun item => item.1.length-item.2) (by
    simp only [forall_mem_map]; intro item mem
    have := valid.folded item mem
    unfold Odd Even at *; omega)
  have last := band.cross_path (pivot+tail.folded.length) (widths := tail.shallow.map List.length)
    (by simpa using valid.shallow)
  simp only [length_map] at wet bend again extra last
  exact wet.join (bend.join ((band.retreat_path pivot tail.folded.length).join
    ((band.retreat_path start tail.wet.length).join (loop.join (again.join (extra.join last))))))

end Tail

def compact (row : List Nat) :=
  let active := row.length - row.count 0
  active + active%2

def core (row : List Nat) := max 2 (compact row)

theorem core_even (row : List Nat) : Even (core row) := by
  unfold Even core
  rw [Nat.max_def]
  split <;> simp [compact] at * <;> omega

end GracefulDiam6.SD62.TwoLane

namespace GracefulDiam6.SD62.Shifted
open TwoLane List

def swapPairs : Rows → Rows
  | first :: second :: rest => second :: first :: swapPairs rest
  | rest => rest

theorem swap_perm (rows : Rows) : (swapPairs rows).Perm rows := by
  induction rows using swapPairs.induct with
  | case1 first second rest ih => exact (ih.cons first |>.cons second).trans (.swap _ _ _)
  | case2 rest other => rw [swapPairs.eq_2 rest other]

def band : Band := ⟨1, 2⟩

structure Frame where
  pivot : List Nat
  anchor : List Nat
  partner : List Nat
  tail : Tail

namespace Frame

def rows (frame : Frame) : Rows :=
  frame.pivot :: frame.anchor :: frame.partner :: swapPairs frame.tail.rows

def opening (frame : Frame) :=
  horizontal 0 frame.pivot.length ⋄ vertical 1 (core frame.anchor-1) ⋄
  horizontal 1 frame.partner.length ⋄ vertical 1 1

def extra (frame : Frame) := vertical 1 (frame.anchor.length - core frame.anchor)

def rest (frame : Frame) :=
  if frame.tail.front = [] then frame.tail.sweep band 0 frame.extra
  else frame.extra ⋄ band.cross 0 (frame.tail.front.map List.length) ⋄
    frame.tail.sweep band frame.tail.front.length emptyTrace

def trace (frame : Frame) := frame.opening ⋄ frame.rest

structure Valid (frame : Frame) : Prop where
  pivot : Odd frame.pivot.length
  anchor : Even frame.anchor.length
  partner : frame.partner.length % 2 = 0
  tail : frame.tail.Valid

variable {frame : Frame}

theorem opening_walk (valid : frame.Valid) : TwoLane.Walk 0 0 1 2 frame.opening := by
  have pivot := horizontal_walk 0 0 frame.pivot.length
  have anchor := vertical_walk 1 0 (core frame.anchor-1) (by decide)
  have partner := horizontal_walk 1 1 frame.partner.length
  have size := core_even frame.anchor
  rw [valid.pivot] at pivot
  rw [show (core frame.anchor-1)%2 = 1 by unfold Even at size; omega] at anchor
  rw [valid.partner] at partner
  exact pivot.join (anchor.join (partner.join (.up .nil)))

theorem rest_path (valid : frame.Valid) : band.Path 0 frame.tail.rows.length frame.rest := by
  have paired := valid.anchor
  have compacted := core_even frame.anchor
  have loop : band.Path 0 0 frame.extra := by
    have paid := vertical_walk 1 2 (frame.anchor.length - core frame.anchor) (by decide)
    rw [show (frame.anchor.length - core frame.anchor)%2 = 0 by unfold Even at *; omega] at paid
    exact paid
  unfold rest
  split
  · rename_i noFront
    simpa only [Tail.rows, length_append, length_map, noFront, length_nil] using
      Tail.sweep_path valid.tail loop
  · have front := Tail.front_path valid.tail band 0
    rw [Nat.zero_add] at front
    simp only [Tail.rows, length_append, length_map]
    exact loop.join (front.join (Tail.sweep_path valid.tail .nil))

theorem walk (valid : frame.Valid) (odd : Odd frame.rows.length) :
    TwoLane.Walk 0 0 (corner (frame.rows.length/2) false) (corner (frame.rows.length/2) true) frame.trace := by
  have len : frame.rows.length = frame.tail.rows.length+3 := by
    simp only [rows, length_cons, (swap_perm frame.tail.rows).length_eq]
  unfold Odd at odd
  rw [show corner (frame.rows.length/2) false = band.col frame.tail.rows.length by
        simp only [corner, band, Band.col, Bool.false_eq_true, ↓reduceIte]; omega,
      show corner (frame.rows.length/2) true = band.level frame.tail.rows.length by
        simp only [corner, band, Band.level, ↓reduceIte]; omega]
  exact (opening_walk valid).join (rest_path valid)

end Frame

def reduced (tree : RootedH3Tree) := {tree with centerLeaves := tree.centerLeaves-2}

def Plan (tree : RootedH3Tree) :=
  ∃ frame : Frame, frame.Valid ∧
    ((tree.centerLeaves = 2 ∧ frame.partner ≠ []) ∨ (tree.centerLeaves = 3 ∧ frame.partner = [])) ∧
    frame.rows.Perm (profile (reduced tree)) ∧ Pays frame.rows frame.trace false

theorem sound (tree : Diam6Tree) (hyp : Hyp tree) (plan : Plan tree.toRootedH3Tree) : Result tree := by
  obtain ⟨frame, valid, leaves, perm, paid⟩ := plan
  have lower : 2 ≤ tree.centerLeaves := by rcases leaves with h | h <;> omega
  have same : KCutClosure.addCenterLeaves (reduced tree.toRootedH3Tree) 2 = tree.toRootedH3Tree := by
    simp [KCutClosure.addCenterLeaves, reduced, Nat.sub_add_cancel lower]
  have odd : Odd frame.rows.length := by
    have := hyp.1
    unfold degree at this
    rw [perm.length_eq]
    simp only [Odd, profile, reduced, length_append, length_replicate, length_map]
    omega
  exact restore same (realize perm odd (Frame.walk valid odd) paid)

namespace Family

def tree (three : Bool) (pairs even odd : Nat) : Diam6Tree where
  branchesA := [⟨0, [2*even+2], by simp, by simp⟩, ⟨1, [2*odd+1], by simp, by simp⟩]
  starsB := (if three then [] else [2]) ++ replicate (2*pairs) 1
  starsB_pos := by cases three <;> simp <;> omega
  centerLeaves := if three then 3 else 2
  m_ge_two := by simp

def frame (three : Bool) (pairs even odd : Nat) : Frame :=
  ⟨[2*even+2], [2*odd+1, 0], if three then [] else [0, 0], ⟨[], [], [], replicate (2*pairs) [0]⟩⟩

theorem satisfies (three : Bool) (pairs even odd : Nat) :
    Hyp (tree three pairs even odd) ∧ degree (tree three pairs even odd).toRootedH3Tree = 2*pairs+5 := by
  cases three <;> simp [tree, Hyp, degree, evenRows, BranchA.numL2] <;> omega

def stamp (owners : List Nat) := owners.map fun rank => (rank, 0)

private theorem zeroTail (pairs start : Nat) :
    let out := band.cross (2*start) (replicate (2*pairs) 1)
    out.low.length = out.high.length ∧
      (stamp out.low ++ stamp out.high).Perm (inventory (2*start+3) (replicate (2*pairs) [0])) := by
  induction pairs generalizing start with
  | zero => exact ⟨rfl, .nil⟩
  | succ pairs ih =>
    have next := ih (start+1)
    rw [show 2*(start+1) = 2*start+1+1 by omega] at next
    rw [show 2*(pairs+1) = 2*pairs+1+1 by omega]
    simp only [replicate_succ, Band.cross, Band.step, show 2*start%2 = 0 by omega,
      show (2*start+1)%2 ≠ 0 by omega, ↓reduceIte, horizontal, vertical, Trace.join,
      inventory, map_cons, map_nil, cons_append, nil_append, Band.level, Band.col, band]
    have first : 2*(2+2*start/2) = 2*start+4 := by omega
    have second : 2*(1+(2*start+1+1)/2)-1 = 2*start+3 := by omega
    rw [first, second]
    let rest := band.cross (2*start+1+1) (replicate (2*pairs) 1)
    change ((2*start+4) :: rest.low).length = ((2*start+3) :: rest.high).length ∧
      (stamp ((2*start+4) :: rest.low) ++ stamp ((2*start+3) :: rest.high)).Perm
        ((2*start+3, 0) :: (2*start+4, 0) :: inventory (2*start+3+1+1) (replicate (2*pairs) [0]))
    refine ⟨congrArg Nat.succ next.1, ?_⟩
    rw [show 2*start+3+1+1 = 2*start+1+1+3 by omega]
    exact ((perm_middle.cons (2*start+4, 0)).trans (.swap _ _ _)).trans ((next.2.cons _).cons _)

private theorem zeros {left right : List Nat} (len : left.length = right.length) :
    ∃ sizes, Deal ((stamp left).map Prod.snd) ((stamp right).map Prod.snd) sizes ∧ Accept .done sizes := by
  induction left generalizing right with
  | nil =>
    have : right = [] := eq_nil_of_length_eq_zero len.symm
    subst right
    exact ⟨[], .nil, .stop⟩
  | cons head tail ih =>
    cases right with
    | nil => simp at len
    | cons other rest =>
      obtain ⟨sizes, order, done⟩ := ih (right := rest) (by simpa using len)
      exact ⟨0 :: 0 :: sizes, .cons (.cons order), .zero (.zero done)⟩

private theorem dZeros {sizes : List Nat} (done : Accept .done sizes) : Accept .D sizes := by
  cases done with
  | stop => exact .stop
  | zero rest => exact .dz rest

private theorem swap_same (pairs : Nat) : swapPairs (replicate (2*pairs) [0]) = replicate (2*pairs) [0] := by
  induction pairs with
  | zero => rfl
  | succ pairs ih => rw [show 2*(pairs+1) = 2*pairs+1+1 by omega, replicate_succ, replicate_succ, swapPairs, ih]

private theorem fst_stamp (owners : List Nat) : (stamp owners).map Prod.fst = owners := by
  simp [stamp, Function.comp_def]

theorem payment (three : Bool) (pairs even odd : Nat) :
    Pays (frame three pairs even odd).rows (frame three pairs even odd).trace false := by
  let out := band.cross 0 (replicate (2*pairs) 1)
  have tail : out.low.length = out.high.length ∧
      (stamp out.low ++ stamp out.high).Perm (inventory 3 (replicate (2*pairs) [0])) := zeroTail pairs 0
  obtain ⟨sizes, order, paid⟩ := zeros tail.1
  have coreEq : core [2*odd+1, 0] = 2 := by simp [core, compact]
  have evenSize : Even (2*even+2) := by unfold Even; omega
  have oddSize : Odd (2*odd+1) := by unfold Odd; omega
  simp only [frame, Frame.rows, Tail.rows, nil_append, map_nil, swap_same, Frame.trace,
    Frame.opening, Frame.rest, Frame.extra, coreEq, ↓reduceIte, Tail.sweep, map_replicate]
  cases three <;> simp only [Bool.false_eq_true, ↓reduceIte, length_cons, length_nil, Nat.reduceAdd]
  · refine ⟨(0,2*even+2) :: (2,0) :: stamp out.low,
      (1,2*odd+1) :: (2,0) :: (1,0) :: stamp out.high, ?_, ?_, ?_, ?_⟩
    · rw [map_cons, map_cons, fst_stamp]; rfl
    · rw [map_cons, map_cons, map_cons, fst_stamp]; rfl
    · apply perm_iff_count.mpr
      intro value
      have counts := (perm_iff_count.mp tail.2) value
      simp only [inventory, map_cons, map_nil, cons_append, nil_append, count_append, count_cons,
        Nat.reduceAdd] at counts ⊢
      omega
    · exact ⟨(2*odd+1) :: (2*even+2) :: 0 :: 0 :: 0 :: sizes, .cons (.cons (.cons (.cons (.cons order)))),
        .odd oddSize (.ee evenSize rfl (.dz (.zero paid)))⟩
  · refine ⟨(0,2*even+2) :: stamp out.low, (1,2*odd+1) :: (1,0) :: stamp out.high, ?_, ?_, ?_, ?_⟩
    · rw [map_cons, fst_stamp]; rfl
    · rw [map_cons, map_cons, fst_stamp]; rfl
    · apply perm_iff_count.mpr
      intro value
      have counts := (perm_iff_count.mp tail.2) value
      simp only [inventory, map_cons, map_nil, cons_append, nil_append, count_append, count_cons,
        Nat.reduceAdd] at counts ⊢
      omega
    · exact ⟨(2*odd+1) :: (2*even+2) :: 0 :: sizes, .cons (.cons (.cons order)),
        .odd oddSize (.ee evenSize rfl (dZeros paid))⟩

theorem plan (three : Bool) (pairs even odd : Nat) : Plan (tree three pairs even odd).toRootedH3Tree := by
  refine ⟨frame three pairs even odd, ?_, ?_, ?_, payment three pairs even odd⟩
  · constructor
    · exact rfl
    · simp [frame, Even]
    · cases three <;> simp [frame]
    · constructor <;> simp [frame, Odd]
  · cases three <;> simp [tree, frame]
  · cases three <;> simp [frame, Frame.rows, Tail.rows, swap_same, tree, reduced, profile, map_replicate]
    all_goals exact perm_append_comm (l₁ := [_, _]) (l₂ := _ :: _)

theorem witness (three : Bool) (pairs even odd : Nat) :
    Hyp (tree three pairs even odd) ∧ Result (tree three pairs even odd) :=
  ⟨(satisfies three pairs even odd).1, sound _ (satisfies three pairs even odd).1 (plan three pairs even odd)⟩

end Family

end GracefulDiam6.SD62.Shifted
