import GracefulDiam6.Superdock62Shifted

namespace GracefulDiam6.SD62.MixedSquare
open TwoLane List

def band : Band := ⟨0, 0⟩

def turn (idx : Nat) : Trace :=
  if idx%2 = 0 then ⟨[idx], [idx+3]⟩ else ⟨[idx+3], [idx]⟩

theorem turn_path (idx : Nat) : band.Path (idx+1) (idx+3) (turn idx) := by
  unfold Band.Path turn
  split
  · rw [show band.col (idx+1) = idx/2+1 by simp [band, Band.col]; omega,
        show band.level (idx+1) = idx/2 by simp [band, Band.level]; omega,
        show band.col (idx+3) = idx/2+1+1 by simp [band, Band.col]; omega,
        show band.level (idx+3) = idx/2+1 by simp [band, Band.level]; omega]
    have path : TwoLane.Walk (idx/2+1) (idx/2) (idx/2+1+1) (idx/2+1)
        ⟨[2*(idx/2)], [2*(idx/2+1)+1]⟩ := .right (.up .nil)
    rwa [show 2*(idx/2) = idx by omega, show 2*(idx/2+1)+1 = idx+3 by omega] at path
  · rw [show band.col (idx+1) = idx/2+1 by simp [band, Band.col]; omega,
        show band.level (idx+1) = idx/2+1 by simp [band, Band.level]; omega,
        show band.col (idx+3) = idx/2+1+1 by simp [band, Band.col]; omega,
        show band.level (idx+3) = idx/2+1+1 by simp [band, Band.level]; omega]
    have path : TwoLane.Walk (idx/2+1) (idx/2+1) (idx/2+1+1) (idx/2+1+1)
        ⟨[2*(idx/2+1+1)], [2*(idx/2)+1]⟩ := .up (.right .nil)
    rwa [show 2*(idx/2+1+1) = idx+3 by omega, show 2*(idx/2)+1 = idx by omega] at path

theorem second_middle (idx width : Nat) (even : width%2 = 0) :
    band.Path (idx+3) (idx+3) (band.step (idx+2) width) := by
  unfold Band.Path Band.step
  split
  · rw [show band.level (idx+2) = band.level (idx+3) by unfold Band.level; omega]
    simpa only [even, Nat.add_zero] using horizontal_walk (band.col (idx+3)) (band.level (idx+3)) width
  · rw [show band.col (idx+2) = band.col (idx+3) by unfold Band.col; omega]
    simpa only [even, Nat.add_zero] using vertical_walk (band.col (idx+3)) (band.level (idx+3)) width
      (by unfold Band.col; omega)

def trim : List Nat → List Nat
  | [] => []
  | amount :: rest => if amount = 0 then [] else (amount-1) :: trim rest

theorem trim_spec (amounts : List Nat) (paired : ∀ amount ∈ amounts, amount%2 = 0) :
    (trim amounts).length ≤ amounts.length ∧ ∀ width ∈ trim amounts, Odd width := by
  induction amounts with
  | nil => simp [trim]
  | cons amount rest ih =>
    obtain ⟨bound, odd⟩ := ih (fun value mem => paired value (mem_cons_of_mem _ mem))
    rw [trim]
    split
    · simp
    · have even := paired amount (by simp)
      rw [length_cons, length_cons, forall_mem_cons]
      exact ⟨by omega, by unfold Odd; omega, odd⟩

structure Block where
  lead : List Nat
  middleLeft : List Nat
  middleRight : List Nat
  anchor : List Nat

namespace Block

def rows (block : Block) : Rows := [block.lead, block.middleLeft, block.middleRight, block.anchor]

def debts (block : Block) :=
  [block.anchor.length - core block.anchor, block.middleRight.length - compact block.middleRight,
    block.middleLeft.length - compact block.middleLeft, block.lead.length - core block.lead]

def fringe (block : Block) := (trim block.debts).reverse

def back (block : Block) (finish : Nat) :=
  let start := finish-block.fringe.length
  band.retreat start block.fringe.length ⋄ band.cross start block.fringe

def main (block : Block) (idx : Nat) :=
  let count := block.fringe.length
  let lead := if 4 ≤ count then core block.lead else block.lead.length
  let left := if 3 ≤ count then compact block.middleLeft else block.middleLeft.length
  let right := if 2 ≤ count then compact block.middleRight else block.middleRight.length
  let anchor := if 1 ≤ count then core block.anchor else block.anchor.length
  band.step idx (lead-1) ⋄ band.step (idx+1) left ⋄ turn idx ⋄
    band.step (idx+2) right ⋄ band.step (idx+3) (anchor-1)

structure Valid (block : Block) : Prop where
  lead : Even block.lead.length
  left : block.middleLeft.length%2 = 0
  right : block.middleRight.length%2 = 0
  anchor : Even block.anchor.length

private theorem compact_even (row : List Nat) : compact row % 2 = 0 := by
  simp only [compact]; omega

variable {block : Block}

theorem back_path (valid : block.Valid) (idx : Nat) :
    band.Path (idx+4) (idx+4) (block.back (idx+4)) := by
  have even : ∀ amount ∈ block.debts, amount%2 = 0 := by
    obtain ⟨lead, left, right, anchor⟩ := valid
    have leadCore := core_even block.lead
    have anchorCore := core_even block.anchor
    have leftCompact := compact_even block.middleLeft
    have rightCompact := compact_even block.middleRight
    simp only [debts, forall_mem_cons, not_mem_nil, false_implies, implies_true, and_true]
    unfold Even at *
    omega
  have spec := trim_spec block.debts even
  have bound : block.fringe.length ≤ 4 := by
    rw [fringe, length_reverse]
    exact spec.1
  have odd : ∀ width ∈ block.fringe, Odd width := by simpa only [fringe, mem_reverse] using spec.2
  have loop := (band.retreat_path (idx+4-block.fringe.length) block.fringe.length).join
    (band.cross_path _ odd)
  rw [Nat.sub_add_cancel (by omega)] at loop
  exact loop

private theorem outerOdd (count threshold : Nat) (row : List Nat) (even : Even row.length) :
    Odd ((if threshold ≤ count then core row else row.length)-1) := by
  have := core_even row
  unfold Even Odd at *
  split <;> omega

private theorem middleEven (count threshold : Nat) (row : List Nat) (even : row.length%2 = 0) :
    (if threshold ≤ count then compact row else row.length)%2 = 0 := by
  split
  · exact compact_even row
  · exact even

theorem main_path (valid : block.Valid) (idx : Nat) : band.Path idx (idx+4) (block.main idx) := by
  let count := block.fringe.length
  have first := band.step_go idx (outerOdd count 4 _ valid.lead)
  have left := band.step_stay (idx+1) (middleEven count 3 _ valid.left)
  have right := second_middle idx _ (middleEven count 2 _ valid.right)
  have last := band.step_go (idx+3) (outerOdd count 1 _ valid.anchor)
  exact first.join (left.join ((turn_path idx).join (right.join last)))

end Block

structure Frame where
  block : Block
  tail : Tail

namespace Frame

def rows (frame : Frame) := frame.tail.front ++ frame.block.rows ++ frame.tail.wet.map Prod.fst ++
  frame.tail.folded.map Prod.fst ++ frame.tail.shallow

def trace (frame : Frame) :=
  let idx := frame.tail.front.length
  band.cross 0 (frame.tail.front.map List.length) ⋄ frame.block.main idx ⋄
    frame.tail.sweep band (idx+4) (frame.block.back (idx+4))

theorem walk {frame : Frame} (block : frame.block.Valid) (tail : frame.tail.Valid)
    (odd : Odd frame.rows.length) :
    TwoLane.Walk 0 0 (corner (frame.rows.length/2) true) (corner (frame.rows.length/2) false) frame.trace := by
  have first := Tail.front_path tail band 0
  rw [Nat.zero_add] at first
  have path := first.join ((Block.main_path block _).join (Tail.sweep_path tail (Block.back_path block _)))
  have result : band.Path 0 frame.rows.length frame.trace := by
    simp only [rows, Block.rows, length_append, length_map, length_cons, length_nil, Nat.reduceAdd]
    exact path
  unfold Odd at odd
  rw [show corner (frame.rows.length/2) true = band.col frame.rows.length by
        simp [band, corner, Band.col]; omega,
      show corner (frame.rows.length/2) false = band.level frame.rows.length by simp [band, corner, Band.level]]
  exact result

end Frame

def Plan (tree : RootedH3Tree) :=
  tree.centerLeaves ≤ 1 ∧ ∃ frame : Frame, frame.block.Valid ∧ frame.tail.Valid ∧
    frame.rows.Perm (profile tree) ∧ Pays frame.rows frame.trace true

theorem sound (tree : Diam6Tree) (hyp : Hyp tree) (plan : Plan tree.toRootedH3Tree) : Result tree := by
  obtain ⟨_, frame, block, tail, perm, paid⟩ := plan
  have odd : Odd frame.rows.length := by
    have := hyp.1
    unfold degree at this
    rw [perm.length_eq]
    simp only [Odd, profile, length_append, length_replicate, length_map]
    omega
  exact ⟨tree.hasDiameter6, realize perm odd (Frame.walk block tail odd) paid⟩

namespace Family

def tree (one : Bool) (pairs even odd : Nat) : Diam6Tree where
  branchesA := [⟨0, [2*odd+1, 2*even+2], by simp, by simp⟩,
    ⟨0, [1, 1], by simp, by simp⟩, ⟨1, [1], by simp, by simp⟩]
  starsB := (if one then [] else [2]) ++ replicate (2*pairs+1) 1
  starsB_pos := by cases one <;> simp <;> omega
  centerLeaves := if one then 1 else 0
  m_ge_two := by simp

def frame (one : Bool) (pairs even odd : Nat) : Frame :=
  ⟨⟨[2*odd+1, 2*even+2], [1, 1], if one then [] else [0, 0], [1, 0]⟩,
    ⟨[], [], [], replicate (2*pairs+1) [0]⟩⟩

theorem satisfies (one : Bool) (pairs even odd : Nat) :
    Hyp (tree one pairs even odd) ∧ degree (tree one pairs even odd).toRootedH3Tree = 2*pairs+5 := by
  cases one <;> simp [tree, Hyp, degree, evenRows, BranchA.numL2] <;> omega

def stamp (owners : List Nat) := owners.map fun rank => (rank, 0)

private theorem zeroTail (count start : Nat) :
    let out := band.cross start (replicate count 1)
    (stamp out.low ++ stamp out.high).Perm (inventory start (replicate count [0])) := by
  induction count generalizing start with
  | zero => exact .nil
  | succ count ih =>
    rw [replicate_succ, replicate_succ, Band.cross, inventory]
    let next := band.cross (start+1) (replicate count 1)
    by_cases par : start%2 = 0
    · have eq : band.step start 1 = ⟨[start], []⟩ := by
        simp [Band.step, par, band, horizontal, Band.level]; omega
      rw [eq]
      exact (ih (start+1)).cons _
    · have eq : band.step start 1 = ⟨[], [start]⟩ := by
        simp [Band.step, par, band, vertical, Band.col]; omega
      rw [eq]
      exact perm_middle.trans ((ih (start+1)).cons _)

private theorem zeros {left right : List Nat} (len : left.length = right.length + 1) :
    ∃ sizes, Deal ((stamp left).map Prod.snd) ((stamp right).map Prod.snd) (0 :: sizes) ∧
      Accept .done sizes := by
  induction right generalizing left with
  | nil =>
    match left with
    | [] => simp at len
    | [_] => exact ⟨[], .cons .nil, .stop⟩
    | _ :: _ :: _ => simp at len
  | cons head rest ih =>
    cases left with
    | nil => simp at len
    | cons other tail =>
      obtain ⟨sizes, deal, done⟩ := ih (left := tail) (by simpa using len)
      exact ⟨0 :: 0 :: sizes, .cons (.cons deal), .zero (.zero done)⟩

private theorem fst_stamp (owners : List Nat) : (stamp owners).map Prod.fst = owners := by
  simp [stamp, Function.comp_def]

private theorem trace_eq (one : Bool) (pairs even odd : Nat) :
    (frame one pairs even odd).trace =
      (if one then (⟨[0,1,0], [1,3,3]⟩ : Trace) else ⟨[0,1,0,2], [1,3,2,3]⟩) ⋄
        band.cross 4 (replicate (2*pairs+1) 1) := by
  have coreEq : core [1, 0] = 2 := by decide
  cases one <;>
    simp only [frame, Frame.trace, Block.main, Block.back, Block.fringe, Block.debts, coreEq,
      length_cons, length_nil, Nat.reduceAdd, Nat.reduceSub, trim, ↓reduceIte, reverse_nil,
      Bool.false_eq_true, Tail.sweep, map_nil, map_replicate] <;> simp <;> rfl

theorem payment (one : Bool) (pairs even odd : Nat) :
    Pays (frame one pairs even odd).rows (frame one pairs even odd).trace true := by
  let out := band.cross 4 (replicate (2*pairs+1) 1)
  have tail : (stamp out.low ++ stamp out.high).Perm (inventory 4 (replicate (2*pairs+1) [0])) :=
    zeroTail _ _
  have len : out.low.length = out.high.length+1 := by
    have path := band.cross_path 4 (widths := replicate (2*pairs+1) 1) (by simp [Odd])
    have bounds := TwoLane.Walk.bounds path
    simp only [Band.col, Band.level, band, length_replicate] at bounds
    unfold out band
    omega
  obtain ⟨sizes, deal, done⟩ := zeros len
  have evenSize : Even (2*even+2) := by unfold Even; omega
  have oddSize : Odd (2*odd+1) := by unfold Odd; omega
  rw [trace_eq]
  cases one <;> simp only [frame, Frame.rows, Block.rows, nil_append, map_nil, append_nil,
    Bool.false_eq_true, ↓reduceIte, cons_append]
  · refine ⟨(0,2*odd+1) :: (1,1) :: (0,2*even+2) :: (2,0) :: stamp out.low,
      (1,1) :: (3,1) :: (2,0) :: (3,0) :: stamp out.high, ?_, ?_, ?_, ?_⟩
    · simp only [map_cons, fst_stamp]; rfl
    · simp only [map_cons, fst_stamp]; rfl
    · apply perm_iff_count.mpr
      intro value
      have counts := (perm_iff_count.mp tail) value
      simp only [inventory, map_cons, map_nil, cons_append, nil_append, count_append, count_cons,
        Nat.reduceAdd] at counts ⊢
      omega
    · exact ⟨(2*odd+1) :: 1 :: 1 :: 1 :: (2*even+2) :: 0 :: 0 :: 0 :: 0 :: sizes,
        .cons (.cons (.cons (.cons (.cons (.cons (.cons (.cons deal))))))),
        .odd oddSize (.odd rfl (.odd rfl (.odd rfl (.ee evenSize rfl (.dz (.zero (.zero done)))))))⟩
  · refine ⟨(0,2*odd+1) :: (1,1) :: (0,2*even+2) :: stamp out.low,
      (1,1) :: (3,1) :: (3,0) :: stamp out.high, ?_, ?_, ?_, ?_⟩
    · simp only [map_cons, fst_stamp]; rfl
    · simp only [map_cons, fst_stamp]; rfl
    · apply perm_iff_count.mpr
      intro value
      have counts := (perm_iff_count.mp tail) value
      simp only [inventory, map_cons, map_nil, cons_append, nil_append, count_append, count_cons,
        Nat.reduceAdd] at counts ⊢
      omega
    · exact ⟨(2*odd+1) :: 1 :: 1 :: 1 :: (2*even+2) :: 0 :: 0 :: sizes,
        .cons (.cons (.cons (.cons (.cons (.cons deal))))),
        .odd oddSize (.odd rfl (.odd rfl (.odd rfl (.ee evenSize rfl (.dz done)))))⟩

theorem plan (one : Bool) (pairs even odd : Nat) : Plan (tree one pairs even odd).toRootedH3Tree := by
  refine ⟨by cases one <;> simp [tree], frame one pairs even odd, ?_, ?_, ?_, payment one pairs even odd⟩
  · constructor <;> cases one <;> simp [frame, Even]
  · constructor <;> simp [frame, Odd]
  · cases one <;> simp [frame, Frame.rows, Block.rows, tree, profile, map_replicate]
    all_goals
      apply perm_iff_count.mpr
      intro row
      simp only [count_cons, count_append, count_nil]
      omega

theorem witness (one : Bool) (pairs even odd : Nat) :
    Hyp (tree one pairs even odd) ∧ Result (tree one pairs even odd) :=
  ⟨(satisfies one pairs even odd).1, sound _ (satisfies one pairs even odd).1 (plan one pairs even odd)⟩

end Family

end GracefulDiam6.SD62.MixedSquare
