import GracefulDiam6.Superdock62Mixed

namespace GracefulDiam6.SD62.TwoLane
open Ranks List

inductive State where
  | N | D | done

abbrev Even (size : Nat) := 0 < size ∧ size % 2 = 0
abbrev Odd (size : Nat) := size % 2 = 1

inductive Accept : State → List Nat → Prop where
  | eee {a b c} : Even a → Even b → Even c → Accept .N [a,b,c]
  | doeooo {a b c d e} : Odd a → Even b → Odd c → Odd d → Odd e → Accept .D [a,b,c,d,e]
  | doeooe {a b c d e tail} : Odd a → Even b → Odd c → Odd d → Even e →
      Accept .N tail → Accept .D (a :: b :: c :: d :: e :: tail)
  | stop {state} : Accept state []
  | zero {tail} : Accept .done tail → Accept .done (0 :: tail)
  | last {size tail} : Accept .done tail → Accept .N (size :: tail)
  | dz {tail} : Accept .done tail → Accept .D (0 :: tail)
  | odd {size tail} : Odd size → Accept .N tail → Accept .N (size :: tail)
  | ee {first second tail} : Even first → second % 2 = 0 → Accept .D tail →
      Accept .N (first :: second :: tail)
  | doo {first second tail} : Odd first → Odd second → Accept .D tail →
      Accept .D (first :: second :: tail)
  | dee {first second tail} : first % 2 = 0 → Even second → Accept .N tail →
      Accept .D (first :: second :: tail)
  | deo {first second tail} : first % 2 = 0 → Odd second → Accept .done tail →
      Accept .D (first :: second :: tail)
  | eooo {aa bb cc dd tail} : Even aa → Odd bb → Odd cc → Odd dd → Accept .done tail →
      Accept .N (aa :: bb :: cc :: dd :: tail)
  | eoooe {aa bb cc dd ee tail} : Even aa → Odd bb → Odd cc → Odd dd → Even ee →
      Accept .N tail → Accept .N (aa :: bb :: cc :: dd :: ee :: tail)
  | eoeeoe {aa bb cc dd ee ff tail} : Even aa → Odd bb → Even cc → Even dd → Odd ee →
      Even ff → Accept .N tail → Accept .N (aa :: bb :: cc :: dd :: ee :: ff :: tail)

def host (total : Nat) (vertical : Bool) (pos : Nat) := if vertical then pos else total-pos

def bill (total : Nat) (vertical : Bool) (col level : Nat) : List Nat → List Nat
  | [] => []
  | size :: tail => replicate size (host total vertical col) ++ bill total (!vertical) (level+1) col tail

def Lane (total : Nat) (vertical : Bool) (col level : Nat) (cost : List Nat) :=
  if vertical then Reach total col level cost else Reach total level col cost

variable {total col level size : Nat} {vertical : Bool} {cost next : List Nat}

theorem Lane.stop : Lane total vertical col level [] := by
  cases vertical <;> exact Reach.stop

theorem Lane.swap (walk : Lane total (!vertical) level col cost) : Lane total vertical col level cost := by
  cases vertical <;> exact walk

theorem Lane.permute (walk : Lane total vertical col level cost) (perm : cost.Perm next) :
    Lane total vertical col level next := by
  cases vertical <;> exact Reach.reorder walk perm

theorem Lane.up (walk : Lane total vertical col (level+1) cost) (odd : Odd size) :
    Lane total vertical col level (replicate size (host total vertical col) ++ cost) := by
  cases vertical
  · exact Reach.oddR walk odd
  · exact Reach.oddU walk odd

theorem Lane.down (walk : Lane total vertical col level cost) (odd : Odd size) :
    Lane total vertical col (level+1) (replicate size (host total vertical col) ++ cost) := by
  rw [show size = 2*(size/2)+1 by unfold Odd at odd; omega, ← replicate_append_replicate, append_assoc]
  cases vertical
  · exact (Reach.l walk).high _
  · exact (Reach.d walk).low _

theorem Lane.right (walk : Lane total vertical (col+1) level cost) (odd : Odd size) :
    Lane total vertical col level (replicate size (host total (!vertical) level) ++ cost) := by
  apply Lane.swap
  apply Lane.up _ odd
  cases vertical <;> exact walk

theorem Lane.left (walk : Lane total vertical col level cost) (odd : Odd size) :
    Lane total vertical (col+1) level (replicate size (host total (!vertical) level) ++ cost) := by
  apply Lane.swap
  apply Lane.down _ odd
  cases vertical <;> exact walk

theorem Lane.two (walk : Lane total vertical col (level+2) cost) (even : Even size)
    {other : Nat} (paired : other % 2 = 0) :
    Lane total vertical col level (replicate size (host total vertical col) ++
      (replicate other (host total (!vertical) (level+1)) ++ cost)) := by
  rw [show size = 2*(size/2-1)+2 by unfold Even at even; omega, show other = 2*(other/2) by omega]
  cases vertical
  · exact Reach.firstTwoHigh walk _ _
  · exact Reach.firstTwo walk _ _

theorem Lane.across (walk : Lane total vertical (col+2) level cost) (even : Even size) :
    Lane total vertical col level (replicate size (host total (!vertical) level) ++ cost) := by
  apply Lane.swap
  apply Lane.two (other := 0) _ even rfl
  cases vertical <;> exact walk

private theorem bend {aa bb cc dd : Nat} (ha : Even aa) (hb : Odd bb) (hc : Odd cc) (hd : Odd dd)
    (walk : Lane total vertical (col+2) (level+1) cost) :
    Lane total vertical col level (replicate aa (host total vertical col) ++
      (replicate bb (host total (!vertical) (level+1)) ++ (replicate cc (host total vertical (col+1)) ++
      (replicate dd (host total (!vertical) (level+2)) ++ cost)))) := by
  have path := (((walk.right hb).down hc).right hd).two ha (other := 0) rfl
  apply path.permute
  apply perm_iff_count.mpr
  intro value
  simp only [replicate_zero, nil_append, count_append, Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem splitCount {amount : Nat} (even : Even amount) (pos value : Nat) :
    count value (replicate amount pos) = count value (replicate (amount-1) pos) +
      count value (replicate 1 pos) := by
  rw [← count_append, replicate_append_replicate, Nat.sub_add_cancel even.1]

private theorem pause (walk : Lane total vertical col level cost) (paired : size % 2 = 0) :
    Lane total vertical col level (replicate size (host total vertical col) ++ cost) := by
  rw [show size = 2*(size/2) by omega]
  cases vertical
  · exact Reach.high walk _
  · exact Reach.low walk _

/-- U, R, a pause at the third line, L, U. -/
private theorem threeEven {a b c : Nat} (ha : Even a) (hb : Even b) (hc : Even c) :
    Lane total vertical col level (bill total vertical col level [a,b,c]) := by
  have last : Lane total vertical col (level+1) _ :=
    Lane.up Lane.stop (size := 1) rfl
  have turn := pause (last.left (size := 1) rfl) hc.2
  have path := (turn.right (size := b-1) (by unfold Odd; unfold Even at hb; omega)).up
    (size := a-1) (by unfold Odd; unfold Even at ha; omega)
  apply path.permute
  apply perm_iff_count.mpr
  intro value
  simp only [bill, Bool.not_not, count_append, splitCount ha, splitCount hb]
  omega

/-- RURDR visits the second line twice. Its end can take one or two more up steps. -/
private theorem shiftedBend {a b c d : Nat} (ha : Odd a) (hb : Even b) (hc : Odd c) (hd : Odd d)
    (walk : Lane total vertical (col+3) (level+2) cost) :
    Lane total vertical col (level+2) (replicate a (host total vertical (col+1)) ++
      (replicate b (host total (!vertical) (level+2)) ++ (replicate c (host total vertical (col+2)) ++
      (replicate d (host total (!vertical) (level+3)) ++ cost)))) := by
  have mid := (((walk.right (size := 1) rfl).down hc).right hd).up ha
  have path := mid.right (size := b-1) (by unfold Odd; unfold Even at hb; omega)
  apply path.permute
  apply perm_iff_count.mpr
  intro value
  simp only [count_append, splitCount hb, Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem six {aa bb cc dd ee ff : Nat} (ha : Even aa) (hb : Odd bb) (hc : Even cc)
    (hd : Even dd) (he : Odd ee) (hf : Even ff)
    (walk : Lane total vertical (col+3) (level+3) cost) :
    Lane total vertical col level (replicate aa (host total vertical col) ++
      (replicate bb (host total (!vertical) (level+1)) ++ (replicate cc (host total vertical (col+1)) ++
      (replicate dd (host total (!vertical) (level+2)) ++ (replicate ee (host total vertical (col+2)) ++
      (replicate ff (host total (!vertical) (level+3)) ++ cost)))))) := by
  have step := (((walk.across hf).up (size := 1) rfl).left (size := 1) rfl).up he
  have mid := (step.right hb).down (size := cc-1) (by unfold Odd; unfold Even at hc; omega)
  have path := (mid.right (size := dd-1) (by unfold Odd; unfold Even at hd; omega)).two ha (other := 0) rfl
  apply path.permute
  apply perm_iff_count.mpr
  intro value
  simp only [replicate_zero, nil_append, count_append, splitCount hc, splitCount hd,
    Nat.add_assoc, Nat.reduceAdd]
  omega

def Valid (state : State) (sizes : List Nat) (total : Nat) (vertical : Bool) (col level : Nat) : Prop :=
  match state with
  | .N => Lane total vertical col level (bill total vertical col level sizes)
  | .D => Lane total vertical col (level+2) (bill total vertical (col+1) (level+1) sizes)
  | .done => bill total vertical col level sizes = []

theorem Accept.sound {state sizes} (ok : Accept state sizes) (total : Nat) (vertical : Bool)
    (col level : Nat) : Valid state sizes total vertical col level := by
  induction ok generalizing vertical col level with
  | eee ha hb hc => exact threeEven ha hb hc
  | doeooo ha hb hc hd he =>
    simp only [Valid, bill, Bool.not_not]
    exact shiftedBend ha hb hc hd (Lane.stop.up he)
  | doeooe ha hb hc hd he _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    exact shiftedBend ha hb hc hd ((Lane.swap (ih (!vertical) (level+4) (col+3))).two he
      (other := 0) rfl)
  | @stop state => cases state <;> first | exact Lane.stop | rfl
  | zero _ ih => exact ih (!vertical) (level+1) col
  | dz _ ih =>
    simp only [Valid] at ih ⊢
    rw [bill, ih]; exact Lane.stop
  | @last size tail _ ih =>
    simp only [Valid] at ih ⊢
    rw [bill, ih]
    by_cases par : size % 2 = 1
    · exact Lane.stop.up par
    rw [show size = 2*(size/2) by omega]
    cases vertical
    · exact Reach.stop.high _
    · exact Reach.stop.low _
  | odd ha _ ih => exact (Lane.swap (ih (!vertical) (level+1) col)).up ha
  | ee ha hb _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    exact (ih vertical col level).two ha hb
  | doo ha hb _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    apply (((ih vertical (col+1) (level+1)).up ha).right hb).permute
    exact perm_append_comm_assoc _ _ _
  | dee ha hb _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    have path := Lane.two (vertical := !vertical) (col := level+2) (level := col)
      (Lane.swap (vertical := !vertical) (by rw [Bool.not_not]; exact ih vertical (col+2) (level+2))) hb ha
    rw [Bool.not_not] at path
    exact (Lane.swap path).permute (perm_append_comm_assoc _ _ _)
  | @deo first second tail ha hb _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    rw [ih, show first = 2*(first/2) by omega]
    apply Lane.permute _ (perm_append_comm_assoc _ _ _)
    apply Lane.right _ hb
    cases vertical
    · exact Reach.stop.high _
    · exact Reach.stop.low _
  | eooo ha hb hc hd _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    rw [ih]; exact bend ha hb hc hd Lane.stop
  | eoooe ha hb hc hd he _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    exact bend ha hb hc hd ((Lane.swap (ih (!vertical) (level+3) (col+2))).two he (other := 0) rfl)
  | eoeeoe ha hb hc hd he hf _ ih =>
    simp only [Valid, bill, Bool.not_not] at ih ⊢
    exact six ha hb hc hd he hf (ih vertical (col+3) (level+3))

inductive Deal : List Nat → List Nat → List Nat → Prop where
  | nil : Deal [] [] []
  | cons {size first second tail} : Deal second first tail → Deal (size :: first) second (size :: tail)

def price (total : Nat) (vertical : Bool) (start : Nat) : List Nat → List Nat
  | [] => []
  | size :: rest => replicate size (host total vertical start) ++ price total vertical (start+1) rest

theorem Deal.split {first second sizes} (deal : Deal first second sizes) (total : Nat)
    (vertical : Bool) (col level : Nat) :
    (bill total vertical col level sizes).Perm
      (price total vertical col first ++ price total (!vertical) (level+1) second) := by
  induction deal generalizing vertical col level with
  | nil => exact .nil
  | cons _ ih =>
    have perm := ih (!vertical) (level+1) col
    rw [Bool.not_not] at perm
    rw [bill, price, append_assoc]
    exact (perm.trans perm_append_comm).append_left _

def Paid (vertical : Bool) (low high : List Nat) :=
  ∃ sizes, (if vertical then Deal low high sizes else Deal high low sizes) ∧ Accept .N sizes

def corner (half : Nat) (vertical : Bool) := if vertical then half+1 else half

theorem Paid.reach {low high} (paid : Paid vertical low high) (total half : Nat) :
    Reach total (corner half vertical) (corner half (!vertical))
      (price total true (half+1) low ++ price total false (half+1) high) := by
  obtain ⟨sizes, order, accepted⟩ := paid
  have path := accepted.sound total vertical (half+1) half
  cases vertical
  · exact Reach.reorder path (((show Deal high low sizes from order).split total false _ _).trans perm_append_comm)
  · exact Reach.reorder path ((show Deal low high sizes from order).split total true _ _)

structure Trace where
  low : List Nat
  high : List Nat

def Trace.join (first second : Trace) : Trace :=
  ⟨first.low ++ second.low, first.high ++ second.high⟩

infixr:65 " ⋄ " => Trace.join

inductive Walk : Nat → Nat → Nat → Nat → Trace → Prop where
  | nil {col level : Nat} : Walk col level col level ⟨[], []⟩
  | right {col level last top : Nat} {low high} : Walk (col+1) level last top ⟨low, high⟩ →
      Walk col level last top ⟨2*level :: low, high⟩
  | left {col level last top : Nat} {low high} : Walk col level last top ⟨low, high⟩ →
      Walk (col+1) level last top ⟨low, 2*level :: high⟩
  | up {col level last top : Nat} {low high} : Walk (col+1) (level+1) last top ⟨low, high⟩ →
      Walk (col+1) level last top ⟨low, (2*col+1) :: high⟩
  | down {col level last top : Nat} {low high} : Walk (col+1) level last top ⟨low, high⟩ →
      Walk (col+1) (level+1) last top ⟨(2*col+1) :: low, high⟩

variable {last top : Nat} {out : Trace}

theorem Walk.join {mid height : Nat} {other : Trace} (first : Walk col level mid height out)
    (second : Walk mid height last top other) : Walk col level last top (out ⋄ other) := by
  induction first with
  | nil => exact second
  | right _ ih => exact .right (ih second)
  | left _ ih => exact .left (ih second)
  | up _ ih => exact .up (ih second)
  | down _ ih => exact .down (ih second)

theorem Walk.bounds (walk : Walk col level last top out) :
    last ≤ col + out.low.length ∧ last + level + out.high.length = top + col + out.low.length := by
  induction walk <;> simp only [length_cons, length_nil] at * <;> omega

variable {tree : RootedH3Tree} {labeling : V tree → Nat}

def Side (labeling : V tree → Nat) (total : Nat) (low : Bool) (start : Nat) : List Nat → Prop
  | [] => True
  | rank :: tail => IntervalCover.At labeling (label total rank) (host total low start) ∧
      Side labeling total low (start+1) tail

theorem Walk.fill (walk : Walk col level last top out) {lower bottom remaining : Nat}
    (lo : lower = bottom + col)
    (hi : total+1 = level + lower + bottom + (out.low.length + out.high.length + remaining))
    (low : Side labeling total true lower out.low)
    (high : Side labeling total false (level+bottom) out.high)
    (tail : ∀ start floor, start = lower + out.low.length → start = floor + last →
      total+1 = top + start + floor + remaining → Filled labeling start floor remaining) :
    Filled labeling lower bottom (out.low.length + out.high.length + remaining) := by
  induction walk generalizing lower bottom with
  | nil => simpa using tail lower bottom rfl lo (by simpa using hi)
  | @right col level last top lows highs _ ih =>
    rw [Side] at low
    simp only [length_cons, Nat.succ_add] at hi ⊢
    apply SD62.right (a := lower) low.1 (by unfold label; split <;> omega)
    simp only [length_cons] at ih tail
    exact ih (by omega) (by omega) low.2 high (fun start floor eq => tail start floor (by omega))
  | @left col level last top lows highs _ ih =>
    rw [Side] at high
    simp only [length_cons, Nat.add_succ, Nat.succ_add] at hi ⊢
    have hit := high.1
    rw [show host total false (level+bottom) = lower+(lows.length+highs.length+remaining) by
      simp [host]; omega] at hit
    apply SD62.left hit (by unfold label; split <;> omega)
    exact ih (by omega) (by simp only; omega) low high.2 tail
  | @up col level last top lows highs _ ih =>
    rw [Side] at high
    simp only [length_cons, Nat.add_succ, Nat.succ_add] at hi ⊢
    have hit := high.1
    rw [show host total false (level+bottom) = lower+(lows.length+highs.length+remaining) by
      simp [host]; omega] at hit
    apply SD62.up hit (by unfold label; split <;> omega)
    rw [show level+bottom+1 = level+1+bottom by omega] at high
    exact ih (by omega) (by simp only; omega) low high.2 tail
  | @down col level last top lows highs _ ih =>
    rw [Side] at low
    simp only [length_cons, Nat.succ_add] at hi ⊢
    apply SD62.down (a := lower) low.1 (by unfold label; split <;> omega)
    rw [show level+1+bottom = level+(bottom+1) by omega] at high
    simp only [length_cons] at ih tail
    exact ih (by omega) (by omega) low.2 high (fun start floor eq => tail start floor (by omega))

abbrev Rows := List (List Nat)

def profile (tree : RootedH3Tree) : Rows :=
  replicate tree.centerLeaves [] ++ (tree.starsB.map (fun width => replicate width 0) ++
    tree.branchesA.map (fun branch => branch.stars ++ replicate branch.p 0))

def inventory (rank : Nat) : Rows → List (Nat × Nat)
  | [] => []
  | values :: rest => values.map (Prod.mk rank) ++ inventory (rank+1) rest

def Pays (rows : Rows) (out : Trace) (vertical : Bool) :=
  ∃ low high : List (Nat × Nat), low.map Prod.fst = out.low ∧ high.map Prod.fst = out.high ∧
    (low ++ high).Perm (inventory 0 rows) ∧ Paid vertical (low.map Prod.snd) (high.map Prod.snd)

def allRoots (tree : RootedH3Tree) := (finRange tree.centerLeaves).map H3Vertex.l1Leaf ++ roots tree

def quota (vertex : V tree) := (third vertex).length

def values (root : V tree) := (children root).map quota

private theorem finMap {α β : Type} (items : List α) (fn : α → β) :
    (finRange items.length).map (fun idx => fn items[idx]) = items.map fn := by
  apply List.ext_getElem <;> simp

private theorem deepValues (idx : Fin tree.branchesA.length) :
    values (H3Vertex.aRoot (T := tree) idx) = tree.branchesA[idx].stars ++ replicate tree.branchesA[idx].p 0 := by
  simp only [values, children, active, terminal, map_append, map_map, Function.comp_def, quota,
    third, length_map, length_finRange, map_const']
  simpa using finMap tree.branchesA[idx].stars id

theorem profile_eq (tree : RootedH3Tree) : (allRoots tree).map values = profile tree := by
  have emptyRow (idx : Fin tree.centerLeaves) : values (H3Vertex.l1Leaf (T := tree) idx) = [] := rfl
  have shallowRow (idx : Fin tree.starsB.length) :
      values (H3Vertex.bRoot (T := tree) idx) = replicate tree.starsB[idx] 0 := by
    simp [values, children, active, terminal, Function.comp_def, quota, third, map_const']
  simp only [allRoots, roots, map_append, map_map, Function.comp_def, emptyRow, shallowRow,
    deepValues, map_const', length_finRange, profile]
  rw [finMap tree.starsB (fun width => replicate width 0),
    finMap tree.branchesA (fun branch => branch.stars ++ replicate branch.p 0)]

private theorem assembly (tree : RootedH3Tree) : (allRoots tree).flatMap row = tree.nonRootVertices := by
  have leaves : ((finRange tree.centerLeaves).map (@H3Vertex.l1Leaf tree)).flatMap row =
      (finRange tree.centerLeaves).map H3Vertex.l1Leaf := by
    generalize finRange tree.centerLeaves = indices
    induction indices <;> simp_all [row, active, terminal]
  rw [allRoots, flatMap_append, leaves]
  simp only [roots, flatMap_append, flatMap_map, row, terminal, active, third,
    RootedH3Tree.nonRootVertices, RootedH3Tree.allVertices, flatMap_nil, append_nil, cons_append,
    nil_append, append_assoc]
  rfl

private theorem rootParent (root : V tree) (mem : root ∈ allRoots tree) : root.parent = .center := by
  rcases mem_append.mp mem with left | right
  · obtain ⟨_, _, rfl⟩ := mem_map.mp left
    rfl
  exact roots_parent root right

private theorem leafParent (slot leaf : V tree) (mem : leaf ∈ third slot) : leaf.parent = slot := by
  cases slot <;> simp [third] at mem
  obtain ⟨_, _, rfl⟩ := mem
  rfl

def ticket (rank : V tree → Nat) (slot : V tree) := (rank slot.parent, quota slot)

private theorem inventory_eq {rank : V tree → Nat} {start : Nat} {rs : List (V tree)}
    (nd : rs.Nodup) (ordered : ∀ root ∈ rs, rank root = start + rs.idxOf root) :
    (rs.flatMap children).map (ticket rank) = inventory start (rs.map values) := by
  induction rs generalizing start with
  | nil => rfl
  | cons root rest ih =>
    rw [nodup_cons] at nd
    rw [flatMap_cons, map_append, map_cons, inventory]
    congr 1
    · rw [values, map_map]
      apply map_congr_left
      intro slot mem
      simp [ticket, children_parent root slot mem, ordered root (by simp)]
    apply ih nd.2
    intro other mem
    have ne : root ≠ other := fun eq => nd.1 (eq.symm ▸ mem)
    rw [ordered other (mem_cons_of_mem _ mem), idxOf_cons, ite_eq_right (by simpa using ne)]
    omega

def Mark (labeling : V tree → Nat) (total : Nat) (low : Bool) (start : Nat) : List (V tree) → Prop
  | [] => True
  | slot :: rest => labeling slot = host total low start ∧ Mark labeling total low (start+1) rest

variable {start : Nat} {slots : List (V tree)}

private theorem mark_of_index (nd : slots.Nodup)
    (assigned : ∀ slot ∈ slots, labeling slot = host total vertical (start + slots.idxOf slot)) :
    Mark labeling total vertical start slots := by
  induction slots generalizing start with
  | nil => trivial
  | cons slot rest ih =>
    rw [nodup_cons] at nd
    refine ⟨by simpa using assigned slot (by simp), ih nd.2 ?_⟩
    intro other mem
    have ne : slot ≠ other := fun eq => nd.1 (eq.symm ▸ mem)
    rw [assigned other (mem_cons_of_mem _ mem), idxOf_cons, ite_eq_right (by simpa using ne),
      show start+(rest.idxOf other+1) = start+1+rest.idxOf other by omega]

private theorem Mark.charges (mark : Mark labeling total vertical start slots) :
    (slots.flatMap third).map (fun leaf => labeling leaf.parent) =
      price total vertical start (slots.map quota) := by
  induction slots generalizing start with
  | nil => rfl
  | cons slot rest ih =>
    rw [Mark] at mark
    rw [flatMap_cons, map_append, map_cons, price, ih mark.2]
    congr 1
    exact map_eq_replicate_iff.mpr (fun leaf mem => by rw [leafParent slot leaf mem, mark.1])

private theorem Mark.side {rank : V tree → Nat} (mark : Mark labeling total vertical start slots)
    (known : ∀ slot ∈ slots, labeling slot.parent = label total (rank slot.parent)) :
    Side labeling total vertical start (slots.map fun slot => rank slot.parent) := by
  induction slots generalizing start with
  | nil => trivial
  | cons slot rest ih =>
    rw [Mark] at mark
    exact ⟨⟨slot, mark.1, known slot (by simp)⟩, ih mark.2 (fun other mem => known other (mem_cons_of_mem _ mem))⟩

open IntervalCover

/-- Keep the ordered root labels, so that a later extension can use a
particular maximum even when several rows have identical data. -/
def Placed (rs : List (V tree)) : Prop :=
  ∃ f, IsGraceful tree.numEdges tree.toGraph f ∧ (f .center).val = 0 ∧
    ∀ r ∈ rs, (f r).val = label tree.numEdges (rs.idxOf r)

theorem Placed.zero {rs : List (V tree)} (p : Placed rs) : Zero tree := by
  obtain ⟨f,h,c,_⟩ := p
  exact ⟨f,h,c⟩

private theorem finishRoots {rs : List (V tree)} {half count : Nat}
    (rootsOk : ∀ root ∈ rs, root.parent = .center) (nd : rs.Nodup)
    (len : rs.length = 2*half+1) (size : tree.numEdges = rs.length + count)
    (center : labeling .center = 0)
    (assigned : ∀ root ∈ rs, labeling root = label tree.numEdges (rs.idxOf root))
    (fill : Filled labeling (half+1) (half+1) count) : Placed rs := by
  have outer : ∀ value, value ≤ tree.numEdges → value < half+1 ∨ half+1+count ≤ value →
      Hit labeling value ∧ Hit (weight labeling) value := by
    intro value bound outside
    by_cases hz : value = 0
    · subst value
      exact ⟨⟨.center, center⟩, ⟨.center, by simp [weight, H3Vertex.parent, natDist]⟩⟩
    have pos : ∃ idx, idx < rs.length ∧ label tree.numEdges idx = value := by
      rcases outside with small | large
      · exact ⟨2*value-1, by omega, by unfold label; split <;> omega⟩
      · exact ⟨2*(tree.numEdges-value), by omega, by unfold label; split <;> omega⟩
    obtain ⟨idx, boundIdx, eq⟩ := pos
    have hit : labeling rs[idx] = value := by
      rw [assigned _ (getElem_mem boundIdx), nd.idxOf_getElem idx boundIdx, eq]
    refine ⟨⟨_, hit⟩, ⟨rs[idx], ?_⟩⟩
    simp [weight, rootsOk _ (getElem_mem boundIdx), hit, center, natDist, hz]
  have hv : ∀ j, j ≤ tree.numEdges → Hit labeling j := by
    intro j hj
    by_cases w : j < half+1 ∨ half+1+count ≤ j
    · exact (outer j hj w).1
    · exact fill.1 j (by omega) (by omega)
  have hw : ∀ j, j ≤ tree.numEdges → Hit (weight labeling) j := by
    intro j hj
    by_cases w : j < half+1 ∨ half+1+count ≤ j
    · exact (outer j hj w).2
    · exact fill.2 j (by omega) (by omega)
  exact ⟨KCutClosure.mkGracefulFin labeling hv, KCutClosure.isGraceful_of_hits hv hw, center, assigned⟩

/-- A pair of columns may fill the two outside intervals in any order.
Only the geometric end point and the residual interval are prescribed. -/
structure Cover (x y u v : Nat) (ts : Trace) : Prop where
  bounds : u ≤ x + ts.low.length ∧ u + y + ts.high.length = v + x + ts.low.length
  fill : ∀ {T : RootedH3Tree} {f : V T → Nat} {total lower bottom remaining : Nat},
    lower = bottom + x →
    total+1 = y + lower + bottom + (ts.low.length + ts.high.length + remaining) →
    Side f total true lower ts.low →
    Side f total false (y+bottom) ts.high →
    (∀ start floor, start = lower + ts.low.length → start = floor + u →
      total+1 = v + start + floor + remaining → Filled f start floor remaining) →
    Filled f lower bottom (ts.low.length + ts.high.length + remaining)

theorem Walk.cover (walk : Walk col level last top out) :
    Cover col level last top out := ⟨walk.bounds, fun l h a b t => walk.fill l h a b t⟩

/-- The exact payment obligation of the last layer, allowing arbitrary proofs
of reachability in addition to the built-in Accept calculus. -/
def Discharge (vertical : Bool) (low high : List Nat) : Prop :=
  ∀ total half, Reach total (corner half vertical) (corner half (!vertical))
    (price total true (half+1) low ++ price total false (half+1) high)

def CoversRows (rows : Rows) (out : Trace) (vertical : Bool) : Prop :=
  ∃ low high : List (Nat × Nat), low.map Prod.fst = out.low ∧ high.map Prod.fst = out.high ∧
    (low ++ high).Perm (inventory 0 rows) ∧ Discharge vertical (low.map Prod.snd) (high.map Prod.snd)

private theorem place {rs low high : List (V tree)} {half : Nat}
    (pr : rs.Perm (allRoots tree)) (ps : (low ++ high).Perm (rs.flatMap children))
    (len : rs.length = 2*half+1)
    (walk : Cover 0 0 (corner half vertical) (corner half (!vertical))
      ⟨low.map (fun slot => rs.idxOf slot.parent), high.map (fun slot => rs.idxOf slot.parent)⟩)
    (paid : Discharge vertical (low.map quota) (high.map quota)) : Placed rs := by
  let leaves := (low ++ high).flatMap third
  have full : (rs ++ (low ++ high) ++ leaves).Perm tree.nonRootVertices := by
    rw [← assembly]
    apply Perm.trans _ ((children_group rs).trans (pr.flatMap_right row))
    exact (ps.append_left rs).append (ps.flatMap_right third)
  have nd := nodup_append.mp (full.symm.nodup tree.nonRootVertices_nodup)
  have rows := nodup_append.mp nd.1
  have sides := nodup_append.mp rows.2.1
  have size : tree.numEdges = rs.length + (low.length + high.length + leaves.length) := by
    simpa only [tree.nonRootVertices_length, length_append, Nat.add_assoc] using full.length_eq.symm
  have parentSlots : ∀ slot ∈ low ++ high, slot.parent ∈ rs := by
    intro slot mem
    obtain ⟨root, belongs, child⟩ := mem_flatMap.mp (ps.mem_iff.mp mem)
    rwa [children_parent root slot child]
  have parentLeaves : ∀ leaf ∈ leaves, leaf.parent ∈ low ++ high := by
    intro leaf mem
    obtain ⟨slot, belongs, child⟩ := mem_flatMap.mp mem
    rwa [leafParent slot leaf child]
  have external : ∀ leaf ∈ leaves, leaf.parent ∉ leaves := fun leaf mem inside =>
    nd.2.2 _ (mem_append.mpr (.inr (parentLeaves leaf mem))) _ inside rfl
  let base := fun vertex : V tree =>
    if vertex ∈ rs then label tree.numEdges (rs.idxOf vertex)
    else if vertex ∈ low then host tree.numEdges true (half+1+low.idxOf vertex)
    else if vertex ∈ high then host tree.numEdges false (half+1+high.idxOf vertex) else 0
  have lowEq : ∀ slot ∈ low, base slot = host tree.numEdges true (half+1+low.idxOf slot) := by
    intro slot mem
    have outside : slot ∉ rs := fun inside => rows.2.2 _ inside _ (mem_append.mpr (.inl mem)) rfl
    simp [base, outside, mem]
  have highEq : ∀ slot ∈ high, base slot = host tree.numEdges false (half+1+high.idxOf slot) := by
    intro slot mem
    have outside : slot ∉ rs := fun inside => rows.2.2 _ inside _ (mem_append.mpr (.inr mem)) rfl
    have other : slot ∉ low := fun inside => sides.2.2 _ inside _ mem rfl
    simp [base, outside, other, mem]
  have reach := paid tree.numEdges half
  have eq : leaves.map (fun leaf => base leaf.parent) =
      price tree.numEdges true (half+1) (low.map quota) ++ price tree.numEdges false (half+1) (high.map quota) := by
    rw [show leaves = low.flatMap third ++ high.flatMap third from flatMap_append, map_append,
      (mark_of_index sides.1 lowEq).charges, (mark_of_index sides.2.1 highEq).charges]
  rw [← eq] at reach
  have bounds := walk.bounds
  simp only [length_map] at bounds
  let floor := half+1+low.length - corner half vertical
  obtain ⟨final, kept, filled⟩ := Reach.fill nd.2.1 external reach
    (a := half+1+low.length) (c := floor) (by unfold floor; omega) (by unfold floor; omega)
  have same : ∀ vertex ∈ rs ++ (low ++ high), final vertex = base vertex :=
    fun vertex mem => kept vertex (fun inside => nd.2.2 _ mem _ inside rfl)
  have assigned : ∀ root ∈ rs, final root = label tree.numEdges (rs.idxOf root) := by
    intro root mem
    rw [same _ (mem_append.mpr (.inl mem))]
    simp [base, mem]
  have parent : ∀ slot ∈ low ++ high, final slot.parent = label tree.numEdges (rs.idxOf slot.parent) :=
    fun slot mem => assigned _ (parentSlots slot mem)
  have lowMark : Mark final tree.numEdges true (half+1) low := mark_of_index sides.1
    (fun slot mem => (same slot (mem_append.mpr (.inr (mem_append.mpr (.inl mem))))).trans (lowEq slot mem))
  have highMark : Mark final tree.numEdges false (half+1) high := mark_of_index sides.2.1
    (fun slot mem => (same slot (mem_append.mpr (.inr (mem_append.mpr (.inr mem))))).trans (highEq slot mem))
  have center : final .center = 0 := by
    have notIn : H3Vertex.center ∉ rs ++ (low ++ high) ++ leaves := fun mem =>
      (tree.mem_nonRootVertices_iff _).mp (full.mem_iff.mp mem) rfl
    simp only [mem_append, not_or] at notIn
    rw [kept _ notIn.2]
    simp [base, notIn.1.1, notIn.1.2.1, notIn.1.2.2]
  apply finishRoots (fun root mem => rootParent root (pr.mem_iff.mp mem)) rows.1 len size center assigned
  have result := walk.fill (lower := half+1) (bottom := half+1) (remaining := leaves.length)
    (by omega) (by simp only [length_map]; omega)
    (lowMark.side (rank := rs.idxOf) (fun slot mem => parent slot (mem_append.mpr (.inl mem))))
    (by
      rw [Nat.zero_add]
      exact highMark.side (rank := rs.idxOf) (fun slot mem => parent slot (mem_append.mpr (.inr mem)))) (by
      intro start bottom first second _
      simp only [length_map] at first
      rw [first, show bottom = floor by unfold floor; omega]
      exact filled)
  simpa only [length_map] using result

theorem realizeRanks {rows : Rows} {rs : List (V tree)} (pr : rs.Perm (allRoots tree))
    (valuesEq : rs.map values = rows) (odd : rows.length % 2 = 1)
    (walk : Cover 0 0 (corner (rows.length/2) vertical) (corner (rows.length/2) (!vertical)) out)
    (payment : CoversRows rows out vertical) : Placed rs := by
  have len := congrArg List.length valuesEq
  rw [length_map] at len
  have nd : rs.Nodup := by
    have full := (children_group rs).trans (pr.flatMap_right row)
    rw [assembly] at full
    exact (nodup_append.mp (nodup_append.mp (full.symm.nodup tree.nonRootVertices_nodup)).1).1
  obtain ⟨low, high, lowEq, highEq, cover, paid⟩ := payment
  rw [← valuesEq, ← inventory_eq (rank := rs.idxOf) nd (fun _ _ => (Nat.zero_add _).symm)] at cover
  obtain ⟨slots, ps, eq⟩ := route cover
  obtain ⟨left, right, rfl, rfl, rfl⟩ := map_eq_append_iff.mp eq
  simp only [map_map, Function.comp_def, ticket] at lowEq highEq paid
  cases out with
  | mk lows highs =>
    change _ = lows at lowEq
    change _ = highs at highEq
    subst lows highs
    exact place pr ps (by omega) walk paid

theorem realizeCover {rows : Rows} (arrangement : rows.Perm (profile tree)) (odd : rows.length % 2 = 1)
    (walk : Cover 0 0 (corner (rows.length/2) vertical) (corner (rows.length/2) (!vertical)) out)
    (payment : CoversRows rows out vertical) : Zero tree := by
  rw [← profile_eq] at arrangement
  obtain ⟨rs, pr, valuesEq⟩ := route arrangement
  exact (realizeRanks pr valuesEq odd walk payment).zero

theorem realize {rows : Rows} (arrangement : rows.Perm (profile tree)) (odd : rows.length % 2 = 1)
    (walk : Walk 0 0 (corner (rows.length/2) vertical) (corner (rows.length/2) (!vertical)) out)
    (payment : Pays rows out vertical) : Zero tree := by
  obtain ⟨lo,hi,p,q,r,t⟩ := payment
  exact realizeCover arrangement odd walk.cover ⟨lo,hi,p,q,r,t.reach⟩

theorem restore {target : Diam6Tree} {count : Nat}
    (same : KCutClosure.addCenterLeaves tree count = target.toRootedH3Tree)
    (zero : Zero tree) : Result target :=
  ⟨target.hasDiameter6, same ▸ add_leaves tree count zero⟩

end GracefulDiam6.SD62.TwoLane
