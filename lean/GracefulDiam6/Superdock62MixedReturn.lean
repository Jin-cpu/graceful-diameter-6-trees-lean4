import GracefulDiam6.Superdock62SeamParity

namespace GracefulDiam6.SD62
open Ranks
namespace MixedReturn
open List MixedFold LatePivot SeamParity
variable {T : RootedH3Tree}

private abbrev wt (star : V T) := (third star).length
private def holes (root : V T) := (leafChildren root).take ((evenChildren root).length%2)

private structure Arm (root : V T) where
  pivot : V T
  back : V T
  body : List (V T)
  pairs : Nat
  part : ((pivot :: body) ++ back :: rest root).Perm (children root)
  even : body.length%2 = 0
  odd : wt pivot%2 = 1
  pay : ∀ phase, Segment body phase (flip pairs phase)

private theorem reserve (root back : V T) (odds : List (V T))
    (pos : 0 < (leafChildren root).length) (odd : odds.length%2 = 1)
    (all : ∀ star ∈ odds, wt star%2 = 1)
    (part : ((odds ++ (evenChildren root ++ holes root)) ++ back :: rest root).Perm (children root)) :
    ∃ arm : Arm root, arm.back = back := by
  have len : (holes root).length = (evenChildren root).length%2 := by
    rw [holes,length_take]; omega
  obtain ⟨_,_,evens,zeros⟩ := partition_children root
  obtain ⟨pivot,body,pr,par,_,pay⟩ := pick odds (evenChildren root) (holes root)
    (by simp only [length_append]; omega) (by omega) all evens
    (fun star mem => zeros star (mem_of_mem_take mem))
  have size := pr.length_eq
  simp only [length_cons,length_append] at size
  exact ⟨⟨pivot,back,body,_,(pr.append_right _).trans part,by omega,par.trans odd,pay⟩,rfl⟩

private theorem tipArm (root : V T) (late : Late root) : ∃ arm : Arm root, wt arm.back = 0 := by
  obtain ⟨odd,pos⟩ := late
  obtain ⟨part,all,_,zeros⟩ := partition_children root
  have len : 0 < (finish root).length := by rw [finish,length_drop]; omega
  obtain ⟨back,more,eq⟩ : ∃ back more, finish root = back :: more := by
    cases h : finish root with
    | nil => simp [h] at len
    | cons back more => exact ⟨_,_,rfl⟩
  have backZero := zeros back (finish_mem root (by simp [eq]))
  have suffix : back :: rest root = finish root := by simp [rest,odd,eq]
  obtain ⟨arm,same⟩ := reserve root back (oddChildren root) (by omega) odd all (by
    rw [suffix]
    simpa only [holes,finish,append_assoc,take_append_drop] using part)
  exact ⟨arm,same.symm ▸ backZero⟩

private theorem partnerArm (root : V T) (row : ReturnRow root) (pos : 0 < (oddChildren root).length) :
    ∃ arm : Arm root, wt arm.back%2 = 1 := by
  obtain ⟨even,nz⟩ := row
  obtain ⟨part,all,_,_⟩ := partition_children root
  have suffix : rest root = finish root := by simp [rest,even]
  generalize oddChildren root = odds at part all pos even
  cases odds with
  | nil => simp at pos
  | cons back odds =>
    rw [length_cons] at even
    obtain ⟨arm,same⟩ := reserve root back odds nz (by omega) (fun x hx => all x (by simp [hx])) (by
      apply perm_middle.trans
      rw [suffix]
      simpa only [holes,finish,append_assoc,take_append_drop,cons_append] using part)
    exact ⟨arm,by rw [same]; exact all back (by simp)⟩

private theorem sameRest {rows : List (V T)} (all : ∀ root ∈ rows, ReturnRow root) :
    rows.flatMap rest = rows.flatMap finish := by
  induction rows with
  | nil => rfl
  | cons root rows ih =>
    rw [flatMap_cons,flatMap_cons,ih (fun x hx => all x (by simp [hx]))]
    simp [rest,(all root (by simp)).1]

private theorem nest {left right : V T} (outer : Arm left) (inner : Arm right)
    {rows slots : List (V T)} (trace : TraceWith rest rows slots) {phase out : Bool}
    (move : ∀ ws, (∀ n k, 0 < k → Phase n k out ws) → ∀ n k, 0 < k →
      Phase n k (flip inner.pairs (flip outer.pairs phase)) (slots.map wt ++ ws))
    (last : ∀ n k, 0 < k → Phase n k out [wt inner.back,wt outer.back]) :
    CrossRow.Excursion (left :: right :: rows) rest phase := by
  obtain ⟨us,pu,first⟩ := outer.pay phase
  obtain ⟨vs,pv,second⟩ := inner.pay (flip outer.pairs phase)
  have inside := wrapWith (x := right) (us := inner.pivot :: vs) (b := inner.back)
    (by
      rw [append_assoc,singleton_append]
      exact ((pv.cons _).append_right _).trans inner.part)
    (by rw [length_cons,pv.length_eq]; have := inner.even; omega) trace
  have outside := wrapWith (x := left) (us := us ++ [outer.pivot]) (b := outer.back)
    (by
      simp only [append_assoc,singleton_append]
      apply perm_middle.trans
      exact ((pu.cons _).append_right _).trans outer.part)
    (by rw [length_append,pu.length_eq,length_singleton]; have := outer.even; omega) inside
  refine ⟨_,outside.1,outside.2,?_⟩
  intro n k hk
  simp only [map_append,map_cons,map_nil,append_assoc,cons_append,nil_append]
  apply first _ _ _ hk
  apply Phase.odd_pair (by omega) outer.odd inner.odd
  apply second _ _ _ (by omega)
  exact move _ last _ _ (by omega)

theorem rotate (tip partner : V T) (rows : List (V T)) (late : Late tip)
    (row : ReturnRow partner) (pos : 0 < (oddChildren partner).length)
    (closed : Shell.Closed rows) (phase : Bool) :
    ∃ order, order.Perm (tip :: partner :: rows) ∧ CrossRow.Excursion order rest phase := by
  obtain ⟨first,zero⟩ := tipArm tip late
  obtain ⟨second,odd⟩ := partnerArm partner row pos
  obtain ⟨slots,out,⟨part,run⟩,move⟩ := closed.2 (flip second.pairs (flip first.pairs phase))
  have trace : TraceWith rest rows slots := ⟨by rw [sameRest closed.1]; exact part,run⟩
  cases out with
  | false =>
    refine ⟨_,.refl _,nest first second trace move ?_⟩
    intro n k hk
    rw [zero]
    exact Chain.prepend_odd (ws := [0]) Reach.stop odd
  | true =>
    have commute : flip second.pairs (flip first.pairs phase) = flip first.pairs (flip second.pairs phase) := by
      unfold SeamParity.flip
      split <;> split <;> rfl
    rw [commute] at move
    refine ⟨_,.swap _ _ _,nest second first trace move ?_⟩
    intro n k hk
    rw [zero]
    exact ShiftTail.skip _ _ _ odd

inductive Tail : List (V T) → Prop where
  | fold {rows} : Shell.Closed rows → Tail rows
  | tip {root rows} : Late root → (∀ x ∈ rows, FoldOdd x) → Tail (root :: rows)
  | pair {tip partner rows} : Late tip → ReturnRow partner → 0 < (oddChildren partner).length →
      Shell.Closed rows → Tail (tip :: partner :: rows)

private theorem Tail.rows {rows : List (V T)} (tail : Tail rows) :
    ∀ root ∈ rows, Late root ∨ ReturnRow root := by
  intro root mem
  cases tail with
  | fold closed => exact .inr (closed.1 root mem)
  | tip late all =>
    rcases mem_cons.mp mem with rfl | mem
    · exact .inl late
    obtain ⟨even,_,odd⟩ := all root mem
    exact .inr ⟨even,by omega⟩
  | pair late row _ closed =>
    rcases mem_cons.mp mem with rfl | mem
    · exact .inl late
    rcases mem_cons.mp mem with rfl | mem
    · exact .inr row
    · exact .inr (closed.1 root mem)

private theorem Tail.walk {rows : List (V T)} (tail : Tail rows) (phase : Bool) :
    ∃ order : List (V T), order.Perm rows ∧ CrossRow.Excursion order rest phase := by
  cases tail with
  | fold closed =>
    obtain ⟨slots,out,⟨part,run⟩,pay⟩ := closed.2 phase
    exact ⟨_,.refl _,slots,by rw [sameRest closed.1]; exact part,run,
      by simpa only [append_nil] using pay [] (fun n k _ => Phase.stop n k out)⟩
  | tip late all => exact LatePivot.turn _ _ late all phase
  | pair late row pos closed => exact rotate _ _ _ late row pos closed phase

def Plan (tree : RootedH3Tree) : Prop :=
  ∃ pivots rows : List (V tree), (pivots ++ rows).Perm (roots tree) ∧
    (∀ root ∈ pivots, wantsPivot root = true) ∧ JoinTest pivots ∧ Tail rows

theorem zero_plan (center : T.centerLeaves = 0) (degree : (roots T).length%2 = 1)
    (lengths : ∀ root ∈ roots T, (children root).length%2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨pivots,rows,perm,on,key,tail⟩ := plan
  obtain ⟨early,late,order,first,last,ready⟩ := CrossRow.plan pivots
    (fun x hx => ⟨lengths x (perm.mem_iff.mp (mem_append.mpr (.inl hx))),on x hx⟩) key
  refine CrossRow.zero_reordered early late rows center ((order.append_right _).trans perm)
    degree first last ready rest own (fun x _ y hy => free x y hy) ?_ tail.walk
  intro root mem
  have len := lengths root (perm.mem_iff.mp (mem_append.mpr (.inr mem)))
  rcases tail.rows root mem with h | h
  · exact residue root len (.inl h)
  · rw [rest,h.1,drop_zero]; exact finish_odd root h len

def Fits (pure early front late : Nat) : Prop :=
  pure%2 = late%2 ∨ (pure%2 = 0 ∧ (front = 0 ∨ (front%2 = 0 ∧ 0 < early)))

def Counts (q pure early front late mixed movableFront movableBack : Nat) : Prop :=
  q%2 = 0 ∨ 0 < mixed ∨
    (0 < movableFront ∧ Fits pure early (front-1) late) ∨
    (0 < movableBack ∧ Fits pure early front late)

def qCount (ps : List (V T)) := (ps.filter fun x => !oddPivot x).length
def earlyCount (ps : List (V T)) := ((ps.filter earlyRow).filter oddPivot).length
def frontCount (ps : List (V T)) := ((ps.filter earlyRow).filter fun x => !oddPivot x).length
def lateCount (ps : List (V T)) := ((ps.filter fun x => !earlyRow x).filter oddPivot).length
def movable (root : V T) := !oddPivot root && decide (0 < (leafChildren root).length)

def Test (tree : RootedH3Tree) : Prop :=
  let ps := (roots tree).filter wantsPivot
  let pure := ((roots tree).filter fun x => !wantsPivot x).filter hasOdd
  let anchors := ps.filter movable
  Counts (qCount ps) pure.length (earlyCount ps) (frontCount ps) (lateCount ps)
    (anchors.filter hasOdd).length (anchors.filter earlyRow).length
    (anchors.filter fun x => !earlyRow x).length

private def Turning : List (V T) → Prop
  | [] => True
  | root :: rows => 0 < (oddChildren root).length ∧ ReturnPairs rows

private def Shallow (root : V T) : Prop :=
  FoldOdd root ∧ (oddChildren root).length = 0

private theorem closed {ds ss : List (V T)} (ok : ∀ x ∈ ds, ReturnRow x)
    (pairs : ReturnPairs ds) (shallow : ∀ x ∈ ss, Shallow x) : Shell.Closed (ds ++ ss) := by
  have inside : Shell.Inside ds [] ss := by
    refine ⟨ok,pairs,by simp,.inl rfl,?_⟩
    intro x hx
    obtain ⟨⟨even,empty,odd⟩,zero⟩ := shallow x hx
    exact ⟨⟨even,by omega⟩,zero,by rw [empty]; rfl⟩
  simpa only [append_nil] using Shell.inside inside

private theorem joinable (ps : List (V T)) (even : qCount ps%2 = 0)
    (can : lateCount ps%2 = 0 ∨ frontCount ps = 0 ∨ (frontCount ps%2 = 0 ∧ 0 < earlyCount ps)) :
    JoinTest ps := by
  have eq := ((filter_append_perm earlyRow ps).filter (fun x => !oddPivot x)).length_eq
  rw [filter_append,length_append] at eq
  exact (joinCounts_iff ..).mpr ⟨eq.symm ▸ even,can⟩

private def Schedule (ps ds : List (V T)) : Prop :=
  (JoinTest ps ∧ ReturnPairs ds) ∨ (lateCount ps%2 = 1 ∧ Turning ds)

private theorem schedule {ps ds ss : List (V T)} (perm : (ps ++ (ds ++ ss)).Perm (roots T))
    (on : ∀ x ∈ ps, wantsPivot x = true) (even : qCount ps%2 = 0)
    (ok : ∀ x ∈ ds, ReturnRow x) (shallow : ∀ x ∈ ss, Shallow x)
    (key : Schedule ps ds) : Plan T := by
  rcases key with ⟨join,pairs⟩ | ⟨odd,can⟩
  · exact ⟨_,_,perm,on,join,.fold (closed ok pairs shallow)⟩
  obtain ⟨tip,mem,late,join⟩ := split_late ps even (show lateCount ps%2 ≠ 0 by omega)
  have order : (ps.erase tip ++ tip :: (ds ++ ss)).Perm (roots T) :=
    perm_middle.trans (((perm_cons_erase mem).symm.append_right _).trans perm)
  refine ⟨_,_,order,fun x hx => on x (mem_of_mem_erase hx),join,?_⟩
  cases ds with
  | nil => exact Tail.tip late (fun root mem => (shallow root mem).1)
  | cons partner rows =>
    exact .pair late (ok partner (by simp)) can.1
      (closed (fun x hx => ok x (by simp [hx])) can.2 shallow)

private theorem positiveSchedule {ps ds : List (V T)} (even : qCount ps%2 = 0)
    (pos : ∀ x ∈ ds, 0 < (oddChildren x).length) : Schedule ps ds := by
  by_cases par : lateCount ps%2 = 0
  · exact .inl ⟨joinable ps even (.inl par),pairs_odd ds pos⟩
  right
  refine ⟨by omega,?_⟩
  cases ds with
  | nil => trivial
  | cons root rows => exact ⟨pos root (by simp),pairs_odd rows (fun x hx => pos x (by simp [hx]))⟩

private theorem extraSchedule {ps pure : List (V T)} {anchor : V T}
    (even : qCount ps%2 = 0) (pos : ∀ x ∈ pure, 0 < (oddChildren x).length)
    (fits : 0 < (oddChildren anchor).length ∨ Fits pure.length (earlyCount ps) (frontCount ps) (lateCount ps)) :
    Schedule ps (pure ++ [anchor]) := by
  rcases fits with rich | fits
  · apply positiveSchedule even
    intro root mem
    rcases mem_append.mp mem with mem | mem
    · exact pos root mem
    · exact (mem_singleton.mp mem).symm ▸ rich
  unfold Fits at fits
  by_cases par : pure.length%2 = 0
  · exact .inl ⟨joinable ps even (by omega),(pairs_odd pure pos).append par (by exact True.intro)⟩
  right
  refine ⟨by omega,?_⟩
  cases pure with
  | nil => simp at par
  | cons root rows =>
    rw [length_cons] at par
    exact ⟨pos root (by simp),(pairs_odd rows (fun x hx => pos x (by simp [hx]))).append
      (by omega) (by exact True.intro)⟩

private theorem selectAnchor (ps : List (V T)) (pure : Nat) (odd : qCount ps%2 ≠ 0)
    (counts : Counts (qCount ps) pure (earlyCount ps) (frontCount ps) (lateCount ps)
      ((ps.filter movable).filter hasOdd).length ((ps.filter movable).filter earlyRow).length
      ((ps.filter movable).filter fun x => !earlyRow x).length) :
    ∃ root ∈ ps, ReturnRow root ∧ qCount (ps.erase root)%2 = 0 ∧
      (0 < (oddChildren root).length ∨
        Fits pure (earlyCount (ps.erase root)) (frontCount (ps.erase root)) (lateCount (ps.erase root))) := by
  have choice : ∃ root ∈ ps.filter movable, 0 < (oddChildren root).length ∨
      Fits pure (earlyCount ps) (frontCount ps - (if earlyRow root then 1 else 0)) (lateCount ps) := by
    rcases counts with q | mixed | ⟨front,ok⟩ | ⟨back,ok⟩
    · exact False.elim (odd q)
    · obtain ⟨root,mem⟩ := exists_mem_of_ne_nil _ (ne_nil_of_length_pos mixed)
      obtain ⟨mem,has⟩ := mem_filter.mp mem
      exact ⟨root,mem,.inl (of_decide_eq_true has)⟩
    · obtain ⟨root,mem⟩ := exists_mem_of_ne_nil _ (ne_nil_of_length_pos front)
      obtain ⟨mem,early⟩ := mem_filter.mp mem
      exact ⟨root,mem,.inr (by simpa [early] using ok)⟩
    · obtain ⟨root,mem⟩ := exists_mem_of_ne_nil _ (ne_nil_of_length_pos back)
      obtain ⟨mem,late⟩ := mem_filter.mp mem
      have no : earlyRow root = false := by simpa using late
      exact ⟨root,mem,.inr (by simpa [no] using ok)⟩
  obtain ⟨root,mem,can⟩ := choice
  obtain ⟨mem,take⟩ := mem_filter.mp mem
  have good : oddPivot root = false ∧ 0 < (leafChildren root).length := by simpa [movable] using take
  have no := good.1
  have row : ReturnRow root := by
    simp [oddPivot] at no
    exact ⟨by omega,good.2⟩
  have order := (perm_cons_erase mem).symm
  have q := (order.filter fun x => !oddPivot x).length_eq
  have early := ((order.filter earlyRow).filter oddPivot).length_eq
  have front := ((order.filter earlyRow).filter fun x => !oddPivot x).length_eq
  have late := ((order.filter fun x => !earlyRow x).filter oddPivot).length_eq
  simp [no] at q
  refine ⟨root,mem,row,by unfold qCount at *; omega,?_⟩
  unfold earlyCount frontCount lateCount at can ⊢
  cases side : earlyRow root <;> simp [side,no] at early front late can <;>
    rw [← early,← front,← late] at can <;> simpa using can

theorem of_test (lengths : ∀ root ∈ roots T, (children root).length%2 = 1)
    (test : Test T) : Plan T := by
  let ps := (roots T).filter wantsPivot
  let fs := (roots T).filter fun x => !wantsPivot x
  let pure := fs.filter hasOdd
  let ss := fs.filter fun x => !hasOdd x
  have split : (ps ++ fs).Perm (roots T) := filter_append_perm _ _
  have rows : (pure ++ ss).Perm fs := filter_append_perm _ _
  have perm := (rows.append_left ps).trans split
  have on (x : V T) (mem : x ∈ ps) : wantsPivot x = true := (mem_filter.mp mem).2
  have pos (x : V T) (mem : x ∈ pure) : 0 < (oddChildren x).length :=
    of_decide_eq_true (mem_filter.mp mem).2
  have ok (x : V T) (mem : x ∈ pure) : ReturnRow x := by
    obtain ⟨even,_,odd⟩ := nonpivot lengths x (mem_filter.mp mem).1
    exact ⟨even,by omega⟩
  have shallow (x : V T) (mem : x ∈ ss) : Shallow x := by
    obtain ⟨mem,empty⟩ := mem_filter.mp mem
    exact ⟨nonpivot lengths x mem,by simpa [hasOdd] using empty⟩
  by_cases even : qCount ps%2 = 0
  · exact schedule perm on even ok shallow (positiveSchedule even pos)
  obtain ⟨anchor,mem,row,par,can⟩ := selectAnchor ps pure.length even test
  have order : (ps.erase anchor ++ ((pure ++ [anchor]) ++ ss)).Perm (roots T) := by
    rw [append_assoc pure,singleton_append]
    apply (perm_middle.append_left _).trans
    apply perm_middle.trans
    exact ((perm_cons_erase mem).symm.append_right _).trans perm
  refine schedule order (fun x hx => on x (mem_of_mem_erase hx)) par ?_ shallow
    (extraSchedule par pos can)
  intro x hx
  rcases mem_append.mp hx with hx | hx
  · exact ok x hx
  · exact (mem_singleton.mp hx).symm ▸ row

end MixedReturn

theorem four_mixed_return (tree : Diam6Tree) (hyp : Hyp tree) (center : tree.centerLeaves = 4)
    (test : MixedReturn.Test {tree.toRootedH3Tree with centerLeaves := 0}) : Result tree :=
  four_core tree hyp center (fun zero degree lengths =>
    MixedReturn.zero_plan zero degree lengths (MixedReturn.of_test lengths test))

end GracefulDiam6.SD62
