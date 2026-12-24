import GracefulDiam6.Superdock62CrossCounts
import GracefulDiam6.OddBranchCalculus

namespace GracefulDiam6.SD62.Ranks
open List

namespace Hook

private def low (n : Nat) (flip : Bool) (col : Nat) := if flip then n-col else col
private def high (n : Nat) (flip : Bool) (row : Nat) := if flip then row else n-row

private def At (n : Nat) (flip : Bool) (col row : Nat) (bill : List Nat) : Prop :=
  if flip then Reach n row col bill else Reach n col row bill

variable {n col row k : Nat} {flip : Bool} {bill next : List Nat}

private theorem At.permute (walk : At n flip col row bill) (perm : bill.Perm next) :
    At n flip col row next := by
  cases flip <;> exact Reach.reorder walk perm

private theorem At.up (walk : At n flip col (row+1) bill) {size : Nat} (odd : size % 2 = 1) :
    At n flip col row (replicate size (low n flip col) ++ bill) := by
  cases flip
  · exact Reach.oddU walk odd
  · exact Reach.oddR walk odd

private theorem At.right (walk : At n flip (col+1) row bill) {size : Nat} (odd : size % 2 = 1) :
    At n flip col row (replicate size (high n flip row) ++ bill) := by
  cases flip
  · exact Reach.oddR walk odd
  · exact Reach.oddU walk odd

private theorem At.down (walk : At n flip col row bill) {size : Nat} (odd : size % 2 = 1) :
    At n flip col (row+1) (replicate size (low n flip col) ++ bill) := by
  rw [show size = 2*(size/2)+1 by omega, ← replicate_append_replicate, append_assoc]
  cases flip
  · exact (Reach.d walk).low _
  · exact (Reach.l walk).high _

private theorem At.left (walk : At n flip col row bill) {size : Nat} (odd : size % 2 = 1) :
    At n flip (col+1) row (replicate size (high n flip row) ++ bill) := by
  rw [show size = 2*(size/2)+1 by omega, ← replicate_append_replicate, append_assoc]
  cases flip
  · exact (Reach.l walk).high _
  · exact (Reach.d walk).low _

private theorem At.rise (walk : At n flip col (row+2) bill) {size : Nat}
    (even : 0 < size ∧ size % 2 = 0) (pairs : Nat) :
    At n flip col row (replicate size (low n flip col) ++
      (replicate (2*pairs) (high n flip (row+1)) ++ bill)) := by
  rw [show size = 2*(size/2-1)+2 by omega]
  cases flip
  · exact Reach.firstTwo walk _ _
  · exact Reach.firstTwoHigh walk _ _

private theorem At.across (walk : At n flip (col+2) row bill) {size : Nat}
    (even : 0 < size ∧ size % 2 = 0) :
    At n flip col row (replicate size (high n flip row) ++ bill) := by
  rw [show size = 2*(size/2-1)+2 by omega]
  cases flip
  · exact Reach.firstTwoHigh walk _ 0
  · exact Reach.firstTwo walk _ 0

private def turn (k : Nat) := decide (k%2 = 0)

private theorem start : Chain n k bill ↔
    At n (turn k) ((k+1)/2) (k/2) (charges n k bill) := by
  unfold At turn Chain
  split
  · rename_i parity
    have := of_decide_eq_true parity
    rw [show (k+1)/2 = k/2 by omega]
  · rfl

private theorem finish (walk : Chain n (k+2*col) bill) :
    At n (turn k) ((k+1)/2+col) (k/2+col) (charges n (k+2*col) bill) := by
  rw [start, show turn (k+2*col) = turn k by unfold turn; rw [show (k+2*col)%2 = k%2 by omega],
    show (k+2*col+1)/2 = (k+1)/2+col by omega, show (k+2*col)/2 = k/2+col by omega] at walk
  exact walk

private theorem lo (n k idx : Nat) : label n (k+2*idx) = low n (turn k) ((k+1)/2+idx) := by
  unfold label low turn
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

private theorem hi (n k idx : Nat) : label n (k+2*idx+1) = high n (turn k) (k/2+idx+1) := by
  unfold label high turn
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

private theorem two (n k idx first second : Nat) (tail : List Nat) :
    charges n (k+2*idx) (first :: second :: tail) =
      replicate first (low n (turn k) ((k+1)/2+idx)) ++
      (replicate second (high n (turn k) (k/2+idx+1)) ++ charges n (k+2*(idx+1)) tail) := by
  rw [charges, charges, lo, hi, show k+2*idx+1+1 = k+2*(idx+1) by omega]

private theorem bend {even first second last : Nat} {tail : List Nat}
    (he : 0 < even ∧ even % 2 = 0) (ha : first % 2 = 1)
    (hb : second % 2 = 1) (hc : last % 2 = 1)
    (walk : At n (turn k) ((k+1)/2+2) (k/2+1) (charges n (k+4) tail)) :
    Chain n k (even :: first :: second :: last :: tail) := by
  rw [start]
  change At _ _ _ _ (charges n (k+2*0) _)
  rw [two, two]
  have step := (((walk.right ha).down hb).right hc).rise he 0
  simp only [Nat.mul_zero, replicate_zero, nil_append] at step
  apply step.permute
  apply Perm.append_left
  apply (perm_append_comm_assoc _ _ _).trans
  apply (Perm.append_left _ (perm_append_comm_assoc _ _ _)).trans
  exact perm_append_comm_assoc _ _ _

private theorem terminalSlot (n col row size : Nat) (flip : Bool) :
    At n flip col row (replicate size (low n flip col) ++ []) := by
  by_cases par : size % 2 = 1
  · apply At.up _ par
    cases flip <;> exact Reach.stop
  rw [show size = 2*(size/2) by omega]
  cases flip
  · exact Reach.stop.low _
  · exact Reach.stop.high _

theorem eooo (n k : Nat) {even first second last : Nat}
    (he : 0 < even ∧ even % 2 = 0) (ha : first % 2 = 1)
    (hb : second % 2 = 1) (hc : last % 2 = 1) : Chain n k [even,first,second,last] := by
  apply bend he ha hb hc
  cases eq : turn k <;> exact Reach.stop

theorem eooow (n k size : Nat) {even first second last : Nat}
    (he : 0 < even ∧ even % 2 = 0) (ha : first % 2 = 1)
    (hb : second % 2 = 1) (hc : last % 2 = 1) : Chain n k [even,first,second,last,size] := by
  apply bend he ha hb hc
  rw [charges, charges, lo n k 2]
  exact terminalSlot ..

theorem eoooe {even first second last size : Nat} {tail : List Nat}
    (he : 0 < even ∧ even % 2 = 0) (ha : first % 2 = 1)
    (hb : second % 2 = 1) (hc : last % 2 = 1) (hs : 0 < size ∧ size % 2 = 0)
    (walk : Chain n (k+5) tail) : Chain n k (even :: first :: second :: last :: size :: tail) := by
  apply bend he ha hb hc
  rw [charges, lo n k 2]
  suffices step : At n (turn k) ((k+1)/2+2) (k/2+3) (charges n (k+5) tail) from step.rise hs 0
  unfold turn At
  unfold Chain at walk
  split
  · rename_i par
    have := of_decide_eq_true par
    rwa [show k/2+3 = (k+5+1)/2 by omega, show (k+1)/2+2 = (k+5)/2 by omega]
  · rename_i par
    simp at par
    rwa [show k/2+3 = (k+5)/2 by omega, show (k+1)/2+2 = (k+5+1)/2 by omega]

private abbrev Even (size : Nat) := 0 < size ∧ size % 2 = 0

private theorem splitCount {size : Nat} (even : Even size) (host value : Nat) :
    count value (replicate size host) = count value (replicate (size-1) host) +
      count value (replicate 1 host) := by
  rw [← count_append, replicate_append_replicate, Nat.sub_add_cancel even.1]

private theorem six {aa bb cc dd ee ff : Nat} (ha : Even aa) (hb : bb%2 = 1)
    (hc : Even cc) (hd : Even dd) (he : ee%2 = 1) (hf : Even ff)
    (walk : Chain n (k+6) bill) : Chain n k (aa::bb::cc::dd::ee::ff::bill) := by
  have stay := (finish (col := 3) walk).across hf
  have step := ((stay.up (size := 1) rfl).left (size := 1) rfl).up he
  have bend := (step.right hb).down (size := cc-1) (by have := hc.1; have := hc.2; omega)
  have path := (bend.right (size := dd-1) (by have := hd.1; have := hd.2; omega)).rise ha 0
  rw [start]
  change At _ _ _ _ (charges n (k+2*0) _)
  rw [two, two, two]
  apply path.permute
  apply perm_iff_count.mpr
  intro value
  simp only [Nat.mul_zero, replicate_zero, nil_append, count_append, splitCount hc, splitCount hd,
    Nat.add_zero, Nat.reduceAdd, Nat.add_assoc]
  omega

private theorem ten {aa bb cc dd ee ff gg hh ii jj : Nat} (ha : Even aa) (hb : Even bb)
    (hc : cc%2 = 1) (hd : Even dd) (he : ee%2 = 1) (hf : Even ff)
    (hg : Even gg) (hh' : hh%2 = 1) (hi' : ii%2 = 1) (hj : Even jj)
    (walk : Chain n (k+10) bill) :
    Chain n k (aa::bb::cc::dd::ee::ff::gg::hh::ii::jj::bill) := by
  have stay := (finish (col := 5) walk).across hj
  have step := ((stay.up (size := 1) rfl).left hh').up hi'
  have first := (step.right (size := 1) rfl).up (size := gg-1) (by unfold Even at hg; omega)
  have back := (first.right (size := 1) rfl).down he
  have middle := (back.right (size := ff-1) (by unfold Even at hf; omega)).up hc
  have path := (middle.right (size := dd-1) (by unfold Even at hd; omega)).rise ha (bb/2)
  rw [start]
  change At _ _ _ _ (charges n (k+2*0) _)
  rw [two, two, two, two, two]
  apply path.permute
  apply perm_iff_count.mpr
  intro value
  rw [show 2*(bb/2) = bb by unfold Even at hb; omega]
  simp only [count_append, splitCount hd, splitCount hf, splitCount hg,
    Nat.add_zero, Nat.reduceAdd, Nat.add_assoc]
  omega

private theorem takeEven {sizes : List Nat} {word : List StarParity}
    (matchWord : MatchesParities sizes (.e :: word)) :
    ∃ size rest, sizes = size :: rest ∧ Even size ∧ MatchesParities rest word := by
  obtain ⟨len,pos,eq⟩ := matchWord
  cases sizes with
  | nil => simp at len
  | cons size rest =>
    obtain ⟨head,tail⟩ := List.cons.inj eq
    have hp := pos size (by simp)
    exact ⟨_,_,rfl,⟨hp,(parityOf_even_pos hp head).2⟩,Nat.succ.inj len,
      fun v hv => pos v (by simp [hv]), tail⟩

private theorem takeOdd {sizes : List Nat} {word : List StarParity}
    (matchWord : MatchesParities sizes (.o :: word)) :
    ∃ size rest, sizes = size :: rest ∧ size%2 = 1 ∧ MatchesParities rest word := by
  obtain ⟨len,pos,eq⟩ := matchWord
  cases sizes with
  | nil => simp at len
  | cons size rest =>
    obtain ⟨head,tail⟩ := List.cons.inj eq
    exact ⟨_,_,rfl,(parityOf_odd head).2,Nat.succ.inj len,fun v hv => pos v (by simp [hv]),tail⟩

private theorem emptyWord {sizes : List Nat} (matchWord : MatchesParities sizes []) : sizes = [] :=
  eq_nil_of_length_eq_zero matchWord.1

private theorem displaced {k : Nat} {sizes : List Nat} (len : sizes.length%2 = 0)
    (odd : ∀ size ∈ sizes, size%2 = 1) (pos : 0 < k)
    (walk : Phase n (k+sizes.length) true bill) : Phase n k true (sizes ++ bill) := by
  match sizes with
  | [] => exact walk
  | [_] => simp at len
  | aa :: bb :: rest =>
    simp only [length_cons] at len walk
    rw [show k+(rest.length+1+1) = k+2+rest.length by omega] at walk
    exact Phase.odd_pair pos (odd aa (by simp)) (odd bb (by simp))
      (displaced (sizes := rest) (k := k+2) (by omega) (fun v hv => odd v (by simp [hv])) (by omega) walk)

private theorem middle {sizes : List Nat} {size : Nat}
    (matchWord : MatchesParities sizes (replicate (2*size) .o ++ [.e,.e])) (pos : 0 < k)
    (walk : Chain n (k+sizes.length) bill) : Phase n k true (sizes ++ bill) := by
  obtain ⟨odds,evens,eq⟩ := matchWord.split
  generalize sizes.take _ = os at odds eq
  generalize sizes.drop _ = es at evens eq
  obtain ⟨aa,rest,rfl,ha,ok⟩ := takeEven evens
  obtain ⟨bb,rest,rfl,hb,ok⟩ := takeEven ok
  rw [emptyWord ok] at eq
  rw [eq, length_append, ← Nat.add_assoc] at walk
  rw [eq, append_assoc]
  refine displaced ?_ ?_ pos (Phase.even_pair (off := true) (by omega) ha.2 hb.2 hb.1 walk)
  · rw [odds.1, length_replicate]; omega
  · intro value hv
    have mem := mem_map_of_mem (f := parityOf) hv
    rw [odds.2.2] at mem
    exact (parityOf_odd (eq_of_mem_replicate mem)).2

theorem prepend {word : List StarParity} (blocks : OddPrefix word) {sizes : List Nat}
    (matchWord : MatchesParities sizes word) (pos : 0 < k)
    (walk : Chain n (k+sizes.length) bill) : Chain n k (sizes ++ bill) := by
  induction blocks generalizing sizes k bill with
  | nil => rw [emptyWord matchWord] at walk ⊢; exact walk
  | single =>
    obtain ⟨aa,rest,rfl,ha,ok⟩ := takeOdd matchWord
    rw [emptyWord ok] at walk ⊢
    exact walk.prepend_odd ha
  | hook =>
    obtain ⟨aa,_,rfl,ha,ok⟩ := takeEven matchWord
    obtain ⟨bb,_,rfl,hb,ok⟩ := takeOdd ok
    obtain ⟨cc,_,rfl,hc,ok⟩ := takeOdd ok
    obtain ⟨dd,_,rfl,hd,ok⟩ := takeOdd ok
    obtain ⟨ee,_,rfl,he,ok⟩ := takeEven ok
    rw [emptyWord ok] at walk ⊢
    exact eoooe ha hb hc hd he walk
  | six =>
    obtain ⟨aa,_,rfl,ha,ok⟩ := takeEven matchWord
    obtain ⟨bb,_,rfl,hb,ok⟩ := takeOdd ok
    obtain ⟨cc,_,rfl,hc,ok⟩ := takeEven ok
    obtain ⟨dd,_,rfl,hd,ok⟩ := takeEven ok
    obtain ⟨ee,_,rfl,he,ok⟩ := takeOdd ok
    obtain ⟨ff,_,rfl,hf,ok⟩ := takeEven ok
    rw [emptyWord ok] at walk ⊢
    exact six ha hb hc hd he hf walk
  | ten =>
    obtain ⟨aa,_,rfl,ha,ok⟩ := takeEven matchWord
    obtain ⟨bb,_,rfl,hb,ok⟩ := takeEven ok
    obtain ⟨cc,_,rfl,hc,ok⟩ := takeOdd ok
    obtain ⟨dd,_,rfl,hd,ok⟩ := takeEven ok
    obtain ⟨ee,_,rfl,he,ok⟩ := takeOdd ok
    obtain ⟨ff,_,rfl,hf,ok⟩ := takeEven ok
    obtain ⟨gg,_,rfl,hg,ok⟩ := takeEven ok
    obtain ⟨hh,_,rfl,hh',ok⟩ := takeOdd ok
    obtain ⟨ii,_,rfl,hi',ok⟩ := takeOdd ok
    obtain ⟨jj,_,rfl,hj,ok⟩ := takeEven ok
    rw [emptyWord ok] at walk ⊢
    exact ten ha hb hc hd he hf hg hh' hi' hj walk
  | pairs size =>
    rw [append_assoc] at matchWord
    obtain ⟨aa,_,rfl,ha,ok⟩ := takeEven matchWord
    obtain ⟨bb,rest,rfl,hb,ok⟩ := takeEven ok
    rw [length_cons,length_cons,show k+(rest.length+1+1) = k+2+rest.length by omega] at walk
    exact Phase.even_pair (off := false) pos ha.2 hb.2 ha.1 (middle ok (by omega) walk)
  | append left right ih ig =>
    obtain ⟨first,second,eq⟩ := matchWord.split
    rw [eq,length_append,← Nat.add_assoc] at walk
    rw [eq,append_assoc]
    exact ih first pos (ig second (by omega) walk)

private theorem ending {rem : Nat} {evens slots : List Nat} (small : rem < 4)
    (matched : MatchesParities evens (replicate rem .e))
    (test : (∀ size ∈ slots, Even size) ∨
      ((∀ size ∈ slots, size%2 = 1) ∧
        ((rem%2 = 0 ∧ slots.length%2 = 0) ∨
          (rem = 1 ∧ (slots.length = 3 ∨ slots.length = 4))))) :
    Chain n k (evens ++ slots) := by
  have pos (size : Nat) (mem : size ∈ evens) : Even size := by
    have eq := mem_map_of_mem (f := parityOf) mem
    rw [matched.2.2] at eq
    have hp := matched.2.1 size mem
    exact ⟨hp,(parityOf_even_pos hp (eq_of_mem_replicate eq)).2⟩
  have len := matched.1
  rw [length_replicate] at len
  rcases test with all | ⟨odd, (⟨even,par⟩ | ⟨one,hook⟩)⟩
  · exact Chain.evens _ _ _ (fun size mem => (mem_append.mp mem).elim (pos size) (all size))
  · match evens with
    | [] => simpa using Chain.prepend_odds (n := n) (k := k) (ws := []) slots Reach.stop odd
    | [aa,bb] => exact Chain.even_pair_odds n k aa bb slots (pos aa (by simp)) (pos bb (by simp)) par odd
    | [_] | _::_::_::_ => simp only [length_cons,length_nil] at len; omega
  · match evens, slots with
    | [aa], [bb,cc,dd] =>
      exact eooo _ _ (pos aa (by simp)) (odd bb (by simp)) (odd cc (by simp)) (odd dd (by simp))
    | [aa], [bb,cc,dd,ee] =>
      exact eooow _ _ ee (pos aa (by simp)) (odd bb (by simp)) (odd cc (by simp)) (odd dd (by simp))
    | [], _ | _::_::_, _ => simp only [length_cons,length_nil] at len; omega
    | [_], [] | [_], [_] | [_], [_,_] | [_], _::_::_::_::_::_ =>
      simp only [length_cons,length_nil] at hook; omega

variable {T : RootedH3Tree}
private abbrev weightOf (star : V T) := (third star).length
private abbrev Row (T : RootedH3Tree) := V T × List (V T)
private def sizes (item : Row T) := item.2.map weightOf
private def valid (items : List (Row T)) := ∀ item ∈ items, item.2.Perm (active item.1)

private theorem toPerm {α : Type} {xs ys : List α} (perm : LPerm xs ys) : xs.Perm ys := by
  induction perm with
  | nil => exact .nil
  | cons val _ ih => exact ih.cons val
  | swap _ _ _ => exact .swap _ _ _
  | trans _ _ ih ig => exact ih.trans ig

private theorem reorderStars {before after : List (List Nat)} (perm : LPermStars before after)
    (items : List (Row T)) (good : valid items) (eq : items.map sizes = before) :
    ∃ data : List (Row T), data.map Prod.fst = items.map Prod.fst ∧ valid data ∧ data.map sizes = after := by
  induction perm generalizing items with
  | nil => exact ⟨items,rfl,good,eq⟩
  | cons head _ ih =>
    cases items with
    | nil => simp at eq
    | cons item items =>
      obtain ⟨fst,snd⟩ := List.cons.inj eq
      have part := (toPerm head).symm
      rw [← fst,sizes] at part
      obtain ⟨stars,pr,word⟩ := route part
      obtain ⟨data,roots,ok,rest⟩ := ih items (fun x hx => good x (by simp [hx])) snd
      refine ⟨(item.1,stars) :: data, by simp [roots], ?_, by simp [rest,sizes,word]⟩
      intro row mem
      rcases mem_cons.mp mem with rfl | mem
      · exact pr.trans (good item (by simp))
      · exact ok row mem

private theorem reorderRows {before after : List (List Nat)} (perm : BranchEquiv before after)
    (items : List (Row T)) (good : valid items) (eq : items.map sizes = before) :
    ∃ data : List (Row T), (data.map Prod.fst).Perm (items.map Prod.fst) ∧ valid data ∧
      data.map sizes = after := by
  induction perm generalizing items with
  | refl => exact ⟨items,.refl _,good,eq⟩
  | perm rows =>
    have part := (toPerm rows).symm
    rw [← eq] at part
    obtain ⟨data,pr,word⟩ := route part
    exact ⟨data,pr.map _,fun item mem => good item (pr.mem_iff.mp mem),word⟩
  | permStars stars =>
    obtain ⟨data,pr,ok,word⟩ := reorderStars stars items good eq
    exact ⟨data,.of_eq pr,ok,word⟩
  | trans _ _ ih ig =>
    obtain ⟨mid,pr,ok,word⟩ := ih items good eq
    obtain ⟨data,ps,done,final⟩ := ig mid ok word
    exact ⟨data,ps.trans pr,done,final⟩

private theorem owner (root star : V T) (mem : star ∈ active root) : star.parent = root :=
  children_parent root star (mem_append.mpr (.inl mem))

private theorem positive (root star : V T) (mem : star ∈ active root) : 0 < weightOf star := by
  cases root <;> simp [active] at mem
  rename_i idx
  obtain ⟨_,_,rfl⟩ := mem
  simp only [weightOf,third,length_map,length_finRange]
  exact T.branchesA[idx].stars_pos _ (List.getElem_mem _)

private theorem flattenRows (items : List (Row T)) (ok : valid items) :
    (items.flatMap Prod.snd).Perm ((items.map Prod.fst).flatMap active) ∧
    (items.flatMap Prod.snd).map H3Vertex.parent = pay (items.map Prod.fst) (fun x => (active x).length) ∧
    (items.flatMap Prod.snd).map weightOf = (items.map sizes).flatten := by
  induction items with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | cons item items ih =>
    obtain ⟨pr,parents,eq⟩ := ih (fun x hx => ok x (by simp [hx]))
    have part := ok item (by simp)
    have same : item.2.map H3Vertex.parent = replicate (active item.1).length item.1 := by
      rw [← part.length_eq]
      exact map_eq_replicate_iff.mpr (fun star mem => owner _ _ (part.mem_iff.mp mem))
    simp only [flatMap_cons,map_cons,map_append,same,parents,eq,flatten_cons]
    exact ⟨part.append pr,rfl,rfl⟩

def oddActive (root : V T) := decide ((active root).length % 2 = 1)
def branches (xs : List (V T)) := xs.map (fun root => (active root).map weightOf)

def completeRow (root : V T) := decide ((terminal root).length = 0)

def UniformEnd (count : Nat) (layers : List (V T)) :=
  (∀ star ∈ layers, weightOf star % 2 = 0) ∨
    ((∀ star ∈ layers, weightOf star % 2 = 1) ∧
      (count%2 = 0 ∨ (count = 1 ∧ layers.length = 4)))

def Boundary (outer inner : List (List Nat)) (layers : List (V T)) : Prop :=
  ∃ left right word rem tail, BranchEquiv outer left ∧ BranchEquiv inner right ∧
    parFlat (left ++ right) = word ++ (replicate rem .e ++ replicate tail .o) ∧
    OddPrefix word ∧ rem < 4 ∧
    ((tail = 0 ∧ ∀ star ∈ layers, weightOf star % 2 = 0) ∨
      ((∀ star ∈ layers, weightOf star % 2 = 1) ∧
        ((rem%2 = 0 ∧ (tail+layers.length)%2 = 0) ∨
          (rem = 1 ∧ (tail+layers.length = 3 ∨ tail+layers.length = 4)) ∨ rem = 0)))

def Test (T : RootedH3Tree) : Prop :=
  let first := (roots T).filter oddActive
  let layers := ((roots T).filter fun root => !oddActive root).flatMap active
  let outer := branches (first.filter completeRow)
  let inner := branches (first.filter fun root => !completeRow root)
  ((outer = [] ∨ inner = []) ∧ UniformEnd (countPar .e (parFlat (outer ++ inner))) layers) ∨
    Boundary outer inner layers

private theorem evenLength (xs : List (V T)) (ok : ∀ root ∈ xs, (active root).length%2 = 0) :
    (xs.flatMap active).length%2 = 0 := by
  induction xs with
  | nil => rfl
  | cons root xs ih =>
    have := ok root (by simp)
    have := ih (fun x hx => ok x (by simp [hx]))
    rw [flatMap_cons,length_append]; omega

private theorem normalize {outer inner : List (List Nat)} {later : List (V T)}
    (odd : ∀ sizes ∈ outer ++ inner, sizes.length%2 = 1)
    (even : ∀ root ∈ later, (active root).length%2 = 0)
    (test : ((outer = [] ∨ inner = []) ∧
      UniformEnd (countPar .e (parFlat (outer ++ inner))) (later.flatMap active)) ∨
      Boundary outer inner (later.flatMap active)) : Boundary outer inner (later.flatMap active) := by
  rcases test with ⟨one,uniform⟩ | done
  · obtain ⟨rows,word,rem,eq,_,flat,blocks,small,par⟩ := oddBranches_lemma21_blocks _ odd
    have count := eq.countPar_eq .e
    rw [flat,countPar_append,countPar_replicate,ite_eq_left rfl] at count
    obtain ⟨left,right,pl,pr,rfl⟩ : ∃ left right, BranchEquiv outer left ∧
        BranchEquiv inner right ∧ rows = left ++ right := by
      rcases one with rfl | rfl
      · exact ⟨[],rows,.refl _,eq,rfl⟩
      · rw [append_nil] at eq
        exact ⟨rows,[],eq,.refl _,(append_nil _).symm⟩
    refine ⟨_,_,word,rem,0,pl,pr,by simpa using flat,blocks,small,?_⟩
    rcases uniform with all | ⟨all,ok⟩
    · exact .inl ⟨rfl,all⟩
    · have := evenLength later even
      exact .inr ⟨all,by omega⟩
  · exact done

private theorem arrange {rows : List (List Nat)} (xs : List (V T))
    (eq : BranchEquiv (branches xs) rows) :
    ∃ items : List (Row T), (items.map Prod.fst).Perm xs ∧ valid items ∧ items.map sizes = rows := by
  let original := xs.map (fun root => (root,active root))
  obtain ⟨items,pr,good,layout⟩ := reorderRows eq original (by
    intro item mem
    obtain ⟨_,_,rfl⟩ := mem_map.mp mem
    exact .refl _) (by simp [original,sizes,branches,Function.comp_def])
  exact ⟨items,by simpa [original,Function.comp_def] using pr,good,layout⟩

private theorem terminalZero (root leaf : V T) (mem : leaf ∈ terminal root) : weightOf leaf = 0 := by
  cases root <;> simp [terminal] at mem <;> obtain ⟨_,_,rfl⟩ := mem <;> rfl

theorem normal_layers (center : T.centerLeaves = 0) (degree : (roots T).length%2 = 1)
    (len : ∀ root ∈ roots T, (children root).length%2 = 1) (test : Test T) : Zero T := by
  let first := (roots T).filter oddActive
  let later := (roots T).filter fun root => !oddActive root
  let le := fun x y : V T => decide ((active y).length ≤ (active x).length)
  let sorted := later.mergeSort le
  have split : (first ++ later).Perm (roots T) := filter_append_perm _ _
  have ps : sorted.Perm later := mergeSort_perm _ _
  have ordered : sorted.Pairwise (fun x y => (active y).length ≤ (active x).length) := by
    have hs := pairwise_mergeSort (le := le) (by simp [le]; intros; omega) (by simp [le]; intros; omega) later
    simpa [le, sorted] using hs
  have odd (root : V T) (mem : root ∈ first) : (active root).length%2 = 1 :=
    of_decide_eq_true (mem_filter.mp mem).2
  have even (root : V T) (mem : root ∈ later) : (active root).length%2 = 0 := by
    have := (mem_filter.mp mem).2
    simp [oddActive] at this
    omega
  let outer := first.filter completeRow
  let inner := first.filter fun root => !completeRow root
  have partition : (outer ++ inner).Perm first := filter_append_perm _ _
  obtain ⟨left,right,word,rem,tail,pl,pi,flat,blocks,small,uniform⟩ :=
    normalize (outer := branches outer) (inner := branches inner) (by
      intro sizes mem
      rw [← show branches (outer ++ inner) = branches outer ++ branches inner by simp [branches]] at mem
      obtain ⟨root,hr,rfl⟩ := mem_map.mp mem
      rw [length_map]; exact odd root (partition.mem_iff.mp hr)) even test
  obtain ⟨front,pf,gf,lf⟩ := arrange outer pl
  obtain ⟨back,pb,gb,lb⟩ := arrange inner pi
  let items := front ++ back
  let early := front.map Prod.fst
  let returning := back.map Prod.fst
  have pe : (early ++ returning).Perm first := (pf.append pb).trans partition
  have rootsPerm := (pe.append ps).trans split
  obtain ⟨stars,owned,bills⟩ := flattenRows items (fun item mem =>
    (mem_append.mp mem).elim (gf item) (gb item))
  rw [show items.map Prod.fst = early ++ returning from map_append] at stars owned
  rw [show items.map sizes = left ++ right by simp [items,lf,lb]] at bills
  obtain ⟨path,pp,run⟩ := layers_spec (fun root mem => even root (ps.mem_iff.mp mem)) ordered
  have mapped : path.Perm ((sorted.flatMap active).map H3Vertex.parent) := by
    rw [parents owner]; exact pp
  obtain ⟨slots,perm,visit⟩ := route mapped
  have layerPerm := perm.trans (ps.flatMap_right active)
  have own (root leaf : V T) (mem : leaf ∈ terminal root) :=
    children_parent root leaf (mem_append.mpr (.inr mem))
  refine MixedRow.zero_scheduled id terminal terminalZero own early returning [] sorted terminal
    ?_ ?_ ?_ center (by simp) (by simp) ?_ ?_ own (by simpa using rootsPerm) degree
  · apply eq_nil_iff_forall_not_mem.mpr
    intro leaf mem
    obtain ⟨root,hr,hm⟩ := mem_flatMap.mp mem
    have zero := of_decide_eq_true (mem_filter.mp (pf.mem_iff.mp hr)).2
    exact Nat.ne_of_gt (length_pos_of_mem hm) zero
  · intro root mem
    obtain ⟨hr,nz⟩ := mem_filter.mp (pb.mem_iff.mp mem)
    have size := len root (mem_filter.mp hr).1
    have := odd root hr
    have nonzero : (terminal root).length ≠ 0 := by simpa [completeRow] using nz
    change 0 < (terminal root).length ∧ (terminal root).length%2 = 0
    rw [children,length_append] at size; omega
  · refine ⟨items.flatMap Prod.snd ++ slots,?_,?_,?_⟩
    · rw [map_id,← flatMap_append]
      apply Perm.trans _ (distribute active terminal _)
      rw [show ((early ++ returning) ++ sorted).flatMap active =
        (early ++ returning).flatMap active ++ sorted.flatMap active from flatMap_append]
      exact (stars.append perm).append_right _
    · intro rank start span
      rw [map_id] at span
      obtain ⟨firstSpan,last⟩ := span_append.mp span
      have out := sweep firstSpan (fun x hx => odd x (pe.mem_iff.mp hx))
      rw [map_append,owned,visit]
      exact out.join (run rank _ last)
    · intro total start pos
      rw [map_append,bills]
      have matchWord : MatchesParities (left ++ right).flatten
          (word ++ (replicate rem .e ++ replicate tail .o)) := by
        refine ⟨by rw [← flat,parFlat,length_map],?_,flat⟩
        intro value mem
        rw [← bills] at mem
        obtain ⟨star,hm,rfl⟩ := mem_map.mp mem
        obtain ⟨root,_,hs⟩ := mem_flatMap.mp (stars.mem_iff.mp hm)
        exact positive root star hs
      obtain ⟨pre,last,join⟩ := matchWord.split
      obtain ⟨evens,odds,splitLast⟩ := last.split
      rw [join,splitLast,append_assoc,append_assoc]
      apply prepend blocks pre pos
      have olen := odds.1
      rw [length_replicate (n := tail)] at olen
      rcases uniform with ⟨rfl,all⟩ | ⟨all,ok⟩
      · rw [eq_nil_of_length_eq_zero olen,nil_append]
        apply ending small evens
        left
        intro value mem
        obtain ⟨star,hm,rfl⟩ := mem_map.mp mem
        obtain ⟨root,_,hs⟩ := mem_flatMap.mp (layerPerm.mem_iff.mp hm)
        exact ⟨positive root star hs,all star (layerPerm.mem_iff.mp hm)⟩
      · have allOdd : ∀ value ∈ (((left ++ right).flatten.drop word.length).drop
            (replicate rem StarParity.e).length ++ slots.map weightOf), value%2 = 1 := by
          intro value mem
          rcases mem_append.mp mem with hm | hm
          · have eq := mem_map_of_mem (f := parityOf) hm
            rw [odds.2.2] at eq
            exact (parityOf_odd (eq_of_mem_replicate eq)).2
          · obtain ⟨star,member,rfl⟩ := mem_map.mp hm
            exact all star (layerPerm.mem_iff.mp member)
        rcases ok with ok | ok | zero
        · exact ending small evens (.inr ⟨allOdd,.inl ⟨ok.1,by
            rw [length_append,olen,length_map,layerPerm.length_eq]; exact ok.2⟩⟩)
        · exact ending small evens (.inr ⟨allOdd,.inr ⟨ok.1,by
            rw [length_append,olen,length_map,layerPerm.length_eq]; exact ok.2⟩⟩)
        · subst rem
          rw [emptyWord evens,nil_append]
          simpa using Chain.prepend_odds (n := total)
            (k := start+((left ++ right).flatten.take word.length).length) (ws := []) _ Reach.stop allOdd
  · intro root mem
    obtain ⟨inRoots,_⟩ := mem_filter.mp (ps.mem_iff.mp mem)
    have size := len root inRoots
    have := even root (ps.mem_iff.mp mem)
    rw [children,length_append] at size; omega
  · intro leaf mem
    obtain ⟨root,_,hm⟩ := mem_flatMap.mp mem
    exact terminalZero root leaf hm

end Hook
end GracefulDiam6.SD62.Ranks

namespace GracefulDiam6.SD62

def NormalLayers (tree : RootedH3Tree) : Prop :=
  (∃ bit, UniformStars tree bit) ∨ Ranks.Hook.Test tree

theorem four_normal_layers (tree : Diam6Tree) (hyp : Hyp tree) (center : tree.centerLeaves = 4)
    (test : NormalLayers {tree.toRootedH3Tree with centerLeaves := 0}) : Result tree := by
  rcases test with ⟨_,uniform⟩ | layers
  · exact four_uniform tree hyp center uniform
  · exact four_core tree hyp center (fun zero degree len => Ranks.Hook.normal_layers zero degree len layers)

namespace HookFamily
open Ranks Hook List

def returning (parameters : Nat × Nat) : BranchA :=
  ⟨2*parameters.2+2,[2*parameters.1+1],by simp,by simp⟩

def singleton (size : Nat) : BranchA := ⟨0,[2*size+1],by simp,by simp⟩

def five (first second left even right : Nat) (inner₁ inner₂ : Nat × Nat) : Diam6Tree where
  branchesA := [singleton first, singleton second,
    ⟨0,[2*left+1,2*even+2,2*right+1],by simp,by simp⟩,returning inner₁,returning inner₂]
  starsB := []
  starsB_pos := by simp
  centerLeaves := 4
  m_ge_two := by simp

private theorem oddParity (value : Nat) : parityOf (2*value+1) = .o := by
  unfold parityOf; split <;> first | rfl | omega

private theorem evenParity (value : Nat) : parityOf (2*value+2) = .e := by
  unfold parityOf; split <;> first | rfl | omega

theorem witness (first second left even right : Nat) (inner₁ inner₂ : Nat × Nat) :
    Hyp (five first second left even right inner₁ inner₂) ∧
    Result (five first second left even right inner₁ inner₂) := by
  have hyp : Hyp (five first second left even right inner₁ inner₂) := by
    simp [Hyp,degree,evenRows,five,singleton,returning,BranchA.numL2] <;> omega
  let S : RootedH3Tree := { (five first second left even right inner₁ inner₂).toRootedH3Tree with centerLeaves := 0 }
  let r0 : V S := .aRoot ⟨0, by simp [S, five]⟩
  let r1 : V S := .aRoot ⟨1, by simp [S, five]⟩
  let r2 : V S := .aRoot ⟨2, by simp [S, five]⟩
  let r3 : V S := .aRoot ⟨3, by simp [S, five]⟩
  let r4 : V S := .aRoot ⟨4, by simp [S, five]⟩
  have hRoots : roots S = [r0, r1, r2, r3, r4] := rfl
  have ho0 : oddActive r0 = true := rfl
  have ho1 : oddActive r1 = true := rfl
  have ho2 : oddActive r2 = true := by
    unfold oddActive active; rw [length_map, length_finRange]
    change decide (3 % 2 = 1) = true; simp
  have ho3 : oddActive r3 = true := rfl
  have ho4 : oddActive r4 = true := rfl
  have hc0 : completeRow r0 = true := rfl
  have hc1 : completeRow r1 = true := rfl
  have hc2 : completeRow r2 = true := rfl
  have hc3 : completeRow r3 = false := by
    unfold completeRow terminal; rw [length_map, length_finRange]
    change decide (2 * inner₁.2 + 2 = 0) = false; simp
  have hc4 : completeRow r4 = false := by
    unfold completeRow terminal; rw [length_map, length_finRange]
    change decide (2 * inner₂.2 + 2 = 0) = false; simp
  have hOdd : (roots S).filter oddActive = [r0, r1, r2, r3, r4] := by
    rw [hRoots]; simp [List.filter, ho0, ho1, ho2, ho3, ho4]
  have hNoLayers : (roots S).filter (fun root => !oddActive root) = [] := by
    rw [hRoots]; simp [List.filter, ho0, ho1, ho2, ho3, ho4]
  have hComp : ((roots S).filter oddActive).filter completeRow = [r0, r1, r2] := by
    rw [hOdd]; simp [List.filter, hc0, hc1, hc2, hc3, hc4]
  have hRet : ((roots S).filter oddActive).filter (fun root => !completeRow root) = [r3, r4] := by
    rw [hOdd]; simp [List.filter, hc0, hc1, hc2, hc3, hc4]
  have hRow (i : Fin S.branchesA.length) :
      (active (H3Vertex.aRoot i)).map weightOf = S.branchesA[i].stars := by
    unfold active weightOf third
    rw [map_map]
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp
  refine ⟨hyp, four_normal_layers _ hyp rfl (.inr (.inr ?_))⟩
  refine ⟨_,_,replicate 3 .o,1,3,.refl _,.refl _,?_,OddPrefix.odds 3,by decide,
    .inr ⟨?_,.inr (.inl ⟨rfl,.inl (by change 3 + ((roots S).filter (fun root => !oddActive root) |>.flatMap active).length = 3; rw [hNoLayers]; rfl)⟩)⟩⟩
  · change parFlat (branches (((roots S).filter oddActive).filter completeRow) ++
        branches (((roots S).filter oddActive).filter (fun root => !completeRow root))) = _
    rw [hComp, hRet]
    simp only [branches, map_cons, map_nil, cons_append, nil_append, r0, r1, r2, r3, r4, hRow]
    change parFlat [[2*first+1], [2*second+1], [2*left+1, 2*even+2, 2*right+1],
      [2*inner₁.1+1], [2*inner₂.1+1]] = _
    simp [parFlat, oddParity, evenParity, replicate_succ]
  · intro star mem
    change star ∈ ((roots S).filter (fun root => !oddActive root)).flatMap active at mem
    rw [hNoLayers] at mem
    exact False.elim (not_mem_nil (a := star) mem)

end HookFamily

end GracefulDiam6.SD62
