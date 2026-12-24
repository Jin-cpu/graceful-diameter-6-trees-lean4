import GracefulDiam6.Superdock62Pairs

/-! Mixed rows with arbitrarily many odd stars and terminal leaves.
    Pairing successive rows handles their positive stars. A separate closed
    return assigns all terminal leaves that were not used as initial slots. -/
namespace GracefulDiam6.SD62
open Ranks

/-- Positive stars built from single odd sizes and blocks of four even sizes. -/
inductive StarBlocks (T : RootedH3Tree) : List (V T) → Prop where
  | nil : StarBlocks T []
  | odd {x : V T} {xs : List (V T)} : (third x).length % 2 = 1 →
      StarBlocks T xs → StarBlocks T (x :: xs)
  | four {a b c d : V T} {xs : List (V T)} :
      (0 < (third a).length ∧ (third a).length % 2 = 0) →
      (0 < (third b).length ∧ (third b).length % 2 = 0) →
      (0 < (third c).length ∧ (third c).length % 2 = 0) →
      (0 < (third d).length ∧ (third d).length % 2 = 0) →
      StarBlocks T xs → StarBlocks T (a :: b :: c :: d :: xs)

namespace StarBlocks
variable {T : RootedH3Tree} {xs ys : List (V T)}

theorem of_odds (xs : List (V T)) (h : ∀ x ∈ xs, (third x).length % 2 = 1) :
    StarBlocks T xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .odd (h x (by simp)) (ih (by simp_all))

theorem of_evens (xs : List (V T)) (len : xs.length % 4 = 0)
    (h : ∀ x ∈ xs, 0 < (third x).length ∧ (third x).length % 2 = 0) :
    StarBlocks T xs := by
  match xs with
  | [] => exact .nil
  | [a] | [a,b] | [a,b,c] => simp at len
  | a :: b :: c :: d :: rest =>
    exact .four (h a (by simp)) (h b (by simp)) (h c (by simp)) (h d (by simp))
      (of_evens rest (by simp only [List.length_cons] at len; omega)
        (by intro x hx; exact h x (by simp [hx])))

theorem append (h : StarBlocks T xs) (g : StarBlocks T ys) : StarBlocks T (xs ++ ys) := by
  induction h with
  | nil => exact g
  | odd e _ ih => exact .odd e ih
  | four a b c d _ ih => exact .four a b c d ih

theorem reverse (h : StarBlocks T xs) : StarBlocks T xs.reverse := by
  induction h with
  | nil => exact .nil
  | odd e _ ih => simpa only [List.reverse_cons] using ih.append (.odd e .nil)
  | four a b c d _ ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using
      ih.append (.four d c b a .nil)

theorem prepend (h : StarBlocks T xs) {n k : Nat} {ws : List Nat}
    (last : Chain n (k+xs.length) ws) :
    Chain n k ((xs.map fun x => (third x).length) ++ ws) := by
  induction h generalizing k with
  | nil => simpa using last
  | @odd x xs e h ih =>
    have tail := ih (k := k+1) (by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using last)
    simpa only [List.map_cons, List.cons_append] using tail.prepend_odd e
  | @four a b c d xs ha hb hc hd h ih =>
    have tail := ih (k := k+4) (by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using last)
    have step := Chain.prepend_four (qs := [(third a).length, (third b).length,
      (third c).length, (third d).length]) tail (by simp)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv;
          rcases hv with rfl | rfl | rfl | rfl <;> assumption)
    simpa only [List.map_cons, List.cons_append, List.nil_append] using step

end StarBlocks

structure MixedRow (T : RootedH3Tree) where
  root : V T
  prefixStars : List (V T)
  oddStar : V T
  evenStar : V T
  leaf : V T
  extra : List (V T)
  layout : (prefixStars ++ [oddStar, evenStar, leaf] ++ extra).Perm (children root)
  prefix_even : prefixStars.length % 2 = 0
  prefix_blocks : StarBlocks T prefixStars
  odd_size : (third oddStar).length % 2 = 1
  even_size : 0 < (third evenStar).length ∧ (third evenStar).length % 2 = 0
  leaf_size : (third leaf).length = 0
  extra_even : extra.length % 2 = 0
  extra_zero : ∀ x ∈ extra, (third x).length = 0

namespace MixedRow
variable {T : RootedH3Tree}

def forward (b : MixedRow T) := b.prefixStars ++ [b.oddStar,b.evenStar,b.leaf]
def backward (b : MixedRow T) := b.forward.reverse

theorem backward_eq (b : MixedRow T) :
    b.backward = [b.leaf,b.evenStar,b.oddStar] ++ b.prefixStars.reverse := by
  simp [backward, forward]

theorem forward_parent (b : MixedRow T) (x : V T) (hx : x ∈ b.forward) : x.parent = b.root :=
  children_parent b.root x (b.layout.mem_iff.mp (List.mem_append.mpr (.inl hx)))

theorem extra_parent (b : MixedRow T) (x : V T) (hx : x ∈ b.extra) : x.parent = b.root :=
  children_parent b.root x (b.layout.mem_iff.mp (List.mem_append.mpr (.inr hx)))

theorem forward_parents (b : MixedRow T) :
    b.forward.map H3Vertex.parent = List.replicate b.forward.length b.root :=
  List.map_eq_replicate_iff.mpr b.forward_parent

theorem backward_parents (b : MixedRow T) :
    b.backward.map H3Vertex.parent = List.replicate b.forward.length b.root := by
  rw [backward, List.map_reverse, b.forward_parents, List.reverse_replicate]

def arrangement : List (MixedRow T) → List (V T)
  | [] => []
  | [b] => b.forward
  | b :: c :: bs => b.forward ++ c.backward ++ arrangement bs

theorem arrangement_perm (bs : List (MixedRow T)) :
    (arrangement bs).Perm (bs.flatMap forward) := by
  match bs with
  | [] => exact .nil
  | [b] => simp [arrangement]
  | b :: c :: bs =>
    simpa only [arrangement, backward, List.flatMap_cons, List.append_assoc] using
      ((List.Perm.refl b.forward).append (List.reverse_perm c.forward)).append
        (arrangement_perm bs)

theorem arrangement_parents (bs : List (MixedRow T)) :
    (arrangement bs).map H3Vertex.parent =
      bs.flatMap (fun b => List.replicate b.forward.length b.root) := by
  match bs with
  | [] => rfl
  | [b] => simp [arrangement, b.forward_parents]
  | b :: c :: bs =>
    simp only [arrangement, List.map_append, b.forward_parents, c.backward_parents,
      arrangement_parents bs, List.flatMap_cons, List.append_assoc]

theorem arrangement_children (bs : List (MixedRow T)) :
    (arrangement bs ++ bs.flatMap extra).Perm ((bs.map root).flatMap children) := by
  have rows : (bs.flatMap (fun b => b.forward ++ b.extra)).Perm
      ((bs.map root).flatMap children) := by
    induction bs with
    | nil => exact .nil
    | cons b bs ih =>
      exact b.layout.append ih
  exact ((arrangement_perm bs).append_right _).trans ((distribute forward extra bs).trans rows)

private theorem row_sweep {α : Type} (root : α → V T) (slots : α → List (V T))
    (odd : ∀ b, (slots b).length % 2 = 1) {r : V T → Nat} {k : Nat} (bs : List α)
    (sp : Span (r ∘ root) k bs) :
    Run r k (k+bs.length)
      (bs.flatMap fun b => List.replicate (slots b).length (root b)) := by
  induction bs generalizing k with
  | nil => exact .nil _
  | cons b bs ih =>
    rw [Span] at sp
    have first := sweep (xs := [(root b)]) (r := r) (k := k)
      (by exact ⟨sp.1, trivial⟩) (w := fun _ => (slots b).length)
      (by intro x hx; exact odd b)
    have last := ih sp.2
    simpa only [List.flatMap_cons, pay, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_cons, List.length_nil,
      show k+1+bs.length = k+(bs.length+1) by omega] using first.join last

private theorem span_map {α β : Type} {r : β → Nat} {f : α → β} {k : Nat} {xs : List α}
    (s : Span r k (xs.map f)) : Span (r ∘ f) k xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih => exact ⟨s.1, ih s.2⟩

theorem slot_sweep {α : Type} (root : α → V T) (slots : α → List (V T))
    (odd : ∀ b, (slots b).length % 2 = 1) (bs : List α) {r : V T → Nat} {k : Nat}
    (s : Span r k (bs.map root)) :
    Run r k (k+bs.length) (bs.flatMap fun b => List.replicate (slots b).length (root b)) :=
  row_sweep root slots odd bs (span_map s)

theorem arrangement_run (bs : List (MixedRow T)) {r : V T → Nat} {k : Nat}
    (s : Span r k (bs.map root)) :
    Run r k (k+bs.length) ((arrangement bs).map H3Vertex.parent) := by
  rw [arrangement_parents]
  apply slot_sweep root forward _ bs s
  intro b
  simp only [forward, List.length_append, List.length_cons, List.length_nil]
  have := b.prefix_even
  omega

theorem arrangement_chain (bs : List (MixedRow T)) (n k : Nat) :
    Chain n k ((arrangement bs).map fun x => (third x).length) := by
  match bs with
  | [] => exact Reach.stop
  | [b] =>
    have h := Chain.mixed_single n (k+b.prefixStars.length) _ _ b.odd_size b.even_size
    have step := b.prefix_blocks.prepend h
    simpa only [arrangement, forward, List.map_append, List.map_cons,
      List.map_nil, b.leaf_size] using step
  | b :: c :: bs =>
    have h := arrangement_chain bs n (k+b.prefixStars.length+6+c.prefixStars.length)
    have back := c.prefix_blocks.reverse.prepend
      (k := k+b.prefixStars.length+6)
      (by simpa only [List.length_reverse] using h)
    have middle := back.prepend_mixed_pair b.odd_size c.odd_size b.even_size c.even_size
    have step := b.prefix_blocks.prepend middle
    simpa only [arrangement, forward, backward_eq, List.map_append, List.map_cons,
      List.map_nil, b.leaf_size, c.leaf_size, List.append_assoc,
      List.cons_append, List.nil_append] using step

private theorem third_parent (x y : V T) (hy : y ∈ third x) : y.parent = x := by
  cases x <;> simp [third] at hy
  obtain ⟨i, _, rfl⟩ := hy
  rfl

private theorem zero_thirds (xs : List (V T)) (h : ∀ x ∈ xs, (third x).length = 0) :
    xs.flatMap third = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hy
  rw [List.eq_nil_of_length_eq_zero (h x hx)] at hm
  simp at hm

/-- A prefix may permute its own slots, as long as their owner sequence is
    unchanged and every continuation at the normal corner remains possible. -/
def NormalFront (front : List (V T)) : Prop :=
  ∃ us : List (V T), us.Perm (front.flatMap children) ∧
    us.map H3Vertex.parent = pay front (fun x => (children x).length) ∧
    ∀ n k ws, 0 < k → Chain n (k+us.length) ws →
      Chain n k (us.map (fun x => (third x).length) ++ ws)

theorem normal_of_odd (front : List (V T))
    (loads : ∀ y ∈ front.flatMap children, (third y).length % 2 = 1) : NormalFront front := by
  refine ⟨_,.refl _,parents children_parent _,?_⟩
  intro n k ws hk h
  apply Chain.prepend_odds
  · rw [List.length_map]; exact h
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact loads y hy

/-- Assemble an ordered list of rows followed by a final group whose
    terminal children are paid after a closed return. The slot walk may
    visit the final group provided it comes back to the same rank. -/
theorem zero_prefixed {α : Type} (root : α → V T) (extra : α → List (V T))
    (extra_zero : ∀ b, ∀ x ∈ extra b, (third x).length = 0)
    (extra_parent : ∀ b, ∀ x ∈ extra b, x.parent = root b)
    (early late : List α) (front shallow : List (V T)) (finish : V T → List (V T))
    (no_early : early.flatMap extra = [])
    (late_positive : ∀ b ∈ late, 0 < (extra b).length ∧ (extra b).length % 2 = 0)
    (arrange : ∃ slots : List (V T),
      (slots ++ ((early ++ late).flatMap extra ++ shallow.flatMap finish)).Perm
        (((early ++ late).map root ++ shallow).flatMap children) ∧
      (∀ {r k}, Span r k ((early ++ late).map root ++ shallow) →
        Run r k (k+(early ++ late).length) (slots.map H3Vertex.parent)) ∧
      ∀ n k, 0 < k → Chain n k (slots.map fun x => (third x).length))
    (hc : T.centerLeaves = 0)
    (front_odd : ∀ x ∈ front, (children x).length % 2 = 1)
    (loads : NormalFront front)
    (shallow_odd : ∀ x ∈ shallow, (finish x).length % 2 = 1)
    (leaves : ∀ y ∈ shallow.flatMap finish, (third y).length = 0)
    (own : ∀ x, ∀ y ∈ finish x, y.parent = x)
    (pr : (front ++ (early ++ late).map root ++ shallow).Perm (roots T))
    (odd : (roots T).length % 2 = 1) : Zero T := by
  obtain ⟨fst,fp,fo,fstep⟩ := loads
  let rows := early ++ late
  let rs := front ++ rows.map root ++ shallow
  obtain ⟨middle, layout, run_slots, seed_slots⟩ := arrange
  let slots := fst ++ middle
  let extras := rows.flatMap extra
  let rest := (extras ++ shallow.flatMap finish) ++ slots.flatMap third
  have roots_perm : rs.Perm (roots T) := pr
  have odd_roots : rs.length % 2 = 1 := by rw [roots_perm.length_eq]; exact odd
  have extras_third : extras.flatMap third = [] := by
    apply zero_thirds
    intro x hx
    obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp hx
    exact extra_zero b x he
  have cp : (slots ++ (extras ++ shallow.flatMap finish)).Perm (rs.flatMap children) := by
    simpa only [slots, rs, extras, rows, List.flatMap_append, List.append_assoc] using
      (fp.append layout)
  have lp : (slots.flatMap third).Perm ((rs.flatMap children).flatMap third) := by
    simpa only [List.flatMap_append, extras_third, zero_thirds _ leaves, List.append_nil] using cp.flatMap_right third
  have full : (rs ++ slots ++ rest).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    have all := ((cp.append lp).append_left rs).trans
      (by simpa only [List.append_assoc] using
        (children_group rs).trans (roots_perm.flatMap_right row))
    simpa only [rest, List.append_assoc] using all
  have slot_parent : ∀ x ∈ slots, x.parent ∈ rs := by
    intro x hx
    have hm := cp.mem_iff.mp (List.mem_append.mpr (.inl hx))
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp hm
    rw [children_parent v x he]
    exact hv
  have extra_parent_mem : ∀ x ∈ extras ++ shallow.flatMap finish, x.parent ∈ rs := by
    intro x hx
    have hm := cp.mem_iff.mp (List.mem_append.mpr (.inr hx))
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp hm
    rw [children_parent v x he]
    exact hv
  apply realize_remaining (rs := rs) (slots := slots) (rest := rest) (t := front.length + rows.length)
    full (fun x hx => roots_parent x (roots_perm.mem_iff.mp hx)) odd_roots slot_parent
  · intro x hx
    rcases List.mem_append.mp hx with he | he
    · exact List.mem_append.mpr (.inl (extra_parent_mem x he))
    · obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp he
      rw [third_parent v x hm]
      exact List.mem_append.mpr (.inr hv)
  · intro r sr
    obtain ⟨sf, sm⟩ := span_append.mp (span_append.mp sr).1
    rw [Nat.zero_add] at sm
    have first := sweep sf front_odd
    rw [Nat.zero_add] at first
    unfold slots
    rw [List.map_append, fo]
    have post := (span_append.mp sr).2
    rw [Nat.zero_add, List.length_append, List.length_map] at post
    have both : Span r front.length (rows.map root ++ shallow) := by
      apply span_append.mpr
      rw [List.length_map]
      exact ⟨sm, post⟩
    exact first.join (run_slots both)
  · intro n r sr
    have root_span := (span_append.mp sr).1
    have slot_span := (span_append.mp sr).2
    rw [Nat.zero_add] at slot_span
    obtain ⟨left_span, right_span⟩ := span_append.mp root_span
    have row_span := (span_append.mp left_span).2
    rw [Nat.zero_add] at row_span
    have inner_span := (span_append.mp (span_map row_span)).2
    obtain ⟨perm, run⟩ := return_spec late_positive
    have loop := run (r ∘ root) (front.length + early.length) inner_span
    have seed : Chain n rs.length (slots.map fun x => (third x).length) := by
      unfold slots
      rw [List.map_append]
      exact fstep _ _ _ (by omega) (seed_slots n _ (by omega))
    unfold Chain at seed
    have last := sweep right_span shallow_odd
    rw [Nat.zero_add] at last
    have before := last.reach n (by simpa only [rs, List.length_append] using seed)
    have tail := loop.reach n (by
      simpa only [rows, List.length_append, List.length_map, Nat.add_assoc] using before)
    have extra_eq : extras.map H3Vertex.parent = (pay late fun b => (extra b).length).map root := by
      have fn : (fun b : α => (extra b).map H3Vertex.parent) =
          (fun b : α => List.replicate (extra b).length (root b)) := by
        funext b
        exact List.map_eq_replicate_iff.mpr (extra_parent b)
      simp only [extras, rows, List.flatMap_append, no_early, List.nil_append,
        List.map_flatMap, pay, List.map_replicate]
      exact congrArg (fun f => late.flatMap f) fn
    have third_eq : (slots.flatMap third).map (label n ∘ r ∘ H3Vertex.parent) =
        charges n rs.length (slots.map fun x => (third x).length) := by
      calc
        _ = ((slots.flatMap third).map H3Vertex.parent).map (label n ∘ r) := by
          simp only [List.map_map, Function.comp_def]
        _ = _ := by
          rw [parents third_parent, charges_eq slot_span n (fun x => (third x).length)]
    have total_eq : rest.map (label n ∘ r ∘ H3Vertex.parent) =
        (pay late fun b => (extra b).length).map (label n ∘ r ∘ root) ++
          ((pay shallow fun x => (finish x).length).map (label n ∘ r) ++
          charges n rs.length (slots.map fun x => (third x).length)) := by
      simp only [rest, List.map_append, List.append_assoc]
      rw [third_eq]
      have eq := congrArg (fun xs => xs.map (label n ∘ r)) extra_eq
      have extra_labels : extras.map (label n ∘ r ∘ H3Vertex.parent) =
          (pay late fun b => (extra b).length).map (label n ∘ r ∘ root) := by
        simpa only [List.map_map, Function.comp_def] using eq
      have sh_eq := congrArg (fun xs => xs.map (label n ∘ r)) (parents own shallow)
      simp only [List.map_map, Function.comp_def] at sh_eq
      rw [extra_labels]
      simp only [Function.comp_def, sh_eq]
    rw [total_eq]
    have moved := tail.reorder ((perm.map (label n ∘ r ∘ root)).append_right _)
    simpa only [rs, rows, List.length_map, List.length_append, Function.comp_def,
      Nat.add_assoc] using moved

theorem zero_scheduled {α : Type} (root : α → V T) (extra : α → List (V T))
    (extra_zero : ∀ b, ∀ x ∈ extra b, (third x).length = 0)
    (extra_parent : ∀ b, ∀ x ∈ extra b, x.parent = root b)
    (early late : List α) (front shallow : List (V T)) (finish : V T → List (V T))
    (no_early : early.flatMap extra = [])
    (late_positive : ∀ b ∈ late, 0 < (extra b).length ∧ (extra b).length % 2 = 0)
    (arrange : ∃ slots : List (V T),
      (slots ++ ((early ++ late).flatMap extra ++ shallow.flatMap finish)).Perm
        (((early ++ late).map root ++ shallow).flatMap children) ∧
      (∀ {r k}, Span r k ((early ++ late).map root ++ shallow) →
        Run r k (k+(early ++ late).length) (slots.map H3Vertex.parent)) ∧
      ∀ n k, 0 < k → Chain n k (slots.map fun x => (third x).length))
    (hc : T.centerLeaves = 0)
    (front_odd : ∀ x ∈ front, (children x).length % 2 = 1)
    (loads : ∀ y ∈ front.flatMap children, (third y).length % 2 = 1)
    (shallow_odd : ∀ x ∈ shallow, (finish x).length % 2 = 1)
    (leaves : ∀ y ∈ shallow.flatMap finish, (third y).length = 0)
    (own : ∀ x, ∀ y ∈ finish x, y.parent = x)
    (pr : (front ++ (early ++ late).map root ++ shallow).Perm (roots T))
    (odd : (roots T).length % 2 = 1) : Zero T :=
  zero_prefixed root extra extra_zero extra_parent early late front shallow finish no_early
    late_positive arrange hc front_odd (normal_of_odd front loads) shallow_odd leaves own pr odd

/-- Common assembly for odd rows. The extra children are terminal and
    assigned on a closed return, independent of the order of the other slots. -/
theorem zero_with_ends {α : Type} (root : α → V T) (extra : α → List (V T))
    (extra_even : ∀ b, (extra b).length % 2 = 0)
    (extra_zero : ∀ b, ∀ x ∈ extra b, (third x).length = 0)
    (extra_parent : ∀ b, ∀ x ∈ extra b, x.parent = root b)
    (arrange : ∀ rows : List α, ∃ slots : List (V T),
      (slots ++ rows.flatMap extra).Perm ((rows.map root).flatMap children) ∧
      (∀ {r k}, Span r k (rows.map root) →
        Run r k (k+rows.length) (slots.map H3Vertex.parent)) ∧
      ∀ n k, 0 < k → Chain n k (slots.map fun x => (third x).length))
    (bs : List α) (front shallow : List (V T)) (hc : T.centerLeaves = 0)
    (front_odd : ∀ x ∈ front, (children x).length % 2 = 1)
    (loads : ∀ y ∈ front.flatMap children, (third y).length % 2 = 1)
    (shallow_odd : ∀ x ∈ shallow, (children x).length % 2 = 1)
    (leaves : ∀ y ∈ shallow.flatMap children, (third y).length = 0)
    (pr : (front ++ bs.map root ++ shallow).Perm (roots T))
    (odd : (roots T).length % 2 = 1) : Zero T := by
  let p := fun b : α => decide ((extra b).length = 0)
  let early := bs.filter p
  let late := bs.filter fun b => !p b
  let rows := early ++ late
  have rp : rows.Perm bs := List.filter_append_perm p bs
  have no_early : early.flatMap extra = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp hx
    have z : (extra b).length = 0 := of_decide_eq_true (List.mem_filter.mp hb).2
    rw [List.eq_nil_of_length_eq_zero z] at he
    simp at he
  have late_positive : ∀ b ∈ late, 0 < (extra b).length ∧ (extra b).length % 2 = 0 := by
    intro b hb
    have he : (extra b).length ≠ 0 := by simpa [p] using (List.mem_filter.mp hb).2
    exact ⟨by omega, extra_even b⟩
  apply zero_scheduled root extra extra_zero extra_parent early late front shallow children
    no_early late_positive _ hc front_odd loads shallow_odd leaves children_parent
    ((((rp.map root).append_left front).append_right shallow).trans pr) odd
  obtain ⟨vs, perm, walk, seed⟩ := arrange rows
  refine ⟨vs, ?_, ?_, seed⟩
  · simpa only [List.flatMap_append, List.append_assoc, rows] using
      perm.append_right (shallow.flatMap children)
  · intro r k s
    exact walk (span_append.mp s).1

theorem zero_layout {α : Type} (root : α → V T) (extra : α → List (V T))
    (extra_even : ∀ b, (extra b).length % 2 = 0)
    (extra_zero : ∀ b, ∀ x ∈ extra b, (third x).length = 0)
    (extra_parent : ∀ b, ∀ x ∈ extra b, x.parent = root b)
    (arrange : ∀ rows : List α, ∃ slots : List (V T),
      (slots ++ rows.flatMap extra).Perm ((rows.map root).flatMap children) ∧
      (∀ {r k}, Span r k (rows.map root) →
        Run r k (k+rows.length) (slots.map H3Vertex.parent)) ∧
      ∀ n k, 0 < k → Chain n k (slots.map fun x => (third x).length))
    (bs : List α) (hc : T.centerLeaves = 0)
    (pr : (bs.map root).Perm (roots T)) (odd : bs.length % 2 = 1) : Zero T := by
  apply zero_with_ends root extra extra_even extra_zero extra_parent arrange bs [] [] hc
  · simp
  · simp
  · simp
  · simp
  · simpa using pr
  · simpa only [← pr.length_eq, List.length_map] using odd

/-- Every row has a positive odd number of odd stars, 1 modulo 4 positive
    even stars and a positive odd number of terminal children. The prefix
    groups its even stars in blocks of four. All counts are unbounded. -/
theorem zero (bs : List (MixedRow T)) (hc : T.centerLeaves = 0)
    (pr : (bs.map root).Perm (roots T)) (odd : bs.length % 2 = 1) : Zero T :=
  zero_layout root extra extra_even extra_zero extra_parent
    (fun rows => ⟨arrangement rows, arrangement_children rows,
      fun s => arrangement_run rows s, fun n k _ => arrangement_chain rows n k⟩) bs hc pr odd

end MixedRow

/-- Count the three possible sizes of second-level hosts directly on the tree. -/
def oddChildren (x : V T) :=
  (children x).filter fun y => decide ((third y).length % 2 = 1)

def evenChildren (x : V T) :=
  ((children x).filter fun y => !decide ((third y).length % 2 = 1)).filter
    fun y => decide (0 < (third y).length)

def leafChildren (x : V T) :=
  ((children x).filter fun y => !decide ((third y).length % 2 = 1)).filter
    fun y => !decide (0 < (third y).length)

def MixedRowCounts (x : V T) : Prop :=
  (oddChildren x).length % 2 = 1 ∧ (evenChildren x).length % 4 = 1 ∧
    (leafChildren x).length % 2 = 1

theorem select_three {α : Type} (os es zs : List α) (o e z : α) :
    ((os ++ es) ++ [o,e,z] ++ zs).Perm ((o :: os) ++ (e :: es) ++ (z :: zs)) := by
  have first : ((os ++ es) ++ o :: e :: z :: zs).Perm
      (o :: ((os ++ es) ++ e :: z :: zs)) := List.perm_middle
  have second : (es ++ e :: z :: zs).Perm (e :: (es ++ z :: zs)) := List.perm_middle
  have next : (o :: ((os ++ es) ++ e :: z :: zs)).Perm
      (o :: (os ++ e :: (es ++ z :: zs))) := by
    simpa only [List.append_assoc] using (second.append_left os).cons o
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    first.trans next

theorem partition_children {T : RootedH3Tree} (x : V T) :
    (oddChildren x ++ evenChildren x ++ leafChildren x).Perm (children x) ∧
    (∀ y ∈ oddChildren x, (third y).length % 2 = 1) ∧
    (∀ y ∈ evenChildren x, 0 < (third y).length ∧ (third y).length % 2 = 0) ∧
    (∀ y ∈ leafChildren x, (third y).length = 0) := by
  have partition : (oddChildren x ++ evenChildren x ++ leafChildren x).Perm (children x) := by
    have p := List.filter_append_perm (fun y : V T => decide ((third y).length % 2 = 1))
      (children x)
    have q := List.filter_append_perm (fun y : V T => decide (0 < (third y).length))
      ((children x).filter fun y => !decide ((third y).length % 2 = 1))
    simpa only [oddChildren, evenChildren, leafChildren, List.append_assoc] using
      (q.append_left (oddChildren x)).trans p
  have ho : ∀ y ∈ oddChildren x, (third y).length % 2 = 1 := by
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  have he : ∀ y ∈ evenChildren x, 0 < (third y).length ∧ (third y).length % 2 = 0 := by
    intro y hy
    obtain ⟨hm, pos⟩ := List.mem_filter.mp hy
    have hn : (third y).length % 2 ≠ 1 := by simpa using (List.mem_filter.mp hm).2
    exact ⟨of_decide_eq_true pos, by omega⟩
  have hz : ∀ y ∈ leafChildren x, (third y).length = 0 := by
    intro y hy
    have hn : ¬0 < (third y).length := by simpa using (List.mem_filter.mp hy).2
    omega
  exact ⟨partition, ho, he, hz⟩

theorem MixedRow.exists_of_counts {T : RootedH3Tree} (x : V T) (h : MixedRowCounts x) :
    ∃ b : MixedRow T, b.root = x := by
  obtain ⟨partition, ho, he, hz⟩ := partition_children x
  obtain ⟨lo, le, lz⟩ := h
  generalize eo : oddChildren x = odds at *
  generalize ee : evenChildren x = evens at *
  generalize ez : leafChildren x = leaves at *
  cases odds with
  | nil => simp at lo
  | cons o os =>
    cases evens with
    | nil => simp at le
    | cons e es =>
      cases leaves with
      | nil => simp at lz
      | cons z zs =>
        refine ⟨{
          root := x
          prefixStars := os ++ es
          oddStar := o
          evenStar := e
          leaf := z
          extra := zs
          layout := (select_three os es zs o e z).trans partition
          prefix_even := by simp only [List.length_cons] at lo le; simp only [List.length_append]; omega
          prefix_blocks := (StarBlocks.of_odds os (by
            intro y hy; exact ho y (by simp [hy]))).append
            (StarBlocks.of_evens es (by simp only [List.length_cons] at le; omega)
              (by intro y hy; exact he y (by simp [hy])))
          odd_size := ho o (by simp)
          even_size := he e (by simp)
          leaf_size := hz z (by simp)
          extra_even := by simp only [List.length_cons] at lz; omega
          extra_zero := by intro y hy; exact hz y (by simp [hy])
        }, rfl⟩

private theorem rows_of_counts {T : RootedH3Tree} (xs : List (V T))
    (h : ∀ x ∈ xs, MixedRowCounts x) :
    ∃ bs : List (MixedRow T), bs.map MixedRow.root = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := MixedRow.exists_of_counts x (h x (by simp))
    obtain ⟨bs, hbs⟩ := ih (by intro y hy; exact h y (by simp [hy]))
    exact ⟨b :: bs, by simp only [List.map_cons, hb, hbs]⟩

def MixedRows (T : RootedH3Tree) : Prop :=
  ∃ bs : List (MixedRow T), (bs.map MixedRow.root).Perm (roots T) ∧ bs.length % 2 = 1

theorem MixedRows.of_counts {T : RootedH3Tree} (hd : (roots T).length % 2 = 1)
    (h : ∀ x ∈ roots T, MixedRowCounts x) : MixedRows T := by
  obtain ⟨bs, eq⟩ := rows_of_counts (roots T) h
  refine ⟨bs, eq ▸ List.Perm.refl _, ?_⟩
  have len := congrArg List.length eq
  simp only [List.length_map] at len
  omega

theorem MixedRows.zero {T : RootedH3Tree} (p : MixedRows T) (hc : T.centerLeaves = 0) : Zero T := by
  obtain ⟨bs, pr, odd⟩ := p
  exact MixedRow.zero bs hc pr odd

theorem mixed_rows (T : Diam6Tree)
    (p : MixedRows {T.toRootedH3Tree with centerLeaves := 0}) : Result T := by
  let S : RootedH3Tree := {T.toRootedH3Tree with centerLeaves := 0}
  have h : Zero S := p.zero rfl
  have eq : KCutClosure.addCenterLeaves S T.centerLeaves = T.toRootedH3Tree := by
    simp [S, KCutClosure.addCenterLeaves]
  exact ⟨T.hasDiameter6, eq ▸ add_leaves S T.centerLeaves h⟩

end GracefulDiam6.SD62
