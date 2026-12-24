import GracefulDiam6.Superdock62Turn
import GracefulDiam6.Superdock62ShiftTail
import GracefulDiam6.Superdock62

/-! Four center leaves, with an odd complete core or an even terminal run. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}

/-- The zero-even-row endpoint of the complete-tree reduction. The
    nonempty rows can have arbitrary positive star sizes. -/
theorem odd_core (B : List (List Nat)) (valid : ValidBranches B)
    (degree : B.length % 2 = 1) (rows : ∀ s ∈ B, s.length % 2 = 1) :
    Zero (treeOfBranches B valid) := by
  obtain ⟨C, P, r, eq, odd, word, nice, small, _⟩ := oddBranches_lemma21 B rows
  have cv := eq.valid valid
  have pb : planBranches (C.map Stage1Item.odd) = C := by
    simp [planBranches, List.flatMap_map, Stage1Item.branches]
  have pw : planParWord (C.map Stage1Item.odd) = parFlat C := by
    simp [planParWord, List.flatMap_map, Stage1Item.parWord, parFlat, List.map_flatten]
    rfl
  apply executeStage1Plan valid (C.map Stage1Item.odd) (by rw [pb]; exact eq) degree
  · intro item hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    refine ⟨?_, odd s hs⟩
    intro t ht
    rw [show t = s by simpa using ht]
    exact cv s hs
  · rw [pw, word]
    by_cases h : r = 0
    · subst r
      rw [List.replicate_zero, List.append_nil] at word ⊢
      apply nice.2
      intro hn
      have size := eq.length_eq
      cases C with
      | nil => rw [List.length_nil] at size; omega
      | cons x xs =>
        have pos := odd x (by simp)
        rw [parFlat_cons, hn] at word
        have len := congrArg List.length word
        simp only [List.length_append, List.length_map, List.length_nil] at len
        omega
    · exact nice.append_att (att_e_rem r (by omega) small)

theorem four_complete (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (hs : D.starsB = []) (hz : ∀ b ∈ D.branchesA, b.p = 0) : Result D := by
  refine ⟨D.hasDiameter6, ?_⟩
  unfold Zero
  apply lemma2_free_leaf_peeling
  rw [strip_eq_treeOfBranches D.toRootedH3Tree hs hz]
  apply odd_core
  · have deg := h.1
    simp only [degree, hs, hc, List.length_nil] at deg
    rw [List.length_map]
    omega
  · intro s hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have he := h.2
    simp only [evenRows, hs, hc, List.filter_nil, List.length_nil] at he
    by_cases even : b.stars.length % 2 = 0
    · have m : b ∈ D.branchesA.filter (fun y => y.numL2 % 2 == 0) :=
        List.mem_filter.mpr ⟨hb, by simp [BranchA.numL2, hz b hb, even]⟩
      have p := List.length_pos_of_mem m
      omega
    · omega

namespace Terminal
private abbrev wt (y : V T) := (third y).length

/-- Use a distinct positive even star for every zero. -/
private theorem absorb (es zs : List (V T)) (le : zs.length ≤ es.length)
    (par : (es.length + zs.length) % 2 = 0)
    (he : ∀ y ∈ es, 0 < wt y ∧ wt y % 2 = 0) (hz : ∀ y ∈ zs, wt y = 0) :
    Flexible wt (es ++ zs) := by
  induction zs generalizing es with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at par ⊢
    exact .pairs _ par he
  | cons z zs ih =>
    cases es with
    | nil => simp at le
    | cons e es =>
      simp only [List.length_cons] at le par
      have first : Flexible wt [e,z] :=
        .partner (he e (by simp)) (by rw [hz z (by simp)])
      have rest := ih es (by omega) (by omega) (fun y hy => he y (by simp [hy]))
        (fun y hy => hz y (by simp [hy]))
      intro off
      obtain ⟨us, out, pu, next⟩ := (first.append rest) off
      have p : (us.Perm ((e :: es) ++ z :: zs)) :=
        pu.trans ((List.perm_middle (l₁ := es) (l₂ := zs) (a := z)).symm.cons e)
      refine ⟨us, out, p, ?_⟩
      rw [← p.length_eq, pu.length_eq]
      exact next

/-- All second-level children of an absorbed row are issued on the outward
    leg. No residual zero visits to that root are needed. -/
private theorem pack (x : V T) (len : (children x).length % 2 = 1)
    (le : (leafChildren x).length ≤ (evenChildren x).length) :
    ∃ b : CrossRow T, b.root = x ∧ b.extra = [] ∧ b.bit = (oddChildren x).length % 2 := by
  obtain ⟨part, ho, he, hz⟩ := partition_children x
  have size := part.length_eq
  simp only [List.length_append] at size
  have pairs (os : List (V T)) (even : os.length % 2 = 0)
      (h : ∀ y ∈ os, wt y % 2 = 1) : Flexible wt os :=
    .pairs _ (c := 1) even (fun y hy => ⟨by have := h y hy; omega, h y hy⟩)
  by_cases odd : (oddChildren x).length % 2 = 1
  · have body := absorb _ _ le (by omega) he hz
    generalize oddChildren x = os at *
    cases os with
    | nil => simp at odd
    | cons o os =>
      rw [List.length_cons] at odd
      have oh := ho o (by simp)
      have q := pairs os (by omega) (fun y hy => ho y (by simp [hy]))
      rw [List.append_assoc, List.cons_append] at part
      exact ⟨⟨x, children x, [], by simp, len, 1,
        ⟨o, _, part, by omega, oh, q.append body⟩, rfl, by simp⟩,
        rfl, rfl, by change 1 = _; rw [List.length_cons]; omega⟩
  · have q := pairs _ (by omega) ho
    generalize evenChildren x = es at *
    cases es with
    | nil => rw [List.length_nil] at size le; omega
    | cons e es =>
      rw [List.length_cons] at le size
      have body := absorb es _ (by omega) (by omega) (fun y hy => he y (by simp [hy])) hz
      rw [List.append_assoc, List.cons_append] at part
      have p := List.perm_middle.symm.trans part
      have eh := he e (by simp)
      exact ⟨⟨x, children x, [], by simp, len, 0,
        ⟨e, _, p, eh.1, eh.2, q.append body⟩, rfl, by simp⟩,
        rfl, rfl, by change 0 = _; omega⟩

private theorem lift_rows (ps : List (V T))
    (h : ∀ x ∈ ps, (children x).length % 2 = 1 ∧
      (leafChildren x).length ≤ (evenChildren x).length) :
    ∃ bs : List (CrossRow T), bs.map CrossRow.root = ps ∧
      (∀ b ∈ bs, b.extra = []) ∧
      CrossRow.evenCount bs = (ps.filter fun x => !oddPivot x).length := by
  induction ps with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons x xs ih =>
    obtain ⟨l, z⟩ := h x (by simp)
    obtain ⟨b, root, ext, bit⟩ := pack x l z
    obtain ⟨bs, eq, none, cnt⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨b :: bs, by simp [root, eq], by simp [ext]; exact none, ?_⟩
    have d : CrossRow.pivotOdd b = oddPivot x := by simp [CrossRow.pivotOdd, oddPivot, bit]
    unfold CrossRow.evenCount at cnt ⊢
    cases v : oddPivot x <;> simp [d, v, cnt]

def Blocks (xs : List (V T)) : List (V T) :=
  xs.flatMap fun x => oddChildren x ++ evenChildren x ++ leafChildren x

private theorem blocks (xs : List (V T)) :
    (Blocks xs).Perm (xs.flatMap children) ∧
      (Blocks xs).map H3Vertex.parent = pay xs (fun x => (children x).length) := by
  induction xs with
  | nil => exact ⟨.nil, rfl⟩
  | cons x xs ih =>
    have p := (partition_children x).1
    have eq : (oddChildren x ++ evenChildren x ++ leafChildren x).map H3Vertex.parent =
        List.replicate (children x).length x := by
      rw [← p.length_eq]
      apply List.map_eq_replicate_iff.mpr
      exact fun y hy => children_parent x y (p.mem_iff.mp hy)
    refine ⟨p.append ih.1, ?_⟩
    rw [Blocks, List.flatMap_cons, List.map_append, eq]
    exact congrArg (List.replicate (children x).length x ++ ·) ih.2

private theorem trim (n k : Nat) (ws zs : List Nat) (h : ∀ z ∈ zs, z = 0) :
    charges n k (ws ++ zs) = charges n k ws := by
  induction ws generalizing k with
  | nil =>
    rw [List.nil_append, charges]
    induction zs generalizing k with
    | nil => rfl
    | cons z zs ih =>
      rw [charges, h z (by simp), List.replicate_zero, List.nil_append]
      exact ih (fun a ha => h a (by simp [ha])) _
  | cons a ws ih =>
    rw [List.cons_append, charges, charges, ih]

private theorem terminal_evens (off : Bool) (ws : List Nat)
    (he : ∀ v ∈ ws, 0 < v ∧ v % 2 = 0) (enough : ws.length ≠ 1 ∨ off = false)
    (n k : Nat) (hk : 0 < k) : Phase n k off ws := by
  cases off with
  | false => exact Chain.evens n k ws he
  | true =>
    match ws with
    | [] => exact .stop _ _ _
    | [_] => simp at enough
    | a :: b :: rest =>
      exact Phase.even_pair hk (he a (by simp)).2 (he b (by simp)).2 (he b (by simp)).1
        (Chain.evens n (k+2) rest (fun y hy => he y (by simp [hy])))

private theorem terminal_odds (os : List Nat) (es : List Nat) (off : Bool)
    (ho : ∀ a ∈ os, a % 2 = 1) (he : ∀ a ∈ es, 0 < a ∧ a % 2 = 0)
    (ok : (os.length % 2 = 0 ∧ es.length ≠ 1) ∨ off = false)
    (n k : Nat) (hk : 0 < k) : Phase n k off (os ++ es) := by
  by_cases p : off = false
  · subst off
    exact Chain.prepend_odds os (Chain.evens n _ es he) ho
  obtain ⟨len, enough⟩ := ok.resolve_right p
  clear ok
  match os with
  | [] => exact terminal_evens off es he (.inl enough) n k hk
  | [_] => simp at len
  | a :: b :: os =>
    rw [List.cons_append, List.cons_append]
    exact Phase.odd_pair hk (ho a (by simp)) (ho b (by simp))
      (terminal_odds os es off (fun y hy => ho y (by simp [hy])) he
        (.inl ⟨by simp only [List.length_cons] at len; omega, enough⟩) n _ (by omega))

/-- A suffix can contain any number of consecutive all-even hosts.
    Trailing zeros never use any charges, even if they come from different rows. -/
def Ending (ts : List (V T)) (normal : Prop) : Prop :=
  ∃ os es zs : List Nat, (Blocks ts).map wt = os ++ es ++ zs ∧
    (∀ v ∈ os, v % 2 = 1) ∧ (∀ v ∈ es, 0 < v ∧ v % 2 = 0) ∧
    (∀ v ∈ zs, v = 0) ∧ ((os.length % 2 = 0 ∧ es.length ≠ 1) ∨ normal)

private theorem pay_end {ts : List (V T)} {normal : Prop} (tail : Ending ts normal)
    (off : Bool) (h : normal → off = false) :
    ∀ n k, 0 < k → Phase n k off ((Blocks ts).map wt) := by
  obtain ⟨os, es, zs, eq, ho, he, hz, ok⟩ := tail
  intro n k hk
  rw [eq]
  have pay := terminal_odds os es off ho he (ok.imp_right h) n k hk
  unfold Phase Chain at pay ⊢
  rw [trim _ _ _ _ hz]
  exact pay

def Front (ps : List (V T)) : Prop :=
  (∀ x ∈ ps, (leafChildren x).length ≤ (evenChildren x).length) ∧
    (ps.filter fun x => !oddPivot x).length % 2 = 0

/-- Reorder a prefix without any residual visits to its roots. -/
private theorem front (ps : List (V T)) (h : Front ps)
    (lens : ∀ x ∈ ps, (children x).length % 2 = 1) :
    ∃ roots' slots : List (V T), roots'.Perm ps ∧ slots.Perm (roots'.flatMap children) ∧
      slots.map H3Vertex.parent = pay roots' (fun x => (children x).length) ∧
      ∃ off, (ps = [] → off = false) ∧
        ∀ ws : List Nat, (∀ n k, 0 < k → Phase n k off ws) →
          ∀ n k, 0 < k → Chain n k (slots.map wt ++ ws) := by
  by_cases empty : ps = []
  · subst ps
    exact ⟨[], [], .nil, .nil, rfl, false, fun _ => rfl, fun _ h => h⟩
  obtain ⟨bs, eq, none, count⟩ := lift_rows ps (fun x hx => ⟨lens x hx, h.1 x hx⟩)
  have ev : CrossRow.evenCount bs % 2 = 0 := count ▸ h.2
  obtain ⟨us, vs, pu, pv, ready⟩ := (CrossRow.schedule_iff bs []).mpr
    (.inr (.inl ⟨by simpa only [show CrossRow.evenCount ([] : List (CrossRow T)) = 0
      from rfl, Nat.add_zero] using ev, rfl⟩))
  have nv : vs = [] := List.eq_nil_of_length_eq_zero pv.length_eq
  rw [nv, List.append_nil] at ready
  obtain ⟨ys, p, parents', off, step⟩ := CrossRow.arrange_open us ready
  have perm : (us.map CrossRow.root).Perm ps := by rw [← eq]; exact pu.map _
  have layout (b : CrossRow T) (hb : b ∈ us) : b.slots.Perm (children b.root) := by
    have l := b.layout
    rw [none b (pu.mem_iff.mp hb), List.append_nil] at l
    exact l
  refine ⟨_, ys, perm, p.trans ?_, parents'.trans ?_, off, fun hh => (empty hh).elim, step⟩
  · clear ready pu perm p parents'
    induction us with
    | nil => exact .nil
    | cons b us ih => exact (layout b (by simp)).append (ih (fun y hy => layout y (by simp [hy])))
  · rw [pay, List.flatMap_map]
    clear ready pu perm p parents'
    induction us with
    | nil => rfl
    | cons b us ih =>
      rw [List.flatMap_cons, List.flatMap_cons, (layout b (by simp)).length_eq,
        ih (fun y hy => layout y (by simp [hy]))]

def Plan (T : RootedH3Tree) : Prop :=
  ∃ ps ts : List (V T), (ps ++ ts).Perm (roots T) ∧ Front ps ∧ Ending ts (ps = [])

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (test : Plan T) : Zero T := by
  obtain ⟨ps, ts, pr, hp, ht⟩ := test
  obtain ⟨rs, vs, p, q, parents', off, start, next⟩ := front ps hp
    (fun x hx => lens x (pr.mem_iff.mp (List.mem_append.mpr (.inl hx))))
  obtain ⟨perm, par⟩ := blocks ts
  have full := (p.append_right ts).trans pr
  have odd : (rs ++ ts).length % 2 = 1 := by rw [full.length_eq]; exact hd
  apply realize_children (rs := rs ++ ts) (slots := vs ++ Blocks ts) hc full _ odd
  · intro r s
    rw [List.map_append, parents', par, pay, pay, ← List.flatMap_append]
    simpa only [Nat.zero_add, pay] using
      sweep s (w := fun x => (children x).length) (fun x hx => lens x (full.mem_iff.mp hx))
  · intro n
    rw [List.map_append]
    exact next _ (pay_end ht off start) n _ (by omega)
  · rw [List.flatMap_append]
    exact q.append perm

open MixedFold

/-- The test does not ask for an ordering. A terminal row can retain all
    of its zeros. The shallow rows always come last. -/
def Test (T : RootedH3Tree) : Prop :=
  let ds := (roots T).filter deep
  Front ds ∨ ∃ x ∈ ds, Front (ds.erase x) ∧
    (oddChildren x).length % 2 = 0 ∧ (evenChildren x).length ≠ 1

private theorem empty_charges (ss : List (V T)) (h : ∀ x ∈ ss, deep x = false) :
    ∀ a ∈ (Blocks ss).map wt, a = 0 := by
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hy
  have p : oddChildren x = [] ∧ evenChildren x = [] := by simpa [deep] using h x hx
  exact (partition_children x).2.2.2 y (by simpa [p.1, p.2] using hm)

theorem of_test (h : Test T) : Plan T := by
  let ds := (roots T).filter deep
  let ss := (roots T).filter fun x => !deep x
  have p : (ds ++ ss).Perm (roots T) := List.filter_append_perm _ _
  have zero := empty_charges ss (fun _ hx => by simpa using (List.mem_filter.mp hx).2)
  rcases h with h | ⟨x, hx, before, ho, he⟩
  · exact ⟨ds, ss, p, h, [], [], _, rfl, by simp, by simp, zero, .inl ⟨rfl, by decide⟩⟩
  · have q : (ds.erase x ++ [x]).Perm ds :=
      List.perm_append_comm.trans (List.perm_cons_erase hx).symm
    have all := (q.append_right ss).trans p
    rw [List.append_assoc, List.singleton_append] at all
    obtain ⟨_, odd, even, z⟩ := partition_children x
    refine ⟨_, _, all, before, (oddChildren x).map wt, (evenChildren x).map wt,
      (leafChildren x ++ Blocks ss).map wt, ?_, ?_, ?_, ?_, .inl ?_⟩
    · simp only [Blocks, List.flatMap_cons, List.map_append, List.append_assoc]
    · intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact odd y hy
    · intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact even y hy
    · intro a ha
      rw [List.map_append] at ha
      rcases List.mem_append.mp ha with hm | hm
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        exact z y hy
      · exact zero a hm
    · simpa only [List.length_map] using And.intro ho he

namespace Bridge

private def Accept (off : Bool) (ts ws : List (V T)) : Prop :=
  ∃ us : List (V T), us.Perm ts ∧
    ∀ n k, 0 < k → Phase n k off ((us ++ ws).map wt)

private theorem ordinary (os es zs : List (V T))
    (ho : ∀ y ∈ os, wt y % 2 = 1) (he : ∀ y ∈ es, 0 < wt y ∧ wt y % 2 = 0)
    (hz : ∀ y ∈ zs, wt y = 0) (n k : Nat) (hk : 0 < k) :
    Phase n k false ((os ++ es ++ zs).map wt) := by
  rw [List.map_append, List.map_append]
  have ok := terminal_odds (os.map wt) (es.map wt) false (by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact ho y hy) (by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact he y hy) (.inr rfl) n k hk
  unfold Phase Chain at ok ⊢
  rw [trim _ _ _ _ (by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact hz y hy)]
  exact ok

private theorem odd_run (os : List (V T)) (ho : ∀ y ∈ os, wt y % 2 = 1)
    (off : Bool) (even : os.length % 2 = 0 ∨ off = false)
    (ws : List Nat) (next : ∀ n k, 0 < k → Phase n k off ws)
    (n k : Nat) (hk : 0 < k) : Phase n k off (os.map wt ++ ws) := by
  by_cases normal : off = false
  · subst off
    apply Chain.prepend_odds _ (next n _ (by omega))
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact ho y hy
  match os with
  | [] => exact next n k hk
  | [_] => simp [normal] at even
  | a :: b :: os =>
    simp only [List.map_cons, List.cons_append]
    exact Phase.odd_pair hk (ho a (by simp)) (ho b (by simp))
      (odd_run os (fun y hy => ho y (by simp [hy])) off
        (.inl (by have h := even.resolve_right normal; simp only [List.length_cons] at h; omega))
        ws next _ _ (by omega))

/-- A single spare zero makes a last row accessible from either corner. -/
private theorem last (os es zs : List (V T)) (z : V T)
    (ho : ∀ y ∈ os, wt y % 2 = 1) (he : ∀ y ∈ es, 0 < wt y ∧ wt y % 2 = 0)
    (hz : wt z = 0) (hzs : ∀ y ∈ zs, wt y = 0) (off : Bool) :
    Accept off (os ++ es ++ z :: zs) [] := by
  have all : ∀ y ∈ z :: zs, wt y = 0 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz
    · exact hzs y hy
  cases off with
  | false =>
    refine ⟨_, .refl _, ?_⟩
    rw [List.append_nil]
    exact ordinary os es _ ho he all
  | true =>
    cases es with
    | cons e es =>
      have p : (z :: e :: (os ++ es ++ zs)).Perm (os ++ (e :: es) ++ z :: zs) := by
        have p1 : (e :: (os ++ es ++ zs)).Perm (os ++ (e :: es) ++ zs) := by
          simpa only [List.append_assoc, List.cons_append] using
            (List.perm_middle (l₁ := os) (l₂ := es ++ zs) (a := e)).symm
        exact (p1.cons z).trans List.perm_middle.symm
      refine ⟨_, p, ?_⟩
      intro n k hk
      rw [List.append_nil, List.map_cons, List.map_cons]
      exact Phase.even_pair hk (by rw [hz]) (he e (by simp)).2 (he e (by simp)).1
        (ordinary os es zs ho (fun y hy => he y (by simp [hy])) hzs n _ (by omega))
    | nil =>
      rw [List.append_nil]
      by_cases even : os.length % 2 = 0
      · refine ⟨_, .refl _, ?_⟩
        rw [List.append_nil, List.map_append]
        apply odd_run os ho _ (.inl even)
        intro n k hk
        have zero := trim n k [] ((z :: zs).map wt) (by
          intro a ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          exact all y hy)
        simp only [List.nil_append, charges] at zero
        unfold Phase
        rw [zero]
        exact Reach.stop
      cases os with
      | nil => simp at even
      | cons a os =>
        have p : (os ++ z :: a :: zs).Perm ((a :: os) ++ z :: zs) :=
          (List.Perm.swap _ _ _ |>.append_left os).trans List.perm_middle
        refine ⟨_, p, ?_⟩
        rw [List.append_nil, List.map_append]
        apply odd_run os (fun y hy => ho y (by simp [hy])) _
          (.inl (by rw [List.length_cons] at even; omega))
        intro n k hk
        have ha := ho a (by simp)
        have strip := trim n k [wt z, wt a] (zs.map wt) (by
          intro v hv
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
          exact hzs y hy)
        rw [List.map_cons, List.map_cons]
        change Phase n k true ([wt z, wt a] ++ zs.map wt)
        unfold Phase
        rw [strip, hz]
        exact ShiftTail.skip n k _ ha

private def Good (m : Nat) (off : Bool) (y : V T) : Prop :=
  0 < (leafChildren y).length ∧
  (m % 2 = 0 ∨ 0 < (evenChildren y).length ∨
    (2 ≤ (leafChildren y).length ∧ m % 4 = (if off then 3 else 1)))

/-- A positive even partner works from either corner and keeps the last
    zero available. Without a partner use a spare zero from the normal corner. -/
private theorem one (v : Nat) (hv : 0 < v ∧ v % 2 = 0)
    (off : Bool) (y : V T) (ok : Good 1 off y) :
    ∃ us : List (V T), us.Perm (children y) ∧
      ∀ n k, 0 < k → Phase n k off (v :: us.map wt) := by
  obtain ⟨p, ho, he, hz⟩ := partition_children y
  rcases ok.2.resolve_left (by decide) with pos | ⟨len, state⟩
  · have zpos := ok.1
    generalize evenChildren y = es at *
    generalize leafChildren y = zs at *
    match es, zs with
    | [], _ => simp at pos
    | _, [] => simp at zpos
    | e :: es, z :: zs =>
      obtain ⟨us, pu, pay⟩ := last _ es zs z ho (fun t ht => he t (by simp [ht]))
        (hz z (by simp)) (fun t ht => hz t (by simp [ht])) (!off)
      rw [List.append_nil] at pay
      rw [List.append_assoc] at pu
      rw [List.append_assoc,List.cons_append] at p
      have perm := (pu.cons e).trans (List.perm_middle.symm.trans p)
      refine ⟨_,perm,?_⟩
      intro n k hk
      rw [List.map_cons]
      have h := he e (by simp)
      exact Phase.even_pair hk hv.2 h.2 (by split; exact h.1; exact hv.1) (pay n _ (by omega))
  · have normal : off = false := by cases off <;> simp_all
    subst off
    generalize leafChildren y = zs at *
    match zs with
    | [] => simp at len
    | [_] => simp at len
    | z :: w :: zs =>
      obtain ⟨us, pu, pay⟩ := last _ _ zs w ho he (hz w (by simp))
        (fun t ht => hz t (by simp [ht])) true
      rw [List.append_nil] at pay
      have perm := (pu.cons z).trans (List.perm_middle.symm.trans p)
      refine ⟨_, perm, ?_⟩
      intro n k hk
      rw [List.map_cons]
      exact Phase.even_pair hk hv.2 (by unfold wt; rw [hz z (by simp)]) hv.1
        (pay n _ (by omega))

private theorem run (es : List Nat) (he : ∀ v ∈ es, 0 < v ∧ v % 2 = 0)
    (off : Bool) (y : V T) (ok : Good es.length off y) :
    ∃ us : List (V T), us.Perm (children y) ∧
      ∀ n k, 0 < k → Phase n k off (es ++ us.map wt) := by
  match es with
  | [] =>
    obtain ⟨p, ho, he, hz⟩ := partition_children y
    have len := ok.1
    generalize leafChildren y = zs at *
    cases zs with
    | nil => simp at len
    | cons z zs =>
      obtain ⟨us, pu, pay⟩ := last _ _ zs z ho he (hz z (by simp))
        (fun t ht => hz t (by simp [ht])) off
      rw [List.append_nil] at pay
      exact ⟨_, pu.trans p, pay⟩
  | [a] => exact one a (he a (by simp)) off y ok
  | a :: b :: es =>
    have ok' : Good es.length (!off) y := by
      unfold Good at ok ⊢
      cases off <;> simp only [List.length_cons, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false] at ok ⊢ <;> omega
    obtain ⟨us, pu, pay⟩ := run es (fun v hv => he v (by simp [hv])) (!off) y ok'
    refine ⟨_, pu, ?_⟩
    intro n k hk
    have ha := he a (by simp)
    have hb := he b (by simp)
    exact Phase.even_pair (a := a) (b := b) hk ha.2 hb.2 (by split <;> omega)
      (pay n _ (by omega))

def Compatible (ps qs : List (V T)) (y : V T) (ss : List (V T)) : Prop :=
  let os := qs.flatMap oddChildren
  let es := qs.flatMap evenChildren
  Front ps ∧
    Blocks qs = os ++ es ∧ (os.length % 2 = 0 ∨ ps = []) ∧
    0 < (leafChildren y).length ∧
    (es.length % 2 = 0 ∨ 0 < (evenChildren y).length ∨
      (2 ≤ (leafChildren y).length ∧ ps = [] ∧ es.length % 4 = 1)) ∧
    (∀ x ∈ ss, deep x = false)

def Plan (T : RootedH3Tree) : Prop :=
  ∃ ps qs y ss, (ps ++ (qs ++ y :: ss)).Perm (roots T) ∧ Compatible ps qs y ss

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (test : Plan T) : Zero T := by
  obtain ⟨ps, qs, y, ss, pr, hp, eq, oc, nz, cond, shallow⟩ := test
  let os := qs.flatMap oddChildren
  let es := qs.flatMap evenChildren
  have ho : ∀ t ∈ os, wt t % 2 = 1 := by
    intro t ht
    obtain ⟨x, _, h⟩ := List.mem_flatMap.mp ht
    exact (partition_children x).2.1 t h
  have he : ∀ v ∈ es.map wt, 0 < v ∧ v % 2 = 0 := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    obtain ⟨x, _, h⟩ := List.mem_flatMap.mp ht
    exact (partition_children x).2.2.1 t h
  obtain ⟨rs, vs, p, q, parents', off, start, next⟩ := front ps hp
    (fun x hx => lens x (pr.mem_iff.mp (List.mem_append.mpr (.inl hx))))
  have ok : Good (es.map wt).length off y := by
    rw [List.length_map]
    refine ⟨nz, ?_⟩
    rcases cond with e | h | ⟨z, nil, rem⟩
    · exact .inl e
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨z, by rw [start nil]; exact rem⟩)
  obtain ⟨us, pu, pay'⟩ := run (es.map wt) he off y ok
  have own : us.map H3Vertex.parent = List.replicate (children y).length y := by
    rw [← pu.length_eq]
    exact List.map_eq_replicate_iff.mpr (fun t ht => children_parent y t (pu.mem_iff.mp ht))
  obtain ⟨pq, mq⟩ := blocks qs
  obtain ⟨pss, ms⟩ := blocks ss
  have full := (p.append_right _).trans pr
  have odd : (rs ++ (qs ++ y :: ss)).length % 2 = 1 := by rw [full.length_eq]; exact hd
  apply realize_children (slots := vs ++ (Blocks qs ++ (us ++ Blocks ss))) hc full _ odd
  · intro r s
    rw [List.map_append, List.map_append, List.map_append, parents', mq, own, ms]
    simpa only [Nat.zero_add, pay, List.flatMap_append, List.flatMap_cons] using
      sweep s (w := fun x => (children x).length) (fun x hx => lens x (full.mem_iff.mp hx))
  · intro n
    rw [List.map_append]
    apply next _ _ n _ (by omega)
    intro n k hk
    have act := odd_run os ho off (oc.imp_right start) _ pay' n k hk
    rw [List.map_append, List.map_append, eq, List.map_append, List.append_assoc,
      ← List.append_assoc (es.map wt), ← List.append_assoc]
    unfold Phase Chain at act ⊢
    rw [trim _ _ _ _ (empty_charges ss shallow)]
    exact act
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
    exact q.append (pq.append (pu.append pss))

def Test (T : RootedH3Tree) : Prop :=
  let ds := (roots T).filter deep
  let ss := (roots T).filter fun x => !deep x
  ∃ y ∈ ds,
    let rest := ds.erase y
    Compatible rest [] y ss ∨ Compatible [] rest y ss

theorem of_test (h : Test T) : Plan T := by
  let ds := (roots T).filter deep
  let ss := (roots T).filter fun x => !deep x
  have p : (ds ++ ss).Perm (roots T) := List.filter_append_perm _ _
  obtain ⟨y, hy, test⟩ := h
  have q : (ds.erase y ++ [y]).Perm ds :=
    List.perm_append_comm.trans (List.perm_cons_erase hy).symm
  have perm := (q.append_right ss).trans p
  rw [List.append_assoc, List.singleton_append] at perm
  rcases test with h | h
  · exact ⟨ds.erase y, [], y, ss, perm, h⟩
  · exact ⟨[], ds.erase y, y, ss, perm, h⟩

/-- All but one deep row can spend every zero on a distinct even host.
    The last row has a zero and either a positive even host or another zero. -/
def Partner (T : RootedH3Tree) : Prop :=
  let ds := (roots T).filter deep
  ∃ y ∈ ds, 0 < (leafChildren y).length ∧
    (0 < (evenChildren y).length ∨ 2 ≤ (leafChildren y).length) ∧
    ∀ x ∈ ds.erase y, (leafChildren x).length ≤ (evenChildren x).length

private theorem attach (v : Nat) (hv : 0 < v ∧ v % 2 = 0)
    (off : Bool) (y : V T) (dy : deep y = true)
    (len : (children y).length % 2 = 1) (nz : 0 < (leafChildren y).length)
    (ok : 0 < (evenChildren y).length ∨ 2 ≤ (leafChildren y).length) :
    ∃ us : List (V T), us.Perm (children y) ∧
      ∀ n k, 0 < k → Phase n k off (v :: us.map wt) := by
  by_cases pos : 0 < (evenChildren y).length
  · exact one v hv off y ⟨nz,.inr (.inl pos)⟩
  have two := ok.resolve_left pos
  cases off with
  | false => exact one v hv false y ⟨nz,.inr (.inr ⟨two,rfl⟩)⟩
  | true =>
    obtain ⟨p,ho,_,hz⟩ := partition_children y
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos pos)
    rw [nil,List.append_nil] at p
    have sz := p.length_eq
    rw [List.length_append] at sz
    have odd : 0 < (oddChildren y).length := by simpa [deep,nil] using dy
    obtain ⟨us,pu,step⟩ := ShiftTail.displaced wt _ _ ho hz odd (by omega) v hv
    exact ⟨us,pu.trans p,step⟩

private theorem detached (x : V T) (len : (children x).length % 2 = 1)
    (le : (leafChildren x).length ≤ (evenChildren x).length)
    (bit : oddPivot x = false) (off : Bool) :
    ∃ (vs : List (V T)) (b : V T) (out : Bool), (vs ++ [b]).Perm (children x) ∧
      (0 < wt b ∧ wt b % 2 = 0) ∧
      ∀ n k ws, 0 < k → Phase n (k+vs.length) out ws → Phase n k off (vs.map wt ++ ws) := by
  obtain ⟨r,hr,hz,hb⟩ := pack x len le
  obtain ⟨b,us,pu,bp,be,flex⟩ := r.pivot
  obtain ⟨vs,out,pv,step⟩ := flex off
  have layout := r.layout
  rw [hr,hz,List.append_nil] at layout
  have odd : (oddChildren x).length % 2 ≠ 1 := by simpa [oddPivot] using bit
  refine ⟨vs,b,out,?_,⟨bp,by unfold wt; omega⟩,?_⟩
  · exact List.perm_append_comm.trans ((pv.cons b).trans (pu.trans layout))
  · rw [pv.length_eq]
    exact step

theorem partner_zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (test : Partner T) : Zero T := by
  let ds := (roots T).filter deep
  let ss := (roots T).filter fun x => !deep x
  have shallow (x : V T) (h : x ∈ ss) : deep x = false :=
    by simpa using (List.mem_filter.mp h).2
  have split : (ds ++ ss).Perm (roots T) := List.filter_append_perm _ _
  obtain ⟨y,hy,nz,pos,ok⟩ := test
  let rest := ds.erase y
  have p : (rest ++ [y]).Perm ds := List.perm_append_comm.trans (List.perm_cons_erase hy).symm
  have pr := (p.append_right ss).trans split
  rw [List.append_assoc, List.singleton_append] at pr
  by_cases even : (rest.filter fun x => !oddPivot x).length % 2 = 0
  · exact zero hc hd lens ⟨rest,[],y,ss,pr,⟨ok,even⟩,rfl,.inl rfl,nz,.inl rfl,shallow⟩
  have ne : (rest.filter fun x => !oddPivot x) ≠ [] := by
    intro h
    rw [h] at even
    exact even rfl
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨m,bit⟩ := List.mem_filter.mp hx
  let ps := rest.erase x
  have q : (x :: ps).Perm rest := (List.perm_cons_erase m).symm
  have count := (q.filter (fun v => !oddPivot v)).length_eq
  simp only [List.filter_cons,bit,ite_true,List.length_cons] at count
  have hp : Front ps := ⟨fun v h => ok v (List.mem_of_mem_erase h),by omega⟩
  have perm : (ps ++ x :: y :: ss).Perm (roots T) := by
    apply List.perm_middle.trans
    exact (q.append_right _).trans pr
  obtain ⟨rs,vs,pv,qv,parents',off,_,next⟩ := front ps hp
    (fun v hv => lens v (perm.mem_iff.mp (List.mem_append.mpr (.inl hv))))
  have full := (pv.append_right _).trans perm
  obtain ⟨us,b,i,pu,hb,step⟩ := detached x
    (lens x (perm.mem_iff.mp (by simp))) (ok x m) (by simpa using bit) off
  obtain ⟨zs,pz,pay'⟩ := attach (wt b) hb i y (List.mem_filter.mp hy).2
    (lens y (List.mem_filter.mp hy).1) nz pos
  obtain ⟨pSS,mSS⟩ := blocks ss
  have owner (u : V T) (ws : List (V T)) (p : ws.Perm (children u)) :
      ws.map H3Vertex.parent = List.replicate (children u).length u := by
    rw [← p.length_eq]
    exact List.map_eq_replicate_iff.mpr (fun v h => children_parent u v (p.mem_iff.mp h))
  have odd : (rs ++ x :: y :: ss).length % 2 = 1 := by rw [full.length_eq]; exact hd
  apply realize_children (slots := vs ++ ((us ++ [b]) ++ (zs ++ Blocks ss))) hc full _ odd
  · intro r s
    rw [List.map_append, List.map_append, List.map_append (l₁ := zs),
      parents', owner x _ pu, owner y _ pz, mSS]
    simpa only [Nat.zero_add,pay,List.flatMap_append,List.flatMap_cons] using
      sweep s (w := fun v => (children v).length) (fun v h => lens v (full.mem_iff.mp h))
  · intro n
    rw [List.map_append]
    apply next _ _ n _ (by omega)
    intro n k hk
    rw [List.map_append, List.map_append, List.map_append, List.append_assoc,
      List.map_singleton, List.singleton_append]
    apply step _ _ _ hk
    have act := pay' n (k+us.length) (by omega)
    rw [← List.cons_append]
    unfold Phase Chain at act ⊢
    rw [trim _ _ _ _ (empty_charges ss shallow)]
    exact act
  · rw [List.flatMap_append,List.flatMap_cons,List.flatMap_cons]
    exact qv.append (pu.append (pz.append pSS))

end Bridge

end Terminal
theorem four_terminal (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (test : Terminal.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => Terminal.zero h0 hd odd test)

theorem four_bridge (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (test : Terminal.Bridge.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => Terminal.Bridge.zero h0 hd odd test)

theorem four_partner (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (test : Terminal.Bridge.Partner {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => Terminal.Bridge.partner_zero h0 hd odd test)

end GracefulDiam6.SD62
