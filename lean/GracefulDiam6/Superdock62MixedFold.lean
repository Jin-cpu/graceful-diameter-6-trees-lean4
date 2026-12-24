import GracefulDiam6.Superdock62CrossCounts

/-! Mixed closed excursions for Superdock 6.2. Two odd stars in each
    returning row carry the outward and inward crossings. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}

/-- A returning row may now contain any number of positive even stars.
    If it has no odd stars at all we only allow a shallow row. -/
def CanFold (x : V T) : Prop :=
  (oddChildren x).length % 2 = 0 ∧ 0 < (leafChildren x).length ∧
    (0 < (oddChildren x).length ∨ (evenChildren x).length = 0)

/-- Choose any subset of eligible rows to fold. -/
def MixedFoldCounts (T : RootedH3Tree) : Prop :=
  ∃ ps fs : List (V T), (ps ++ fs).Perm (roots T) ∧
    (∀ x ∈ ps, wantsPivot x = true) ∧ (∀ x ∈ fs, CanFold x) ∧ JoinTest ps

namespace MixedFold

def finish (x : V T) : List (V T) :=
  (leafChildren x).drop ((evenChildren x).length % 2)

theorem finish_mem (x : V T) {y : V T} (hy : y ∈ finish x) :
    y ∈ leafChildren x := List.mem_of_mem_drop hy

theorem finish_odd (x : V T)
    (h : (oddChildren x).length % 2 = 0 ∧ 0 < (leafChildren x).length)
    (len : (children x).length % 2 = 1) :
    (finish x).length % 2 = 1 := by
  have eq := (partition_children x).1.length_eq
  simp only [List.length_append] at eq
  rw [finish, List.length_drop]
  obtain ⟨ho, hz⟩ := h
  omega

private abbrev wt (y : V T) := (third y).length

theorem even_block (es zs : List (V T)) (pos : 0 < zs.length)
    (he : ∀ y ∈ es, 0 < wt y ∧ wt y % 2 = 0) (hz : ∀ y ∈ zs, wt y = 0) :
    ∃ block, (block ++ zs.drop (es.length % 2)).Perm (es ++ zs) ∧
      block.length % 2 = 0 ∧ Flexible wt block := by
  by_cases h : es.length % 2 = 0
  · rw [h, List.drop_zero]
    exact ⟨es, .refl _, h, .pairs es h he⟩
  have odd : es.length % 2 = 1 := by omega
  rw [odd]
  cases es with
  | nil => simp at h
  | cons e es =>
    cases zs with
    | nil => simp at pos
    | cons z zs =>
      rw [List.length_cons] at odd
      have p : Flexible wt es := .pairs es (c := 0) (by omega)
        (fun y hy => he y (by simp [hy]))
      have q : Flexible wt [e,z] :=
        .partner (he e (by simp)) (by rw [hz z (by simp)])
      refine ⟨es ++ [e,z], ?_, ?_, p.append q⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons,
          List.drop_zero] using
          (List.perm_middle : (es ++ e :: z :: zs).Perm (e :: (es ++ z :: zs)))
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

/-- Select the two crossings and order all local pairs for the incoming state. -/
theorem reserveOdds (x : V T) (h : CanFold x) (pos : 0 < (oddChildren x).length)
    (off : Bool) :
    ∃ (us : List (V T)) (a b : V T) (out : Bool),
      ((us ++ [a,b]) ++ finish x).Perm (children x) ∧ us.length % 2 = 0 ∧
      wt a % 2 = 1 ∧ wt b % 2 = 1 ∧
      ∀ n k ws, 0 < k → Phase n (k+us.length) out ws →
        Phase n k off (us.map wt ++ ws) := by
  obtain ⟨part, ho, he, hz⟩ := partition_children x
  obtain ⟨len, nz, _⟩ := h
  obtain ⟨es, pe, le, fe⟩ := even_block _ _ nz he hz
  change (es ++ finish x).Perm _ at pe
  generalize oddChildren x = os at *
  match os with
  | [] => simp at pos
  | [_] => simp at len
  | a :: b :: os =>
    simp only [List.length_cons] at len
    have lo : os.length % 2 = 0 := by omega
    have fo : Flexible wt os := .pairs os (c := 1) lo (by
      intro y hy
      have hy' := ho y (by simp [hy])
      exact ⟨by unfold wt; omega, hy'⟩)
    obtain ⟨us, out, pu, step⟩ := (fo.append fe) off
    refine ⟨us, a, b, out, ?_, ?_, ho a (by simp), ho b (by simp), ?_⟩
    · have pp := (List.perm_append_comm (l₁ := us) (l₂ := [a,b])).trans (pu.append_left _)
      apply (pp.append_right _).trans
      apply List.Perm.trans _ part
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        ((pe.append_left os).cons b).cons a
    · rw [pu.length_eq, List.length_append]
      omega
    · rw [pu.length_eq]
      exact step

/-- The final row needs no crossing pair from any other row. Its even
    list of slots can be traversed as alternating forward and back steps on
    one line, including when the only positive host is a single even star. -/
private theorem turn_block (x : V T) (ho : (oddChildren x).length % 2 = 0)
    (hz : 0 < (leafChildren x).length) :
    ∃ us, (us ++ finish x).Perm (children x) ∧ us.length % 2 = 0 ∧ Flexible wt us := by
  obtain ⟨part, odd, he, zero⟩ := partition_children x
  obtain ⟨es, pe, le, fe⟩ := even_block _ _ hz he zero
  have fo : Flexible wt (oddChildren x) := .pairs _ (c := 1) ho (by
    intro y hy
    have hy' := odd y hy
    exact ⟨by unfold wt; omega, hy'⟩)
  refine ⟨oddChildren x ++ es, ?_, by rw [List.length_append]; omega, fo.append fe⟩
  rw [List.append_assoc]
  apply (pe.append_left _).trans
  simpa only [List.append_assoc] using part

/-- Two positive even hosts can replace the two odd crossings. A row
    with both kinds of pairs may be assigned either role. -/
theorem even_row (x : V T) (ho : (oddChildren x).length % 2 = 0)
    (nz : 0 < (leafChildren x).length) (pos : 2 ≤ (evenChildren x).length)
    (off : Bool) :
    ∃ (us : List (V T)) (a b : V T) (out : Bool),
      ((us ++ [a,b]) ++ finish x).Perm (children x) ∧ us.length % 2 = 0 ∧
      (0 < wt a ∧ wt a % 2 = 0) ∧ (0 < wt b ∧ wt b % 2 = 0) ∧
      ∀ n k ws, 0 < k → Phase n (k+us.length) out ws →
        Phase n k off (us.map wt ++ ws) := by
  obtain ⟨part, odd, he, hz⟩ := partition_children x
  have fo : Flexible wt (oddChildren x) := .pairs _ (c := 1) ho (by
    intro y hy
    have hy' := odd y hy
    exact ⟨by unfold wt; omega, hy'⟩)
  unfold finish
  generalize evenChildren x = es at *
  match es with
  | [] => simp at pos
  | [_] => simp at pos
  | a :: b :: es =>
    obtain ⟨vs, pv, lv, fv⟩ := even_block es _ nz
      (fun y hy => he y (by simp [hy])) hz
    obtain ⟨us, out, pu, step⟩ := (fo.append fv) off
    refine ⟨us, a, b, out, ?_, ?_, he a (by simp), he b (by simp), ?_⟩
    · rw [show (a :: b :: es).length % 2 = es.length % 2 by
        simp only [List.length_cons]; omega]
      apply ((pu.append_right _).append_right _).trans
      apply List.Perm.trans _ part
      have move := ((List.perm_append_comm (l₁ := vs) (l₂ := [a,b])).append_right
        ((leafChildren x).drop (es.length % 2))).trans
        (by simpa only [List.append_assoc] using pv.append_left [a,b] :
          (([a,b] ++ vs) ++ (leafChildren x).drop (es.length % 2)).Perm
            ([a,b] ++ (es ++ leafChildren x)))
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        move.append_left (oddChildren x)
    · rw [pu.length_eq, List.length_append]
      omega
    · rw [pu.length_eq]
      exact step

def TraceWith (finish : V T → List (V T)) (fs ys : List (V T)) : Prop :=
  (ys ++ fs.flatMap finish).Perm (fs.flatMap children) ∧
  ∀ r k, Span r k fs → Run r k k (ys.map H3Vertex.parent)

abbrev Trace (fs ys : List (V T)) := TraceWith finish fs ys

theorem wrapWith {finish : V T → List (V T)} {x : V T} {us : List (V T)} {b : V T} {fs ys : List (V T)}
    (part : ((us ++ [b]) ++ finish x).Perm (children x)) (len : us.length % 2 = 1)
    (t : TraceWith finish fs ys) : TraceWith finish (x :: fs) (us ++ (ys ++ [b])) := by
  have own (y : V T) (hy : y ∈ us ++ [b]) : y.parent = x :=
    children_parent x y (part.mem_iff.mp (List.mem_append.mpr (.inl hy)))
  have parents : us.map H3Vertex.parent = List.replicate us.length x :=
    List.map_eq_replicate_iff.mpr (fun y hy => own y (by simp [hy]))
  constructor
  · rw [List.flatMap_cons, List.flatMap_cons]
    have p := (List.perm_append_comm_assoc ys ([b] ++ finish x)
      (fs.flatMap finish)).append_left us
    simpa only [List.append_assoc] using
      p.trans (by simpa only [List.append_assoc] using part.append t.1)
  · intro r k s
    rw [Span] at s
    have first := sweep (r := r) (k := k) (xs := [x]) (w := fun _ => us.length)
      (by exact ⟨s.1, trivial⟩) (fun _ _ => len)
    simp only [pay, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_cons, List.length_nil] at first
    rw [List.map_append, List.map_append, parents, List.map_cons, List.map_nil,
      own b (by simp)]
    exact first.join ((t.2 r _ s.2).join (.back s.1 (.nil _)))

theorem wrap {x : V T} {us : List (V T)} {b : V T} {fs ys : List (V T)}
    (part : ((us ++ [b]) ++ finish x).Perm (children x)) (len : us.length % 2 = 1)
    (t : Trace fs ys) : Trace (x :: fs) (us ++ (ys ++ [b])) := by
  exact wrapWith part len t

def Tail (fs : List (V T)) (off : Bool) : Prop :=
  ∃ (ys : List (V T)) (out : Bool), Trace fs ys ∧
    ∀ ws, (∀ n k, 0 < k → Phase n k out ws) →
      ∀ n k, 0 < k → Phase n k off (ys.map wt ++ ws)

/-- A folded row has odd residual zero count. -/
def ReturnRow (x : V T) : Prop :=
  (oddChildren x).length % 2 = 0 ∧ 0 < (leafChildren x).length

/-- For each nested pair use two crossings of a common parity.
    A singleton at the turn has no restriction on star counts. -/
def ReturnPairs : List (V T) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest =>
      ((0 < (oddChildren x).length ∧ 0 < (oddChildren y).length) ∨
        (2 ≤ (evenChildren x).length ∧ 2 ≤ (evenChildren y).length)) ∧ ReturnPairs rest

private theorem turn (x : V T) (h : ReturnRow x) (off : Bool) : Tail [x] off := by
  obtain ⟨ws, p, l, f⟩ := turn_block x h.1 h.2
  obtain ⟨us, out, pu, next⟩ := f off
  have part := (pu.append_right _).trans p
  refine ⟨us, out, ⟨by simpa only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using part, ?_⟩, ?_⟩
  · intro r k s
    have parents : us.map H3Vertex.parent = List.replicate us.length x := by
      apply List.map_eq_replicate_iff.mpr
      exact fun y hy => children_parent x y (part.mem_iff.mp (List.mem_append.mpr (.inl hy)))
    have run (j : Nat) : Run r k k (List.replicate (2*j) x) := by
      induction j with
      | zero => exact .nil _
      | succ j ih =>
        rw [show 2*(j+1) = 2*j+1+1 by omega, List.replicate_succ, List.replicate_succ]
        exact .forward s.1 (.back s.1 ih)
    rw [parents, pu.length_eq, show ws.length = 2*(ws.length/2) by omega]
    exact run _
  · intro tail can n k hk
    exact next _ _ _ hk (can _ _ (by omega))

private theorem reserve (x : V T) (h : ReturnRow x) (bit : Nat)
    (pos : (bit = 1 ∧ 0 < (oddChildren x).length) ∨
      (bit = 0 ∧ 2 ≤ (evenChildren x).length)) (off : Bool) :
    ∃ (us : List (V T)) (a b : V T) (out : Bool),
      ((us ++ [a,b]) ++ finish x).Perm (children x) ∧ us.length % 2 = 0 ∧
      (0 < wt a ∧ wt a % 2 = bit) ∧ (0 < wt b ∧ wt b % 2 = bit) ∧
      ∀ n k ws, 0 < k → Phase n (k+us.length) out ws →
        Phase n k off (us.map wt ++ ws) := by
  rcases pos with ⟨rfl, p⟩ | ⟨rfl, p⟩
  · obtain ⟨us, a, b, out, q, l, ha, hb, next⟩ :=
      reserveOdds x ⟨h.1, h.2, .inl p⟩ p off
    exact ⟨us, a, b, out, q, l, ⟨by omega, ha⟩, ⟨by omega, hb⟩, next⟩
  · exact even_row x h.1 h.2 p off

private def flip (bit : Nat) (off : Bool) := if bit = 0 then !off else off

private theorem cross {a b bit n k : Nat} {off : Bool} {ws : List Nat}
    (hk : 0 < k) (ha : 0 < a ∧ a % 2 = bit) (hb : 0 < b ∧ b % 2 = bit)
    (next : Phase n (k+2) (flip bit off) ws) : Phase n k off (a :: b :: ws) := by
  unfold flip at next
  split at next
  · exact Phase.even_pair hk (by omega) (by omega) (by split <;> omega) next
  · exact Phase.odd_pair hk (by omega) (by omega) next

/-- Nest an even number of paired rows around any closed walk.
    A lone last row can turn only when the inner walk is empty. -/
theorem loopAround (fs : List (V T)) (ok : ∀ x ∈ fs, ReturnRow x)
    (pairs : ReturnPairs fs) (core : List (V T)) (base : ∀ i, Tail core i)
    (allowed : fs.length % 2 = 0 ∨ core = []) (off : Bool) : Tail (fs ++ core) off := by
  match fs with
  | [] => exact base off
  | [x] =>
    have nil := allowed.resolve_left (by simp)
    subst core
    exact turn x (ok x (by simp)) off
  | x :: y :: rest =>
    rw [ReturnPairs] at pairs
    have shared : ∃ bit : Nat, ∀ z ∈ [x,y],
        (bit = 1 ∧ 0 < (oddChildren z).length) ∨
        (bit = 0 ∧ 2 ≤ (evenChildren z).length) := by
      rcases pairs.1 with ⟨p, q⟩ | ⟨p, q⟩
      · exact ⟨1, by simp [p, q]⟩
      · exact ⟨0, by simp [p, q]⟩
    obtain ⟨bit, use⟩ := shared
    obtain ⟨us, a, b, mid, p, l, ha, hb, step⟩ :=
      reserve x (ok x (by simp)) bit (use x (by simp)) off
    obtain ⟨vs, c, d, after, q, m, hc, hd, move⟩ :=
      reserve y (ok y (by simp)) bit (use y (by simp)) (flip bit mid)
    have allow : rest.length % 2 = 0 ∨ core = [] := by
      simp only [List.length_cons] at allowed
      exact allowed.imp_left (by omega)
    obtain ⟨zs, out, tz, next⟩ :=
      loopAround rest (fun z hz => ok z (by simp [hz])) pairs.2 core base allow after
    have ty := wrap (x := y) (us := c :: vs) (b := d)
      (by
        have pp := (List.perm_middle (a := c) (l₁ := vs) (l₂ := [d])).symm
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          (pp.append_right _).trans (by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using q))
      (by rw [List.length_cons]; omega) tz
    have tx := wrap (x := x) (us := us ++ [a]) (b := b)
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using p)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) ty
    refine ⟨_, flip bit out, tx, ?_⟩
    intro ws can n k hk
    have back : ∀ n k, 0 < k → Phase n k out (wt d :: wt b :: ws) :=
      fun n k hk => cross hk hd hb (can n _ (by omega))
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    apply step n k _ hk
    apply cross (by omega) ha hc
    apply move _ _ _ (by omega)
    exact next _ back _ _ (by omega)

private theorem loop (fs : List (V T)) (ok : ∀ x ∈ fs, ReturnRow x)
    (pairs : ReturnPairs fs) (off : Bool) : Tail fs off := by
  simpa only [List.append_nil] using loopAround fs ok pairs []
    (fun i => ⟨[], i, ⟨.nil, fun _ _ _ => .nil _⟩, fun _ h => h⟩) (.inr rfl) off

private theorem close (ds ss : List (V T))
    (hd : ∀ x ∈ ds, ReturnRow x) (pairs : ReturnPairs ds)
    (hs : ∀ x ∈ ss, CanFold x ∧ (oddChildren x).length = 0) (off : Bool) :
    CrossRow.Excursion (ds ++ ss) finish off := by
  obtain ⟨ys, out, ⟨perm, run⟩, step⟩ := loop ds hd pairs off
  have shallow : (ss.flatMap finish).Perm (ss.flatMap children) := by
    induction ss with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨⟨_, _, cut⟩, ho⟩ := hs x (by simp)
      have he := cut.resolve_left (by omega)
      have p := (partition_children x).1
      have h1 := List.eq_nil_of_length_eq_zero ho
      have h2 := List.eq_nil_of_length_eq_zero he
      have eq : (finish x).Perm (children x) := by
        simpa [finish, h1, h2] using p
      exact eq.append (ih (fun y hy => hs y (by simp [hy])))
  refine ⟨ys, ?_, fun r k s => run r k (span_append.mp s).1, ?_⟩
  · rw [List.flatMap_append, List.flatMap_append, ← List.append_assoc]
    exact perm.append shallow
  · simpa only [List.append_nil] using step [] (fun n k _ => Phase.stop n k out)

def Plan (T : RootedH3Tree) : Prop :=
  ∃ ps ds ss : List (V T), (ps ++ (ds ++ ss)).Perm (roots T) ∧
    (∀ x ∈ ps, wantsPivot x = true) ∧ JoinTest ps ∧
    (∀ x ∈ ds, ReturnRow x) ∧ ReturnPairs ds ∧
    (∀ x ∈ ss, CanFold x ∧ (oddChildren x).length = 0)

theorem zero_plan (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (oddLen : ∀ x ∈ roots T, (children x).length % 2 = 1) (test : Plan T) : Zero T := by
  obtain ⟨ps, ds, ss, perm, hp, key, hds, pairs, hss⟩ := test
  obtain ⟨early, late, pr, a, b, ready⟩ := CrossRow.plan ps
    (fun x hx => ⟨oddLen x (perm.mem_iff.mp (List.mem_append.mpr (.inl hx))), hp x hx⟩) key
  refine CrossRow.zero_tail early late (ds ++ ss) hc ((pr.append_right _).trans perm)
    hd a b ready finish ?_ ?_ ?_ (close ds ss hds pairs hss)
  · intro x y hy
    exact children_parent x y (List.mem_filter.mp (List.mem_filter.mp (finish_mem x hy)).1).1
  · intro x _ y hy
    exact (partition_children x).2.2.2 y (finish_mem x hy)
  · intro x hx
    have h : ReturnRow x := by
      rcases List.mem_append.mp hx with h | h
      · exact hds x h
      · exact ⟨(hss x h).1.1, (hss x h).1.2.1⟩
    exact finish_odd x h (oddLen x (perm.mem_iff.mp (List.mem_append.mpr (.inr hx))))

theorem pairs_odd (ds : List (V T)) (h : ∀ x ∈ ds, 0 < (oddChildren x).length) :
    ReturnPairs ds := by
  match ds with
  | [] | [_] => trivial
  | x :: y :: rest => exact ⟨.inl ⟨h x (by simp), h y (by simp)⟩,
      pairs_odd rest (fun z hz => h z (by simp [hz]))⟩

theorem pairs_even (ds : List (V T)) (h : ∀ x ∈ ds, 2 ≤ (evenChildren x).length) :
    ReturnPairs ds := by
  match ds with
  | [] | [_] => trivial
  | x :: y :: rest => exact ⟨.inr ⟨h x (by simp), h y (by simp)⟩,
      pairs_even rest (fun z hz => h z (by simp [hz]))⟩

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (oddLen : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (test : MixedFoldCounts T) : Zero T := by
  obtain ⟨ps, fs, perm, hp, hf, key⟩ := test
  let pos := fun x : V T => decide (0 < (oddChildren x).length)
  let ds := fs.filter pos
  let ss := fs.filter fun x => !pos x
  have split : (ds ++ ss).Perm fs := List.filter_append_perm _ _
  refine zero_plan hc hd oddLen ⟨ps, ds, ss, (split.append_left _).trans perm, hp, key,
    ?_, pairs_odd ds (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2), ?_⟩
  · intro x hx
    have h := hf x (List.mem_filter.mp hx).1
    exact ⟨h.1, h.2.1⟩
  · intro x hx
    obtain ⟨m, h⟩ := List.mem_filter.mp hx
    exact ⟨hf x m, by simpa [pos] using h⟩

end MixedFold

/-- A row must keep its pivot if an odd star remains unpaired, or if
    there are even stars but no two odd crossings or no spare zero. -/
def fixedPivot (x : V T) : Bool :=
  decide ((oddChildren x).length % 2 = 1 ∨
    (0 < (evenChildren x).length ∧
      ((oddChildren x).length = 0 ∨ (leafChildren x).length = 0)))

/-- b,d count compulsory even pivots. The optional early and late
    even pivots give intervals of lengths u and v above those counts. -/
def FoldWindow (a b c d u v : Nat) : Prop :=
  (b % 2 ≤ u ∧ d % 2 ≤ v ∧ (c % 2 = 0 ∨ b = 0 ∨ 0 < a)) ∨
  ((b+1) % 2 ≤ u ∧ (d+1) % 2 ≤ v ∧ c % 2 = 0)

/-- Only the smallest available counts of each common parity are needed. -/
theorem foldWindow_iff (a b c d u v : Nat) :
    FoldWindow a b c d u v ↔
      ∃ i j, i ≤ u ∧ j ≤ v ∧ JoinCounts a (b+i) c (d+j) := by
  constructor
  · rintro (⟨hi, hj, h⟩ | ⟨hi, hj, h⟩)
    · exact ⟨_, _, hi, hj, (joinCounts_iff ..).mpr (by omega)⟩
    · exact ⟨_, _, hi, hj, (joinCounts_iff ..).mpr (by omega)⟩
  · rintro ⟨i, j, hi, hj, h⟩
    rw [joinCounts_iff] at h
    unfold FoldWindow
    omega

def WindowTest (xs : List (V T)) (u v : Nat) : Prop :=
  let l := xs.filter earlyRow
  let r := xs.filter fun x => !earlyRow x
  FoldWindow (l.filter oddPivot).length (l.filter fun x => !oddPivot x).length
    (r.filter oddPivot).length (r.filter fun x => !oddPivot x).length u v

def FoldTest (T : RootedH3Tree) : Prop :=
  let rs := roots T
  let opt := (rs.filter fun x => !fixedPivot x).filter wantsPivot
  WindowTest (rs.filter fixedPivot) (opt.filter earlyRow).length
    (opt.filter fun x => !earlyRow x).length

private theorem drop_filter {α : Type} {xs : List α} {p : α → Bool}
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨m, yes⟩ := List.mem_filter.mp hx
  simp [h x m] at yes

private theorem window_select (ps us vs : List (V T))
    (hu : ∀ x ∈ us, earlyRow x = true ∧ oddPivot x = false)
    (hv : ∀ x ∈ vs, earlyRow x = false ∧ oddPivot x = false)
    (test : WindowTest ps us.length vs.length) :
    ∃ ks rest, (ks ++ rest).Perm (us ++ vs) ∧ JoinTest (ps ++ ks) := by
  unfold WindowTest at test
  obtain ⟨i, j, hi, hj, key⟩ := (foldWindow_iff ..).mp test
  let a := us.take i
  let b := vs.take j
  have ha : ∀ x ∈ a, earlyRow x = true ∧ oddPivot x = false :=
    fun x hx => hu x (List.mem_of_mem_take hx)
  have hb : ∀ x ∈ b, earlyRow x = false ∧ oddPivot x = false :=
    fun x hx => hv x (List.mem_of_mem_take hx)
  refine ⟨a ++ b, us.drop i ++ vs.drop j, ?_, ?_⟩
  · have pp := (List.perm_append_comm_assoc b (us.drop i) (vs.drop j)).append_left a
    simpa only [List.append_assoc] using
      pp.trans (by
        rw [← List.append_assoc, show a ++ us.drop i = us from List.take_append_drop ..,
          show b ++ vs.drop j = vs from List.take_append_drop ..])
  · have au : a.filter earlyRow = a := List.filter_eq_self.mpr (fun x hx => (ha x hx).1)
    have av : a.filter (fun x => !earlyRow x) = [] :=
      drop_filter (fun x hx => by simp [(ha x hx).1])
    have bu : b.filter earlyRow = [] := drop_filter (fun x hx => (hb x hx).1)
    have bv : b.filter (fun x => !earlyRow x) = b :=
      List.filter_eq_self.mpr (fun x hx => by simp [(hb x hx).1])
    have ao : a.filter oddPivot = [] := drop_filter (fun x hx => (ha x hx).2)
    have bo : b.filter oddPivot = [] := drop_filter (fun x hx => (hb x hx).2)
    have ae : a.filter (fun x => !oddPivot x) = a :=
      List.filter_eq_self.mpr (fun x hx => by simp [(ha x hx).2])
    have be : b.filter (fun x => !oddPivot x) = b :=
      List.filter_eq_self.mpr (fun x hx => by simp [(hb x hx).2])
    have la : a.length = i := by simp [a, Nat.min_eq_left hi]
    have lb : b.length = j := by simp [b, Nat.min_eq_left hj]
    simpa only [JoinTest, List.filter_append, au, av, bu, bv, ao, bo, ae, be,
      List.filter_nil, List.nil_append, List.append_nil, List.length_append, la, lb] using key

private theorem fixed_wants (x : V T) (hx : fixedPivot x = true) : wantsPivot x = true :=
  decide_eq_true ((of_decide_eq_true hx).imp_right And.left)

private theorem movable (x : V T) (hl : (children x).length % 2 = 1)
    (h : (!fixedPivot x) = true) : CanFold x ∧ oddPivot x = false := by
  have eq := (partition_children x).1.length_eq
  simp only [List.length_append] at eq
  have hn : ¬ ((oddChildren x).length % 2 = 1 ∨
      (0 < (evenChildren x).length ∧
        ((oddChildren x).length = 0 ∨ (leafChildren x).length = 0))) := by
    intro p
    have yes : fixedPivot x = true := decide_eq_true p
    simp [yes] at h
  exact ⟨by unfold CanFold; omega, decide_eq_false (by omega)⟩

/-- Fold all eligible rows. For a partial fold use MixedFoldCounts directly. -/
theorem MixedFoldCounts.of_test
    (oddLen : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (test : JoinTest ((roots T).filter fixedPivot)) : MixedFoldCounts T := by
  refine ⟨_, _, List.filter_append_perm fixedPivot (roots T), ?_, ?_, test⟩
  · exact fun x hx => fixed_wants x (List.mem_filter.mp hx).2
  · intro x hx
    obtain ⟨m, h⟩ := List.mem_filter.mp hx
    exact (movable x (oddLen x m) h).1

/-- Determine how many optional early and late pivots to retain, then
    construct the partition. The input has no ordering or witness data. -/
theorem MixedFoldCounts.of_window
    (oddLen : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (test : FoldTest T) : MixedFoldCounts T := by
  let ps := (roots T).filter fixedPivot
  let fs := (roots T).filter fun x => !fixedPivot x
  let opt := fs.filter wantsPivot
  let rest := fs.filter fun x => !wantsPivot x
  let u := opt.filter earlyRow
  let v := opt.filter fun x => !earlyRow x
  have eligible (x : V T) (hx : x ∈ fs) : CanFold x ∧ oddPivot x = false := by
    obtain ⟨m, h⟩ := List.mem_filter.mp hx
    exact movable x (oddLen x m) h
  have bit (x : V T) (hx : x ∈ opt) : oddPivot x = false :=
    (eligible x (List.mem_filter.mp hx).1).2
  obtain ⟨ks, rs, part, key⟩ := window_select ps u v (by
    intro x hx
    obtain ⟨m, h⟩ := List.mem_filter.mp hx
    exact ⟨h, bit x m⟩) (by
    intro x hx
    obtain ⟨m, h⟩ := List.mem_filter.mp hx
    exact ⟨by simpa using h, bit x m⟩) test
  have choice : (ks ++ rs).Perm opt := part.trans (List.filter_append_perm _ _)
  have split : ((ks ++ rs) ++ rest).Perm fs :=
    (choice.append_right _).trans (List.filter_append_perm _ _)
  refine ⟨ps ++ ks, rs ++ rest, ?_, ?_, ?_, key⟩
  · simpa only [List.append_assoc] using
      (split.append_left ps).trans (List.filter_append_perm fixedPivot (roots T))
  · intro x hx
    rcases List.mem_append.mp hx with hp | hk
    · exact fixed_wants x (List.mem_filter.mp hp).2
    · exact (List.mem_filter.mp (choice.mem_iff.mp (List.mem_append.mpr (.inl hk)))).2
  · intro x hx
    rw [List.append_assoc] at split
    exact (eligible x (split.mem_iff.mp (List.mem_append.mpr (.inr hx)))).1

/-- A local sufficient condition with no counts of groups left to test. -/
theorem MixedFoldCounts.of_local
    (oddLen : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (rows : ∀ x ∈ roots T, (oddChildren x).length % 2 = 1 ∨
      evenChildren x = [] ∨ (0 < (oddChildren x).length ∧ 0 < (leafChildren x).length)) :
    MixedFoldCounts T := by
  refine ⟨_, _, List.filter_append_perm oddPivot (roots T), ?_, ?_, ?_⟩
  · intro x hx
    exact decide_eq_true (.inl (of_decide_eq_true (List.mem_filter.mp hx).2))
  · intro x hx
    obtain ⟨m, h⟩ := List.mem_filter.mp hx
    have no : (oddChildren x).length % 2 ≠ 1 := by simpa [oddPivot] using h
    have l := oddLen x m
    have eq := (partition_children x).1.length_eq
    simp only [List.length_append] at eq
    unfold CanFold
    rcases (rows x m).resolve_left no with he | hp
    · rw [he, List.length_nil] at eq ⊢
      omega
    · exact ⟨by omega, hp.2, .inl hp.1⟩
  · have none (p : V T → Bool) :
        (((roots T).filter oddPivot).filter p).filter (fun x => !oddPivot x) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨m, no⟩ := List.mem_filter.mp hx
      have yes := (List.mem_filter.mp (List.mem_filter.mp m).1).2
      simp [yes] at no
    unfold JoinTest JoinCounts
    exact .inl ⟨by rw [none]; rfl, by rw [none]; rfl⟩

theorem mixed_fold (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (test : MixedFoldCounts {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => MixedFold.zero h0 hd odd test)

end GracefulDiam6.SD62
