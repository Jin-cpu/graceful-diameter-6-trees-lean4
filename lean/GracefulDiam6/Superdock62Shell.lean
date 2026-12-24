import GracefulDiam6.Superdock62Turn
import GracefulDiam6.Superdock62ShiftTail

/-! A last odd host can be reached after an arbitrary closed inner walk.
    In the displaced state the closing visit uses a spare zero first. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}

namespace MixedFold
namespace Shell

private abbrev wt (x : V T) := (third x).length

def Single (x : V T) : Prop :=
  ReturnRow x ∧ (oddChildren x).length = 0 ∧ (evenChildren x).length = 1

private theorem splitSingle (x : V T) (h : Single x) (off : Bool) :
    ∃ a b, ([a,b] ++ finish x).Perm (children x) ∧
      wt a % 2 = 0 ∧ wt b % 2 = 0 ∧ 0 < (if off then wt b else wt a) := by
  obtain ⟨p, _, he, hz⟩ := partition_children x
  obtain ⟨⟨_, nz⟩, empty, one⟩ := h
  rw [List.eq_nil_of_length_eq_zero empty, List.nil_append] at p
  unfold finish
  generalize evenChildren x = es at *
  generalize leafChildren x = zs at *
  match es, zs with
  | [], _ => simp at one
  | _ :: _ :: _, _ => simp at one
  | [_], [] => simp at nz
  | [a], b :: bs =>
    have ha := he a (by simp)
    have hb := hz b (by simp)
    cases off
    · exact ⟨a, b, p, ha.2, by unfold wt; omega, ha.1⟩
    · exact ⟨b, a, (List.Perm.swap _ _ _).trans p,
        by unfold wt; omega, ha.2, ha.1⟩

/-- Each odd nest of single-even rows reverses the incoming corner. -/
private theorem singles (xs : List (V T)) (all : ∀ x ∈ xs, Single x)
    (odd : xs.length % 2 = 1) (off : Bool) :
    ∃ ys, Trace xs ys ∧ ∀ ws, (∀ n k, 0 < k → Phase n k (!off) ws) →
      ∀ n k, 0 < k → Phase n k off (ys.map wt ++ ws) := by
  match xs with
  | [] => simp at odd
  | [x] =>
    obtain ⟨a,b,p,ha,hb,hp⟩ := splitSingle x (all x (by simp)) off
    have t := wrap (x := x) (us := [a]) (b := b) (fs := []) (ys := [])
      p rfl ⟨.nil, fun _ _ _ => .nil _⟩
    exact ⟨_, t, fun ws next n k hk =>
      Phase.even_pair hk ha hb hp (next n _ (by omega))⟩
  | x :: y :: rest =>
    obtain ⟨a,b,p,ha,hb,hp⟩ := splitSingle x (all x (by simp)) off
    obtain ⟨c,d,q,hc,hd,hq⟩ := splitSingle y (all y (by simp)) (!off)
    obtain ⟨zs,t,step⟩ := singles rest (fun z hz => all z (by simp [hz]))
      (by simp only [List.length_cons] at odd; omega) (!off)
    have ty := wrap (x := y) (us := [c]) (b := d) q rfl t
    have tx := wrap (x := x) (us := [a]) (b := b) p rfl ty
    refine ⟨_, tx, ?_⟩
    intro ws next n k hk
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    have one : 0 < (if off then wt c else wt a) := by
      cases off <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_false, ite_true]
    have two : 0 < (if off then wt b else wt d) := by
      cases off <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_false, ite_true]
    apply Phase.even_pair hk ha hc one
    apply step _ _ n _ (by omega)
    intro m j hj
    rw [Bool.not_not]
    exact Phase.even_pair hj hd hb two (next m _ (by omega))

def Inside (fs ws ss : List (V T)) : Prop :=
  (∀ x ∈ fs, ReturnRow x) ∧ ReturnPairs fs ∧
  (∀ x ∈ ws, Single x) ∧ (ws = [] ∨ (fs.length % 2 = 0 ∧ ws.length % 2 = 1)) ∧
  (∀ x ∈ ss, ReturnRow x ∧ (oddChildren x).length = 0 ∧ (evenChildren x).length = 0)





private theorem own (x : V T) (y : V T) (hy : y ∈ finish x) : y.parent = x :=
  children_parent x y (List.mem_filter.mp (List.mem_filter.mp (finish_mem x hy)).1).1

private theorem leaf (x : V T) (y : V T) (hy : y ∈ finish x) : wt y = 0 :=
  (partition_children x).2.2.2 y (finish_mem x hy)

private theorem leaves (xs : List (V T)) (y : V T) (hy : y ∈ xs.flatMap finish) : wt y = 0 := by
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hy
  exact leaf x y h

private theorem complete {front ds vs : List (V T)} {x b : V T} {off : Bool}
    (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (pr : (front ++ x :: ds).Perm (roots T))
    (len : ∀ v ∈ front, (children v).length % 2 = 1)
    (loads : MixedRow.NormalFront front)
    (rem : ∀ v ∈ x :: ds, (finish v).length % 2 = 1)
    (trace : Trace (x :: ds) (vs ++ [b])) (pb : b.parent = x) (hb : wt b % 2 = 1)
    (next : ∀ ws, (∀ n k, 0 < k → Phase n k off ws) →
      ∀ n k, 0 < k → Chain n k (vs.map wt ++ ws)) : Zero T := by
  cases off
  · refine MixedRow.zero_prefixed id finish leaf own [] [] front (x :: ds) finish
      rfl (by simp) ⟨vs ++ [b], trace.1, fun {r k} s => trace.2 r k s, ?_⟩
      hc len loads rem (leaves _) own (by simpa using pr) hd
    intro n k hk
    rw [List.map_append]
    exact next [wt b] (fun _ _ _ => Chain.prepend_odd Reach.stop hb) n k hk
  have odd := rem x (by simp)
  have split : ∃ z zs, finish x = z :: zs := by
    cases h : finish x with
    | nil => simp [h] at odd
    | cons z zs => exact ⟨z,zs,rfl⟩
  obtain ⟨z,zs,h⟩ := split
  have hz : z ∈ finish x := by simp [h]
  let extra := fun v : V T => (finish v).drop 1
  have ex : extra x = zs := by simp [extra,h]
  obtain ⟨early, late, groups, empty, plenty⟩ :
      ∃ early late : List (V T), early ++ late = [x] ∧ early.flatMap extra = [] ∧
        ∀ v ∈ late, 0 < (extra v).length ∧ (extra v).length % 2 = 0 := by
    rw [h, List.length_cons] at odd
    by_cases e : zs = []
    · exact ⟨[x],[],rfl,by simp [ex,e],by simp⟩
    · refine ⟨[],[x],rfl,rfl,?_⟩
      intro v hv
      obtain rfl : v = x := by simpa using hv
      rw [ex]
      have pos := List.length_pos_iff.mpr e
      omega
  refine MixedRow.zero_prefixed id extra
    (fun v y hy => leaf v y (List.mem_of_mem_drop hy))
    (fun v y hy => own v y (List.mem_of_mem_drop hy))
    early late front ds finish empty plenty ?_ hc len loads
    (fun v hv => rem v (by simp [hv])) (leaves _) own ?_ hd
  · rw [groups]
    refine ⟨vs ++ [z,b], ?_, ?_, ?_⟩
    · have swap := (List.Perm.swap b z (zs ++ ds.flatMap finish)).append_left vs
      have part := trace.1
      rw [List.flatMap_cons, h] at part
      simpa only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, id_eq,
        List.append_nil, List.nil_append, List.cons_append, List.append_assoc, ex] using
        swap.trans (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
          List.flatMap_cons] using part)
    · intro r k s
      change Span r k (x :: ds) at s
      have walk := (trace.2 r k s).join
        (Run.forward (x := x) s.1 (.nil _))
      simpa only [List.map_append, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, List.append_assoc, List.cons_append, List.nil_append,
        own x z hz, pb] using walk
    · intro n k hk
      rw [List.map_append]
      apply next _ _ n k hk
      intro m j _
      change Phase m j true [wt z, wt b]
      rw [leaf x z hz]
      exact ShiftTail.skip _ _ _ hb
  · simpa [groups] using pr

/-- An outer row with a spare zero protects the last odd charge.
    The inner walk may have either output state. -/
def Plan (T : RootedH3Tree) : Prop :=
  ∃ (front : List (V T)) (x : V T) (fs ws ss : List (V T)),
    (front ++ x :: ((fs ++ ws) ++ ss)).Perm (roots T) ∧
    (∀ v ∈ front.flatMap children, (third v).length % 2 = 1) ∧
    ReturnRow x ∧ 0 < (oddChildren x).length ∧ Inside fs ws ss

def Closed (xs : List (V T)) : Prop :=
  (∀ x ∈ xs, ReturnRow x) ∧ ∀ off, Tail xs off

theorem around (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (front : List (V T)) (x : V T) (ds : List (V T))
    (pr : (front ++ x :: ds).Perm (roots T))
    (loads : MixedRow.NormalFront front)
    (hx : ReturnRow x) (ho : 0 < (oddChildren x).length)
    (inner : Closed ds) : Zero T := by
  obtain ⟨ok,loop⟩ := inner
  obtain ⟨us,a,b,mid,p,l,ha,hb,step⟩ := reserveOdds x ⟨hx.1,hx.2,.inl ho⟩ ho false
  obtain ⟨ys,out,t,next⟩ := loop mid
  have part : (((a :: us) ++ [b]) ++ finish x).Perm (children x) := by
    have move := (List.perm_middle (a := a) (l₁ := us) (l₂ := [b])).symm
    apply (List.Perm.append_right _ _).trans p
    simpa only [List.cons_append, List.append_assoc] using move
  have walk := wrap (x := x) (us := a :: us) (b := b) part
    (by rw [List.length_cons]; omega) t
  rw [← List.append_assoc] at walk
  have pb : b.parent = x := children_parent x b (p.mem_iff.mp (by simp))
  refine complete (off := out) hc hd pr
    (fun v hv => lens v (pr.mem_iff.mp (List.mem_append.mpr (.inl hv)))) loads
    ?_ walk pb hb ?_
  · intro v hv
    refine finish_odd v ?_ (lens v (pr.mem_iff.mp (List.mem_append.mpr (.inr hv))))
    rcases List.mem_cons.mp hv with rfl | h
    · exact hx
    · exact ok _ h
  · intro tail pay n k hk
    simp only [List.map_append, List.map_cons, List.cons_append, List.append_assoc]
    apply Chain.prepend_odd _ ha
    exact step n (k+1) _ (by omega) (next tail pay n _ (by omega))



private theorem prepend {xs ds : List (V T)} (ok : ∀ x ∈ xs, ReturnRow x)
    (pair : ReturnPairs xs) (even : xs.length % 2 = 0) (inner : Closed ds) :
    Closed (xs ++ ds) := by
  refine ⟨?_, loopAround xs ok pair ds inner.2 (.inl even)⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (ok x) (inner.1 x)

private theorem shallow {ds ss : List (V T)} (inner : Closed ds)
    (hs : ∀ x ∈ ss, ReturnRow x ∧ (oddChildren x).length = 0 ∧ (evenChildren x).length = 0) :
    Closed (ds ++ ss) := by
  have zeros : (ss.flatMap finish).Perm (ss.flatMap children) := by
    induction ss with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨_,o,e⟩ := hs x (by simp)
      have p : (finish x).Perm (children x) := by
        simpa [finish, List.eq_nil_of_length_eq_zero o, List.eq_nil_of_length_eq_zero e]
          using (partition_children x).1
      exact p.append (ih (fun y hy => hs y (by simp [hy])))
  constructor
  · intro x hx
    exact (List.mem_append.mp hx).elim (inner.1 x) (fun h => (hs x h).1)
  intro off
  obtain ⟨ys,out,⟨part,run⟩,next⟩ := inner.2 off
  refine ⟨ys,out,⟨?_,fun r k s => run r k (span_append.mp s).1⟩,next⟩
  simpa only [List.flatMap_append, List.append_assoc] using part.append zeros

theorem inside {fs ws ss : List (V T)} (h : Inside fs ws ss) :
    Closed ((fs ++ ws) ++ ss) := by
  obtain ⟨hf,hp,hw,par,hs⟩ := h
  apply shallow _ hs
  have base : ∀ i, Tail ws i := by
    intro i
    rcases par with rfl | p
    · exact ⟨[], i, ⟨.nil, fun _ _ _ => .nil _⟩, fun _ f => f⟩
    obtain ⟨ys,t,q⟩ := singles ws hw p.2 i
    exact ⟨ys, !i, t, q⟩
  refine ⟨?_,loopAround fs hf hp ws base (par.elim Or.inr (fun p => .inl p.1))⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (hf x) (fun m => (hw x m).1)

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (plan : Plan T) : Zero T := by
  obtain ⟨front,x,fs,ws,ss,pr,loads,hx,ho,inner⟩ := plan
  exact around hc hd lens _ _ _ pr (MixedRow.normal_of_odd _ loads) hx ho (inside inner)

/-- The outer row pays both crossings when needed. The next row can
    give its positive host to either crossing because the inside flips. -/
private theorem richSingle (x y : V T) (ws : List (V T)) (hx : ReturnRow x)
    (rich : 2 ≤ (evenChildren x).length) (hy : Single y)
    (all : ∀ z ∈ ws, Single z) (odd : ws.length % 2 = 1) :
    Closed (x :: y :: ws) := by
  constructor
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hx
    rcases List.mem_cons.mp h with rfl | h
    · exact hy.1
    exact (all z h).1
  intro off
  obtain ⟨us,a,b,i,p,l,ha,hb,step⟩ := even_row x hx.1 hx.2 rich off
  obtain ⟨c,d,q,hc,hd,hq⟩ := splitSingle y hy (!i)
  obtain ⟨zs,t,next⟩ := singles ws all odd (!i)
  have ty := wrap (x := y) (us := [c]) (b := d) q rfl t
  have tx := wrap (x := x) (us := us ++ [a]) (b := b)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using p)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) ty
  refine ⟨_, !i, tx, ?_⟩
  intro tail pay n k hk
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  apply step n k _ hk
  have one : 0 < (if i then wt c else wt a) := by
    cases i
    · exact ha.1
    · exact hq
  have two : 0 < (if i then wt b else wt d) := by
    cases i
    · exact hq
    · exact hb.1
  apply Phase.even_pair (by omega) ha.2 hc one
  apply next _ _ _ _ (by omega)
  intro m j hj
  rw [Bool.not_not]
  exact Phase.even_pair hj hd hb.2 two (pay m _ (by omega))

/-- Oddly many pure even rows, with no size condition on any host. -/
private theorem pure (ps : List (V T))
    (hp : ∀ v ∈ ps, ReturnRow v ∧ (oddChildren v).length = 0 ∧ 0 < (evenChildren v).length)
    (odd : ps.length % 2 = 1) : ∃ ds, ds.Perm ps ∧ Closed ds := by
  let es := ps.filter rich
  let ws := ps.filter fun x => !rich x
  have split : (es ++ ws).Perm ps := List.filter_append_perm _ _
  have len := split.length_eq
  rw [List.length_append] at len
  have he (x : V T) (h : x ∈ es) : ReturnRow x ∧ 2 ≤ (evenChildren x).length :=
    ⟨(hp x (List.mem_filter.mp h).1).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  have hw (x : V T) (h : x ∈ ws) : Single x := by
    obtain ⟨m,lo⟩ := List.mem_filter.mp h
    obtain ⟨a,b,c⟩ := hp x m
    have small : ¬ 2 ≤ (evenChildren x).length := by simpa [rich] using lo
    exact ⟨a,b,by omega⟩
  by_cases w : ws = []
  · rw [w,List.append_nil] at split
    refine ⟨es,split,?_⟩
    have inside0 : Inside es [] [] :=
      ⟨fun x h => (he x h).1, pairs_even es (fun x h => (he x h).2),
        by simp, .inl rfl, by simp⟩
    simpa only [List.append_nil,Closed] using inside inside0
  by_cases o : ws.length % 2 = 1
  · refine ⟨_,split,?_⟩
    have h : Inside es ws [] :=
      ⟨fun x m => (he x m).1, pairs_even es (fun x m => (he x m).2),
        hw, .inr ⟨by omega,o⟩, by simp⟩
    simpa only [List.append_nil,Closed] using inside h
  have plen : 0 < es.length := by omega
  obtain ⟨x,xs,xe⟩ : ∃ x xs, es = x :: xs := by
    cases h : es with
    | nil => simp [h] at plen
    | cons x xs => exact ⟨_,_,rfl⟩
  obtain ⟨y,ys,ye⟩ : ∃ y ys, ws = y :: ys := by
    cases h : ws with
    | nil => exact (w h).elim
    | cons y ys => exact ⟨_,_,rfl⟩
  rw [xe,ye,List.length_cons,List.length_cons] at len
  rw [ye,List.length_cons] at o
  have ex := he x (by simp [xe])
  have rest (z : V T) (h : z ∈ xs) := he z (by simp [xe,h])
  have inner := richSingle x y ys ex.1 ex.2 (hw y (by simp [ye]))
    (fun z hz => hw z (by simp [ye,hz])) (by omega)
  refine ⟨_, ?_, prepend (fun z hz => (rest z hz).1)
    (pairs_even xs (fun z hz => (rest z hz).2)) (by omega) inner⟩
  rw [xe,ye,List.cons_append] at split
  exact List.perm_middle.trans split

private theorem joined (front ps : List (V T))
    (hf : ∀ x ∈ front, oddPivot x = true ∧ earlyRow x = true)
    (hp : ∀ x ∈ ps, oddPivot x = false) (n : ps.length % 2 = 0) :
    JoinTest (front ++ ps) := by
  have cnt (q : V T → Bool) :
      (((front ++ ps).filter q).filter fun x => !oddPivot x) = ps.filter q := by
    rw [List.filter_append,List.filter_append]
    have nil : ((front.filter q).filter fun x => !oddPivot x) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨h,b⟩ := List.mem_filter.mp hx
      simp [(hf x (List.mem_filter.mp h).1).1] at b
    rw [nil,List.nil_append]
    exact List.filter_eq_self.mpr (fun x hx => by simp [hp x (List.mem_filter.mp hx).1])
  have nil : (((front ++ ps).filter fun x => !earlyRow x).filter oddPivot) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨h,b⟩ := List.mem_filter.mp hx
    obtain ⟨m,t⟩ := List.mem_filter.mp h
    rcases List.mem_append.mp m with u|v
    · simp [(hf x u).2] at t
    · simp [hp x v] at b
  have size := (List.filter_append_perm earlyRow ps).length_eq
  rw [List.length_append] at size
  unfold JoinTest
  apply (joinCounts_iff ..).mpr
  exact ⟨by rw [cnt,cnt,size,n],.inl (by rw [nil]; rfl)⟩

private theorem closedZero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (front ds : List (V T)) (pr : (front ++ ds).Perm (roots T))
    (loads : ∀ v ∈ front.flatMap children, wt v % 2 = 1) (closed : Closed ds) :
    Zero T := by
  obtain ⟨ys,out,⟨part,run⟩,step⟩ := closed.2 false
  refine MixedRow.zero_scheduled id finish leaf own [] [] front ds finish rfl
    (by simp) ⟨ys,part,fun {r k} s => run r k s,?_⟩ hc ?_ loads ?_
    (leaves ds) own (by simpa using pr) hd
  · intro n k hk
    have paid := step [] (fun m j _ => Phase.stop m j out) n k hk
    rw [List.append_nil] at paid
    exact paid
  · exact fun x hx => lens x (pr.mem_iff.mp (List.mem_append.mpr (.inl hx)))
  · exact fun x hx => finish_odd x (closed.1 x hx)
      (lens x (pr.mem_iff.mp (List.mem_append.mpr (.inr hx))))

/-- Per-row hypotheses only. A row either has only positive odd stars
    or has a spare zero and an even number of odd stars. -/
def Local (x : V T) : Prop :=
  ((evenChildren x).length = 0 ∧ (leafChildren x).length = 0) ∨ ReturnRow x

theorem of_local (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (rows : ∀ x ∈ roots T, Local x) : Zero T := by
  let front := (roots T).filter oddPivot
  let rest := (roots T).filter fun v => !oddPivot v
  let ns := rest.filter fun v => !hasOdd v
  let os := rest.filter hasOdd
  let ps := ns.filter deep
  let ss := ns.filter fun v => !deep v
  have split : (front ++ rest).Perm (roots T) := List.filter_append_perm _ _
  have p1 : (os ++ ns).Perm rest := List.filter_append_perm _ _
  have p2 : (ps ++ ss).Perm ns := List.filter_append_perm _ _
  have pr : (front ++ (os ++ (ps ++ ss))).Perm (roots T) :=
    (((p2.append_left os).trans p1).append_left front).trans split
  have hf (x : V T) (h : x ∈ front) :
      oddPivot x = true ∧ earlyRow x = true ∧ (oddChildren x).Perm (children x) := by
    obtain ⟨m,b⟩ := List.mem_filter.mp h
    have v : (oddChildren x).length % 2 = 1 := of_decide_eq_true b
    obtain ⟨e,z⟩ := (rows x m).resolve_right (fun r => by have := r.1; omega)
    exact ⟨b, by simp [earlyRow,z], by
      simpa [List.eq_nil_of_length_eq_zero e, List.eq_nil_of_length_eq_zero z] using
        (partition_children x).1⟩
  have loads (v : V T) (hv : v ∈ front.flatMap children) : wt v % 2 = 1 := by
    obtain ⟨x,h,m⟩ := List.mem_flatMap.mp hv
    exact (partition_children x).2.1 v ((hf x h).2.2.mem_iff.mpr m)
  have hr (x : V T) (h : x ∈ rest) : ReturnRow x := by
    obtain ⟨m,b⟩ := List.mem_filter.mp h
    have v : (oddChildren x).length % 2 ≠ 1 := by simpa [oddPivot] using b
    refine (rows x m).resolve_left ?_
    rintro ⟨e,z⟩
    have part := (partition_children x).1.length_eq
    simp only [List.length_append] at part
    have := lens x m
    omega
  have ho (x : V T) (h : x ∈ os) : ReturnRow x ∧ 0 < (oddChildren x).length :=
    ⟨hr _ (List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  have hn (x : V T) (h : x ∈ ns) : ReturnRow x ∧ (oddChildren x).length = 0 := by
    obtain ⟨m,b⟩ := List.mem_filter.mp h
    exact ⟨hr x m,by simpa [hasOdd] using b⟩
  have hp (x : V T) (h : x ∈ ps) :
      ReturnRow x ∧ (oddChildren x).length = 0 ∧ 0 < (evenChildren x).length := by
    obtain ⟨m,b⟩ := List.mem_filter.mp h
    obtain ⟨r,o⟩ := hn x m
    exact ⟨r,o,by simpa [deep,o] using b⟩
  have hs (x : V T) (h : x ∈ ss) :
      ReturnRow x ∧ (oddChildren x).length = 0 ∧ (evenChildren x).length = 0 := by
    obtain ⟨m,b⟩ := List.mem_filter.mp h
    obtain ⟨r,o⟩ := hn x m
    exact ⟨r,o,by simpa [deep,o] using b⟩
  by_cases even : ps.length % 2 = 0
  · apply MixedFold.zero hc hd lens
    refine ⟨front ++ ps,os ++ ss,?_,?_,?_,joined front ps
      (fun x h => ⟨(hf x h).1,(hf x h).2.1⟩)
      (fun x h => by simp [oddPivot,(hp x h).2.1]) even⟩
    · rw [List.append_assoc]
      exact ((List.perm_append_comm_assoc ps os ss).append_left front).trans pr
    · intro x hx
      apply decide_eq_true
      rcases List.mem_append.mp hx with h|h
      · exact .inl (of_decide_eq_true (hf x h).1)
      · exact .inr (hp x h).2.2
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ⟨(ho x h).1.1,(ho x h).1.2,.inl (ho x h).2⟩
      · exact ⟨(hs x h).1.1,(hs x h).1.2,.inr (hs x h).2.2⟩
  obtain ⟨ds,pd,core⟩ := pure ps hp (by omega)
  have endwalk := shallow core hs
  have perm := (((pd.append_right ss).append_left os).append_left front).trans pr
  by_cases pair : os.length % 2 = 0
  · exact closedZero hc hd lens front _ perm loads (prepend (fun x h => (ho x h).1)
      (pairs_odd os (fun x h => (ho x h).2)) pair endwalk)
  obtain ⟨x,xs,eq⟩ : ∃ x xs, os = x :: xs := by
    cases h : os with
    | nil => simp [h] at pair
    | cons x xs => exact ⟨_,_,rfl⟩
  have hx := ho x (by simp [eq])
  have restOk (y : V T) (hy : y ∈ xs) := ho y (by simp [eq,hy])
  rw [eq,List.length_cons] at pair
  rw [eq,List.cons_append] at perm
  exact around hc hd lens front x _ perm (MixedRow.normal_of_odd _ loads) hx.1 hx.2
    (prepend (fun y hy => (restOk y hy).1)
      (pairs_odd xs (fun y hy => (restOk y hy).2)) (by omega) endwalk)

end Shell
end MixedFold

theorem four_shell (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : MixedFold.Shell.Plan {D.toRootedH3Tree with centerLeaves := 0}) :
    Result D :=
  four_core D h hc (fun h0 hd odd => MixedFold.Shell.zero h0 hd odd plan)

theorem four_even_zero (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (rows : let S := {D.toRootedH3Tree with centerLeaves := 0}
            ∀ x ∈ roots S, MixedFold.Shell.Local x) :
    Result D :=
  four_core D h hc (fun h0 hd odd => MixedFold.Shell.of_local h0 hd odd rows)

end GracefulDiam6.SD62
