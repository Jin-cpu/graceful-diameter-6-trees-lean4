import GracefulDiam6.Superdock62Shell

/-! A late odd pivot can be removed before scheduling the other rows.
    The cyclic order of the last rows depends on the incoming corner. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}
namespace LatePivot
open MixedFold

private abbrev wt (x : V T) := (third x).length

def Late (x : V T) : Prop :=
  (oddChildren x).length % 2 = 1 ∧ 2 ≤ (leafChildren x).length

def rest (x : V T) := (finish x).drop ((oddChildren x).length % 2)

theorem own (x y : V T) (h : y ∈ rest x) : y.parent = x :=
  children_parent x y (List.mem_filter.mp (List.mem_filter.mp
    (finish_mem x (List.mem_of_mem_drop h))).1).1

theorem free (x y : V T) (h : y ∈ rest x) : wt y = 0 :=
  (partition_children x).2.2.2 y (finish_mem x (List.mem_of_mem_drop h))

theorem residue (x : V T) (len : (children x).length % 2 = 1)
    (h : Late x ∨ FoldOdd x) : (rest x).length % 2 = 1 := by
  have size := (partition_children x).1.length_eq
  simp only [List.length_append] at size
  simp only [rest,finish,List.length_drop]
  rcases h with ⟨p,q⟩ | ⟨p,q,u⟩
  · omega
  · rw [q,List.length_nil]
    omega

private theorem reserve (x : V T) (h : Late x) (off : Bool) :
    ∃ (us : List (V T)) (a z : V T) (out : Bool),
      ((us ++ [a,z]) ++ rest x).Perm (children x) ∧ us.length % 2 = 0 ∧
      wt a % 2 = 1 ∧ wt z = 0 ∧
      ∀ n k ws, 0 < k → Phase n (k+us.length) out ws →
        Phase n k off (us.map wt ++ ws) := by
  obtain ⟨p,ho,he,hz⟩ := partition_children x
  obtain ⟨odd,nz⟩ := h
  obtain ⟨es,pe,le,fe⟩ := even_block _ _ (by omega) he hz
  change (es ++ finish x).Perm _ at pe
  obtain ⟨z,zs,eq⟩ : ∃ z zs, finish x = z :: zs := by
    have hl : 0 < (finish x).length := by rw [finish,List.length_drop]; omega
    cases g : finish x with
    | nil => simp [g] at hl
    | cons z zs => exact ⟨_,_,rfl⟩
  have hz' := hz z (finish_mem x (by simp [eq]))
  have tail : rest x = zs := by simp [rest,odd,eq]
  rw [eq] at pe
  generalize oddChildren x = os at *
  cases os with
  | nil => simp at odd
  | cons a os =>
    rw [List.length_cons] at odd
    have fo : Flexible wt os := .pairs os (c := 1) (by omega) (by
      intro v hv
      have h' := ho v (by simp [hv])
      exact ⟨by unfold wt; omega,h'⟩)
    obtain ⟨us,out,pu,pay⟩ := (fo.append fe) off
    refine ⟨us,a,z,out,?_,?_,ho a (by simp),hz',?_⟩
    · rw [tail,List.append_assoc,List.cons_append,List.singleton_append]
      apply List.perm_middle.trans
      apply ((pu.append_right (z :: zs)).cons a).trans
      simpa only [List.append_assoc,List.cons_append] using
        ((pe.append_left os).cons a).trans (by
          simpa only [List.append_assoc,List.cons_append] using p)
    · rw [pu.length_eq,List.length_append]
      omega
    · rw [pu.length_eq]
      exact pay

private theorem prep (ms : List Nat) (even : ms.length % 2 = 0)
    (odd : ∀ a ∈ ms, a % 2 = 1) {off : Bool} {ws : List Nat}
    (next : ∀ n k, 0 < k → Phase n k off ws) :
    ∀ n k, 0 < k → Phase n k off (ms ++ ws) := by
  intro n k hk
  match ms with
  | [] => exact next _ _ hk
  | [_] => simp at even
  | a :: b :: ms =>
    exact Phase.odd_pair hk (odd a (by simp)) (odd b (by simp))
      (prep ms (by simp only [List.length_cons] at even; omega)
        (fun v hv => odd v (by simp [hv])) next n _ (by omega))



private theorem plain (x : V T) (h : FoldOdd x) :
    (oddChildren x ++ rest x).Perm (children x) := by
  simpa [rest,finish,h.1,h.2.1] using (partition_children x).1

private theorem inner (xs : List (V T)) (h : ∀ x ∈ xs, FoldOdd x) :
    ∃ fs ys : List (V T), fs.Perm xs ∧ TraceWith rest fs ys ∧
      (ys.map wt).length % 2 = 0 ∧ (∀ a ∈ ys.map wt, a % 2 = 1) := by
  obtain ⟨fs,ys,p,q,r⟩ := CrossRow.excursion xs h
  have good (v : V T) (m : v ∈ fs) := h v (p.mem_iff.mp m)
  refine ⟨fs,ys,p,⟨?_,r⟩,?_,?_⟩
  · apply (q.append_right _).trans
    apply (distribute oddChildren rest fs).trans
    clear h p q r
    induction fs with
    | nil => exact .nil
    | cons x fs ih =>
      exact (plain x (good x (by simp))).append (ih (fun v m => good v (by simp [m])))
  · rw [List.length_map,q.length_eq]
    clear h p q r
    induction fs with
    | nil => rfl
    | cons x fs ih =>
      have a := (good x (by simp)).1
      have b := ih (fun v m => good v (by simp [m]))
      rw [List.flatMap_cons,List.length_append]
      omega
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp (q.mem_iff.mp hy)
    exact (partition_children v).2.1 y m

private theorem vacant (ss : List (V T)) (h : ∀ x ∈ ss, FoldOdd x)
    (empty : ∀ x ∈ ss, ¬ 0 < (oddChildren x).length) : TraceWith rest ss [] := by
  refine ⟨?_,fun _ _ _ => .nil _⟩
  rw [List.nil_append]
  induction ss with
  | nil => exact .nil
  | cons x ss ih =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos (empty x (by simp)))
    have p := plain x (h x (by simp))
    rw [e,List.nil_append] at p
    exact p.append (ih (fun v m => h v (by simp [m])) (fun v m => empty v (by simp [m])))

private def Inward (fs : List (V T)) : Prop :=
  ∀ i : Bool, ∃ (ys : List (V T)) (out : Bool), TraceWith rest fs ys ∧
    ∀ ws, (∀ n k, 0 < k → Phase n k out ws) →
      ∀ n k, 0 < k → Phase n k i (ys.map wt ++ ws)

/-- Either order gives the same input to the inner walk. Only after
    seeing its output do we decide which row crosses first. -/
private theorem rotate (c x : V T) (fs : List (V T)) (hc : Late c)
    (h : FoldOdd x) (pos : 0 < (oddChildren x).length) (inside : Inward fs)
    (off : Bool) :
    ∃ gs, List.Perm gs (c :: x :: fs) ∧ CrossRow.Excursion gs rest off := by
  obtain ⟨us,a,z,mid,p,l,ha,hz,step⟩ := reserve c hc off
  obtain ⟨ys,out,t,pay⟩ := inside mid
  have part := plain x h
  have odd := (partition_children x).2.1
  have len := h.1
  generalize oddChildren x = os at part odd len pos
  match os with
  | [] => simp at pos
  | [_] => simp at len
  | u :: v :: os =>
    simp only [List.length_cons] at len
    have e : (os.map wt).length % 2 = 0 := by rw [List.length_map]; omega
    have first : ∀ j ∈ os.map wt, j % 2 = 1 := by
      intro j hj
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp hj
      exact odd w (by simp [mw])
    cases out with
    | false =>
      have tx := wrapWith (x := x) (us := u :: os) (b := v)
        (by
          have move := ((List.perm_middle (a := v) (l₁ := os) (l₂ := [])).cons u).append_right (rest x)
          simpa only [List.cons_append,List.append_nil] using
            move.trans (by simpa only [List.append_nil] using part))
        (by rw [List.length_cons]; omega) t
      have tc := wrapWith (x := c) (us := us ++ [a]) (b := z)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using p)
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) tx
      refine ⟨_,.refl _,_,tc.1,tc.2,?_⟩
      intro n k hk
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append,hz]
      apply step _ _ _ hk
      apply Phase.odd_pair (by omega) ha (odd u (by simp))
      apply prep _ e first _ _ _ (by omega)
      intro n k hk
      exact pay [wt v,0] (fun _ _ _ => Chain.prepend_odd (ws := [0]) Reach.stop (odd v (by simp))) n k hk
    | true =>
      have tc := wrapWith (x := c) (us := a :: us) (b := z)
        (by
          have move := (List.perm_middle (a := a) (l₁ := us) (l₂ := [z])).symm
          apply (move.append_right _).trans
          simpa only [List.append_assoc] using p)
        (by rw [List.length_cons]; omega) t
      have tx := wrapWith (x := x) (us := os ++ [u]) (b := v)
        (by
          have move := (List.perm_append_comm (l₁ := os) (l₂ := [u,v])).append_right (rest x)
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using
            move.trans (by simpa using part))
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) tc
      refine ⟨_,List.Perm.swap _ _ _,_,tx.1,tx.2,?_⟩
      intro n k hk
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append,hz]
      apply prep _ e first _ n k hk
      intro n k hk
      apply Phase.odd_pair hk (odd u (by simp)) ha
      apply step _ _ _ (by omega)
      exact pay _ (fun n k _ => ShiftTail.skip n k (wt v) (odd v (by simp))) n _ (by omega)

theorem turn (c : V T) (xs : List (V T)) (hc : Late c)
    (h : ∀ x ∈ xs, FoldOdd x) (off : Bool) :
    ∃ fs, List.Perm fs (c :: xs) ∧ CrossRow.Excursion fs rest off := by
  by_cases nonempty : ∃ x ∈ xs, 0 < (oddChildren x).length
  · obtain ⟨x,m,pos⟩ := nonempty
    obtain ⟨fs,ys,pf,t,e,o⟩ := inner (xs.erase x)
      (fun v hv => h v (List.mem_of_mem_erase hv))
    have inside : Inward fs :=
      fun i => ⟨ys,i,t,fun _ next => prep _ e o next⟩
    obtain ⟨gs,q,g⟩ := rotate c x fs hc (h x m) pos inside off
    exact ⟨gs,q.trans (((pf.cons x).trans (List.perm_cons_erase m).symm).cons c),g⟩
  have nil := vacant xs h (fun x hx pos => nonempty ⟨x,hx,pos⟩)
  obtain ⟨us,a,z,out,p,l,ha,hz,step⟩ := reserve c hc off
  cases out with
  | false =>
    have tr := wrapWith (x := c) (us := us ++ [a]) (b := z)
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using p)
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) nil
    refine ⟨_,.refl _,_,tr.1,tr.2,?_⟩
    intro n k hk
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,hz]
    exact step n k _ hk (Chain.prepend_odd Reach.stop ha)
  | true =>
    have tc := wrapWith (x := c) (us := us ++ [z]) (b := a)
      (by
        have move := ((List.Perm.swap a z []).append_left us).append_right (rest c)
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using move.trans p)
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) nil
    refine ⟨_,.refl _,_,tc.1,tc.2,?_⟩
    intro n k hk
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,hz]
    exact step n k _ hk (ShiftTail.skip _ _ _ ha)

/-- The only count is the number of rows containing a positive even
    star and an even number of odd stars. -/
def Test (T : RootedH3Tree) : Prop :=
  (((roots T).filter wantsPivot).filter fun x => !oddPivot x).length % 2 = 0

private def late (x : V T) := !earlyRow x

private theorem join (ps : List (V T))
    (even : (ps.filter fun x => !oddPivot x).length % 2 = 0)
    (ok : ((ps.filter late).filter oddPivot).length % 2 = 0) : JoinTest ps := by
  have p := (List.filter_append_perm earlyRow ps).filter (fun x => !oddPivot x)
  have q := p.length_eq
  rw [List.filter_append,List.length_append] at q
  unfold JoinTest
  exact (joinCounts_iff ..).mpr ⟨q.symm ▸ even,.inl ok⟩

theorem nonpivot (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (x : V T) (hx : x ∈ (roots T).filter fun v => !wantsPivot v) : FoldOdd x := by
  obtain ⟨m,b⟩ := List.mem_filter.mp hx
  have no : ¬ ((oddChildren x).length % 2 = 1 ∨ 0 < (evenChildren x).length) := by
    simpa [wantsPivot] using b
  have l := lens x m
  have eq := (partition_children x).1.length_eq
  simp only [List.length_append] at eq
  exact ⟨by omega, List.eq_nil_of_length_eq_zero (by omega), by omega⟩

theorem split_late (ps : List (V T))
    (test : (ps.filter fun x => !oddPivot x).length % 2 = 0)
    (even : ¬ ((ps.filter late).filter oddPivot).length % 2 = 0) :
    ∃ c ∈ ps, Late c ∧ JoinTest (ps.erase c) := by
  have nz : (ps.filter late).filter oddPivot ≠ [] := by
    intro e
    rw [e] at even
    exact even rfl
  obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil _ nz
  obtain ⟨m,odd⟩ := List.mem_filter.mp m
  obtain ⟨m,l⟩ := List.mem_filter.mp m
  have chosen : Late c := ⟨of_decide_eq_true odd, by simpa [late,earlyRow] using l⟩
  let rs := ps.erase c
  have perm : (c :: rs).Perm ps := (List.perm_cons_erase m).symm
  have t := (perm.filter (fun x => !oddPivot x)).length_eq
  have s := ((perm.filter late).filter oddPivot).length_eq
  simp only [List.filter_cons,odd,Bool.not_true,Bool.false_eq_true,ite_false] at t
  simp only [List.filter_cons,l,odd,ite_true,List.length_cons] at s
  have key := join rs (by omega) (by omega)
  exact ⟨c,m,chosen,key⟩

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (test : Test T) : Zero T := by
  let ps := (roots T).filter wantsPivot
  let fs := (roots T).filter fun x => !wantsPivot x
  have pr : (ps ++ fs).Perm (roots T) := List.filter_append_perm _ _
  have hf : ∀ x ∈ fs, FoldOdd x := nonpivot lens
  have on (x : V T) (h : x ∈ ps) : (children x).length % 2 = 1 ∧ wantsPivot x = true :=
    ⟨lens x (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
  change (ps.filter fun x => !oddPivot x).length % 2 = 0 at test
  by_cases even : ((ps.filter late).filter oddPivot).length % 2 = 0
  · obtain ⟨u,v,p,a,b,ready⟩ := CrossRow.plan ps on (join ps test even)
    exact CrossRow.zero u v fs hc ((p.append_right _).trans pr) hd a b hf ready
  obtain ⟨c,m,chosen,key⟩ := split_late ps test even
  let rs := ps.erase c
  have perm : (c :: rs).Perm ps := (List.perm_cons_erase m).symm
  obtain ⟨u,v,p,a,b,ready⟩ := CrossRow.plan rs
    (fun x hx => on x (List.mem_of_mem_erase hx)) key
  have order : ((u ++ v).map CrossRow.root ++ c :: fs).Perm (roots T) := by
    apply (p.append_right _).trans
    exact List.perm_middle.trans ((perm.append_right fs).trans pr)
  refine CrossRow.zero_reordered u v (c :: fs) hc order hd a b ready rest own
    (fun x _ y hy => free x y hy) ?_ (turn c fs chosen hf)
  intro x hx
  apply residue x (lens x (order.mem_iff.mp (List.mem_append.mpr (.inr hx))))
  exact (List.mem_cons.mp hx).elim (fun e => .inl (e.symm ▸ chosen)) (fun m => .inr (hf x m))

/-- One row gives a zero to the unmatched even star. It may be
    shallow. After that pair there may still be a late odd pivot. -/
def Donation (T : RootedH3Tree) : Prop :=
  ∃ (front : List (V T)) (x y : V T) (fs : List (V T)),
    (front ++ x :: y :: fs).Perm (roots T) ∧
    (∀ u ∈ front.flatMap children, (third u).length % 2 = 1) ∧
    (leafChildren x).length = 0 ∧ (evenChildren x).length % 4 = 1 ∧
    FoldOdd y ∧ ((∀ u ∈ fs, FoldOdd u) ∨
      ∃ c ∈ fs, Late c ∧ ∀ u ∈ fs.erase c, FoldOdd u)

theorem donateTail (off : Bool) (fs : List (V T))
    (h : (∀ u ∈ fs, FoldOdd u) ∨ ∃ c ∈ fs, Late c ∧ ∀ u ∈ fs.erase c, FoldOdd u) :
    ∃ gs, List.Perm gs fs ∧ (∀ v ∈ gs, Late v ∨ FoldOdd v) ∧
      CrossRow.Excursion gs rest off := by
  rcases h with all | ⟨c,m,l,r⟩
  · obtain ⟨gs,ys,p,t,e,o⟩ := inner fs all
    refine ⟨_,p,fun _ h => .inr (all _ (p.mem_iff.mp h)),_,t.1,t.2,?_⟩
    simpa only [List.append_nil] using prep _ e o (off := off) (ws := [])
      (fun n k _ => Phase.stop n k off)
  obtain ⟨gs,p,t⟩ := turn c _ l r off
  refine ⟨_,p.trans (List.perm_cons_erase m).symm,?_,t⟩
  intro v hv
  rcases List.mem_cons.mp (p.mem_iff.mp hv) with rfl | h
  · exact .inl l
  · exact .inr (r v h)

private theorem payer (x : V T) (hx : (leafChildren x).length = 0)
    (e : (evenChildren x).length % 4 = 1) :
    ∃ (us : List (V T)) (a : V T), (us ++ [a]).Perm (children x) ∧
      StarBlocks T us ∧ 0 < wt a ∧ wt a % 2 = 0 := by
  obtain ⟨p,ho,he,_⟩ := partition_children x
  rw [List.eq_nil_of_length_eq_zero hx,List.append_nil] at p
  generalize evenChildren x = es at *
  cases es with
  | nil => simp at e
  | cons a es =>
    have pay := (StarBlocks.of_odds _ ho).append (StarBlocks.of_evens es
      (by rw [List.length_cons] at e; omega) (fun v h => he v (by simp [h])))
    refine ⟨_,a,?_,pay,he a (by simp)⟩
    rw [List.append_assoc]
    apply List.Perm.trans _ p
    exact (List.perm_append_comm (l₁ := es) (l₂ := [a])).append_left _

private theorem pass {r : V T → Nat} {k : Nat} (x : V T) (h : r x = k)
    (us : List (V T)) (len : us.length % 2 = 1) (m : ∀ v ∈ us, v ∈ children x) :
    Run r k (k+1) (us.map H3Vertex.parent) := by
  have walk := sweep (r := r) (k := k) (xs := [x]) (w := fun _ => us.length)
    (by exact ⟨h,trivial⟩) (fun _ _ => len)
  rw [show us.map H3Vertex.parent = List.replicate us.length x from
    List.map_eq_replicate_iff.mpr (fun v hv => children_parent x v (m v hv))]
  simpa only [pay,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_nil] using walk

theorem donation_zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (plan : Donation T) : Zero T := by
  obtain ⟨front,x,y,fs,pr,loads,hx,ex,hy,h⟩ := plan
  obtain ⟨gs,pg,ok,ys,part,walk,act⟩ := donateTail true fs h
  have perm := (((pg.cons y).cons x).append_left front).trans pr
  obtain ⟨us,a,px,blocks,pos,even⟩ := payer x hx ex
  have len := lens x (perm.mem_iff.mp (by simp))
  have ly := lens y (perm.mem_iff.mp (by simp))
  have odd (v : V T) (hv : v ∈ oddChildren y) : wt v % 2 = 1 :=
    (partition_children y).2.1 v hv
  obtain ⟨z,zs,eq⟩ : ∃ z zs, leafChildren y = z :: zs := by
    have p := hy.2.2
    cases t : leafChildren y with
    | nil => simp [t] at p
    | cons z zs => exact ⟨_,_,rfl⟩
  have py : ((z :: oddChildren y) ++ zs).Perm (children y) := by
    have m := (partition_children y).1
    rw [hy.2.1,List.append_nil,eq] at m
    exact List.perm_middle.symm.trans m
  have zero (v : V T) (hv : v ∈ z :: zs) : wt v = 0 :=
    (partition_children y).2.2.2 v (eq.symm ▸ hv)
  have ez := hy.2.2
  rw [eq,List.length_cons] at ez
  let root (i : Bool) := if i then y else x
  let extra (i : Bool) := if i then zs else []
  obtain ⟨early,late',g,none,many⟩ : ∃ early late' : List Bool,
      early ++ late' = [false,true] ∧ early.flatMap extra = [] ∧
      ∀ i ∈ late', 0 < (extra i).length ∧ (extra i).length % 2 = 0 := by
    by_cases e : zs = []
    · exact ⟨[false,true],[],rfl,by simp [extra,e],by simp⟩
    · refine ⟨[false],[true],rfl,rfl,?_⟩
      intro i hi
      obtain rfl : i = true := by simpa using hi
      exact ⟨List.length_pos_iff.mpr e,by change zs.length % 2 = 0; omega⟩
  refine MixedRow.zero_scheduled root extra ?_ ?_ early late' front gs rest none many ?_
    hc (fun v hv => lens v (perm.mem_iff.mp (List.mem_append.mpr (.inl hv)))) loads
    ?_ ?_ own ?_ hd
  · intro i v hv
    cases i
    · simp [extra] at hv
    · exact zero v (List.mem_cons_of_mem z hv)
  · intro i v hv
    cases i
    · simp [extra] at hv
    · exact children_parent y v (py.mem_iff.mp (List.mem_append.mpr (.inr hv)))
  · rw [g]
    refine ⟨(us ++ [a]) ++ ((z :: oddChildren y) ++ ys),?_,?_,?_⟩
    · have l := (List.perm_append_comm_assoc ys zs (gs.flatMap rest)).append_left
        (z :: oddChildren y)
      have all := px.append (py.append part)
      simpa only [List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
        root,extra,ite_true,Bool.false_eq_true,ite_false,List.nil_append,
        List.append_nil,List.append_assoc] using
        (l.append_left (us ++ [a])).trans (by
          simpa only [List.append_assoc,List.cons_append,List.nil_append,List.flatMap_cons] using all)
    · intro r k s
      change Span r k (x :: y :: gs) at s
      have left := pass x s.1 _ (px.length_eq.symm ▸ len : (us ++ [a]).length % 2 = 1)
        (fun v hv => px.mem_iff.mp hv)
      have right := pass y s.2.1 (z :: oddChildren y)
        (by rw [List.length_cons]; have := hy.1; omega)
        (fun v hv => py.mem_iff.mp (List.mem_append.mpr (.inl hv)))
      rw [List.map_append,List.map_append (l₁ := z :: oddChildren y)]
      exact left.join (right.join (walk r _ s.2.2))
    · intro n k hk
      rw [List.map_append,List.map_append,List.map_append,List.append_assoc]
      apply blocks.prepend
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
      have all (j : Nat) (hj : j ∈ (oddChildren y).map wt) : j % 2 = 1 := by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
        exact odd v hv
      exact Phase.even_pair (off := false) (by omega) even
        (by change wt z % 2 = 0; rw [zero z (by simp)]) pos
        (prep _ (by rw [List.length_map]; exact hy.1) all act n _ (by omega))
  · intro v hv
    exact residue v (lens v (perm.mem_iff.mp (by simp [hv]))) (ok v hv)
  · intro v hv
    obtain ⟨u,_,m⟩ := List.mem_flatMap.mp hv
    exact free u v m
  · rw [g]
    simpa [root] using perm

/-- Two outside rows around an arbitrary closed inner walk.
    The outer order is selected after the inner state is known. -/
def Rotation (T : RootedH3Tree) : Prop :=
  ∃ (ps : List (V T)) (c x : V T) (ds ws ss : List (V T)),
    (ps ++ c :: x :: ((ds ++ ws) ++ ss)).Perm (roots T) ∧
    (∀ y ∈ ps, wantsPivot y = true) ∧ JoinTest ps ∧
    Late c ∧ FoldOdd x ∧ 0 < (oddChildren x).length ∧ Shell.Inside ds ws ss

theorem rotation_zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (plan : Rotation T) : Zero T := by
  obtain ⟨ps,c,x,ds,ws,ss,perm,on,key,l,h,pos,data⟩ := plan
  let fs := (ds ++ ws) ++ ss
  have cl : Shell.Closed fs := Shell.inside data
  have eq : fs.flatMap rest = fs.flatMap finish := by
    suffices same : ∀ xs : List (V T), (∀ y ∈ xs, ReturnRow y) →
        xs.flatMap rest = xs.flatMap finish from same fs cl.1
    intro xs all
    induction xs with
    | nil => rfl
    | cons y xs ih =>
      have e : rest y = finish y := by simp [rest,(all y (by simp)).1]
      rw [List.flatMap_cons,List.flatMap_cons,e,ih (fun z hz => all z (by simp [hz]))]
  have inward : Inward fs := by
    intro i
    obtain ⟨ys,out,⟨p,w⟩,pay⟩ := cl.2 i
    exact ⟨ys,out,⟨by rw [eq]; exact p,w⟩,pay⟩
  obtain ⟨u,v,p,a,b,ready⟩ := CrossRow.plan ps
    (fun y m => ⟨lens y (perm.mem_iff.mp (List.mem_append.mpr (.inl m))),on y m⟩) key
  refine CrossRow.zero_reordered u v (c :: x :: fs) hc ((p.append_right _).trans perm)
    hd a b ready rest own (fun y _ z hz => free y z hz) ?_ (rotate c x fs l h pos inward)
  intro y hy
  have len := lens y (perm.mem_iff.mp (List.mem_append.mpr (.inr hy)))
  rcases List.mem_cons.mp hy with e | m
  · exact residue y len (.inl (e.symm ▸ l))
  rcases List.mem_cons.mp m with e | m
  · exact residue y len (.inr (e.symm ▸ h))
  rw [rest,(cl.1 y m).1,List.drop_zero]
  exact finish_odd y (cl.1 y m) len

/-- Three odd counts and one available zero suffice. The first count
  is the complement of Test. There are no choices of permutations here. -/
def RotationTest (T : RootedH3Tree) : Prop :=
  let ps := (roots T).filter wantsPivot
  let fs := (roots T).filter fun v => !wantsPivot v
  (ps.filter fun v => !oddPivot v).length % 2 = 1 ∧
  ((ps.filter fun v => !earlyRow v).filter oddPivot).length % 2 = 1 ∧
  (fs.filter hasOdd).length % 2 = 1 ∧ ∃ y ∈ ps, ReturnRow y

theorem Rotation.of_test (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (test : RotationTest T) : Rotation T := by
  let ps := (roots T).filter wantsPivot
  let fs := (roots T).filter fun v => !wantsPivot v
  let os := fs.filter hasOdd
  let ss := fs.filter fun v => !hasOdd v
  obtain ⟨q,l,oc,y,my,hy⟩ := test
  change (ps.filter fun v => !oddPivot v).length % 2 = 1 at q
  change ((ps.filter late).filter oddPivot).length % 2 = 1 at l
  change os.length % 2 = 1 at oc
  have py : (y :: ps.erase y).Perm ps := (List.perm_cons_erase my).symm
  have yo : oddPivot y = false := by simp [oddPivot,hy.1]
  have eq := (py.filter (fun v => !oddPivot v)).length_eq
  have el := ((py.filter late).filter oddPivot).length_eq
  simp only [List.filter_cons,yo,Bool.not_false,ite_true,List.length_cons] at eq
  have el' : ((ps.erase y).filter late |>.filter oddPivot).length =
    ((ps.filter late).filter oddPivot).length := by
    cases a : late y <;> simpa [List.filter_cons,a,yo] using el
  obtain ⟨c,mc,hc,key⟩ := split_late (ps.erase y) (by omega) (by omega)
  let rs := (ps.erase y).erase c
  have pc : (c :: rs).Perm (ps.erase y) := (List.perm_cons_erase mc).symm
  have hf : ∀ v ∈ fs, FoldOdd v := nonpivot lens
  have good (v : V T) (m : v ∈ os) : FoldOdd v ∧ 0 < (oddChildren v).length :=
    ⟨hf v (List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have pp : (os ++ ss).Perm fs := List.filter_append_perm _ _
  obtain ⟨x,xs,splitOs⟩ : ∃ x xs, os = x :: xs := by
    cases h : os with
    | nil => simp [h] at oc
    | cons x xs => exact ⟨_,_,rfl⟩
  rw [splitOs] at pp good oc
  have first := good x (by simp)
  refine ⟨rs,c,x,xs ++ [y],[],ss,?_,?_,key,hc,first.1,first.2,?_,?_,
    fun _ hv => False.elim (List.not_mem_nil hv),.inl rfl,?_⟩
  · have mv : (x :: (((xs ++ [y]) ++ []) ++ ss)).Perm (y :: fs) := by
      simp only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
      exact (List.perm_middle.cons x).trans ((List.Perm.swap _ _ _).trans (pp.cons y))
    apply ((mv.cons c).append_left rs).trans
    apply List.perm_middle.trans
    apply (pc.append_right (y :: fs)).trans
    apply List.perm_middle.trans
    exact (py.append_right fs).trans (List.filter_append_perm _ _)
  · exact fun v m => (List.mem_filter.mp (List.mem_of_mem_erase
      (List.mem_of_mem_erase m) : v ∈ ps)).2
  · intro v hv
    rcases List.mem_append.mp hv with m | m
    · have h := (good v (by simp [m])).1
      exact ⟨h.1,by have := h.2.2; omega⟩
    · exact (List.mem_singleton.mp m).symm ▸ hy
  · exact (pairs_odd xs (fun v m => (good v (by simp [m])).2)).append
      (by rw [List.length_cons] at oc; omega) (by exact True.intro)
  · intro v m
    obtain ⟨mv,b⟩ := List.mem_filter.mp m
    have h := hf v mv
    exact ⟨⟨h.1,by have := h.2.2; omega⟩,by simpa [hasOdd] using b,by simp [h.2.1]⟩

/-- Remove one even pivot to the innermost return. The other returning
    deep rows cross in odd pairs. An unmatched row needs one odd pair in y. -/
def OneReturn (T : RootedH3Tree) : Prop :=
  let ps := (roots T).filter wantsPivot
  let fs := (roots T).filter fun v => !wantsPivot v
  (ps.filter fun v => !oddPivot v).length % 2 = 1 ∧
    ∃ y ∈ ps, ReturnRow y ∧
      ((fs.filter hasOdd).length % 2 = 0 ∨ 0 < (oddChildren y).length) ∧
      (((ps.filter fun v => !earlyRow v).filter oddPivot).length % 2 = 0 ∨
       JoinTest (ps.erase y))

theorem oneReturn_plan (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (test : OneReturn T) : MixedFold.Plan T := by
  let ps := (roots T).filter wantsPivot
  let fs := (roots T).filter fun v => !wantsPivot v
  let os := fs.filter hasOdd
  let ss := fs.filter fun v => !hasOdd v
  obtain ⟨q,y,my,hy,good,h⟩ := test
  have py : (y :: ps.erase y).Perm ps := (List.perm_cons_erase my).symm
  have key : JoinTest (ps.erase y) := by
    rcases h with l|ready
    · change (ps.filter fun v => !oddPivot v).length % 2 = 1 at q
      change ((ps.filter late).filter oddPivot).length % 2 = 0 at l
      have yo : oddPivot y = false := by simp [oddPivot,hy.1]
      have eq := (py.filter (fun v => !oddPivot v)).length_eq
      have el := ((py.filter late).filter oddPivot).length_eq
      simp only [List.filter_cons,yo,Bool.not_false,ite_true,List.length_cons] at eq
      have el' : ((ps.erase y).filter late |>.filter oddPivot).length =
          ((ps.filter late).filter oddPivot).length := by
        cases a : late y <;> simpa [List.filter_cons,a,yo] using el
      exact join _ (by omega) (by omega)
    · exact ready
  have hf : ∀ v ∈ fs, FoldOdd v := nonpivot lens
  have ho (v : V T) (m : v ∈ os) : 0 < (oddChildren v).length :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have pp : (os ++ ss).Perm fs := List.filter_append_perm _ _
  refine ⟨ps.erase y,os ++ [y],ss,?_,?_,key,?_,?_,?_⟩
  · have move : ((os ++ [y]) ++ ss).Perm (y :: fs) := by
      rw [List.append_assoc,List.cons_append,List.nil_append]
      exact List.perm_middle.trans (pp.cons y)
    exact (move.append_left _).trans (List.perm_middle.trans
      ((py.append_right fs).trans (List.filter_append_perm _ _)))
  · exact fun v m => (List.mem_filter.mp (List.mem_of_mem_erase m : v ∈ ps)).2
  · intro v m
    rcases List.mem_append.mp m with m | m
    · have t := hf v (List.mem_filter.mp m).1
      exact ⟨t.1,by have := t.2.2; omega⟩
    · exact (List.mem_singleton.mp m).symm ▸ hy
  · rcases good with e|pos
    · exact (pairs_odd os ho).append e (by exact True.intro)
    · apply pairs_odd
      intro v m
      rcases List.mem_append.mp m with m|m
      · exact ho v m
      · exact (List.mem_singleton.mp m).symm ▸ pos
  · intro v m
    obtain ⟨mv,b⟩ := List.mem_filter.mp m
    have h := hf v mv
    exact ⟨⟨h.1,by have := h.2.2; omega,.inr (by simp [h.2.1])⟩,
      by simpa [hasOdd] using b⟩

end LatePivot

theorem four_even_pivots (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (test : LatePivot.Test {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => LatePivot.zero h0 hd odd test)
theorem four_donation (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : LatePivot.Donation {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => LatePivot.donation_zero h0 hd odd plan)

theorem four_rotation (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : LatePivot.Rotation {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => LatePivot.rotation_zero h0 hd odd plan)

end GracefulDiam6.SD62
