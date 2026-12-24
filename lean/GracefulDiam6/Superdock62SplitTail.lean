import GracefulDiam6.Superdock62SeamParity

/-! One unpaired positive even star in the displaced state. Split the
    missing positions between two successive rows. The penultimate row
    can even pay two of the positions with positive even stars. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}
namespace SplitTail
open List

private abbrev wt (v : V T) := (third v).length

def evenSlots (x : V T) := evenChildren x ++ leafChildren x
def count (x : V T) := 1 + (oddChildren x).length % 2
def extra (x : V T) := (evenSlots x).drop (count x)
def Fits (x y : V T) : Prop :=
  0 < (oddChildren x).length ∧ (evenChildren x).length ≤ count x ∧
  count x ≤ (evenSlots x).length ∧
  (oddChildren y).length % 2 = 1 ∧ evenChildren y = [] ∧ 0 < (leafChildren y).length ∧
  ((oddChildren x).length ≠ 1 ∨ (oddChildren y).length = 1)

private theorem travel {r : V T → Nat} {k : Nat} {x : V T} (s : r x = k)
    (xs : List (V T)) (own : ∀ v ∈ xs, v.parent = x)
    (len : xs.length % 2 = 1) : Run r k (k+1) (xs.map H3Vertex.parent) := by
  have t := sweep (r := r) (k := k) (xs := [x]) (w := fun _ => xs.length)
    (by exact ⟨s,trivial⟩) (fun _ _ => len)
  rw [map_eq_replicate_iff.mpr own]
  simpa only [Ranks.pay,flatMap_cons,flatMap_nil,append_nil,length_cons,length_nil] using t

private theorem back {r : V T → Nat} {k : Nat} {x : V T} (s : r x = k)
    (xs : List (V T)) (own : ∀ v ∈ xs, v.parent = x)
    (len : xs.length % 2 = 0) : Run r k k (xs.map H3Vertex.parent) := by
  match xs with
  | [] => exact .nil _
  | [_] => simp at len
  | a :: b :: xs =>
    rw [map_cons,map_cons,own a (by simp),own b (by simp)]
    exact .forward s (.back s (back s xs (fun v m => own v (by simp [m]))
      (by simp only [length_cons] at len; omega)))

private def End (x y : V T) (xs ys : List (V T)) : Prop :=
  ∃ vs : List (V T), vs.Perm (xs ++ ys) ∧
    (∀ (r : V T → Nat) k, r x = k → r y = k+1 →
      Run r k (k+1) (vs.map H3Vertex.parent)) ∧
    ∀ v n k, 0 < v ∧ v % 2 = 0 → 0 < k → Phase n k true (v :: vs.map wt)

private theorem layout (x y : V T) (os ds ys : List (V T)) (b z : V T)
    (ox : ∀ v ∈ os, v.parent = x ∧ wt v % 2 = 1)
    (dx : ∀ v ∈ ds, v.parent = x ∧ wt v % 2 = 0)
    (oy : ∀ v ∈ ys, v.parent = y ∧ wt v % 2 = 1)
    (hb : b.parent = y ∧ wt b % 2 = 1) (hz : z.parent = y ∧ wt z = 0)
    (nx : 0 < os.length) (size : ds.length = 1 + os.length % 2)
    (ey : ys.length % 2 = 0) (ok : os.length ≠ 1 ∨ ys.length = 0) :
    End x y (os ++ ds) (ys ++ [z,b]) := by
  have endrun (r : V T → Nat) (k : Nat) (h : r y = k+1) :
      Run r (k+1) (k+1) ([z,b].map H3Vertex.parent) :=
    back h [z,b] (by intro v hv; simp at hv; rcases hv with rfl|rfl; exact hz.1; exact hb.1) (by simp)
  match os,ds with
  | [],_ => simp at nx
  | [a],[d,c] =>
    have e : ys = [] := eq_nil_of_length_eq_zero (ok.resolve_left (by simp))
    subst ys
    refine ⟨[a,d,c,z,b],.refl _,?_,?_⟩
    · intro r k s t
      have p := travel s [a,d,c] (by
        intro v m
        rcases List.mem_cons.mp m with rfl|m
        · exact (ox _ (by simp)).1
        · exact (dx v m).1) (by simp)
      exact p.join (endrun r k t)
    · intro v n k hv hk
      simp only [map_cons,map_nil,hz.2]
      exact ShiftTail.short _ _ _ _ _ hv (ox _ (by simp)).2 (dx c (by simp)).2
        (dx d (by simp)).2 hb.2 _ _ hk
  | a :: f :: us, [d] =>
    have eu : us.length % 2 = 0 := by simp only [length_cons,length_nil] at size; omega
    refine ⟨(a :: f :: d :: us) ++ (ys ++ [z,b]),?_,?_,?_⟩
    · have v : (a :: f :: d :: us).Perm ((a :: f :: us) ++ [d]) := by
        simpa only [append_nil,cons_append] using
          (((List.perm_middle (a := d) (l₁ := us) (l₂ := [])).symm.cons f).cons a)
      exact v.append_right _
    · intro r k s t
      have p := travel s (a :: f :: d :: us) (by
        intro v m
        by_cases e : v = d
        · exact (dx v (by simp [e])).1
        · exact (ox v (by simpa [e] using m)).1)
        (by simp only [length_cons]; omega)
      rw [map_append,map_append]
      exact p.join ((back t ys (fun v m => (oy v m).1) ey).join (endrun r k t))
    · intro v n k hv hk
      simp only [cons_append,map_cons,map_nil,hz.2,map_append,← append_assoc]
      apply ShiftTail.split _ _ _ _ _ _ hv (ox a (by simp)).2 (ox f (by simp)).2
        (dx d (by simp)).2 hb.2 _ _ n k hk
      · rw [length_append,length_map,length_map]; omega
      · intro w hw
        rcases mem_append.mp hw with h|h
        · obtain ⟨u,m,rfl⟩ := mem_map.mp h
          exact (ox u (by simp [m])).2
        · obtain ⟨u,m,rfl⟩ := mem_map.mp h
          exact (oy u m).2
  | a :: f :: t :: us, [d,c] =>
    have eu : us.length % 2 = 0 := by simp only [length_cons,length_nil] at size; omega
    let left := a :: f :: d :: us
    refine ⟨left ++ (ys ++ [c,t,z,b]),?_,?_,?_⟩
    · have p : (left ++ [c,t]).Perm ((a :: f :: t :: us) ++ [d,c]) := by
        have h := (perm_middle (a := d) (l₁ := us) (l₂ := [c,t])).symm
        have j := perm_middle (a := t) (l₁ := us ++ [d,c]) (l₂ := [])
        apply Perm.cons
        apply Perm.cons
        change (d :: (us ++ [c,t])).Perm (t :: (us ++ [d,c]))
        exact h.trans (by simpa only [append_assoc,cons_append,nil_append,append_nil] using j)
      apply Perm.trans _ (p.append_right (ys ++ [z,b]))
      rw [append_assoc]
      exact (perm_append_comm_assoc ys [c,t] [z,b]).append_left _
    · intro r k s h
      have p := travel s left (by
        intro v m
        by_cases e : v = d
        · exact (dx v (by simp [e])).1
        · apply (ox v _).1
          simp [left,e] at m
          simp; grind)
        (by simp only [left,length_cons]; omega)
      have turn : Run r (k+1) (k+1) ([c,t].map H3Vertex.parent) := by
        rw [map_cons,map_cons,(dx c (by simp)).1,(ox t (by simp)).1]
        exact .back s (.forward s (.nil _))
      rw [map_append,map_append]
      exact p.join ((back h ys (fun v m => (oy v m).1) ey).join (turn.join (endrun r k h)))
    · intro v n k hv hk
      simp only [left,cons_append,map_cons,map_nil,hz.2,map_append,← append_assoc]
      apply ShiftTail.three _ _ _ _ _ _ _ _ hv (ox a (by simp)).2 (ox f (by simp)).2
        (dx d (by simp)).2 (dx c (by simp)).2 (ox t (by simp)).2 hb.2 _ _ n k hk
      · rw [length_append,length_map,length_map]; omega
      · intro w hw
        rcases mem_append.mp hw with h|h
        · obtain ⟨u,m,rfl⟩ := mem_map.mp h
          exact (ox u (by simp [m])).2
        · obtain ⟨u,m,rfl⟩ := mem_map.mp h
          exact (oy u m).2
  | _, [] | _, _ :: _ :: _ :: _ | [_], [_] | [_,_], [_,_] =>
    simp only [length_cons,length_nil] at size; omega

def Shallow (v : V T) : Prop := oddChildren v = [] ∧ evenChildren v = []

private theorem finish (x y : V T) (h : Fits x y)
    (ly : (children y).length % 2 = 1) :
    ∃ vs : List (V T),
      (vs ++ (extra x ++ LatePivot.rest y)).Perm (children x ++ children y) ∧
      (∀ r k, r x = k → r y = k+1 → Run r k (k+1) (vs.map H3Vertex.parent)) ∧
      (∀ v n k, 0 < v ∧ v % 2 = 0 → 0 < k → Phase n k true (v :: vs.map wt)) ∧
      (∀ v ∈ extra x, v.parent = x ∧ wt v = 0) ∧
      (LatePivot.rest y).length % 2 = 1 := by
  obtain ⟨nx,le,many,yo,ye,yz,ok⟩ := h
  obtain ⟨px,ox,ex,zx⟩ := partition_children x
  obtain ⟨py,oy,_,zy⟩ := partition_children y
  rw [ye,append_nil] at py
  rw [append_assoc] at px
  let ds := (evenSlots x).take (count x)
  have ax : ((oddChildren x ++ ds) ++ extra x).Perm (children x) := by
    simpa [ds,extra,evenSlots,append_assoc] using px
  have d : ∀ v ∈ evenSlots x, wt v % 2 = 0 := by
    intro v m
    rcases mem_append.mp m with h|h
    · exact (ex v h).2
    · change (third v).length % 2 = 0
      rw [zx v h]
  have free (v : V T) (m : v ∈ extra x) : v.parent = x ∧ wt v = 0 := by
    refine ⟨children_parent x v (ax.mem_iff.mp (mem_append.mpr (.inr m))),?_⟩
    have sub : v ∈ (evenSlots x).drop (evenChildren x).length := by
      have t : v ∈ ((evenSlots x).drop (evenChildren x).length).drop
          (count x - (evenChildren x).length) := by
        rw [drop_drop,show (evenChildren x).length + (count x - (evenChildren x).length)
          = count x by omega]
        exact m
      exact mem_of_mem_drop t
    exact zx v (by simpa [evenSlots] using sub)
  have oy' (v : V T) (m : v ∈ oddChildren y) : v.parent = y ∧ wt v % 2 = 1 :=
    ⟨children_parent y v (py.mem_iff.mp (mem_append.mpr (.inl m))),oy v m⟩
  have endy : LatePivot.rest y = (leafChildren y).drop 1 := by
    simp [LatePivot.rest,MixedFold.finish,yo,ye]
  generalize oddChildren y = os at py oy' yo ok
  generalize leafChildren y = zs at py zy endy yz
  match os,zs with
  | [], _ => simp at yo
  | _, [] => simp at yz
  | b :: ys, z :: zs =>
    simp only [length_cons] at yo ok
    have uy : ((ys ++ [z,b]) ++ LatePivot.rest y).Perm (children y) := by
      rw [endy,drop_succ_cons,drop_zero,append_assoc]
      apply Perm.trans _ py
      have mv := (perm_middle (a := b) (l₁ := ys ++ [z]) (l₂ := zs))
      simpa only [append_assoc,cons_append,nil_append] using mv
    obtain ⟨vs,p,run,step⟩ := layout x y (oddChildren x) ds ys b z
      (fun v m => ⟨children_parent x v (px.mem_iff.mp (mem_append.mpr (.inl m))),ox v m⟩)
      (fun v m => ⟨children_parent x v (ax.mem_iff.mp
        (mem_append.mpr (.inl (mem_append.mpr (.inr m))))),d v (mem_of_mem_take m)⟩)
      (fun v m => oy' v (by simp [m])) (oy' b (by simp))
      ⟨children_parent y z (py.mem_iff.mp (by simp)),zy z (by simp)⟩ nx
      (by exact (length_take_of_le many)) (by omega) (by omega)
    refine ⟨vs,?_,run,step,free,?_⟩
    · apply (p.append_right _).trans
      apply Perm.trans _ (ax.append uy)
      simpa only [append_assoc] using
        (perm_append_comm_assoc (ys ++ [z,b]) (extra x) (LatePivot.rest y)).append_left
          (oddChildren x ++ ds)
    · have q := py.length_eq
      simp only [length_append,length_cons] at q
      rw [endy,drop_succ_cons,drop_zero]
      omega

private theorem base (r : V T) (len : (children r).length % 2 = 1)
    (empty : leafChildren r = []) (odd : (evenChildren r).length % 4 = 3) :
    ∃ (p : V T) (us : List (V T)), (us ++ [p]).Perm (children r) ∧
      (0 < wt p ∧ wt p % 2 = 0) ∧
      ∀ n k ws, 0 < k → Phase n (k+us.length) true ws →
        Chain n k (us.map wt ++ ws) := by
  let b : SeamParity.Row T := ⟨r,0⟩
  have g : b.slots.Perm (children r) := by
    simpa [b,SeamParity.Row.extra,empty] using b.part
  have size := g.length_eq
  have t : b.valid = true := by
    simp [SeamParity.Row.valid,size,len,b,SeamParity.Row.zs,empty]
  have e : b.bit = 0 := by
    have l := (partition_children r).1.length_eq
    rw [empty,append_nil,length_append] at l
    change (oddChildren r).length % 2 = 0
    omega
  have f : SeamParity.flip b.pairs false = true := by
    simp [SeamParity.flip,b,SeamParity.Row.pairs,SeamParity.Row.es,SeamParity.Row.zs]
    omega
  obtain ⟨p,us,pu,pe,pos,fl⟩ := SeamParity.reserve b t
  obtain ⟨vs,pv,step⟩ := fl false
  rw [f] at step
  have layout : (vs ++ [p]).Perm (children r) :=
    perm_middle.trans (by rw [append_nil]; exact (pv.cons p).trans (pu.trans g))
  refine ⟨_,_,layout,⟨pos (by simp [b,SeamParity.Row.live,SeamParity.Row.zs]),pe.trans e⟩,?_⟩
  rw [pv.length_eq]
  exact step

def Plan (T : RootedH3Tree) : Prop :=
  ∃ (front : List (V T)) (r x y : V T) (ss : List (V T)),
    (front ++ r :: x :: y :: ss).Perm (roots T) ∧
    (∀ u ∈ front.flatMap children, (third u).length % 2 = 1) ∧
    leafChildren r = [] ∧ (evenChildren r).length % 4 = 3 ∧ Fits x y ∧
    ∀ v ∈ ss, Shallow v

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨front,r,x,y,ss,p,loads,empty,odd,h,hs⟩ := plan
  have lenr := lens r (p.mem_iff.mp (by simp))
  have lenx := lens x (p.mem_iff.mp (by simp))
  have leny := lens y (p.mem_iff.mp (by simp))
  obtain ⟨v,us,pr,hv,step⟩ := base r lenr empty odd
  obtain ⟨vs,pv,run,charge,free,last⟩ := finish x y h leny
  have even : (extra x).length % 2 = 0 := by
    have t := (partition_children x).1.length_eq
    rw [append_assoc,length_append] at t
    change (oddChildren x).length + (evenSlots x).length = _ at t
    rw [extra,length_drop,count]
    omega
  have plain (u : V T) (m : u ∈ ss) : (LatePivot.rest u).Perm (children u) := by
    obtain ⟨a,b⟩ := hs u m
    simpa [LatePivot.rest,MixedFold.finish,a,b] using (partition_children u).1
  have tail : (ss.flatMap LatePivot.rest).Perm (ss.flatMap children) := by
    clear hs p
    induction ss with
    | nil => exact .nil
    | cons u ss ih => exact (plain u (by simp)).append (ih (fun q h => plain q (by simp [h])))
  let root (b : Bool) := if b then x else r
  let more (b : Bool) := if b then extra x else []
  obtain ⟨early,late,g,none,many⟩ : ∃ early late : List Bool,
      early ++ late = [false,true] ∧ early.flatMap more = [] ∧
      ∀ i ∈ late, 0 < (more i).length ∧ (more i).length % 2 = 0 := by
    by_cases e : extra x = []
    · exact ⟨[false,true],[],rfl,by simp [more,e],by simp⟩
    · refine ⟨[false],[true],rfl,rfl,?_⟩
      intro i hi
      obtain rfl : i = true := by simpa using hi
      exact ⟨List.length_pos_iff.mpr e,even⟩
  refine MixedRow.zero_scheduled root more ?_ ?_ early late front (y :: ss) LatePivot.rest
    none many ?_ hc (fun u hu => lens u (p.mem_iff.mp (by simp [hu]))) loads ?_ ?_
    LatePivot.own ?_ hd
  · intro i u hu
    cases i
    · simp [more] at hu
    · exact (free u hu).2
  · intro i u hu
    cases i
    · simp [more] at hu
    · exact (free u hu).1
  · rw [g]
    refine ⟨(us ++ [v]) ++ vs,?_,?_,?_⟩
    · simpa only [flatMap_cons,flatMap_nil,map_cons,map_nil,root,more,ite_true,
        Bool.false_eq_true,ite_false,nil_append,append_nil,append_assoc,cons_append] using
        pr.append (pv.append tail)
    · intro f k s
      change Span f k (r :: x :: y :: ss) at s
      rw [map_append]
      exact (travel s.1 (us ++ [v]) (fun q hq => children_parent r q (pr.mem_iff.mp hq))
        (pr.length_eq.symm ▸ lenr)).join (run f _ s.2.1 s.2.2.1)
    · intro n k hk
      rw [map_append,map_append,append_assoc]
      exact step n k _ hk (charge (wt v) n _ hv (by omega))
  · intro u m
    rcases mem_cons.mp m with rfl|m
    · exact last
    · rw [(plain u m).length_eq]
      exact lens u (p.mem_iff.mp (by simp [m]))
  · intro u m
    obtain ⟨t,_,h'⟩ := mem_flatMap.mp m
    exact LatePivot.free t u h'
  · rw [g]
    simpa [root] using p

end SplitTail

theorem four_split_tail (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : SplitTail.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => SplitTail.zero h0 hd odd plan)
end GracefulDiam6.SD62
