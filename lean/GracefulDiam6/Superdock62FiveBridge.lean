import GracefulDiam6.Superdock62Five
import GracefulDiam6.Superdock62SeamParity

/-! A last unpaired even pivot can precede two folded rows.
The five terminal charges can split 4+1 or 2+3 across the two rows. -/
namespace GracefulDiam6.SD62
open Ranks List
variable {T : RootedH3Tree}
namespace FiveBridge
open SeamParity

private abbrev wt (x : V T) := (third x).length

def rest (x : V T) := (leafChildren x).drop
  (((evenChildren x).length + (oddChildren x).length % 2) % 2)

def Shallow (x : V T) : Prop := oddChildren x = [] ∧ evenChildren x = []

private theorem reserveEven (es zs : List (V T)) (hz : 0 < zs.length)
    (he : ∀ u ∈ es, 0 < wt u ∧ wt u % 2 = 0) (zero : ∀ u ∈ zs, wt u = 0) :
    ∃ p vs, (p :: (vs ++ zs.drop ((es.length+1)%2))).Perm (es ++ zs) ∧
      wt p % 2 = 0 ∧ (0 < es.length → 0 < wt p) ∧ vs.length % 2 = 0 ∧ Flexible wt vs := by
  match es,zs with
  | _,[] => simp at hz
  | [],z :: zs =>
    exact ⟨z,[],.refl _,by rw [zero z (by simp)],by simp,rfl,
      fun i => ⟨[],i,.nil,fun _ _ _ _ h => h⟩⟩
  | e :: es,z :: zs =>
    obtain ⟨vs,p,h,f⟩ := MixedFold.even_block es (z :: zs) hz
      (fun x m => he x (by simp [m])) zero
    rw [length_cons,show (es.length+1+1)%2 = es.length%2 by omega]
    exact ⟨e,vs,p.cons e,(he e (by simp)).2,fun _ => (he e (by simp)).1,h,f⟩

/-- Save one odd and one even position. With three odd stars we may
    also save a pair of odds for the centre of the five-term word. -/
def Pick (x : V T) (wide : Bool) : Prop :=
  ∃ (a p : V T) (ds us : List (V T)),
    (a :: p :: (ds ++ (us ++ rest x))).Perm (children x) ∧
    wt a % 2 = 1 ∧ wt p % 2 = 0 ∧ (0 < (evenChildren x).length → 0 < wt p) ∧
    (if wide then ∃ c d, ds = [c,d] ∧ Five.Center (wt c) (wt d) else ds = []) ∧
    us.length % 2 = 0 ∧ Flexible wt us

theorem pickOdds (x : V T) (ho : (oddChildren x).length % 2 = 1)
    (hz : 0 < (leafChildren x).length) (wide : Bool)
    (ok : wide = true → 3 ≤ (oddChildren x).length) : Pick x wide := by
  obtain ⟨part,odd,even,zero⟩ := partition_children x
  obtain ⟨p,bs,pe,hp,pos,l,f⟩ := reserveEven _ _ hz even zero
  have resto : rest x = (leafChildren x).drop (((evenChildren x).length+1)%2) := by
    rw [rest,ho]
  rw [← resto] at pe
  obtain ⟨a,ds,os,eq,ha,shape,len,fl⟩ :
      ∃ (a : V T) (ds os : List (V T)), oddChildren x = a :: (ds ++ os) ∧
        wt a % 2 = 1 ∧ (if wide then ∃ c d, ds = [c,d] ∧ Five.Center (wt c) (wt d)
         else ds = []) ∧ os.length % 2 = 0 ∧ Flexible wt os := by
    generalize oddChildren x = xs at ho odd ok
    match xs,wide with
    | [],_ => simp at ho
    | a :: os,false =>
      rw [length_cons] at ho
      exact ⟨a,[],os,rfl,odd _ (by simp),rfl,by omega,.pairs os (c := 1) (by omega)
        (by intro u m; have h : wt u % 2 = 1 := odd u (by simp [m]); exact ⟨by omega,h⟩)⟩
    | [_],true | [_,_],true => simp at ok
    | a :: c :: d :: os,true =>
      simp only [length_cons] at ho
      exact ⟨a,[c,d],os,rfl,odd _ (by simp),⟨c,d,rfl,.inl ⟨odd _ (by simp),odd _ (by simp)⟩⟩,
        by omega,.pairs os (c := 1) (by omega)
          (by intro u m; have h : wt u % 2 = 1 := odd u (by simp [m]); exact ⟨by omega,h⟩)⟩
  refine ⟨a,p,ds,os ++ bs,?_,ha,hp,pos,shape,by rw [length_append]; omega,fl.append f⟩
  rw [eq,append_assoc] at part
  apply Perm.trans _ part
  rw [cons_append]
  apply Perm.cons
  apply Perm.trans _ (pe.append_left (ds ++ os))
  simpa only [append_assoc] using
    (perm_middle (a := p) (l₁ := ds ++ os) (l₂ := bs ++ rest x)).symm

/-- A zero followed by a second positive even star also works. -/
private theorem pickEven (x : V T) (ho : (oddChildren x).length % 2 = 1)
    (hz : 2 ≤ (leafChildren x).length) (he : 2 ≤ (evenChildren x).length)
    (par : (evenChildren x).length % 2 = 0) : Pick x true := by
  obtain ⟨part,odd,even,zero⟩ := partition_children x
  unfold Pick rest
  rw [ho]
  generalize oddChildren x = os at odd part ho
  generalize evenChildren x = es at even part he par
  generalize leafChildren x = zs at zero part hz
  match os,es,zs with
  | [],_,_ => simp at ho
  | _,[],_ | _,[_],_ => simp at he
  | _,_,[] | _,_,[_] => simp at hz
  | a :: os,p :: d :: es,z :: zs =>
    simp only [length_cons] at ho hz
    obtain ⟨bs,pe,l,f⟩ := MixedFold.even_block es zs (by omega)
      (fun u m => even u (by simp [m])) (fun u m => zero u (by simp [m]))
    have fl : Flexible wt os := .pairs os (c := 1) (by omega)
      (by intro u m; have h : wt u % 2 = 1 := odd u (by simp [m]); exact ⟨by omega,h⟩)
    have hd := even d (by simp)
    refine ⟨a,p,[z,d],os ++ bs,?_,odd _ (by simp),(even p (by simp)).2,
      fun _ => (even p (by simp)).1,⟨z,d,rfl,.inr ⟨zero z (by simp),hd⟩⟩,
      by rw [length_append]; omega,fl.append f⟩
    simp only [length_cons] at par ⊢
    rw [show es.length%2 = 0 by omega,drop_zero] at pe
    rw [show (es.length+1+1+1)%2 = 1 by omega,drop_succ_cons,drop_zero,append_assoc]
    apply Perm.trans _ part
    rw [cons_append,append_assoc]
    apply Perm.cons
    have mv := (perm_append_comm_assoc [p,z,d] os (bs ++ zs))
    apply mv.trans
    apply Perm.append_left
    apply Perm.cons
    apply (Perm.swap d z (bs ++ zs)).trans
    exact ((pe.cons z).trans perm_middle.symm).cons d

private theorem walk {r : V T → Nat} {k : Nat} {x : V T} (s : r x = k)
    (xs : List (V T)) (own : ∀ v ∈ xs, v.parent = x)
    (len : xs.length % 2 = 0) :
    Run r k k (xs.map H3Vertex.parent) ∧ Run r (k+1) (k+1) (xs.map H3Vertex.parent) := by
  match xs with
  | [] => exact ⟨.nil _,.nil _⟩
  | [_] => simp at len
  | a :: b :: xs =>
    rw [map_cons,map_cons,own a (by simp),own b (by simp)]
    obtain ⟨p,q⟩ := walk s xs (fun v m => own v (by simp [m]))
      (by simp only [length_cons] at len; omega)
    exact ⟨.forward s (.back s p),.back s (.forward s q)⟩

private theorem trace (x y : V T) (ss : List (V T)) (p a : V T)
    (us ds vs : List (V T))
    (px : (p :: (us ++ (ds ++ a :: rest x))).Perm (children x))
    (py : (vs ++ rest y).Perm (children y))
    (tail : (ss.flatMap rest).Perm (ss.flatMap children))
    (lu : us.length % 2 = 0) (ld : ds.length % 2 = 0) (lv : vs.length % 2 = 0) :
    MixedFold.TraceWith rest (x :: y :: ss) (p :: (us ++ (vs ++ (ds ++ [a])))) := by
  constructor
  · rw [flatMap_cons,flatMap_cons,flatMap_cons,flatMap_cons]
    apply Perm.trans _ (px.append (py.append tail))
    simp only [cons_append,append_assoc,nil_append]
    simpa only [append_assoc,cons_append] using ((perm_append_comm_assoc vs (ds ++ a :: rest x)
      (rest y ++ ss.flatMap rest)).append_left us).cons p
  · intro r k s
    have own (v : V T) (m : v ∈ p :: (us ++ (ds ++ a :: rest x))) :=
      children_parent x v (px.mem_iff.mp m)
    have f := (walk s.1 us (fun v m => own v (by simp [m])) lu).2
    have g := (walk s.1 ds (fun v m => own v (by simp [m])) ld).2
    have h := (walk s.2.1 vs (fun v m => children_parent y v
      (py.mem_iff.mp (mem_append.mpr (.inl m)))) lv).1
    simp only [map_cons,map_append,map_nil,own p (by simp),own a (by simp)]
    exact .forward s.1 (f.join (h.join (g.join (.back s.1 (.nil _)))))

private theorem folded (x y : V T) (ss : List (V T)) (i side : Bool)
    (hx : Pick x side) (hy : Pick y (!side))
    (tail : (ss.flatMap rest).Perm (ss.flatMap children))
    (live : i = true → 0 < (evenChildren x).length)
    (pos : 0 < (evenChildren y).length) :
    ∃ xs, MixedFold.TraceWith rest (x :: y :: ss) xs ∧
      ∀ n k v, 0 < k → 0 < v ∧ v % 2 = 0 → Phase n k i (v :: xs.map wt) := by
  obtain ⟨a,p,ds,ux,px,ha,hp,pp,dx,lx,fx⟩ := hx
  obtain ⟨b,q,cs,uy,py,hb,hq,pq,dy,ly,fy⟩ := hy
  obtain ⟨us,j,u,fu⟩ := fx (!i)
  obtain ⟨vs,o,w,fv⟩ := fy j
  have shape : ∃ c d, cs ++ ds = [c,d] ∧ Five.Center (wt c) (wt d) ∧
      ds.length % 2 = 0 ∧ cs.length % 2 = 0 := by
    cases side
    · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false] at dx dy
      obtain ⟨c,d,h,g⟩ := dy
      exact ⟨c,d,by rw [dx,h]; rfl,g,by simp [dx],by simp [h]⟩
    · simp only [Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at dx dy
      obtain ⟨c,d,h,g⟩ := dx
      exact ⟨c,d,by rw [dy,h]; rfl,g,by simp [h],by simp [dy]⟩
  obtain ⟨c,d,cd,m,ld,lc⟩ := shape
  have left : (p :: (us ++ (ds ++ a :: rest x))).Perm (children x) := by
    apply Perm.trans _ px
    have mv := perm_middle (a := a) (l₁ := p :: (us ++ ds)) (l₂ := rest x)
    simp only [cons_append,append_assoc] at mv
    apply mv.trans
    exact (((u.append_right _).trans (perm_append_comm_assoc ux ds _)).cons p).cons a
  have right : ((vs ++ (b :: q :: cs)) ++ rest y).Perm (children y) := by
    apply Perm.trans _ py
    rw [append_assoc]
    apply (perm_append_comm_assoc vs (b :: q :: cs) _).trans
    exact (w.append_right _).append_left _
  have tr := trace x y ss p a us ds (vs ++ (b :: q :: cs)) left right tail
    (by rw [u.length_eq]; omega) ld (by rw [length_append,w.length_eq,length_cons,length_cons]; omega)
  refine ⟨_,tr,?_⟩
  intro n k v hk h
  have can : 0 < if i then wt p else v := by split; exact pp (live (by assumption)); exact h.1
  simp only [append_assoc,cons_append]
  rw [← append_assoc cs,cd]
  simp only [map_cons,map_append,map_nil]
  apply Phase.even_pair hk h.2 hp can
  apply fu _ _ _ (by omega)
  apply fv _ _ _ (by omega)
  exact Five.terminal _ _ _ _ _ _ _ _ hb ⟨pq pos,hq⟩ m ha (by omega)

def Wide (x : V T) : Prop :=
  3 ≤ (oddChildren x).length ∨
    (2 ≤ (evenChildren x).length ∧ (evenChildren x).length % 2 = 0 ∧
     2 ≤ (leafChildren x).length)

private theorem wide (x : V T) (ho : (oddChildren x).length % 2 = 1)
    (hz : 0 < (leafChildren x).length) (h : Wide x) : Pick x true := by
  rcases h with m|⟨e,k,z⟩
  · exact pickOdds x ho hz true (fun _ => m)
  · exact pickEven x ho z e k

def Fits (ps : List (Row T)) (r : Row T) (x y : V T) : Prop :=
  r.bit = 0 ∧ r.live = true ∧
  (oddChildren x).length % 2 = 1 ∧ 0 < (leafChildren x).length ∧
  (oddChildren y).length % 2 = 1 ∧ 0 < (leafChildren y).length ∧
  (0 < (evenChildren x).length ∨ (ps = [] ∧ r.pairs % 2 = 0)) ∧
  0 < (evenChildren y).length ∧ (Wide x ∨ Wide y)

def Plan (T : RootedH3Tree) : Prop :=
  ∃ (early late ps : List (Row T)) (r : Row T) (x y : V T) (ss : List (V T)),
    early ++ late = ps ++ [r] ∧
    ((early ++ late).map Row.root ++ x :: y :: ss).Perm (roots T) ∧
    (∀ b ∈ early ++ late, b.valid = true) ∧
    (∀ b ∈ early, b.extra.length = 0) ∧ (∀ b ∈ late, 0 < b.extra.length) ∧
    ready ps = true ∧ Fits ps r x y ∧ ∀ v ∈ ss, Shallow v

private theorem before (ps : List (Row T)) (valid : ∀ b ∈ ps, b.valid = true)
    (h : ready ps = true) :
    ∃ vs : List (V T), vs.Perm (ps.flatMap Row.slots) ∧
      vs.map H3Vertex.parent = ps.flatMap (fun b => replicate b.slots.length b.root) ∧
      ∃ j, (ps = [] → j = false) ∧ ∀ ws : List Nat, (∀ n k, 0 < k → Phase n k j ws) →
        ∀ n k, 0 < k → Chain n k (vs.map wt ++ ws) := by
  by_cases e : ps = []
  · subst ps
    exact ⟨[],.nil,rfl,false,fun _ => rfl,fun _ h => h⟩
  obtain ⟨vs,p,m,j,nxt⟩ := SeamParity.start ps valid h
  exact ⟨vs,p,m,j,fun h => False.elim (e h),nxt⟩

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨early,late,ps,r,x,y,ss,eq,order,valid,he,hl,ready,
    ⟨bit,live,ox,zx,oy,zy,rich,pos,one⟩,sh⟩ := plan
  obtain ⟨vs,pv,parents,j,empty,nxt⟩ := before ps
    (fun b m => valid b (by rw [eq]; simp [m])) ready
  obtain ⟨a,bs,p,ha,pa,block⟩ := reserve r (valid r (by rw [eq]; simp))
  obtain ⟨us,pu,pay⟩ := block j
  let i := flip r.pairs j
  have need (h : i = true) : 0 < (evenChildren x).length := by
    rcases rich with m|⟨em,even⟩
    · exact m
    · simp [i,SeamParity.flip,even,empty em] at h
  have plain (u : V T) (m : u ∈ ss) : (rest u).Perm (children u) := by
    obtain ⟨h,g⟩ := sh u m
    simpa [rest,h,g] using (partition_children u).1
  have tail : (ss.flatMap rest).Perm (ss.flatMap children) := by
    clear sh order
    induction ss with
    | nil => exact .nil
    | cons u ss ih => exact (plain u (by simp)).append (ih (fun q h => plain q (by simp [h])))
  obtain ⟨side,l,t⟩ : ∃ b, Pick x b ∧ Pick y (!b) := by
    rcases one with h|h
    · exact ⟨true,wide x ox zx h,pickOdds y oy zy false (by simp)⟩
    · exact ⟨false,pickOdds x ox zx false (by simp),wide y oy zy h⟩
  obtain ⟨ys,tr,charges⟩ := folded x y ss i side l t tail need pos
  have endp : (us ++ [a]).Perm r.slots :=
    perm_middle.trans (by rw [append_nil]; exact (pu.cons a).trans p)
  have parity (u : V T) (o : (oddChildren u).length % 2 = 1)
      (z : 0 < (leafChildren u).length) (len : (children u).length % 2 = 1) :
      (rest u).length % 2 = 1 := by
    have size := (partition_children u).1.length_eq
    simp only [length_append] at size
    rw [rest,length_drop]
    omega
  refine assemble hc hd lens early late (x :: y :: ss) (vs ++ (us ++ [a])) ys rest
    order valid he hl ?_ ?_ tr ?_ ?_ ?_ ?_
  · rw [eq,flatMap_append,flatMap_cons,flatMap_nil,append_nil]
    exact pv.append endp
  · rw [eq,flatMap_append,flatMap_cons,flatMap_nil,append_nil,map_append,
      parents,SeamParity.parent r endp]
  · intro n k hk
    rw [map_append,append_assoc]
    apply nxt _ _ n k hk
    intro m w hw
    simp only [map_append,map_cons,map_nil,append_assoc,cons_append,nil_append]
    exact pay _ _ _ hw (charges _ _ _ (by omega) ⟨pa live,ha.trans bit⟩)
  · intro u m
    have len := lens u (order.mem_iff.mp (mem_append.mpr (.inr m)))
    rcases mem_cons.mp m with rfl|m
    · exact parity _ ox zx len
    rcases mem_cons.mp m with rfl|m
    · exact parity _ oy zy len
    · rw [(plain u m).length_eq,len]
  · intro u v m
    exact (partition_children u).2.2.2 v (mem_of_mem_drop m)
  · intro u v m
    exact children_parent u v ((partition_children u).1.mem_iff.mp
      (mem_append.mpr (.inr (mem_of_mem_drop m))))

end FiveBridge

theorem four_five_bridge (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : FiveBridge.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => FiveBridge.zero h0 hd odd plan)
end GracefulDiam6.SD62
