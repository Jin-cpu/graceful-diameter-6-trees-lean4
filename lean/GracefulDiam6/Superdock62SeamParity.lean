import GracefulDiam6.Superdock62LatePivot

/-! A zero can cross a row boundary on either side of a positive even
    pivot. The state at that boundary is determined by the two counts. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}
namespace SeamParity
open List

private abbrev wt (v : V T) := (third v).length

/-- A row and the number of zeros issued during the first sweep. -/
structure Row (T : RootedH3Tree) where
  root : V T
  take : Nat

namespace Row
variable (r : Row T)
def os := oddChildren r.root
def es := evenChildren r.root
def zs := (leafChildren r.root).take r.take
def extra := (leafChildren r.root).drop r.take
def slots := r.os ++ (r.es ++ r.zs)
def bit := r.os.length % 2
def pairs := (r.es.length + r.zs.length) / 2
def live : Bool := decide (r.zs.length ≤ r.es.length)
def valid : Bool :=
  decide (r.take ≤ (leafChildren r.root).length ∧
    r.slots.length % 2 = 1 ∧ r.zs.length ≤ r.es.length + (1 - r.bit))

theorem part : (r.slots ++ r.extra).Perm (children r.root) := by
  simpa only [slots,os,es,zs,extra,append_assoc,take_append_drop] using
    (partition_children r.root).1

end Row

def flip (n : Nat) (i : Bool) := if n % 2 = 1 then !i else i

private theorem change_side (n : Nat) (i : Bool) :
    flip ((n+2)/2) i = flip (n/2) (!i) := by
  unfold flip
  split <;> split <;> first | omega | simp

def Segment (xs : List (V T)) (i j : Bool) : Prop :=
  ∃ ys : List (V T), ys.Perm xs ∧ ∀ n k ws, 0 < k → Phase n (k+xs.length) j ws →
    Phase n k i (ys.map wt ++ ws)

private theorem join {as bs : List (V T)} {i j k : Bool}
    (p : Segment as i j) (q : Segment bs j k) : Segment (as ++ bs) i k := by
  obtain ⟨a,pa,f⟩ := p
  obtain ⟨b,pb,g⟩ := q
  refine ⟨_,pa.append pb,?_⟩
  intro n l ws hl h
  rw [length_append,← Nat.add_assoc] at h
  rw [map_append,append_assoc]
  exact f _ _ _ hl (g _ _ _ (by omega) h)

private theorem odd_part (xs : List (V T)) (len : xs.length % 2 = 0)
    (odd : ∀ v ∈ xs, wt v % 2 = 1) (i : Bool) : Segment xs i i := by
  match xs with
  | [] => exact ⟨[],.nil,fun _ _ _ _ h => h⟩
  | [_] => simp at len
  | a :: b :: xs =>
    have f : Segment [a,b] i i := by
      refine ⟨_,.refl _,?_⟩
      exact fun _ _ _ hk h => Phase.odd_pair hk (odd a (by simp)) (odd b (by simp)) h
    exact join f (odd_part xs (by simp only [length_cons] at len; omega)
      (fun x h => odd x (by simp [h])) i)

private theorem two (a b : V T) (pa : 0 < wt a ∧ wt a % 2 = 0)
    (pb : wt b % 2 = 0) (i : Bool) : Segment [a,b] i (!i) := by
  cases i
  · exact ⟨[a,b],.refl _,fun _ _ _ hk h =>
      Phase.even_pair (off := false) hk pa.2 pb pa.1 h⟩
  · exact ⟨[b,a],.swap _ _ _,fun _ _ _ hk h =>
      Phase.even_pair (off := true) hk pb pa.2 pa.1 h⟩

private theorem pack (es zs : List (V T)) (le : zs.length ≤ es.length)
    (len : (es.length+zs.length)%2 = 0)
    (he : ∀ x ∈ es, 0 < wt x ∧ wt x % 2 = 0)
    (hz : ∀ x ∈ zs, wt x = 0) (i : Bool) :
    Segment (es ++ zs) i (flip ((es.length+zs.length)/2) i) := by
  match es, zs with
  | [], [] => exact ⟨[],.nil,fun _ _ _ _ h => by simpa [flip] using h⟩
  | [], _ :: _ => simp at le
  | [_], [] => simp at len
  | a :: b :: es, [] =>
    simp only [length_cons,length_nil] at len
    rw [show (a :: b :: es).length + [].length = es.length + 0 + 2 by simp,
        change_side]
    exact join (as := [a,b]) (bs := es ++ []) (two a b (he a (by simp)) (he b (by simp)).2 i)
      (pack es [] (by simp) (by rw [length_nil]; omega) (fun x h => he x (by simp [h])) hz (!i))
  | a :: es, b :: zs =>
    simp only [length_cons] at le len
    rw [show (a :: es).length + (b :: zs).length = es.length + zs.length + 2 by
      simp only [length_cons]; omega, change_side]
    obtain ⟨us,p,step⟩ := join (two a b (he a (by simp)) (by rw [hz b (by simp)]) i)
      (pack es zs (by omega) (by omega) (fun x h => he x (by simp [h]))
        (fun x h => hz x (by simp [h])) (!i))
    have mv : ([a,b] ++ (es ++ zs)).Perm ((a :: es) ++ (b :: zs)) :=
      (List.perm_middle (a := b) (l₁ := es) (l₂ := zs)).symm.cons a
    exact ⟨us,p.trans mv,by rw [← mv.length_eq]; exact step⟩

theorem pick (os es zs : List (V T))
    (odd : (os ++ (es ++ zs)).length % 2 = 1)
    (room : zs.length ≤ es.length + (1 - os.length % 2))
    (ho : ∀ x ∈ os, wt x % 2 = 1)
    (he : ∀ x ∈ es, 0 < wt x ∧ wt x % 2 = 0)
    (hz : ∀ x ∈ zs, wt x = 0) :
    ∃ a us, (a :: us).Perm (os ++ (es ++ zs)) ∧ wt a % 2 = os.length % 2 ∧
      (zs.length ≤ es.length → 0 < wt a) ∧
      ∀ i, Segment us i (flip ((es.length + zs.length)/2) i) := by
  simp only [length_append] at odd
  by_cases o : os.length % 2 = 1
  · cases os with
    | nil => simp at o
    | cons a os =>
      have ha := ho a (by simp)
      refine ⟨a, _,.refl _,ha.trans o.symm,fun _ => by omega,?_⟩
      rw [length_cons] at o odd room
      intro i
      exact join (odd_part os (by omega) (fun v m => ho v (by simp [m])) i)
        (pack es zs (by omega) (by omega) he hz i)
  have fo := odd_part os (by omega) ho
  by_cases can : zs.length ≤ es.length
  · cases es with
    | nil => simp [length_nil] at can; simp [can] at odd; omega
    | cons a es =>
      have ha := he a (by simp)
      refine ⟨a,os ++ (es ++ zs),List.perm_middle.symm,by omega,fun _ => ha.1,?_⟩
      rw [length_cons] at odd room can ⊢
      rw [show (es.length + 1 + zs.length)/2 = (es.length + zs.length)/2 by omega]
      intro i
      exact join (fo i) (pack es zs (by omega) (by omega) (fun x h => he x (by simp [h])) hz i)
  cases zs with
  | nil => simp at can
  | cons a zs =>
    have ha := hz a (by simp)
    refine ⟨a,os ++ (es ++ zs),?_,by omega,fun h => False.elim (can h),?_⟩
    · rw [← append_assoc,← append_assoc]
      exact List.perm_middle.symm
    rw [length_cons] at odd room can ⊢
    rw [show (es.length + (zs.length + 1))/2 = (es.length + zs.length)/2 by omega]
    intro i
    exact join (fo i) (pack es zs (by omega) (by omega) he (fun x h => hz x (by simp [h])) i)

theorem reserve (r : Row T) (h : r.valid = true) :
    ∃ a us, (a :: us).Perm r.slots ∧ wt a % 2 = r.bit ∧
      (r.live = true → 0 < wt a) ∧ ∀ i, Segment us i (flip r.pairs i) := by
  obtain ⟨_,o,e,z⟩ := partition_children r.root
  obtain ⟨_,odd,room⟩ := of_decide_eq_true h
  obtain ⟨a,us,p,ha,pos,f⟩ := pick r.os r.es r.zs odd room o e
    (fun x hx => z x (List.mem_of_mem_take hx))
  exact ⟨a,us,p,ha,fun g => pos (of_decide_eq_true g),f⟩

/-- The state at a boundary depends only on the pair count of the left row. -/
def ok (r s : Row T) (i : Bool) : Bool :=
  r.bit == s.bit && (r.bit == 1 || if flip r.pairs i then s.live else r.live)

def advance (r s : Row T) (i : Bool) : Bool :=
  let m := flip r.pairs i
  flip s.pairs (if r.bit = 0 then !m else m)

def test : List (Row T) → Bool → Bool
  | [], _ => true
  | [_], _ => false
  | r :: s :: rs, i => ok r s i && test rs (advance r s i)

theorem parent (b : Row T) {xs : List (V T)} (p : xs.Perm b.slots) :
    xs.map H3Vertex.parent = List.replicate b.slots.length b.root := by
  rw [← p.length_eq]
  apply List.map_eq_replicate_iff.mpr
  exact fun x m => children_parent b.root x
    (b.part.mem_iff.mp (List.mem_append.mpr (.inl (p.mem_iff.mp m))))

def Arranged (bs : List (Row T)) (i : Bool) : Prop :=
  ∃ vs : List (V T), vs.Perm (bs.flatMap Row.slots) ∧
    vs.map H3Vertex.parent = bs.flatMap (fun b => List.replicate b.slots.length b.root) ∧
    ∃ j, ∀ ws : List Nat, (∀ n k, 0 < k → Phase n k j ws) →
      ∀ n k, 0 < k → Phase n k i (vs.map wt ++ ws)

private theorem arrange (rows : List (Row T)) (i : Bool)
    (valid : ∀ b ∈ rows, b.valid = true) (h : test rows i = true) : Arranged rows i := by
  match rows with
  | [] => exact ⟨[],.nil,rfl,i,fun _ next => next⟩
  | [_] => simp [test] at h
  | r :: s :: rs =>
    have ⟨link,okTail⟩ := Bool.and_eq_true _ _ |>.mp h
    have eq := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp link).1
    obtain ⟨a,us,p,ha,pos,fa⟩ := reserve r (valid r (by simp))
    obtain ⟨b,vs,q,hb,live,fb⟩ := reserve s (valid s (by simp))
    let m := flip r.pairs i
    let j := if r.bit = 0 then !m else m
    obtain ⟨xs,px,f⟩ := fa i
    obtain ⟨ys,py,g⟩ := fb j
    obtain ⟨zs,t,owners,out,last⟩ := arrange rs (advance r s i)
      (fun v mv => valid v (by simp [mv])) okTail
    have pr : (xs ++ [a]).Perm r.slots :=
      List.perm_middle.trans (by rw [List.append_nil]; exact (px.cons a).trans p)
    have ps := (py.cons b).trans q
    refine ⟨_,pr.append (ps.append t),?_,out,?_⟩
    · rw [List.map_append,parent r pr,List.map_append,parent s ps,owners]
      rfl
    intro ws finish n k hk
    rw [List.append_assoc,List.map_append,List.append_assoc]
    apply f n k _ hk
    simp only [cons_append,nil_append,map_cons,map_append,append_assoc]
    have cont := g n (k+us.length+2) _ (by omega) (last ws finish n _ (by omega))
    by_cases e : r.bit = 0
    · have pay : 0 < if m then wt b else wt a := by
        change (r.bit == s.bit && (r.bit == 1 || if m then s.live else r.live)) = true at link
        cases hm : m
        · exact pos (by simpa [hm,e,← eq] using link)
        · exact live (by simpa [hm,e,← eq] using link)
      simp only [j,e,ite_true] at cont
      exact Phase.even_pair (by omega) (ha.trans e) (hb.trans (eq.symm.trans e)) pay cont
    · simp only [j,e,ite_false] at cont
      exact Phase.odd_pair (a := wt a) (b := wt b) (by omega) (by omega) (by omega) cont

def ready (rows : List (Row T)) : Bool :=
  match rows with
  | [] => true
  | x :: xs => test rows false || (x.bit == 1 && test xs (flip x.pairs false))

theorem start (rows : List (Row T)) (valid : ∀ b ∈ rows, b.valid = true)
    (h : ready rows = true) : Arranged rows false := by
  cases rows with
  | nil => exact arrange _ _ valid rfl
  | cons x xs =>
    rcases Bool.or_eq_true _ _ |>.mp h with h|h
    · exact arrange _ _ valid h
    obtain ⟨one,tail⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨a,us,p,ha,_,fa⟩ := reserve x (valid x (by simp))
    obtain ⟨ys,py,f⟩ := fa false
    obtain ⟨zs,t,owners,out,last⟩ := arrange xs (flip x.pairs false)
      (fun v mv => valid v (by simp [mv])) tail
    have px := (py.cons a).trans p
    refine ⟨_,px.append t,?_,out,?_⟩
    · rw [List.map_append,parent x px,owners]
      rfl
    intro ws finish n k hk
    simp only [cons_append,map_cons,map_append,append_assoc]
    exact Chain.prepend_odd (f n (k+1) _ (by omega) (last ws finish n _ (by omega)))
      (ha.trans (beq_iff_eq.mp one))

def Plan (T : RootedH3Tree) : Prop :=
  ∃ (early late : List (Row T)) (fs : List (V T)),
    ((early ++ late).map Row.root ++ fs).Perm (roots T) ∧
    (∀ b ∈ early ++ late, b.valid = true) ∧
    (∀ b ∈ early, b.extra.length = 0) ∧ (∀ b ∈ late, 0 < b.extra.length) ∧
    ready (early ++ late) = true ∧
    ((∀ x ∈ fs, FoldOdd x) ∨ ∃ c ∈ fs, LatePivot.Late c ∧ ∀ x ∈ fs.erase c, FoldOdd x)

/-- Separate the allocation of rows from the choice of a terminal walk. -/
theorem assemble (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (early late : List (Row T)) (gs vs ys : List (V T)) (rest : V T → List (V T))
    (order : ((early ++ late).map Row.root ++ gs).Perm (roots T))
    (valid : ∀ b ∈ early ++ late, b.valid = true)
    (he : ∀ b ∈ early, b.extra.length = 0) (hl : ∀ b ∈ late, 0 < b.extra.length)
    (perm : vs.Perm ((early ++ late).flatMap Row.slots))
    (parents : vs.map H3Vertex.parent =
      (early ++ late).flatMap (fun b => List.replicate b.slots.length b.root))
    (tr : MixedFold.TraceWith rest gs ys)
    (pay : ∀ n k, 0 < k → Chain n k (vs.map wt ++ ys.map wt))
    (residue : ∀ v ∈ gs, (rest v).length % 2 = 1)
    (free : ∀ v, ∀ x ∈ rest v, wt x = 0)
    (own : ∀ v, ∀ x ∈ rest v, x.parent = v) : Zero T := by
  let bs := early ++ late
  obtain ⟨last,walk⟩ := tr
  have part (b : Row T) (x : V T) (hx : x ∈ b.extra) : x.parent = b.root :=
    children_parent b.root x (b.part.mem_iff.mp (List.mem_append.mpr (.inr hx)))
  have ev (b : Row T) (x : V T) (hx : x ∈ b.extra) : wt x = 0 :=
    (partition_children b.root).2.2.2 x (List.mem_of_mem_drop hx)
  have odd (b : Row T) (hb : b ∈ bs) := (of_decide_eq_true (valid b hb)).2.1
  refine MixedRow.zero_scheduled Row.root Row.extra ev part early late [] gs rest
    ?_ ?_ ?_ hc (by simp) (by simp) residue ?_ own order hd
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hv
    have := List.length_pos_of_mem hm
    have := he b hb
    omega
  · intro b hb
    have m : b ∈ bs := List.mem_append.mpr (.inr hb)
    have l := lens b.root (order.mem_iff.mp (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨b,m,rfl⟩))))
    have eq := b.part.length_eq
    rw [length_append] at eq
    have := odd b m
    exact ⟨hl b hb,by omega⟩
  · refine ⟨vs ++ ys,?_,?_,?_⟩
    · have middle : (vs ++ bs.flatMap Row.extra).Perm ((bs.map Row.root).flatMap children) := by
        apply (perm.append_right _).trans
        apply (distribute Row.slots Row.extra bs).trans
        suffices ∀ rs : List (Row T), (rs.flatMap (fun r => r.slots ++ r.extra)).Perm
            ((rs.map Row.root).flatMap children) from this bs
        intro rs
        induction rs with
        | nil => exact .nil
        | cons b rs ih => exact b.part.append ih
      rw [List.flatMap_append]
      have move := (List.perm_append_comm_assoc ys (bs.flatMap Row.extra)
        (gs.flatMap rest)).append_left vs
      simpa only [bs,List.flatMap_append,List.append_assoc] using
        move.trans (by simpa only [List.append_assoc] using middle.append last)
    · intro r k sp
      obtain ⟨s,t⟩ := span_append.mp sp
      rw [List.length_map] at t
      rw [List.map_append,parents]
      have sweepRows : ∀ (ls : List (Row T)) (k : Nat), (∀ b ∈ ls, b.slots.length % 2 = 1) →
          Span r k (ls.map Row.root) →
          Run r k (k+ls.length) (ls.flatMap fun b => List.replicate b.slots.length b.root) := by
        intro ls
        induction ls with
        | nil => exact fun j _ _ => .nil _
        | cons b ls ih =>
          intro j good spans
          have one := sweep (r := r) (k := j) (xs := [b.root]) (w := fun _ => b.slots.length)
            (by exact ⟨spans.1,trivial⟩) (fun _ _ => good b (by simp))
          simp only [Ranks.pay,flatMap_cons,flatMap_nil,append_nil,length_cons,length_nil] at one
          rw [flatMap_cons,length_cons,show j+(ls.length+1) = j+1+ls.length by omega]
          exact one.join (ih _ (fun v m => good v (by simp [m])) spans.2)
      exact (sweepRows bs k odd s).join (walk r _ t)
    · intro n k hk
      rw [List.map_append]
      exact pay n k hk
  · intro x hx
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp hx
    exact free v x m

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨early,late,fs,pr,valid,he,hl,h,returns⟩ := plan
  let bs := early ++ late
  obtain ⟨vs,perm,parents,out,next⟩ := start bs valid h
  obtain ⟨gs,pg,hg,ys,last,walk,pay⟩ := LatePivot.donateTail out fs returns
  have order := (pg.append_left (bs.map Row.root)).trans pr
  exact assemble hc hd lens early late gs vs ys LatePivot.rest order valid he hl perm parents
    ⟨last,walk⟩ (next _ pay) (fun v hv => LatePivot.residue v
      (lens v (order.mem_iff.mp (List.mem_append.mpr (.inr hv)))) (hg v hv))
    LatePivot.free LatePivot.own

end SeamParity

theorem four_seam_parity (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : SeamParity.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => SeamParity.zero h0 hd odd plan)
end GracefulDiam6.SD62
