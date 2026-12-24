import GracefulDiam6.Superdock62FiveBridge
import GracefulDiam6.Superdock62NormalShell

/-! One unpaired even pivot followed by the outer return of an odd row.
    The remaining rows form an arbitrary closed shell. -/
namespace GracefulDiam6.SD62
open Ranks List
variable {T : RootedH3Tree}
namespace OpenShell
open MixedFold SeamParity FiveBridge

private abbrev wt (v : V T) := (third v).length

private theorem free (v u : V T) (m : u ∈ rest v) : wt u = 0 :=
  (partition_children v).2.2.2 u (mem_of_mem_drop m)

private theorem own (v u : V T) (m : u ∈ rest v) : u.parent = v :=
  children_parent v u ((partition_children v).1.mem_iff.mp
    (mem_append.mpr (.inr (mem_of_mem_drop m))))

private theorem close (pre : List (V T)) (r x a : V T) (fs vs us : List (V T))
    (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ v ∈ roots T, (children v).length % 2 = 1)
    (pr : (pre ++ r :: x :: fs).Perm (roots T))
    (front : MixedRow.NormalFront pre) (layout : vs.Perm (children r))
    (tr : TraceWith rest (x :: fs) (us ++ [a]))
    (odd : ∀ v ∈ x :: fs, (rest v).length % 2 = 1)
    (pa : a.parent = x) (ha : wt a % 2 = 1)
    (i : Bool) (step : ∀ ws, (∀ n k, 0 < k → Phase n k i ws) →
      ∀ n k, 0 < k → Chain n k (vs.map wt ++ (us.map wt ++ ws))) : Zero T := by
  have len (v : V T) (m : v ∈ pre) := lens v (pr.mem_iff.mp (mem_append.mpr (.inl m)))
  have start (f : V T → Nat) (k : Nat) (h : f r = k) :
      Run f k (k+1) (vs.map H3Vertex.parent) := by
    have t := sweep (r := f) (k := k) (xs := [r]) (w := fun _ => vs.length)
      (by exact ⟨h,trivial⟩) (fun _ _ => layout.length_eq.symm ▸ lens r (pr.mem_iff.mp (by simp)))
    rw [map_eq_replicate_iff.mpr (fun y hy => children_parent r y (layout.mem_iff.mp hy))]
    simpa only [Ranks.pay,flatMap_cons,flatMap_nil,append_nil,length_cons,length_nil] using t
  cases i
  · refine MixedRow.zero_prefixed id (fun _ => []) (by simp) (by simp) [r] [] pre
      (x :: fs) rest rfl (by simp) ?_ hc len front odd ?_ own (by simpa using pr) hd
    · refine ⟨vs ++ (us ++ [a]),?_,?_,?_⟩
      · simpa only [map_cons,map_nil,id_eq,cons_append,nil_append,flatMap_cons,
          flatMap_nil,append_assoc] using layout.append tr.1
      · intro f k s
        rw [map_append]
        exact (start f k s.1).join (tr.2 f _ s.2)
      · intro n k hk
        rw [map_append,map_append]
        exact step [wt a] (fun _ _ _ => Chain.prepend_odd Reach.stop ha) n k hk
    · intro u h
      obtain ⟨v,_,m⟩ := mem_flatMap.mp h
      exact free v u m
  have lx := odd x (by simp)
  obtain ⟨z,zs,h⟩ : ∃ z zs, rest x = z :: zs := by
    cases h : rest x with
    | nil => simp [h] at lx
    | cons z zs => exact ⟨z,zs,rfl⟩
  have hz : z ∈ rest x := by simp [h]
  let root (b : Bool) := if b then x else r
  let more (b : Bool) := if b then zs else []
  obtain ⟨early,late,eq,none,many⟩ : ∃ early late : List Bool,
      early ++ late = [false,true] ∧ early.flatMap more = [] ∧
        ∀ b ∈ late, 0 < (more b).length ∧ (more b).length % 2 = 0 := by
    by_cases e : zs = []
    · exact ⟨[false,true],[],rfl,by simp [more,e],by simp⟩
    · refine ⟨[false],[true],rfl,rfl,?_⟩
      intro b m
      obtain rfl : b = true := by simpa using m
      rw [h,length_cons] at lx
      exact ⟨length_pos_iff.mpr e,show zs.length % 2 = 0 by omega⟩
  refine MixedRow.zero_prefixed root more ?_ ?_ early late pre fs rest none many ?_
    hc len front (fun v m => odd v (by simp [m])) ?_ own (by simpa [eq,root] using pr) hd
  · intro b u m
    cases b
    · simp [more] at m
    · exact free x u (by simp [h,show u ∈ zs from m])
  · intro b u m
    cases b
    · simp [more] at m
    · exact own x u (by simp [h,show u ∈ zs from m])
  · rw [eq]
    refine ⟨vs ++ (us ++ [z,a]),?_,?_,?_⟩
    · have t := tr.1
      rw [flatMap_cons,h] at t
      have swap := (Perm.swap a z (zs ++ fs.flatMap rest)).append_left us
      have p := swap.trans (by simpa only [append_assoc,cons_append,nil_append] using t)
      simpa [root,more,append_assoc] using layout.append p
    · intro f k s
      change Span f k (r :: x :: fs) at s
      have moreSteps := (tr.2 f _ s.2).join (Run.forward (x := x) s.2.1 (.nil _))
      rw [map_append]
      apply (start f k s.1).join
      simpa only [map_append,map_cons,map_nil,length_cons,length_nil,append_assoc,
        cons_append,nil_append,own x z hz,pa] using moreSteps
    · intro n k hk
      rw [map_append,map_append]
      refine step [wt z,wt a] ?_ n k hk
      intro m j _
      rw [free x z hz]
      exact ShiftTail.skip _ _ _ ha
  · intro u m
    obtain ⟨v,_,mem⟩ := mem_flatMap.mp m
    exact free v u mem

def Fits (r x : V T) : Prop :=
  (oddChildren r).length % 2 = 0 ∧ (leafChildren r).length ≤ (evenChildren r).length ∧
  (oddChildren x).length % 2 = 1 ∧ 0 < (leafChildren x).length ∧
    (0 < (evenChildren x).length ∨
      ((evenChildren r).length + (leafChildren r).length) / 2 % 2 = 0)

def Plan (T : RootedH3Tree) : Prop :=
  ∃ (pre : List (V T)) (r x : V T) (ds ws ss : List (V T)),
    (pre ++ r :: x :: ((ds ++ ws) ++ ss)).Perm (roots T) ∧
    (∀ u ∈ pre, NormalShell.Clear u) ∧ Fits r x ∧ Shell.Inside ds ws ss

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨pre,r,x,ds,ws,ss,pr,front,⟨ro,le,ox,zx,live⟩,inside⟩ := plan
  let fs := (ds ++ ws) ++ ss
  have lenr := lens r (pr.mem_iff.mp (by simp))
  let row : Row T := ⟨r,(leafChildren r).length⟩
  have part : row.slots.Perm (children r) := by simpa [row,Row.extra] using row.part
  have valid : row.valid = true := by
    simp [Row.valid,part.length_eq,lenr,row,Row.zs,Row.es,Row.bit,Row.os]
    omega
  obtain ⟨v,bs,pv,hv,pos,pay⟩ := reserve row valid
  obtain ⟨vs,perm,first⟩ := pay false
  have pvpos := pos (by simpa [Row.live,row,Row.zs,Row.es] using le)
  let i := SeamParity.flip row.pairs false
  have pv0 : wt v % 2 = 0 := hv.trans ro
  have layout : (vs ++ [v]).Perm (children r) :=
    perm_middle.trans (by rw [append_nil]; exact (perm.cons v).trans (pv.trans part))
  obtain ⟨a,p,cs,us,px,ha,hp,positive,nil,l,f⟩ := pickOdds x ox zx false (by simp)
  have pair : 0 < if i then wt p else wt v := by
    split
    · rename_i h
      apply positive
      rcases live with h|e
      · exact h
      · simp [i,SeamParity.flip,row,Row.pairs,Row.es,Row.zs,e] at h
    · exact pvpos
  change cs = [] at nil
  subst cs
  rw [nil_append] at px
  obtain ⟨xs,j,move,step⟩ := f (!i)
  have ax : (((p :: xs) ++ [a]) ++ rest x).Perm (children x) := by
    simp only [cons_append,append_assoc,nil_append]
    apply Perm.trans _ px
    exact (perm_middle (a := a) (l₁ := p :: xs) (l₂ := rest x)).trans
      (((move.append_right _).cons p).cons a)
  have pa := children_parent x a (px.mem_iff.mp (by simp))
  obtain ⟨all,loop⟩ : Shell.Closed fs := Shell.inside inside
  obtain ⟨ys,out,⟨proof,run⟩,last⟩ := loop j
  have eq (u : V T) (m : u ∈ fs) : rest u = finish u := by
    rw [rest,(all u m).1,Nat.add_zero,finish]
  have same : fs.flatMap rest = fs.flatMap finish := by
    suffices ∀ ls : List (V T), (∀ u ∈ ls, rest u = finish u) →
        ls.flatMap rest = ls.flatMap finish from this fs eq
    intro ls
    induction ls with
    | nil => exact fun _ => rfl
    | cons u ls ih =>
      intro g
      rw [flatMap_cons,flatMap_cons,g u (by simp),ih (fun v m => g v (by simp [m]))]
  have inner : TraceWith rest fs ys := ⟨by rw [same]; exact proof,run⟩
  have tr := wrapWith (x := x) (us := p :: xs) (b := a) ax
    (by rw [length_cons,move.length_eq]; omega) inner
  rw [← append_assoc] at tr
  refine close pre r x a fs (vs ++ [v]) ((p :: xs) ++ ys) hc hd lens pr
    (NormalShell.front _ front) layout tr ?_ pa ha out ?_
  · intro u m
    have len := lens u (pr.mem_iff.mp (mem_append.mpr (.inr (mem_cons_of_mem r m))))
    rcases mem_cons.mp m with rfl|m
    · have size := (partition_children u).1.length_eq
      simp only [length_append] at size
      rw [rest,length_drop]
      omega
    · rw [eq u m]
      exact finish_odd u (all u m) len
  · intro tail next n k hk
    simp only [map_append,map_cons,map_nil,append_assoc,cons_append,nil_append]
    apply first _ _ _ hk
    apply Phase.even_pair (off := i) (by omega) pv0 hp pair
    apply step _ _ _ (by omega)
    exact last tail next n _ (by omega)

end OpenShell

theorem four_open_shell (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : OpenShell.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => OpenShell.zero h0 hd odd plan)
end GracefulDiam6.SD62
