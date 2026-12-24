import GracefulDiam6.Superdock62SeamParity

/-! A mixed row with z ≤ e and e+z divisible by four can precede
    the outer return. Its odd pivot and all pairs restore the normal phase. -/
namespace GracefulDiam6.SD62
open Ranks List
variable {T : RootedH3Tree}
namespace NormalShell
open SeamParity MixedFold

def Clear (x : V T) : Prop :=
  (oddChildren x).length % 2 = 1 ∧ (leafChildren x).length ≤ (evenChildren x).length ∧
  ((evenChildren x).length + (leafChildren x).length) % 4 = 0

theorem front (xs : List (V T)) (h : ∀ x ∈ xs, Clear x) : MixedRow.NormalFront xs := by
  induction xs with
  | nil => exact ⟨[],.nil,rfl,fun _ _ _ _ g => g⟩
  | cons x xs ih =>
    obtain ⟨os,po,own,next⟩ := ih (fun y m => h y (by simp [m]))
    obtain ⟨o,le,par⟩ := h x (by simp)
    let b : Row T := ⟨x,(leafChildren x).length⟩
    have part : b.slots.Perm (children x) := by
      simpa [b,Row.extra] using b.part
    have bit : b.bit = 1 := o
    have valid : b.valid = true := by
      simp [Row.valid,Row.slots,Row.bit,Row.os,Row.es,Row.zs,b]
      omega
    have good : SeamParity.flip b.pairs false = false := by
      simp [SeamParity.flip,b,Row.pairs,Row.es,Row.zs]
      omega
    obtain ⟨p,bs,pp,hp,_,f⟩ := reserve b valid
    obtain ⟨us,pu,pay⟩ := f false
    rw [good] at pay
    have row := (pu.cons p).trans pp
    refine ⟨(p :: us) ++ os,(row.trans part).append po,?_,?_⟩
    · rw [map_append,SeamParity.parent b row,own,part.length_eq]
      rfl
    · intro n k ws hk g
      rw [length_append,length_cons,pu.length_eq,
        show k + (bs.length + 1 + os.length) = k+1+bs.length+os.length by omega] at g
      simp only [map_append,map_cons,cons_append,append_assoc]
      exact Chain.prepend_odd (pay n (k+1) _ (by omega) (next n _ _ (by omega) g)) (hp.trans bit)

def Plan (T : RootedH3Tree) : Prop :=
  ∃ (pre : List (V T)) (x : V T) (fs ws ss : List (V T)),
    (pre ++ x :: ((fs ++ ws) ++ ss)).Perm (roots T) ∧
    (∀ u ∈ pre, Clear u) ∧ ReturnRow x ∧ 0 < (oddChildren x).length ∧
    Shell.Inside fs ws ss

theorem zero (hc : T.centerLeaves = 0) (hd : (roots T).length % 2 = 1)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨pre,x,fs,ws,ss,pr,loads,hx,ho,inner⟩ := plan
  exact Shell.around hc hd lens _ _ _ pr (front pre loads) hx ho (Shell.inside inner)

end NormalShell

theorem four_normal_shell (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : NormalShell.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => NormalShell.zero h0 hd odd plan)
end GracefulDiam6.SD62
