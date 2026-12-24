import GracefulDiam6.SDRecallGuard
import GracefulDiam6.SD62RelayTriple

/-! One long all-even row between singleton rows. With at least two
unreserved rows, retain two of them to use a five-row ending. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree.Recall
open List Prefix Flex
variable {a b x y z : List Nat} {rs os ps ss ts : Rows} {i : Bool} {j k n m : Nat}
variable {q : Kind} {qs cs ds : List Kind}

abbrev es : Kind := (0,1,0)
abbrev osCode : Kind := (2,0,1)
abbrev short (q : Kind) := [osCode,es,es,q]
abbrev extended (q : Kind) := short q ++ [es,es]

theorem extraTwo (pure : q.1 = 0) (even : q.2.2%2 = 0) (odd : q.2.1%2 = 1)
    (alone : ∀ ⦃x a b z⦄, FitsKind x osCode → FitsKind a es → FitsKind b es →
      FitsKind z q → Three [x,a,b,z])
    (left : Run false (extended q)) (right : Run true (extended q)) : Finish (short q) := by
  apply four
  intro x a b z ps gx ga gb gz p d
  have lx := (allOdd gx (by decide)).2.1
  have pa := singleEven ga
  have pb := singleEven gb
  have oz := gz.2.1 even
  rw [pure] at oz
  have lz : z.length%2 = 1 := by
    have := counts z
    have m := gz.1.2.2.2.2
    have h := gz.1.2.2.1
    omega
  have g := guard3 (x := x) (a := a) (b := b) (z := z) (by omega)
    (by have := pa.1; omega) (by have := pb.1; omega) lz d
  have past := g.2 (by simp only [forall_mem_cons]; exact ⟨pa.2,pb.2,oz,by simp⟩)
    (by simp [long,pa.1,pb.1]; exact length_filter_le _ _)
  cases ps with
  | nil => exact alone gx ga gb gz
  | cons u ps =>
    cases ps with
    | nil => have := p.2.1; contradiction
    | cons v ps =>
      obtain ⟨gp,m,w⟩ := p
      simp only [forall_mem_cons] at past gp
      have cu := narrow gp.1 past.1
      have cv := narrow gp.2.1 past.2.1
      have hu : e u = 1 := cu.2.2 (by decide)
      have hv : e v = 1 := cv.2.2 (by decide)
      simp only [length_cons] at m
      rw [Prefix.cons,Prefix.cons,hu,hv] at w
      have t : Pack ps := ⟨gp.2.2,by omega,by omega⟩
      exact both left right (rs := [x,a,b,z,u,v])
        (.cons gx (.cons ga (.cons gb (.cons gz (.cons cu (.cons cv .nil)))))) t

theorem Finish.wide (alone : Run false (short (0,5,2)))
    (left : Run false (extended (0,5,2))) (right : Run true (extended (0,5,2))) :
    Finish (short (0,5,2)) := by
  apply extraTwo rfl rfl rfl _ left right
  intro x a b z gx ga gb gz
  exact alone.apply (ps := []) (rs := [x,a,b,z])
    (.cons gx (.cons ga (.cons gb (.cons gz .nil)))) ⟨by simp,rfl,rfl⟩ rfl

theorem Finish.triple (left : Run false (extended (0,3,0)))
    (right : Run true (extended (0,3,0))) : Finish (short (0,3,0)) := by
  apply extraTwo rfl rfl rfl _ left right
  intro x a b z gx ga gb gz
  obtain ⟨px,lx,nx⟩ := allOdd gx (by decide)
  obtain ⟨u,rfl⟩ := length_eq_one_iff.mp (singleEven ga).1
  obtain ⟨v,rfl⟩ := length_eq_one_iff.mp (singleEven gb).1
  have hu := (allEven ga (by decide)).1 u mem_cons_self
  have hv := (allEven gb (by decide)).1 v mem_cons_self
  have lz : z.length = 3 := by
    have := counts z
    have ho : o z = 0 := gz.2.1 (by decide)
    have he : e z = 3 := gz.2.2 (by decide)
    omega
  have pz := (allEven gz (by decide)).1
  obtain ⟨w,t,rfl,hw,l,g⟩ := uncons (a := 2) lz pz
  obtain ⟨s,r,rfl,hs,l',g'⟩ := uncons (a := 1) l g
  obtain ⟨t,rfl⟩ := length_eq_one_iff.mp l'
  exact (Relay.triple (a := x.length/2-1) (by omega) px hu hv hw hs (g' t mem_cons_self)).many 3

end GracefulDiam6.SD62.TwoLane.OddDegree.Recall
