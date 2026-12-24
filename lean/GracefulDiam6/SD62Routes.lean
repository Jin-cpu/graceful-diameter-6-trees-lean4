import GracefulDiam6.SD62Pin
import GracefulDiam6.OddDegreeEnds

/-! Combine balanced two-lane proofs, internal empty ranks and
nonconsecutive cuts under one predicate over arbitrary actual rows. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane TwoLane.OddDegree

def Routes (r : Nat) (qs : List Kind) : Prop :=
  ∀ ⦃rs : Rows⦄, Realizes qs rs → Free (replicate r [] ++ rs)

variable {x y s : List Nat} {rs : Rows} {qs ts : List Kind} {r l k n : Nat}

theorem Routes.perm (f : Routes r qs) (p : qs.Perm ts) : Routes r ts := by
  intro rs g
  obtain ⟨u,m,h⟩ := g.perm p
  exact (f h).perm (m.append_left _)

theorem Routes.lane (h : Handles false qs) (r : Nat) : Routes r qs := by
  intro rs g
  have z : Free rs := fun ⦃_⦄ m => ((h _ g 0).reorder m).zero
  exact z.many r

theorem Routes.retain (h : Handles false (replicate r (0,0,0) ++ qs)) : Routes r qs := by
  intro rs g
  have e : Realizes (replicate r (0,0,0)) (replicate r []) := by
    clear h
    induction r with
    | zero => exact .nil
    | succ r ih =>
      rw [replicate_succ,replicate_succ]
      exact .cons (by simp [FitsKind,Fits,Positive,o,e,odds,evens]) ih
  exact fun ⦃_⦄ m => ((h _ (e.append g) 0).reorder m).zero

theorem allOdd {f : Nat} (h : FitsKind x (k,0,f)) (fixed : f < 2) :
    All Odd x ∧ x.length%2 = k%2 ∧ k ≤ x.length := by
  have z : e x = 0 := h.2.2 fixed
  have u := counts x
  refine ⟨?_,?_⟩
  · intro a m
    have b := (OddDegree.partition x).mem_iff.mpr m
    rw [show evens x = [] from length_eq_zero_iff.mp z,append_nil] at b
    exact all_odd x _ b
  · simp only [FitsKind,Fits] at h
    omega

theorem allEven {f : Nat} (h : FitsKind x (0,k,f)) (fixed : f%2 = 0) :
    All Even x ∧ x.length%4 = k%4 ∧ k ≤ x.length := by
  have z : o x = 0 := h.2.1 fixed
  have u := counts x
  refine ⟨?_,?_⟩
  · intro a m
    have b := (OddDegree.partition x).mem_iff.mpr m
    rw [show odds x = [] from length_eq_zero_iff.mp z,nil_append] at b
    exact all_even h.1.1 _ b
  · simp only [FitsKind,Fits] at h
    omega

namespace Three

/-- Only two pairs of reduced codes require a nonconsecutive cut. -/
theorem odd_case (big : Routes 2 [(0,2,2),(2,0,1),(1,4,3)]) :
    Routes 2 [(0,2,2),(2,0,1),(1,0,3)] := by
  intro rs g
  cases g with
  | @cons _ es _ _ ge s =>
    cases s with
    | @cons _ xs _ _ gx t =>
      cases t with
      | @cons _ ys _ _ gy u =>
        cases u
        by_cases z : e ys = 0
        · have q : FitsKind ys (1,0,1) := ⟨gy.1,by simp,fun _ => z⟩
          obtain ⟨pa,la,na⟩ := allOdd gx (by decide)
          obtain ⟨pb,lb,nb⟩ := allOdd q (by decide)
          obtain ⟨pe,le,ne⟩ := allEven ge (by decide)
          have sol := Twin.free (a := xs.length/2-1) (b := ys.length/2) (h := es.length/4)
            (by omega) (by omega) (by omega) pa pb pe
          exact sol.perm (.cons _ (.cons _ (perm_middle (l₁ := [xs,ys]) (l₂ := []))))
        · apply big (.cons ge (.cons gx (.cons _ .nil)))
          exact raise_A gy z

theorem even_case (left : Routes 2 [(0,2,2),(2,0,1),(2,1,3)])
    (right : Routes 2 [(0,2,2),(2,0,1),(0,5,2)])
    (wide : Routes 2 [(0,6,2),(2,0,1),(0,1,3)]) :
    Routes 2 [(0,2,2),(2,0,1),(0,1,3)] := by
  intro rs g
  cases g with
  | @cons _ es _ _ ge s =>
    cases s with
    | @cons _ xs _ _ gx t =>
      cases t with
      | @cons _ ys _ _ gy u =>
        cases u
        by_cases p : 0 < o ys
        · apply left (.cons ge (.cons gx (.cons _ .nil)))
          simp only [FitsKind,Fits] at gy ⊢
          exact ⟨⟨gy.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
        by_cases q : 1 < e ys
        · apply right (.cons ge (.cons gx (.cons _ .nil)))
          simp only [FitsKind,Fits] at gy ⊢
          exact ⟨⟨gy.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
        by_cases z : 2 < e es
        · apply wide (.cons _ (.cons gx (.cons gy .nil)))
          have ze : o es = 0 := ge.2.1 (by decide)
          simp only [FitsKind,Fits] at ge ⊢
          exact ⟨⟨ge.1.1,by omega,by omega,by omega,by omega⟩,fun _ => ze,by omega⟩
        obtain ⟨pa,la,na⟩ := allOdd gx (by decide)
        obtain ⟨pe,le,ne⟩ := allEven ge (by decide)
        have ye : FitsKind ys (0,1,0) := by
          simp only [FitsKind,Fits] at gy ⊢
          exact ⟨gy.1,by omega,by omega⟩
        obtain ⟨py,ly,ny⟩ := allEven ye (by decide)
        have len := counts es
        have zo : o es = 0 := ge.2.1 (by decide)
        have l : es.length = 2 := by omega
        have m : ys.length = 1 := by
          have := counts ys
          omega
        obtain ⟨w,rfl⟩ := length_eq_one_iff.mp m
        obtain ⟨v,t,rfl,hv,lt,ht⟩ := uncons (a := 1) l pe
        obtain ⟨r,rfl⟩ := length_eq_one_iff.mp lt
        have sol := Pin.free (s := xs.length/2-1) (by omega) pa hv (ht r mem_cons_self)
          (py w mem_cons_self)
        exact (sol.perm (.swap ..)).many 2

end Three
end GracefulDiam6.SD62.Flex

