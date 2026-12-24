import GracefulDiam6.SD62DuoEO
import GracefulDiam6.SD62DuoOE

/-! The twenty root classes for two positive nonempty rows reduce to
28 balanced lanes and two families with explicit cuts. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane TwoLane.OddDegree

variable {x y : List Nat} {a b : Kind} {k l u v r : Nat} {qs : List Kind}

theorem Routes.more (h : Routes r qs) : Routes (r+1) qs := by
  intro rs f
  rw [replicate_succ,cons_append]
  exact (h f).more

theorem Routes.use2 (h : Routes r [a,b]) (p : FitsKind x a) (q : FitsKind y b) :
    Free (replicate r [] ++ [x,y]) := h (.cons p (.cons q .nil))

theorem Routes.two (solve : ∀ x y, FitsKind x a → FitsKind y b →
    Free (replicate r [] ++ [x,y])) : Routes r [a,b] := by
  intro rs h
  cases h with
  | cons p h =>
    cases h with
    | cons q h =>
      cases h
      exact solve _ _ p q

namespace Duo

theorem split (fixed : Routes 3 [(k,l,0),b]) (moreO : Routes 3 [(k+2,l,3),b])
    (moreE : Routes 3 [(k,l+4,3),b]) : Routes 3 [(k,l,3),b] := by
  apply Routes.two
  intro x y p q
  by_cases big : k < o x
  · exact moreO.use2 (liftO p big) q
  by_cases wet : l < e x
  · exact moreE.use2 (liftE p wet) q
  exact fixed.use2 (fixedKind p big wet) q

theorem fromOE (kind : k = 1 ∨ k = 3)
    (left : Routes 3 [(2,4,3),(0,k,3)]) (right : Routes 3 [(2,0,3),(2,k,3)]) :
    Routes 3 [(2,0,3),(0,k,3)] := by
  apply Routes.two
  intro x y p q
  by_cases big : 0 < e x
  · exact left.use2 (liftE p big) q
  by_cases wet : 0 < o y
  · exact right.use2 p (liftO q wet)
  obtain ⟨px,lx,nx⟩ := pureOdd p big
  obtain ⟨py,ly,ny⟩ := pureEven q wet
  exact oe (by omega) (by omega) (by omega) px py

theorem fromEO (kind : k = 2 ∨ k = 4)
    (left : Routes 3 [(2,k,3),(1,0,3)]) (right : Routes 3 [(0,k,3),(1,4,3)]) :
    Routes 3 [(0,k,3),(1,0,3)] := by
  apply Routes.two
  intro x y p q
  by_cases big : 0 < o x
  · exact left.use2 (liftO p big) q
  by_cases wet : 0 < e y
  · exact right.use2 p (liftE q wet)
  obtain ⟨px,lx,nx⟩ := pureEven p big
  obtain ⟨py,ly,ny⟩ := pureOdd q wet
  exact eo (by omega) (by omega) (by omega) px py

end Duo
end GracefulDiam6.SD62.Flex

