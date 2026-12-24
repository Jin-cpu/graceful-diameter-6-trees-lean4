import GracefulDiam6.Superdock62Mixed

/-! Arbitrarily many mixed rows, with one odd star, one even star and one
    terminal second-level vertex per row. The proof pairs successive rows
    and treats the final row separately. -/
namespace GracefulDiam6.SD62
open Ranks

structure MixedTriple (T : RootedH3Tree) where
  root : V T
  oddStar : V T
  evenStar : V T
  leaf : V T
  slots : [oddStar, evenStar, leaf].Perm (children root)
  odd_size : (third oddStar).length % 2 = 1
  even_size : 0 < (third evenStar).length ∧ (third evenStar).length % 2 = 0
  leaf_size : (third leaf).length = 0

namespace MixedTriple
variable {T : RootedH3Tree}

def forward (b : MixedTriple T) := [b.oddStar, b.evenStar, b.leaf]
def backward (b : MixedTriple T) := [b.leaf, b.evenStar, b.oddStar]

theorem forward_perm (b : MixedTriple T) : b.forward.Perm (children b.root) := b.slots

theorem backward_perm (b : MixedTriple T) : b.backward.Perm (children b.root) :=
  (List.reverse_perm b.forward).trans b.slots

theorem forward_parents (b : MixedTriple T) :
    b.forward.map H3Vertex.parent = [b.root, b.root, b.root] := by
  apply List.map_eq_replicate_iff.mpr
  intro x hx
  exact children_parent b.root x (b.forward_perm.mem_iff.mp hx)

theorem backward_parents (b : MixedTriple T) :
    b.backward.map H3Vertex.parent = [b.root, b.root, b.root] := by
  apply List.map_eq_replicate_iff.mpr
  intro x hx
  exact children_parent b.root x (b.backward_perm.mem_iff.mp hx)

def arrangement : List (MixedTriple T) → List (V T)
  | [] => []
  | [b] => b.forward
  | b :: c :: bs => b.forward ++ c.backward ++ arrangement bs

theorem arrangement_perm (bs : List (MixedTriple T)) :
    (arrangement bs).Perm ((bs.map MixedTriple.root).flatMap children) := by
  match bs with
  | [] => exact .nil
  | [b] => simpa [arrangement] using b.forward_perm
  | b :: c :: bs =>
    simpa only [arrangement, List.map_cons, List.flatMap_cons, List.append_assoc] using
      (b.forward_perm.append c.backward_perm).append (arrangement_perm bs)

theorem arrangement_parents (bs : List (MixedTriple T)) :
    (arrangement bs).map H3Vertex.parent = pay (bs.map MixedTriple.root) (fun _ => 3) := by
  match bs with
  | [] => rfl
  | [b] => simp [arrangement, b.forward_parents, pay]
  | b :: c :: bs =>
    simp only [arrangement, List.map_append, b.forward_parents, c.backward_parents,
      arrangement_parents bs, List.map_cons, pay, List.flatMap_cons]
    rfl

theorem arrangement_chain (bs : List (MixedTriple T)) (odd : bs.length % 2 = 1)
    (n k : Nat) : Chain n k ((arrangement bs).map fun x => (third x).length) := by
  match bs with
  | [] => simp at odd
  | [b] =>
    simpa only [arrangement, forward, List.map_cons, List.map_nil, b.leaf_size] using
      Chain.mixed_single n k _ _ b.odd_size b.even_size
  | b :: c :: bs =>
    have h := arrangement_chain bs (by simp only [List.length_cons] at odd; omega) n (k+6)
    have step := h.prepend_mixed_pair b.odd_size c.odd_size b.even_size c.even_size
    simpa only [arrangement, forward, backward, List.map_append, List.map_cons,
      List.map_nil, b.leaf_size, c.leaf_size, List.cons_append, List.nil_append] using step

theorem zero {T : RootedH3Tree} (bs : List (MixedTriple T))
    (hc : T.centerLeaves = 0) (pr : (bs.map MixedTriple.root).Perm (roots T))
    (odd : bs.length % 2 = 1) : Zero T := by
  apply realize_children hc pr (arrangement_perm bs)
    (by simpa only [List.length_map] using odd)
  · intro r sr
    rw [arrangement_parents]
    simpa only [Nat.zero_add] using
      (sweep sr (w := fun _ => 3) (by intro x hx; decide))
  · exact fun n => arrangement_chain bs odd n _

end MixedTriple

def MixedTriples (T : RootedH3Tree) : Prop :=
  ∃ bs : List (MixedTriple T),
    (bs.map MixedTriple.root).Perm (roots T) ∧ bs.length % 2 = 1

theorem MixedTriples.zero {T : RootedH3Tree} (p : MixedTriples T)
    (hc : T.centerLeaves = 0) : Zero T := by
  obtain ⟨bs, pr, odd⟩ := p
  exact MixedTriple.zero bs hc pr odd

theorem mixed_triples (T : Diam6Tree)
    (p : MixedTriples {T.toRootedH3Tree with centerLeaves := 0}) : Result T := by
  let S : RootedH3Tree := {T.toRootedH3Tree with centerLeaves := 0}
  have h : Zero S := p.zero rfl
  have eq : KCutClosure.addCenterLeaves S T.centerLeaves = T.toRootedH3Tree := by
    simp [S, KCutClosure.addCenterLeaves]
  exact ⟨T.hasDiameter6, eq ▸ add_leaves S T.centerLeaves h⟩

end GracefulDiam6.SD62
