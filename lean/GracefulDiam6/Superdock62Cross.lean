import GracefulDiam6.Superdock62MixedRows
import GracefulDiam6.Superdock62Phase

/-! Reserve one positive pivot per row. Pair adjacent rows of the same
    pivot parity. The remaining even-length tail may consist of odd stars. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}

structure CrossRow (T : RootedH3Tree) where
  root : V T
  slots : List (V T)
  extra : List (V T)
  layout : (slots ++ extra).Perm (children root)
  odd : slots.length % 2 = 1
  bit : Nat
  pivot : ∃ o us, (o :: us).Perm slots ∧ 0 < (third o).length ∧ (third o).length % 2 = bit ∧
    Flexible (fun x => (third x).length) us
  extra_even : extra.length % 2 = 0
  extra_zero : ∀ x ∈ extra, (third x).length = 0

namespace CrossRow

inductive Paired : List (CrossRow T) → Prop where
  | nil : Paired []
  | pair {b c : CrossRow T} {bs : List (CrossRow T)} :
      b.bit = c.bit → Paired bs → Paired (b :: c :: bs)

def Ready (bs : List (CrossRow T)) : Prop :=
  Paired bs ∨ ∃ b rest, bs = b :: rest ∧ b.bit = 1 ∧ Paired rest

theorem Paired.append {xs ys : List (CrossRow T)}
    (hx : Paired xs) (hy : Paired ys) : Paired (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | pair h _ ih => exact .pair h ih

theorem Ready.append {xs ys : List (CrossRow T)}
    (hx : Ready xs) (hy : Paired ys) : Ready (xs ++ ys) := by
  rcases hx with hx | ⟨b, bs, rfl, hb, hbs⟩
  · exact .inl (hx.append hy)
  · exact .inr ⟨b, bs ++ ys, rfl, hb, hbs.append hy⟩

theorem paired_of_uniform (xs : List (CrossRow T)) {bit : Nat}
    (all : ∀ x ∈ xs, x.bit = bit) (len : xs.length % 2 = 0) : Paired xs := by
  match xs with
  | [] => exact .nil
  | [_] => simp at len
  | b :: c :: bs =>
    exact .pair ((all b (by simp)).trans (all c (by simp)).symm)
      (paired_of_uniform bs (by intro x hx; exact all x (by simp [hx]))
        (by simp only [List.length_cons] at len; omega))

theorem ready_of_odd (xs : List (CrossRow T)) (all : ∀ x ∈ xs, x.bit = 1) : Ready xs := by
  by_cases h : xs.length % 2 = 0
  · exact .inl (paired_of_uniform xs all h)
  cases xs with
  | nil => simp at h
  | cons b bs =>
    exact .inr ⟨b, bs, rfl, all b (by simp),
      paired_of_uniform bs (fun x hx => all x (by simp [hx]))
        (by simp only [List.length_cons] at h; omega)⟩

/-- The folded suffix accepts either incoming corner. -/
theorem odd_suffix (ws : List Nat) (len : ws.length % 2 = 0)
    (odd : ∀ a ∈ ws, a % 2 = 1) (off : Bool) (n k : Nat) (hk : 0 < k) :
    Phase n k off ws := by
  match ws with
  | [] => exact Phase.stop _ _ _
  | [_] => simp at len
  | a :: b :: rest =>
    exact Phase.odd_pair hk (odd a (by simp)) (odd b (by simp))
      (odd_suffix rest (by simp only [List.length_cons] at len; omega)
        (fun y hy => odd y (by simp [hy])) off _ _ (by omega))

private theorem parent_list (b : CrossRow T) {xs : List (V T)} (p : xs.Perm b.slots) :
    xs.map H3Vertex.parent = List.replicate b.slots.length b.root := by
  rw [← p.length_eq]
  apply List.map_eq_replicate_iff.mpr
  intro x hx
  exact children_parent b.root x
    (b.layout.mem_iff.mp (List.mem_append.mpr (.inl (p.mem_iff.mp hx))))

private def Arranged (bs : List (CrossRow T)) (off : Bool) : Prop :=
  ∃ vs : List (V T), vs.Perm (bs.flatMap slots) ∧
    vs.map H3Vertex.parent = bs.flatMap (fun b => List.replicate b.slots.length b.root) ∧
    ∃ out, ∀ ws : List Nat, (∀ n k, 0 < k → Phase n k out ws) →
      ∀ n k, 0 < k → Phase n k off (vs.map (fun x => (third x).length) ++ ws)

private theorem arrange_pairs
    (bs : List (CrossRow T)) (off : Bool) (pairs : Paired bs) : Arranged bs off := by
  induction pairs generalizing off with
  | nil => exact ⟨[], .nil, rfl, off, fun _ finish => finish⟩
  | @pair b c bs eq _ ih =>
    obtain ⟨o, us, pu, po, ho, fu⟩ := b.pivot
    obtain ⟨p, vs, pv, pp, hp, fv⟩ := c.pivot
    obtain ⟨xs, mid, px, hx⟩ := fu off
    let next := if b.bit = 0 then !mid else mid
    obtain ⟨ys, out, py, hy⟩ := fv next
    have pb : (xs ++ [o]).Perm b.slots :=
      List.perm_middle.trans (by rw [List.append_nil]; exact (px.cons o).trans pu)
    have pc := (py.cons p).trans pv
    obtain ⟨zs, pz, parents, last, tail⟩ := ih out
    refine ⟨(xs ++ [o]) ++ ((p :: ys) ++ zs), pb.append (pc.append pz), ?_, last, ?_⟩
    · rw [List.map_append, parent_list b pb, List.map_append, parent_list c pc, parents]
      rfl
    · intro ws finish n k hk
      rw [List.append_assoc, List.map_append, List.append_assoc]
      apply hx n k _ hk
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_append]
      rw [List.append_assoc]
      have cont := hy n (k+us.length+2) _ (by omega) (tail ws finish n _ (by omega))
      by_cases bit : b.bit = 0
      · simp only [next, bit, ite_true] at cont
        exact Phase.even_pair (by omega) (ho.trans bit) (hp.trans (eq.symm.trans bit))
          (by split <;> omega) cont
      · simp only [next, bit, ite_false] at cont
        exact Phase.odd_pair (a := (third o).length) (b := (third p).length)
          (by omega) (by omega) (by omega) cont

/-- Start in the ordinary state. An unpaired first row pays its reserved
    star first. All remaining rows come in pairs. -/
theorem arrange_open (bs : List (CrossRow T)) (ready : Ready bs) :
    ∃ vs : List (V T), vs.Perm (bs.flatMap slots) ∧
      vs.map H3Vertex.parent = bs.flatMap (fun b => List.replicate b.slots.length b.root) ∧
      ∃ out, ∀ ws : List Nat, (∀ n k, 0 < k → Phase n k out ws) →
        ∀ n k, 0 < k → Chain n k (vs.map (fun x => (third x).length) ++ ws) := by
  rcases ready with pair | ⟨b, bs, rfl, one, pair⟩
  · exact arrange_pairs bs false pair
  · obtain ⟨o, us, pu, _, ho, fu⟩ := b.pivot
    obtain ⟨xs, out, px, hx⟩ := fu false
    have pb := (px.cons o).trans pu
    obtain ⟨zs, pz, parents, last, tail⟩ := arrange_pairs bs out pair
    refine ⟨(o :: xs) ++ zs, pb.append pz, ?_, last, ?_⟩
    · rw [List.map_append, parent_list b pb, parents]
      rfl
    · intro ws finish n k hk
      rw [List.cons_append, List.map_cons, List.map_append, List.cons_append, List.append_assoc]
      exact Chain.prepend_odd (hx n (k+1) _ (by omega) (tail ws finish n _ (by omega))) (ho.trans one)

theorem arrange (bs : List (CrossRow T)) (ready : Ready bs)
    (ws : List Nat) (finish : ∀ off n k, 0 < k → Phase n k off ws) :
    ∃ vs : List (V T), vs.Perm (bs.flatMap slots) ∧
      vs.map H3Vertex.parent = bs.flatMap (fun b => List.replicate b.slots.length b.root) ∧
      ∀ n k, 0 < k → Chain n k (vs.map (fun x => (third x).length) ++ ws) := by
  obtain ⟨vs, p, eq, out, next⟩ := arrange_open bs ready
  exact ⟨vs, p, eq, next ws (finish out)⟩

end CrossRow
end GracefulDiam6.SD62
