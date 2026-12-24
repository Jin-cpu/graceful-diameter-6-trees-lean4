import GracefulDiam6.Superdock62MixedFold

/-! Group the return rows by the parity of their two crossings.
    An odd number of weak rows contributes one turn and an even number
    of ordinary even pivots. -/
namespace GracefulDiam6.SD62
open Ranks
variable {T : RootedH3Tree}

namespace MixedFold

theorem ReturnPairs.append {xs ys : List (V T)} (hx : ReturnPairs xs)
    (he : xs.length % 2 = 0) (hy : ReturnPairs ys) : ReturnPairs (xs ++ ys) := by
  match xs with
  | [] => exact hy
  | [_] => simp at he
  | x :: y :: rest =>
    rw [ReturnPairs] at hx
    exact ⟨hx.1, hx.2.append (by simp only [List.length_cons] at he; omega) hy⟩

private theorem group (os es ts : List (V T))
    (ho : ∀ x ∈ os, 0 < (oddChildren x).length)
    (he : ∀ x ∈ es, 2 ≤ (evenChildren x).length)
    (key : os.length % 2 + es.length % 2 + ts.length ≤ 1) :
    ∃ ds, ds.Perm (os ++ es ++ ts) ∧ ReturnPairs ds := by
  have po := pairs_odd os ho
  have pe := pairs_even es he
  cases ts with
  | nil =>
    rw [List.append_nil]
    by_cases e : os.length % 2 = 0
    · exact ⟨_, .refl _, po.append e pe⟩
    · exact ⟨_, List.perm_append_comm, pe.append (by omega) po⟩
  | cons t ts =>
    rw [List.length_cons] at key
    have nil := List.eq_nil_of_length_eq_zero (show ts.length = 0 by omega)
    subst ts
    rw [List.append_assoc]
    exact ⟨_, .refl _, po.append (by omega) (pe.append (by omega) trivial)⟩

def keep (x : V T) : Bool :=
  decide ((oddChildren x).length % 2 = 1 ∨ (leafChildren x).length = 0)

def deep (x : V T) : Bool :=
  decide (0 < (oddChildren x).length ∨ 0 < (evenChildren x).length)

def rich (x : V T) : Bool := decide (2 ≤ (evenChildren x).length)

def hasOdd (x : V T) : Bool := decide (0 < (oddChildren x).length)

/-- Mandatory pivots, rows using odd crossings, rows using even crossings,
    single-even rows, and shallow rows. -/
structure Groups (T : RootedH3Tree) where
  ps : List (V T)
  os : List (V T)
  es : List (V T)
  ws : List (V T)
  ss : List (V T)

def groups (rs : List (V T)) : Groups T :=
  let fs := rs.filter fun x => !keep x
  let ds := fs.filter deep
  let small := ds.filter fun x => !rich x
  ⟨rs.filter keep, small.filter hasOdd, ds.filter rich,
    small.filter fun x => !hasOdd x, fs.filter fun x => !deep x⟩

def Test (T : RootedH3Tree) : Prop :=
  let g := groups (roots T)
  g.os.length % 2 + g.es.length % 2 + g.ws.length % 2 ≤ 1 ∧
    JoinTest (g.ps ++ g.ws.drop (g.ws.length % 2))

private theorem shuffle {α : Type} (ps os es ws ss : List α) (n : Nat) :
    ((ps ++ ws.drop n) ++ ((os ++ es ++ ws.take n) ++ ss)).Perm
      (ps ++ ((es ++ (os ++ ws)) ++ ss)) := by
  have p : (ws.drop n ++ ((os ++ es ++ ws.take n) ++ ss)).Perm
      ((es ++ (os ++ ws)) ++ ss) := by
    have rot := List.perm_append_comm_assoc (ws.drop n) (os ++ es ++ ws.take n) ss
    apply rot.trans
    have rev := (List.perm_append_comm (l₁ := os) (l₂ := es)).append_right ws
    rw [List.append_assoc (os ++ es), ← List.append_assoc (ws.take n), List.take_append_drop]
    simpa only [List.append_assoc] using rev.append_right ss
  simpa only [List.append_assoc] using p.append_left ps

theorem of_test (len : ∀ x ∈ roots T, (children x).length % 2 = 1)
    (test : Test T) : Plan T := by
  let rs := roots T
  let fs := rs.filter fun x => !keep x
  let ds := fs.filter deep
  let small := ds.filter fun x => !rich x
  let g := groups rs
  let n := g.ws.length % 2
  have key : g.os.length % 2 + g.es.length % 2 + (g.ws.take n).length ≤ 1 := by
    have h : g.os.length % 2 + g.es.length % 2 + n ≤ 1 := test.1
    rw [List.length_take]
    omega
  obtain ⟨xs, px, pairs⟩ := group g.os g.es (g.ws.take n)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2) key
  have all : (g.ps ++ ((g.es ++ (g.os ++ g.ws)) ++ g.ss)).Perm rs := by
    have p1 : (g.os ++ g.ws).Perm small := List.filter_append_perm hasOdd small
    have p2 : (g.es ++ small).Perm ds := List.filter_append_perm rich ds
    have p3 : (ds ++ g.ss).Perm fs := List.filter_append_perm deep fs
    have p4 : (g.ps ++ fs).Perm rs := List.filter_append_perm keep rs
    exact (((((p1.append_left _).trans p2).append_right _).trans p3).append_left _).trans p4
  have roots_perm : ((g.ps ++ g.ws.drop n) ++ (xs ++ g.ss)).Perm rs := by
    apply ((px.append_right _).append_left _).trans
    exact (shuffle _ _ _ _ _ n).trans all
  have folded (x : V T) (hx : x ∈ fs) : ReturnRow x := by
    have h : ¬ ((oddChildren x).length % 2 = 1 ∨ (leafChildren x).length = 0) := by
      intro h
      have yes : keep x = true := decide_eq_true h
      have no := (List.mem_filter.mp hx).2
      simp [yes] at no
    unfold ReturnRow
    omega
  have weak (x : V T) (hx : x ∈ g.ws) : x ∈ ds :=
    (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  refine ⟨_, _, _, roots_perm, ?_, test.2, ?_, pairs, ?_⟩
  · intro x hx
    apply decide_eq_true
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨m, h⟩ := List.mem_filter.mp h
      have hl := len x m
      have eq := (partition_children x).1.length_eq
      simp only [List.length_append] at eq
      have k : (oddChildren x).length % 2 = 1 ∨ (leafChildren x).length = 0 :=
        of_decide_eq_true h
      omega
    · have hw := List.mem_of_mem_drop h
      have hd := (List.mem_filter.mp (weak x hw)).2
      have ho : (oddChildren x).length = 0 := by
        simpa [hasOdd] using (List.mem_filter.mp hw).2
      have dp : 0 < (oddChildren x).length ∨ 0 < (evenChildren x).length :=
        of_decide_eq_true hd
      omega
  · intro x hx
    apply folded
    have hm : x ∈ ds := by
      rcases List.mem_append.mp (px.mem_iff.mp hx) with h | h
      · rcases List.mem_append.mp h with h | h
        · exact (List.mem_filter.mp (List.mem_filter.mp h).1).1
        · exact (List.mem_filter.mp h).1
      · exact weak x (List.mem_of_mem_take h)
    exact (List.mem_filter.mp hm).1
  · intro x hx
    obtain ⟨m, no⟩ := List.mem_filter.mp hx
    have hz : (oddChildren x).length = 0 ∧ (evenChildren x).length = 0 := by
      simpa [deep] using no
    exact ⟨⟨(folded x m).1, (folded x m).2, .inr hz.2⟩, hz.1⟩

end MixedFold

theorem mixed_turn (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (test : MixedFold.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 hd odd => MixedFold.zero_plan h0 hd odd test)
end GracefulDiam6.SD62
