import GracefulDiam6.OddDegreeReserve

/-! The complete positive-row theorem for odd deep degree at least five
with 4t+2 even rows, and any number of direct center leaves. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List

variable {es os : Rows} {k n : Nat} {i : Bool}

theorem reduce_even (a : ∀ x ∈ es, Narrow x) (b : ∀ x ∈ os, OddRow x)
    (step : 2 ≤ n) (size : es.length%4 = n%4) (bound : n ≤ es.length)
    (last : ∀ {rs : Rows} {j}, (∀ x ∈ rs, Narrow x) → (∀ x ∈ os, OddRow x) →
      rs.length = n → Allowed j rs os → ∀ l, Solved l j (rs ++ os))
    (h : Allowed i es os) (k : Nat) : Solved k i (es ++ os) := by
  suffices ∀ m, es.length = 4*m+n → Solved k i (es ++ os) from this ((es.length-n)/4) (by omega)
  intro m
  clear size bound
  induction m generalizing es i k with
  | zero =>
    intro len
    exact last a b (by omega) h k
  | succ m ih =>
    intro len
    obtain ⟨s,t,ls,p,peel,protect⟩ := keep_four (fun r z => (a r z).1) (by omega)
    have l := p.length_eq
    rw [length_append] at l
    obtain ⟨j,u,w,q,pairs,path⟩ := peel i
    have whole := (q.append_right t).trans p
    have fresh : Allowed j t os := by
      intro shifted dry
      have d := (protect dry).perm whole
      have eq := (path k).dry (fun r z => d r (mem_append_left _ z)) pairs
      exact h (eq.trans shifted) (protect dry)
    have next := ih (fun r z => a _ (p.mem_iff.mp (mem_append_right _ z))) fresh (k+2) (by omega)
    apply (next.prepend (q.length_eq.trans ls) (path k) pairs).reorder
    rw [← append_assoc]
    exact whole.append_right _

/-- Only the peeled rows must be positive and of odd length. The fixed
block can include empty rows, shallow branches and arbitrary zero counts.
The continuation must accept any remaining order and admissible inlet. -/
theorem reduce_pairs (b : ∀ x ∈ os, OddRow x) (step : 3 ≤ n)
    (par : os.length%2 = n%2) (many : n ≤ os.length)
    (last : ∀ {rs : Rows} {j}, (∀ x ∈ rs, OddRow x) → rs.length = n →
      Allowed j es rs → ∀ l, Solved l j (es ++ rs))
    (h : Allowed i es os) (k : Nat) : Solved k i (es ++ os) := by
  suffices ∀ m, os.length = 2*m+n → Solved k i (es ++ os) from this ((os.length-n)/2) (by omega)
  intro m
  clear par many
  induction m generalizing os i k with
  | zero =>
    intro len
    exact last b (by omega) h k
  | succ m ih =>
    intro len
    obtain ⟨x,y,t,u,same,protect⟩ := keep_pair (by omega : 5 ≤ os.length)
    have rest : ∀ l ∈ x::y::t, OddRow l := fun l ml => b _ (u.mem_iff.mp ml)
    simp only [forall_mem_cons] at rest
    obtain ⟨p,A,ap,pa,hp⟩ := tip rest.1.1 rest.1.2
    obtain ⟨q,B,bq,pb,hq⟩ := tip rest.2.1.1 rest.2.1.2
    rw [← same] at hq
    obtain ⟨j,pairs⟩ := ((pa.append (same_pair hp hq)).append pb).2 i
    have path := paired (perm_append_comm.trans ap) bq pa.1 pb.1 k
    have l := u.length_eq
    simp only [length_cons] at l
    have fresh : Allowed j es t := by
      intro shifted dry
      refine ⟨by omega,fun ht => ?_⟩
      have d := (protect ht).perm u
      have dd : Dry [x,y] := fun r z => d r (mem_append_left t z)
      have eq := path.dry dd pairs
      exact (h (eq.trans shifted) dry).2 (protect ht)
    have next := ih rest.2.2 fresh (k+1) (by omega)
    apply (next.prepend (rs := [x,y]) (by simp) path pairs).reorder
    rw [← append_assoc]
    apply Perm.trans (perm_append_comm.append_right t)
    rw [append_assoc]
    exact u.append_left es

theorem reduce_many_odd (a : ∀ x ∈ es, Narrow x) (b : ∀ x ∈ os, OddRow x)
    (even : es.length%4 = 2) (odd : os.length%2 = 1) (many : 3 ≤ os.length)
    (h : Allowed i es os) (k : Nat) : Solved k i (es ++ os) := by
  exact reduce_pairs b (n := 3) (by decide) odd many
    (fun f len => reduce_even a f (n := 2) (by decide) even (by omega)
      (fun g w l => finish_five g w l len)) h k

theorem narrow_4t2 (a : ∀ x ∈ es, Narrow x) (b : ∀ x ∈ os, OddRow x)
    (even : es.length%4 = 2) (odd : os.length%2 = 1) (size : 5 ≤ es.length+os.length) :
    Solved 0 false (es ++ os) := by
  have h : Allowed false es os := fun e => by contradiction
  by_cases few : os.length = 1
  · exact reduce_even a b (n := 6) (by decide) even (by omega)
      (fun g f l => finish_seven g f l few) h 0
  · exact reduce_many_odd a b even odd (by omega) h 0

theorem of_solved (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (can : Solved 0 false (deep D)) : Result D := by
  let T : RootedH3Tree := { D.toRootedH3Tree with centerLeaves := 0 }
  have eq : profile T = deep D := by
    simp only [profile,T,hb,replicate_zero,map_nil,nil_append,deep]
    apply map_congr_left
    intro a m
    simp only [hp a m,replicate_zero,append_nil]
  apply TwoLane.restore (tree := T) (count := D.centerLeaves)
  · simp only [KCutClosure.addCenterLeaves,T,Nat.zero_add]
  · apply Solved.zero
    rw [eq]
    exact can

/-- No shallow branches or level-two leaves. Count deep branches after
removing direct center leaves. No upper bounds on any multiplicities. -/
theorem full_4t2 (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (hd : D.branchesA.length%2 = 1) (size : 5 ≤ D.branchesA.length)
    (he : (evenPart D).length%4 = 2) : Result D := by
  by_cases w : ∃ r ∈ evenPart D, Wide r
  · exact wide_4t2 D hb hp hd he w
  have a : ∀ r ∈ evenPart D, Narrow r := fun r m =>
    ⟨evenPart_good D r m,fun h => w ⟨r,m,h⟩⟩
  let os := (deep D).filter fun x => !(x.length%2 == 0)
  have p : (evenPart D ++ os).Perm (deep D) := filter_append_perm _ _
  have len := p.length_eq
  rw [length_append,show (deep D).length = D.branchesA.length from length_map BranchA.stars] at len
  have b : ∀ x ∈ os, OddRow x := by
    intro x m
    obtain ⟨hx,par⟩ := mem_filter.mp m
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at par
    exact ⟨(deep_good D x hx).1,by omega⟩
  exact of_solved D hb hp ((narrow_4t2 a b he (by omega) (by omega)).reorder p)

end GracefulDiam6.SD62.TwoLane.OddDegree

