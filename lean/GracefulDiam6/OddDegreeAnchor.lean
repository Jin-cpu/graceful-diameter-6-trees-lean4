import GracefulDiam6.OddDegreeOutline
import GracefulDiam6.AttainableCalculus

/-! Pin an actual first root at the maximum. The first row is not lost
under a permutation of rows with equal values. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
open Ranks EndpointLift

def Grace (T : RootedH3Tree) := HasGracefulLabeling T.numEdges T.toGraph

def Leading (rows : Rows) : Prop :=
  ∃ n b, ∃ s : Stock, rows.length = 2*n+1 ∧
    s.Perm (inventory 0 rows) ∧
    Span b 0 0 (corner n b) (corner n (!b)) (s.map Prod.fst) ∧
    Works false (s.map Prod.snd)

/-- A certificate for deleting one star and later lifting at rank zero. -/
def Raises (rows : Rows) : Prop :=
  ∃ a r rs s, (a::rs).Perm rows ∧ (s::r).Perm a ∧ r ≠ [] ∧ Leading (r::rs)

variable {rows us rs : Rows} {r : List Nat} {T U : RootedH3Tree}

theorem Raises.perm (h : Raises rows) (p : rows.Perm us) : Raises us := by
  obtain ⟨a,r,rs,s,q,g⟩ := h
  exact ⟨a,r,rs,s,q.trans p,g⟩

theorem Leading.place {vs : List (V T)} (h : Leading rows)
    (p : vs.Perm (allRoots T)) (eq : vs.map values = rows) : Placed vs := by
  obtain ⟨n,b,s,len,ps,geo,pay⟩ := h
  apply realizeRanks (vertical := b) (out := sides b 0 (s.map Prod.fst)) p eq (by omega)
  · simpa only [show rows.length/2 = n by omega,Nat.zero_add] using geo 0
  refine ⟨column b s,column (!b) s,?_,?_,(column_perm b s).trans ps,?_⟩
  · simp [sides,column_map,map_map,Function.comp_def,locate]
  · simp [sides,column_map,map_map,Function.comp_def,locate]
  apply Read.discharge _ pay
  have order := column_deal (s.map Prod.snd)
  rw [column_map,column_map] at order
  cases b <;> exact order

def bare (bs : List BranchA) : RootedH3Tree where
  branchesA := bs
  starsB := []
  starsB_pos := by simp
  centerLeaves := 0

private theorem witness {α : Type} {xs ys : List α} (p : xs.Perm ys) :
    Nonempty (LPerm xs ys) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | cons x _ ih => exact ih.elim fun q => ⟨.cons x q⟩
  | swap x y t => exact ⟨.swap x y t⟩
  | trans _ _ a b => exact a.elim fun g => b.elim fun q => ⟨.trans g q⟩

theorem Grace.reorder {bs cs : List BranchA} (h : Grace (bare cs)) (p : bs.Perm cs) :
    Grace (bare bs) := by
  obtain ⟨u⟩ := witness p
  obtain ⟨e,he⟩ := u.toEquiv
  obtain ⟨iso,_⟩ := RootedH3Tree.isoOfReindexA (bare bs) (bare cs) e he rfl rfl
  have hn : (bare bs).numEdges = (bare cs).numEdges := by
    simp only [bare,RootedH3Tree.numEdges,(p.map BranchA.numEdges).sum_nat]
  unfold Grace
  rw [hn]
  exact iso.preserves_hasGraceful h

theorem Grace.first {a b : BranchA} {bs : List BranchA}
    (h : Grace (bare (b::bs))) (hp : a.p = b.p) (p : a.stars.Perm b.stars) :
    Grace (bare (a::bs)) := by
  have same (i : Fin (a::bs).length) :
      (b::bs)[i.val].p = (a::bs)[i].p ∧ (a::bs)[i].stars.Perm (b::bs)[i.val].stars := by
    obtain ⟨i,hi⟩ := i
    cases i
    · exact ⟨hp.symm,p⟩
    · exact ⟨rfl,.refl _⟩
  have perms (i : Fin (a::bs).length) : Nonempty (LPerm (a::bs)[i].stars (b::bs)[i.val].stars) :=
    witness (same i).2
  let maps := fun i => (Classical.choice (perms i)).toEquiv
  obtain ⟨iso,_⟩ := RootedH3Tree.isoOfReindexBranchStars (bare (a::bs)) (bare (b::bs))
    rfl (fun i => (same i).1) (fun i => (maps i).1) (fun i => (maps i).2) rfl rfl
  have hn : (bare (a::bs)).numEdges = (bare (b::bs)).numEdges := by
    simp only [bare,RootedH3Tree.numEdges,map_cons,sum_cons,BranchA.numEdges,
      BranchA.numL2,BranchA.numL3,hp,p.length_eq,p.sum_nat]
  unfold Grace
  rw [hn]
  exact iso.preserves_hasGraceful h

theorem Leading.lift {b : BranchA} {bs : List BranchA}
    (h : Leading (b.stars :: bs.map BranchA.stars)) (hb : b.p = 0)
    (hp : ∀ a ∈ bs, a.p = 0) (p s : Nat) : Grace (bare (enlarge b p s :: bs)) := by
  let R := small b (bare bs)
  have pr : profile R = b.stars :: bs.map BranchA.stars := by
    simp only [profile,R,prepend,bare,replicate_zero,map_nil,nil_append,map_cons,hb,append_nil]
    congr 1
    apply map_congr_left
    intro a m
    rw [hp a m,replicate_zero,append_nil]
  have leading := h.place (.refl (allRoots R)) ((profile_eq R).trans pr)
  obtain ⟨f,hf,_,assigned⟩ := leading
  apply attach_star_at_max b (bare bs) p s f hf
  have head : ∃ xs, allRoots R = hub b (bare bs) :: xs := by
    simp only [allRoots,R,roots,hub,small,prepend,bare,length_cons,finRange_succ,finRange_zero,
      map_nil,map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨xs,hx⟩ := head
  rw [assigned _ (by rw [hx]; simp),hx]
  simp [Ranks.label,R]

theorem Raises.graceful {bs : List BranchA} (h : Raises (bs.map BranchA.stars))
    (hp : ∀ b ∈ bs, b.p = 0) : Grace (bare bs) := by
  obtain ⟨x,r,rs,s,p,q,nz,w⟩ := h
  obtain ⟨l,d,v⟩ := route p
  cases l with
  | nil => contradiction
  | cons a cs =>
    obtain ⟨rfl,rfl⟩ := cons.inj v
    have good : ∀ t ∈ s::r, 0 < t := fun t m => a.stars_pos t (q.mem_iff.mp m)
    cases s with
    | zero => exact False.elim (Nat.lt_irrefl _ (good _ (mem_cons_self ..)))
    | succ s =>
      let b : BranchA := ⟨0,r,nz,fun t m => good t (mem_cons_of_mem _ m)⟩
      apply Grace.reorder _ d.symm
      apply Grace.first (b := enlarge b 0 s) _ (hp a (d.mem_iff.mp (mem_cons_self ..))) q.symm
      exact Leading.lift (b := b) (bs := cs) w rfl
        (fun c m => hp c (d.mem_iff.mp (mem_cons_of_mem _ m))) 0 s

theorem Raises.tree (D : Diam6Tree) (hb : D.starsB = []) (hc : D.centerLeaves = 0)
    (hp : ∀ b ∈ D.branchesA, b.p = 0) (h : Raises (D.branchesA.map BranchA.stars)) :
    HasDiameter6 D.toRootedH3Tree.toGraph ∧ Grace D.toRootedH3Tree := by
  refine ⟨D.hasDiameter6,?_⟩
  have eq : D.toRootedH3Tree = bare D.branchesA := by
    cases D with
    | mk T _ =>
      cases T
      simp_all only [bare]
  rw [eq]
  exact h.graceful hp

end GracefulDiam6.SD62.TwoLane.OddDegree

