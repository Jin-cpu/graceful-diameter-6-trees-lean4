import GracefulDiam6.Superdock62Hook
import GracefulDiam6.Superdock62TwoLane

namespace GracefulDiam6.SD62
open Ranks IntervalCover OpenCut List

namespace QuadCut
variable {tree : RootedH3Tree}

theorem close (frame : Frame) {gap : Nat} {lab : V tree → Nat}
    (center : lab .center = 0) (size : tree.numEdges = frame.edges+gap)
    (real : Realized frame gap lab) (fill : Filled lab frame.cut (frame.small+1) gap) : Zero tree := by
  have limit := frame.cut_le
  apply close_grid center _ _ fill
  · intro value bound outside
    rcases outside with low | high
    · have hit := (at_hits (real value (by omega))).1
      rwa [widen,ite_eq_left low] at hit
    · have hit := (at_hits (real (value-gap) (by omega))).1
      rwa [widen,ite_eq_right (by omega),Nat.sub_add_cancel (by omega)] at hit
  · intro value bound outside
    rcases outside with low | high
    · have := frame.first_ok
      have := frame.first_le
      simpa only [ite_eq_left (show value ≤ frame.small by omega)] using
        old_weights frame gap lab real value (by omega)
    · have hit := old_weights frame gap lab real (value-gap) (by omega)
      rwa [ite_eq_right (by omega),Nat.sub_add_cancel (by omega)] at hit

def demand (lab : V tree → Nat) (hosts : List (V tree)) (childrenOf : V tree → List (V tree)) :=
  hosts.flatMap fun host => replicate (childrenOf host).length (lab host)

private theorem demand_eq (lab : V tree → Nat) (hosts : List (V tree))
    (childrenOf : V tree → List (V tree)) (own : ∀ host, ∀ leaf ∈ childrenOf host, leaf.parent = host) :
    ((hosts.flatMap childrenOf).map fun leaf => lab leaf.parent) = demand lab hosts childrenOf := by
  change (hosts.flatMap childrenOf).map (lab ∘ H3Vertex.parent) = _
  rw [← map_map, parents own]
  simp [demand,pay,map_flatMap]

theorem realize (frame : Frame) (rs slots : List (V tree)) (lab : V tree → Nat)
    (center : tree.centerLeaves = 0) (pr : rs.Perm (roots tree)) (ps : slots.Perm (rs.flatMap active))
    (size : frame.edges = rs.length+slots.length) (low : frame.small+1 ≤ frame.cut)
    (high : frame.cut+frame.small ≤ frame.edges) (zero : lab .center = 0)
    (stage : ∀ final : V tree → Nat, final .center = 0 →
      (∀ vertex ∈ rs ++ slots, final vertex = lab vertex) →
      Realized frame (tree.numEdges-frame.edges) final)
    (walk : Reach tree.numEdges (frame.cut-(frame.small+1)) (frame.edges-(frame.cut+frame.small))
      (demand lab rs terminal ++ demand lab slots third)) : Zero tree := by
  let leaves := rs.flatMap terminal ++ slots.flatMap third
  have full : (rs ++ slots ++ leaves).Perm tree.nonRootVertices := by
    rw [← reassemble center]
    simpa only [leaves,append_assoc] using
      ((ps.append ((Perm.refl _).append (ps.flatMap_right third))).append_left rs).trans
        ((group rs).trans (pr.flatMap_right row))
  have nd := nodup_append.mp (full.symm.nodup tree.nonRootVertices_nodup)
  have total : tree.numEdges = frame.edges + leaves.length := by
    rw [size,← length_append,← length_append,full.length_eq,tree.nonRootVertices_length]
  have dead (root leaf : V tree) (mem : leaf ∈ terminal root) :=
    children_parent root leaf (mem_append.mpr (.inr mem))
  have live (star leaf : V tree) (mem : leaf ∈ third star) : leaf.parent = star := by
    cases star <;> simp [third] at mem
    obtain ⟨_,_,rfl⟩ := mem
    rfl
  have outside : ∀ leaf ∈ leaves, leaf.parent ∉ leaves := by
    intro leaf mem bad
    apply nd.2.2 _ _ _ bad rfl
    rcases mem_append.mp mem with hm | hm
    · obtain ⟨root,hr,hl⟩ := mem_flatMap.mp hm
      rw [dead root leaf hl]; exact mem_append.mpr (.inl hr)
    · obtain ⟨star,hs,hl⟩ := mem_flatMap.mp hm
      rw [live star leaf hl]; exact mem_append.mpr (.inr hs)
  rw [← demand_eq lab rs terminal dead,← demand_eq lab slots third live,← map_append] at walk
  obtain ⟨final,same,filled⟩ := Reach.fill nd.2.1 outside walk
    (a := frame.cut) (c := frame.small+1) (by omega) (by omega)
  have fixed : final .center = 0 := by
    rw [same _ (by
      intro mem
      exact (tree.mem_nonRootVertices_iff _).mp (full.mem_iff.mp (mem_append.mpr (.inr mem))) rfl),zero]
  have real := stage final fixed (fun vertex mem => same vertex (fun bad => nd.2.2 _ mem _ bad rfl))
  rw [show tree.numEdges-frame.edges = leaves.length by omega] at real
  exact close frame fixed total real filled

def obstruction (zeros odd₁ odd₂ even₁ even₂ : Nat) (direct : Nat := 2) : Diam6Tree where
  branchesA := [⟨0,[2*odd₁+1,2*odd₂+1],by simp,by simp⟩,
    ⟨0,[2*even₁+2,2*even₂+2],by simp,by simp⟩]
  starsB := [2*zeros+1]
  starsB_pos := by simp
  centerLeaves := direct
  m_ge_two := by simp

private def fork (rank : Nat) := if rank = 2 ∨ rank = 4 then 7 else if rank = 3 ∨ rank = 5 then 1 else 0

private def seven : Frame where
  edges := 7
  cut := 5
  small := 2
  parent := fork
  first := 2
  cut_pos := by decide
  cut_le := by decide
  first_le := by decide
  first_ok := .inl rfl
  dist := by
    intro value bound
    refine ⟨if value = 5 then 2 else if value = 2 then 3 else if value = 3 then 4
      else if value = 4 then 5 else value,?_,?_⟩
    · repeat' first | omega | split
    · unfold fork natDist
      repeat' first | omega | split

private theorem bend (total zeros odd₁ odd₂ even₁ even₂ : Nat) :
    Reach total 2 0 (replicate (2*zeros+1) (total-1) ++
      (replicate (2*odd₁+1) 3 ++ (replicate (2*odd₂+1) (total-2) ++
      (replicate (2*even₁+2) 2 ++ (replicate (2*even₂+2) 4 ++ []))))) := by
  have last : Reach total 4 1 (replicate (2*even₂+2) 4 ++ []) :=
    Reach.firstTwo .stop even₂ 0
  have turn := ((last.oddR (a := 2*zeros+1) (by omega)).d.low odd₁)
  rw [← singleton_append (x := 3),← append_assoc,← replicate_one (a := 3),replicate_append_replicate] at turn
  have path := (turn.oddR (a := 2*odd₂+1) (by omega)).firstTwo even₁ 0
  apply path.reorder
  apply perm_iff_count.mpr
  intro value
  simp only [count_append,replicate_zero,nil_append,Nat.mul_zero,Nat.reduceAdd]
  omega

private theorem forkZero (zeros odd₁ odd₂ even₁ even₂ : Nat) :
    Zero (obstruction zeros odd₁ odd₂ even₁ even₂ 0).toRootedH3Tree := by
  let base := (obstruction zeros odd₁ odd₂ even₁ even₂ 0).toRootedH3Tree
  let gap := base.numEdges-7
  have bound : 7 ≤ base.numEdges := by
    simp [base,obstruction,RootedH3Tree.numEdges,BranchA.numEdges,BranchA.numL2,BranchA.numL3]
    omega
  let shallow : V base := .bRoot ⟨0,by simp [base,obstruction]⟩
  let odds : V base := .aRoot ⟨0,by simp [base,obstruction]⟩
  let evens : V base := .aRoot ⟨1,by simp [base,obstruction]⟩
  let first : V base := .aL2Star ⟨0,by simp [base,obstruction]⟩ ⟨0,by simp [base,obstruction]⟩
  let second : V base := .aL2Star ⟨0,by simp [base,obstruction]⟩ ⟨1,by simp [base,obstruction]⟩
  let thirdSlot : V base := .aL2Star ⟨1,by simp [base,obstruction]⟩ ⟨0,by simp [base,obstruction]⟩
  let fourth : V base := .aL2Star ⟨1,by simp [base,obstruction]⟩ ⟨1,by simp [base,obstruction]⟩
  let lab : V base → Nat
    | .aRoot idx => if idx.val = 0 then 1 else 7+gap
    | .bRoot _ => 6+gap
    | .aL2Star idx pos => if idx.val = 0 then (if pos.val = 0 then 3 else 5+gap)
      else if pos.val = 0 then 2 else 4
    | _ => 0
  refine realize seven [shallow,odds,evens] [first,second,thirdSlot,fourth] lab rfl
    (.of_eq rfl) (.of_eq rfl) rfl (by decide) (by decide) rfl ?_ ?_
  · intro final zero same rank boundRank
    change rank ≤ 7 at boundRank
    have casesRank : rank = 0 ∨ rank = 1 ∨ rank = 2 ∨ rank = 3 ∨ rank = 4 ∨
        rank = 5 ∨ rank = 6 ∨ rank = 7 := by omega
    have root (vertex : V base) (member : vertex ∈ [shallow,odds,evens]) (parent : vertex.parent = .center) :
        At final 0 (lab vertex) := ⟨vertex,same _ (mem_append.mpr (.inl member)),by rw [parent,zero]⟩
    have edge (star : V base) (member : star ∈ [first,second,thirdSlot,fourth])
        (parent : star.parent ∈ [shallow,odds,evens]) : At final (lab star.parent) (lab star) :=
      ⟨star,same _ (mem_append.mpr (.inr member)),same _ (mem_append.mpr (.inl parent))⟩
    rcases casesRank with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨.center,zero,zero⟩
    · exact root odds (by simp) rfl
    · exact edge thirdSlot (by simp) (by change evens ∈ _; simp)
    · exact edge first (by simp) (by change odds ∈ _; simp)
    · exact edge fourth (by simp) (by change evens ∈ _; simp)
    · exact edge second (by simp) (by change odds ∈ _; simp)
    · exact root shallow (by simp) rfl
    · exact root evens (by simp) rfl
  · have path := bend base.numEdges zeros odd₁ odd₂ even₁ even₂
    rw [show base.numEdges-1 = 6+gap by unfold gap; omega,
      show base.numEdges-2 = 5+gap by unfold gap; omega] at path
    simp only [demand,flatMap_cons,flatMap_nil,shallow,odds,evens,first,second,thirdSlot,fourth,
      terminal,third,length_map,length_finRange,lab,base,obstruction,nil_append,append_assoc]
    exact path

end QuadCut

theorem quadCut_r4_zero_family (zeros odd1 odd2 even1 even2 : Nat) :
    Zero (QuadCut.obstruction zeros odd1 odd2 even1 even2 0).toRootedH3Tree :=
  QuadCut.forkZero zeros odd1 odd2 even1 even2

theorem quadCut_r2_obstruction_family (zeros odd₁ odd₂ even₁ even₂ : Nat) :
    Hyp (QuadCut.obstruction zeros odd₁ odd₂ even₁ even₂) ∧
    Result (QuadCut.obstruction zeros odd₁ odd₂ even₁ even₂) := by
  refine ⟨by simp [Hyp,degree,evenRows,QuadCut.obstruction,BranchA.numL2],
    Diam6Tree.hasDiameter6 _,?_⟩
  exact add_leaves _ 2 (QuadCut.forkZero zeros odd₁ odd₂ even₁ even₂)

end GracefulDiam6.SD62
