import GracefulDiam6.Superdock62OddOdd

/-! A common parity for all positive star sizes.
    Rows of length one, shallow rows and repeated entries are all allowed. -/
namespace GracefulDiam6.SD62.Ranks

private theorem charges_append (n k : Nat) (us vs : List Nat) :
    charges n k (us ++ vs) = charges n k us ++ charges n (k+us.length) vs := by
  induction us generalizing k with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append, charges, charges, ih, List.append_assoc, List.length_cons,
      show k+1+us.length = k+(us.length+1) by omega]

variable {T : RootedH3Tree}
abbrev V (T : RootedH3Tree) := H3Vertex T

def roots (T : RootedH3Tree) : List (V T) :=
  (List.finRange T.starsB.length).map H3Vertex.bRoot ++
    (List.finRange T.branchesA.length).map H3Vertex.aRoot

def active : V T → List (V T)
  | .aRoot i => (List.finRange T.branchesA[i].stars.length).map (H3Vertex.aL2Star i)
  | _ => []

def terminal : V T → List (V T)
  | .aRoot i => (List.finRange T.branchesA[i].p).map (H3Vertex.aL2Leaf i)
  | .bRoot j => (List.finRange T.starsB[j]).map (H3Vertex.bLeaf j)
  | _ => []

def third : V T → List (V T)
  | .aL2Star i j => (List.finRange T.branchesA[i].stars[j]).map (H3Vertex.aL3Leaf i j)
  | _ => []

def row (x : V T) := [x] ++ (terminal x ++ (active x ++ (active x).flatMap third))

theorem roots_parent (x : V T) (hx : x ∈ roots T) : x.parent = .center := by
  rcases List.mem_append.mp hx with h | h <;>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h <;> rfl

theorem reassemble (hc : T.centerLeaves = 0) :
    (roots T).flatMap row = T.nonRootVertices := by
  have none : (List.finRange T.centerLeaves).map (@H3Vertex.l1Leaf T) = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [hc]
  simp only [roots, List.flatMap_append, List.flatMap_map, row, terminal, active, third,
    RootedH3Tree.nonRootVertices, RootedH3Tree.allVertices, none, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
  rfl

theorem group (xs : List (V T)) :
    (xs ++ (xs.flatMap active ++ (xs.flatMap terminal ++
      (xs.flatMap active).flatMap third))).Perm (xs.flatMap row) := by
  have a := distribute (fun x => [x]) (fun x : V T =>
    terminal x ++ (active x ++ (active x).flatMap third)) xs
  have b := distribute terminal (fun x : V T => active x ++ (active x).flatMap third) xs
  have c := distribute active (fun x : V T => (active x).flatMap third) xs
  have e : (xs.flatMap (fun x => [x])) = xs := by induction xs <;> simp_all
  rw [e] at a
  rw [List.flatMap_assoc]
  exact ((List.perm_append_comm_assoc _ _ _).trans
    ((c.append_left _).trans b) |>.append_left xs).trans a

theorem parents {f : V T → List (V T)} (h : ∀ v, ∀ y ∈ f v, y.parent = v)
    (xs : List (V T)) :
    (xs.flatMap f).map H3Vertex.parent = pay xs (fun x => (f x).length) := by
  have e : (fun x => (f x).map H3Vertex.parent) =
      (fun x => List.replicate (f x).length x) :=
    funext fun x => List.map_eq_replicate_iff.mpr (h x)
  rw [List.map_flatMap, e]
  rfl

private theorem live_parent (x : V T) (y : V T) (hy : y ∈ active x) : y.parent = x := by
  cases x <;> simp [active] at hy
  obtain ⟨i, _, rfl⟩ := hy
  rfl

private theorem dead_parent (x : V T) (y : V T) (hy : y ∈ terminal x) : y.parent = x := by
  cases x <;> simp [terminal] at hy <;>
    obtain ⟨i, _, rfl⟩ := hy <;> rfl

private theorem third_parent (x : V T) (y : V T) (hy : y ∈ third x) : y.parent = x := by
  cases x <;> simp [third] at hy
  obtain ⟨i, _, rfl⟩ := hy
  rfl

theorem Run.parity {α : Type} {r : α → Nat} {i j : Nat} {xs : List α}
    (h : Run r i j xs) : (i + xs.length) % 2 = j % 2 := by
  induction h with
  | nil => simp
  | forward _ _ ih => rw [List.length_cons]; omega
  | back _ _ ih => rw [List.length_cons]; omega
  | corner _ _ _ ih => rw [List.length_cons, List.length_cons]; omega

theorem realize {bit : Nat} (hc : T.centerLeaves = 0)
    (hd : (roots T).length % 2 = 1)
    (plan : Plan (roots T) (fun x => (active x).length) (fun x => (terminal x).length))
    (leaf : ∀ x ∈ (roots T).flatMap active, 0 < (third x).length ∧ (third x).length % 2 = bit) :
    Zero T := by
  obtain ⟨early, late, a, z, pr, pa, pz, walk, ending⟩ := plan
  let rs := early ++ late
  rw [← parents live_parent rs] at pa
  rw [← parents dead_parent early] at pz
  obtain ⟨stars, ps, ms⟩ := route pa
  obtain ⟨ends, pe, me⟩ := route pz
  let rest := stars ++ ends
  let leaves := late.flatMap terminal ++ stars.flatMap third
  have full : (rs ++ rest ++ leaves).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    apply List.Perm.trans _ ((group rs).trans (pr.flatMap_right row))
    have endPerm : (ends ++ late.flatMap terminal).Perm (rs.flatMap terminal) := by
      unfold rs
      rw [List.flatMap_append]
      exact pe.append_right _
    have h := ((ps.append (endPerm.append (ps.flatMap_right third))).append_left rs)
    simpa only [rest, leaves, List.append_assoc] using h
  have nd := List.nodup_append.mp (full.symm.nodup T.nonRootVertices_nodup)
  have size : T.numEdges = rs.length + (rest.length + leaves.length) := by
    simpa only [T.nonRootVertices_length, List.length_append, Nat.add_assoc] using full.length_eq.symm
  have d : rs.length % 2 = 1 := pr.length_eq ▸ hd
  have run : ∀ r, Span r 0 (rs ++ rest) → Run r 0 early.length (rest.map H3Vertex.parent) := by
    intro r s
    unfold rest
    rw [List.map_append, ms, me]
    exact walk r (span_append.mp s).1
  refine sound nd.1 size (fun x hx => roots_parent x (pr.mem_iff.mp hx)) d run ?_
  intro r s
  let k := rs.length / 2
  let n := T.numEdges
  have rk : rs.length = 2*k+1 := by unfold k; omega
  have parity := (run r s).parity
  rw [Nat.zero_add, List.length_map] at parity
  have hs : Span r (2*k+1) stars := by
    rw [← rk]
    simpa using (span_append.mp (span_append.mp s).2).1
  let w := fun x : V T => (third x).length
  have load : ∀ v ∈ stars.map w, 0 < v ∧ v % 2 = bit := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact leaf x ((ps.trans (pr.flatMap_right active)).mem_iff.mp hx)
  have bill : Reach n (k+1) k (charges n (2*k+1) (stars.map w)) := by
    by_cases b : bit = 1
    · exact odd_charges n k _ (fun v hv => (load v hv).2.trans b)
    · exact even_charges n k _ (by intro v hv; have := load v hv; omega)
  have init : Chain n rs.length (stars.map w) := by
    unfold Chain
    rw [rk, show (2*k+1+1)/2 = k+1 by omega, show (2*k+1)/2 = k by omega]
    exact bill
  have billAll := ending n _ init
  unfold Chain at billAll
  let f := fun x : V T => if x = .center then 0 else label n (r x)
  have known : ∀ x ∈ rs ++ rest, f x = label n (r x) := by
    intro x hx
    have h := full.mem_iff.mp (List.mem_append.mpr (.inl hx))
    exact ite_eq_right ((T.mem_nonRootVertices_iff x).mp h)
  have parentLast : ∀ x ∈ leaves, x.parent ∈ rs ++ rest := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨v, hv, hvx⟩ := List.mem_flatMap.mp h
      rw [dead_parent v x hvx]
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hv)))
    · obtain ⟨v, hv, hvx⟩ := List.mem_flatMap.mp h
      rw [third_parent v x hvx]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hv)))
  have ext : ∀ x ∈ leaves, x.parent ∉ leaves :=
    fun x hx he => nd.2.2 _ (parentLast x hx) _ he rfl
  let q := fun x : V T => (terminal x).length
  have sl : Span r early.length late := by simpa using (span_append.mp (span_append.mp s).1).2
  have eq : (leaves.map fun v => f v.parent) =
      charges n early.length (late.map q ++ stars.map w) := by
    calc
      _ = (leaves.map H3Vertex.parent).map (label n ∘ r) := by
        rw [List.map_map]
        exact List.map_congr_left (fun x hx => known _ (parentLast x hx))
      _ = _ := by
        unfold leaves
        rw [List.map_append, parents dead_parent, parents third_parent, List.map_append,
          charges_eq sl n q, charges_eq hs n w, charges_append, List.length_map,
          ← List.length_append, ← rk]
  change Reach n _ _ (charges n early.length (late.map q ++ stars.map w)) at billAll
  rw [← eq] at billAll
  have bound : early.length ≤ rs.length := by simp [rs]
  obtain ⟨g, eg, filled⟩ := Reach.fill nd.2.1 ext billAll
    (a := (rs.length+rest.length)/2+1) (c := (rs.length+rest.length-early.length)/2+1)
    (by omega) (by unfold n; omega)
  have same : ∀ x ∈ rs ++ rest, g x = label n (r x) := by
    intro x hx
    exact (eg x (fun he => nd.2.2 _ hx _ he rfl)).trans (known x hx)
  have center : H3Vertex.center ∉ leaves := by
    intro hc'
    have h := full.mem_iff.mp (List.mem_append.mpr (.inr hc'))
    exact (T.mem_nonRootVertices_iff _).mp h rfl
  refine ⟨g, by rw [eg _ center]; simp [f], fun x hx => same x (List.mem_append.mpr (.inl hx)),
    ?_, filled⟩
  intro v hv
  refine ⟨same v (List.mem_append.mpr (.inr hv)), same v.parent ?_⟩
  apply List.mem_append.mpr
  left
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (ps.mem_iff.mp h)
    rwa [live_parent x v hp]
  · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (pe.mem_iff.mp h)
    rw [dead_parent x v hp]
    exact List.mem_append.mpr (.inl hx)

end GracefulDiam6.SD62.Ranks

namespace GracefulDiam6.SD62
open Ranks

def UniformStars (T : RootedH3Tree) (bit : Nat) : Prop :=
  ∀ b ∈ T.branchesA, ∀ v ∈ b.stars, v % 2 = bit

private theorem uniform_load {T : RootedH3Tree} {bit : Nat} (hp : UniformStars T bit) :
    ∀ x ∈ (roots T).flatMap active, 0 < (third x).length ∧ (third x).length % 2 = bit := by
  intro x hx
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hx
  cases y <;> simp [active] at h
  rename_i i
  obtain ⟨j, _, rfl⟩ := h
  simp only [third, List.length_map, List.length_finRange]
  exact ⟨T.branchesA[i].stars_pos _ (List.getElem_mem _),
    hp T.branchesA[i] (List.getElem_mem _) T.branchesA[i].stars[j] (List.getElem_mem _)⟩

/-- The number of direct leaves is arbitrary. All nonempty rows have odd length. -/
theorem uniform_zero (T : RootedH3Tree) {bit : Nat}
    (hd : (T.branchesA.length + T.starsB.length) % 2 = 1)
    (ha : ∀ b ∈ T.branchesA, b.numL2 % 2 = 1)
    (hb : ∀ z ∈ T.starsB, z % 2 = 1)
    (hp : UniformStars T bit) : Zero T := by
  let S := {T with centerLeaves := 0}
  suffices h : Zero S by
    have e : KCutClosure.addCenterLeaves S T.centerLeaves = T := by
      simp [S, KCutClosure.addCenterLeaves]
    exact e ▸ add_leaves S T.centerLeaves h
  apply realize (bit := bit) rfl
  · simpa [roots, S, Nat.add_comm] using hd
  · apply plan_odd
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      simpa [active, terminal] using hb S.starsB[j] (List.getElem_mem _)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      simpa [active, terminal, BranchA.numL2, Nat.add_comm] using
        ha S.branchesA[i] (List.getElem_mem _)
  · exact uniform_load (T := S) hp

theorem four_uniform (T : Diam6Tree) {bit : Nat} (h : Hyp T) (hc : T.centerLeaves = 4)
    (hp : UniformStars T.toRootedH3Tree bit) : Result T := by
  obtain ⟨hd, he⟩ := h
  unfold degree at hd
  unfold evenRows at he
  refine ⟨T.hasDiameter6, uniform_zero _ (by omega) ?_ ?_ hp⟩
  · intro b hb
    apply Classical.byContradiction
    intro bad
    have hm : b ∈ T.branchesA.filter (fun v => v.numL2 % 2 == 0) :=
      List.mem_filter.mpr ⟨hb, by simp; omega⟩
    have := List.length_pos_of_mem hm
    omega
  · intro z hz
    apply Classical.byContradiction
    intro bad
    have hm : z ∈ T.starsB.filter (fun v => v % 2 == 0) :=
      List.mem_filter.mpr ⟨hz, by simp; omega⟩
    have := List.length_pos_of_mem hm
    omega

private theorem count_indices {α : Type} (xs : List α) (p : α → Bool) :
    ((List.finRange xs.length).filter fun i => p xs[i]).length = (xs.filter p).length := by
  have e : (List.finRange xs.length).map (fun i => xs[i]) = xs := by
    apply List.ext_getElem <;> simp
  have g := congrArg (fun ys => (ys.filter p).length) e
  simpa only [List.filter_map, List.length_map, Function.comp_def] using g

theorem core_count (T : RootedH3Tree) :
    ((roots T).filter fun x => ((active x).length + (terminal x).length) % 2 == 0).length +
      T.centerLeaves = evenRows T := by
  simp only [roots, List.filter_append, List.filter_map, Function.comp_def,
    active, terminal, List.length_append, List.length_map, List.length_finRange,
    List.length_nil, Nat.zero_add]
  have ha := count_indices T.branchesA (fun b => (b.stars.length + b.p) % 2 == 0)
  have hb := count_indices T.starsB (fun z => z % 2 == 0)
  rw [ha, hb]
  simp [evenRows, BranchA.numL2, Nat.add_comm]

/-- On the four nonempty even rows both counts are even. Either all four
    active counts are positive, or all four terminal counts are positive. -/
theorem four_nonempty_uniform (T : Diam6Tree) {bit : Nat} (h : Hyp T)
    (hc : T.centerLeaves = 0)
    (hz : ∀ b ∈ T.branchesA, b.numL2 % 2 = 0 → b.p % 2 = 0)
    (mode : (∀ z ∈ T.starsB, z % 2 = 1) ∨
      (∀ b ∈ T.branchesA, b.numL2 % 2 = 0 → 0 < b.p))
    (hp : UniformStars T.toRootedH3Tree bit) : Result T := by
  obtain ⟨hd, he⟩ := h
  refine ⟨T.hasDiameter6, realize hc ?_ ?_ (uniform_load hp)⟩
  · simpa [degree, roots, hc, Nat.add_comm] using hd
  · let xs := roots T.toRootedH3Tree
    let a := fun x : V T.toRootedH3Tree => (active x).length
    let z := fun x : V T.toRootedH3Tree => (terminal x).length
    let p := fun x => (a x + z x) % 2 == 0
    let core := xs.filter p
    let ordinary := xs.filter fun x => !p x
    have split : (ordinary ++ core).Perm xs :=
      List.perm_append_comm.trans (List.filter_append_perm p xs)
    have len : core.length = 4 := by
      simpa [hc, he, core, xs, p, a, z] using core_count T.toRootedH3Tree
    have odd : ∀ x ∈ ordinary, (a x + z x) % 2 = 1 := by
      intro x hx
      have e := (List.mem_filter.mp hx).2
      simp [p] at e
      omega
    have spec : ∀ x ∈ core, a x % 2 = 0 ∧ z x % 2 = 0 ∧
        ((∀ v ∈ T.starsB, v % 2 = 1) → 0 < a x) ∧
        ((∀ b ∈ T.branchesA, b.numL2 % 2 = 0 → 0 < b.p) → 0 < z x) := by
      intro x hx
      obtain ⟨hm, e⟩ := List.mem_filter.mp hx
      simp [p] at e
      rcases List.mem_append.mp hm with g | g
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp g
        have hpos := T.starsB_pos T.starsB[j.val] (List.getElem_mem _)
        simp [a, z, active, terminal] at e ⊢
        exact ⟨e, ⟨_, List.getElem_mem _, e⟩, fun _ => hpos⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp g
        simp only [a, z, active, terminal, List.length_map, List.length_finRange] at e ⊢
        have ev : T.branchesA[i.val].numL2 % 2 = 0 := by
          unfold BranchA.numL2
          rw [Nat.add_comm]
          exact e
        have par : T.branchesA[i].p % 2 = 0 := hz _ (List.getElem_mem _) ev
        have pos := List.length_pos_iff.mpr T.branchesA[i.val].stars_ne
        exact ⟨by omega, par, fun _ => pos, fun h => h _ (List.getElem_mem _) ev⟩
    rcases mode with activeCase | terminalCase
    · apply plan_four_active split odd len
      intro x hx
      obtain ⟨pa, pz, hpos, _⟩ := spec x hx
      exact ⟨hpos activeCase, pa, pz⟩
    · apply plan_four split odd len
      intro x hx
      obtain ⟨pa, pz, _, hpos⟩ := spec x hx
      exact ⟨pa, hpos terminalCase, pz⟩

/-- Four nonempty even rows with odd counts on each side. At least one
    has four or more children. There is no restriction on the odd rows
    except the common parity of all positive star sizes. -/
theorem four_odd_odd (T : Diam6Tree) {bit : Nat} (h : Hyp T)
    (hc : T.centerLeaves = 0) (hb : ∀ v ∈ T.starsB, v % 2 = 1)
    (hz : ∀ b ∈ T.branchesA, b.numL2 % 2 = 0 → b.p % 2 = 1)
    (large : ∃ b ∈ T.branchesA, b.numL2 % 2 = 0 ∧ 4 ≤ b.numL2)
    (hp : UniformStars T.toRootedH3Tree bit) : Result T := by
  obtain ⟨hd, he⟩ := h
  refine ⟨T.hasDiameter6, realize hc ?_ ?_ (uniform_load hp)⟩
  · simpa [degree, roots, hc, Nat.add_comm] using hd
  · let xs := roots T.toRootedH3Tree
    let a := fun x : V T.toRootedH3Tree => (active x).length
    let z := fun x : V T.toRootedH3Tree => (terminal x).length
    let p := fun x => (a x + z x) % 2 == 0
    let core := xs.filter p
    let ordinary := xs.filter fun x => !p x
    have split : (ordinary ++ core).Perm xs :=
      List.perm_append_comm.trans (List.filter_append_perm p xs)
    have len : core.length = 4 := by
      simpa [hc, he, core, xs, p, a, z] using core_count T.toRootedH3Tree
    have odd : ∀ x ∈ ordinary, (a x + z x) % 2 = 1 := by
      intro x hx
      have e := (List.mem_filter.mp hx).2
      simp [p] at e
      omega
    apply plan_odd_odd split odd len
    · intro x hx
      obtain ⟨hm, e⟩ := List.mem_filter.mp hx
      simp [p] at e
      rcases List.mem_append.mp hm with g | g
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp g
        have hodd := hb T.starsB[j.val] (List.getElem_mem _)
        simp [a, z, active, terminal] at e
        omega
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp g
        simp only [a, z, active, terminal, List.length_map, List.length_finRange] at e ⊢
        have ev : T.branchesA[i.val].numL2 % 2 = 0 := by
          unfold BranchA.numL2
          rw [Nat.add_comm]
          exact e
        have par : T.branchesA[i].p % 2 = 1 := hz _ (List.getElem_mem _) ev
        omega
    · obtain ⟨b, hm, ev, hl⟩ := large
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      let j : Fin T.branchesA.length := ⟨i, hi⟩
      have par := hz _ hm ev
      unfold BranchA.numL2 at ev hl
      refine ⟨.aRoot j, List.mem_filter.mpr ⟨List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨j, by simp, rfl⟩)), ?_⟩, ?_⟩
      · simp [p, a, z, active, terminal, j, Nat.add_comm, ev] <;> omega
      · simp [a, z, active, terminal, j]
        omega

end GracefulDiam6.SD62
