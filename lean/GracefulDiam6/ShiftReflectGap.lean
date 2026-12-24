import GracefulDiam6.ShiftReflectExt

/-! One center leaf occupies the empty first B row. The rows that follow
    are real branches, so their indices in the partition are offset by one. -/

namespace GracefulDiam6.ShiftReflect
open IntervalCover KCutClosure

def oneGapTree (a b : List Nat) : RootedH3Tree :=
  addCenterLeaves (srEvenTailTree a b) 1

private theorem gapSum (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x) :
    ((xs.map (mkSRBranch 0)).map BranchA.numEdges).sum = xs.length + 2 * xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, ht]
    dsimp [mkSRBranch, BranchA.numEdges, BranchA.numL2, BranchA.numL3]
    rw [sr_repOnes_length, sr_repOnes_sum]
    omega

private theorem gapDiag (m w : Nat) (hw : w < m) :
    ∃ u, 1 ≤ u ∧ u ≤ m ∧ natDist (2*u) (2*(m-u)+1) = 2*w+1 := by
  by_cases hp : (m+w)%2 = 1
  · refine ⟨(m+w+1)/2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega
  · refine ⟨(m-w)/2, by omega, by omega, ?_⟩
    unfold natDist; split <;> omega

/-- Embedding with one unused odd root label at the bottom of the root interval. -/
theorem oneGap_graceful (a b : List Nat)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb : ∀ x ∈ b, 1 ≤ x) (hlen : b.length = a.length)
    (S : SRPart a (0 :: b) 0) :
    let T := oneGapTree a b
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  let T := oneGapTree a b
  let M := a.sum + (0 :: b).sum
  have hn : T.numEdges = 2*M + 2*b.length + 1 := by
    dsimp [T, oneGapTree, addCenterLeaves, srEvenTailTree, RootedH3Tree.numEdges, M]
    rw [List.map_append, List.sum_append, gapSum a ha, gapSum b hb, List.map_nil, List.sum_nil]
    omega
  have hl : T.branchesA.length = b.length + a.length := by
    simp [T, oneGapTree, addCenterLeaves, srEvenTailTree]
  let iA (p : Nat) (hp : p < a.length) : Fin T.branchesA.length := ⟨b.length+p, by omega⟩
  let iB (r : Nat) (hr : r < b.length) : Fin T.branchesA.length := ⟨r, by omega⟩
  let jA (p j : Nat) (hp : p < a.length) (hj : j < a[p]'hp) :
      Fin (T.branchesA[iA p hp]).stars.length :=
    ⟨j, by
      change j < ((b.map (mkSRBranch 0) ++ a.map (mkSRBranch 0))[b.length+p]'(by simp; omega)).stars.length
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.getElem_map, Nat.add_sub_cancel_left,
        mkSRBranch, sr_repOnes_length]
      omega⟩
  let jB (r j : Nat) (hr : r < b.length) (hj : j < b[r]'hr) :
      Fin (T.branchesA[iB r hr]).stars.length :=
    ⟨j, by
      change j < ((b.map (mkSRBranch 0) ++ a.map (mkSRBranch 0))[r]'(by simp; omega)).stars.length
      rw [List.getElem_append_left (by simpa using hr), List.getElem_map]
      dsimp [mkSRBranch]
      rw [sr_repOnes_length]
      omega⟩
  let k0 (i : Fin T.branchesA.length) (j : Fin T.branchesA[i].stars.length) :
      Fin T.branchesA[i].stars[j] := ⟨0, T.branchesA[i].stars_pos _ (List.getElem_mem j.isLt)⟩
  let f : H3Vertex T → Nat
    | .center => 0
    | .l1Leaf _ => 2*M+1
    | .aRoot i => if i.val < b.length then 2*(M+i.val+1)+1 else 2*(M+1+(i.val-b.length))
    | .aL2Star i j =>
      if i.val < b.length then 2*(M-S.uB (i.val+1) j.val)+1 else 2*S.uA (i.val-b.length) j.val
    | .aL3Leaf i j _ =>
      if i.val < b.length then 2*S.uB (i.val+1) j.val else 2*(M-S.uA (i.val-b.length) j.val)+1
    | _ => 0
  have top : ∀ x, 2*M < x → x ≤ T.numEdges → Hit f x ∧ Hit (weight f) x := by
    intro x hx hxn
    suffices ∃ v, f v = x ∧ v.parent = .center by
      obtain ⟨v, hv, hp⟩ := this
      exact ⟨⟨v, hv⟩, v, by rw [weight, hv, hp]; change natDist x 0 = x; unfold natDist; split <;> omega⟩
    by_cases h : x = 2*M+1
    · exact ⟨.l1Leaf ⟨0, Nat.zero_lt_succ 0⟩, h.symm, rfl⟩
    by_cases he : x%2 = 0
    · let p := x/2-M-1
      have hp : p < a.length := by dsimp [p]; omega
      refine ⟨.aRoot (iA p hp), ?_, rfl⟩
      dsimp [f, iA]; rw [ite_false_sr (by omega)]; dsimp [p]; omega
    · let r := (x-1)/2-M-1
      have hr : r < b.length := by dsimp [r]; omega
      refine ⟨.aRoot (iB r hr), ?_, rfl⟩
      dsimp [f, iB]; rw [ite_true_sr hr]; dsimp [r]; omega
  have pair : ∀ u, 1 ≤ u → u ≤ M →
      Hit f (2*u) ∧ Hit f (2*(M-u)+1) ∧ Hit (weight f) (natDist (2*u) (2*(M-u)+1)) := by
    intro u hu hu'
    rcases S.u_hit u hu hu' with ⟨p, hp, j, hj, eq⟩ | ⟨r, hr, j, hj, eq⟩
    · let w := H3Vertex.aL2Star (iA p hp) (jA p j hp hj)
      let z := H3Vertex.aL3Leaf (iA p hp) (jA p j hp hj) (k0 _ _)
      have hw : f w = 2*u := by simp [f, w, iA, jA, eq, show ¬ b.length+p < b.length by omega]
      have hz : f z = 2*(M-u)+1 := by simp [f, z, iA, jA, eq, show ¬ b.length+p < b.length by omega]
      refine ⟨⟨w, hw⟩, ⟨z, hz⟩, z, ?_⟩
      change natDist (f z) (f w) = _
      rw [hz, hw, natDist_symm]
    · cases r with
      | zero => simp at hj
      | succ r =>
        have h : r < b.length := by simpa using hr
        let w := H3Vertex.aL2Star (iB r h) (jB r j h hj)
        let z := H3Vertex.aL3Leaf (iB r h) (jB r j h hj) (k0 _ _)
        have hw : f w = 2*(M-u)+1 := by simp [f, w, iB, jB, h, eq]
        have hz : f z = 2*u := by simp [f, z, iB, jB, h, eq]
        refine ⟨⟨z, hz⟩, ⟨w, hw⟩, z, ?_⟩
        change natDist (f z) (f w) = _
        rw [hz, hw]
  have hf : ∀ x, x ≤ T.numEdges → Hit f x := by
    intro x hx
    by_cases hz : x = 0
    · exact ⟨.center, hz.symm⟩
    by_cases ht : 2*M < x
    · exact (top x ht hx).1
    by_cases he : x%2 = 0
    · have h := (pair (x/2) (by omega) (by omega)).1
      rwa [show 2*(x/2) = x by omega] at h
    · have h := (pair (M-x/2) (by omega) (by omega)).2.1
      rwa [show 2*(M-(M-x/2))+1 = x by omega] at h
  have hw : ∀ d, d ≤ T.numEdges → Hit (weight f) d := by
    intro d hd
    by_cases hz : d = 0
    · exact ⟨.center, by simp [weight, H3Vertex.parent, natDist_self, hz]⟩
    by_cases ht : 2*M < d
    · exact (top d ht hd).2
    by_cases he : d%2 = 0
    · rcases S.d_hit (d/2) (by omega) (by change d/2 ≤ M; omega) with
        ⟨p, hp, j, hj, eq⟩ | ⟨r, hr, j, hj, eq⟩
      · change M+1+0+p-S.uA p j = d/2 at eq
        refine ⟨.aL2Star (iA p hp) (jA p j hp hj), ?_⟩
        simp only [weight, H3Vertex.parent, f, iA, jA, ite_false_sr (show ¬ b.length+p < b.length by omega),
          Nat.add_sub_cancel_left]
        unfold natDist; split <;> omega
      · cases r with
        | zero => simp at hj
        | succ r =>
          have h : r < b.length := by simpa using hr
          have hu : S.uB (r+1) j ≤ M := (S.b_bound _ hr _ hj).2
          refine ⟨.aL2Star (iB r h) (jB r j h hj), ?_⟩
          simp only [weight, H3Vertex.parent, f, iB, jB, ite_true_sr h]
          unfold natDist; split <;> omega
    · obtain ⟨u, hu, hu', eq⟩ := gapDiag M (d/2) (by omega)
      have hit := (pair u hu hu').2.2
      rwa [eq, show 2*(d/2)+1 = d by omega] at hit
  exact ⟨mkGracefulFin f hf, isGraceful_of_hits hf hw, rfl⟩

/-- Consume the empty B row by pairing it with the first odd A row. -/
def oneGapPart (k l : Nat) (as bs : List Nat) (hlen : as.length = bs.length) :
    SRPart ((2*k+1) :: as.map (fun x => 2*x+1))
           (0 :: (bs.map (fun x => 2*x+1) ++ [2*l+1])) 0 :=
  macro_odd_even_d0 k 0
    ((iter_odd_odd_d1 as bs hlen (srPart_single_b (2*l+1) 1)).cast
      (List.append_nil _) rfl rfl)

/-- All positive odd arm sizes, any positive even number of arms, at least one center leaf. -/
theorem oneGap_all_odd (k l r : Nat) (as bs : List Nat) (hlen : as.length = bs.length) :
    let a := (2*k+1) :: as.map (fun x => 2*x+1)
    let b := bs.map (fun x => 2*x+1) ++ [2*l+1]
    let T := addCenterLeaves (oneGapTree a b) r
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  intro a b T
  have pos (xs : List Nat) : ∀ x ∈ xs.map (fun u => 2*u+1), 1 ≤ x := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    omega
  have ha : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · exact pos as x h
  have hb : ∀ x ∈ b, 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact pos bs x h
    · simp at h; omega
  obtain ⟨f, hf, hc⟩ := oneGap_graceful a b ha hb (by simp [a, b, hlen]) (oneGapPart k l as bs hlen)
  let E := extAtCenter (oneGapTree a b) r
  obtain ⟨g, hg, he, _⟩ := E.kCut_graceful hf (isKCut_top _ f) (Or.inl (by omega))
  refine ⟨g, hg, ?_⟩
  have h : E.embed .center = .center := rfl
  rw [← h, he .center, hc, shiftAt_lt (by omega)]

end GracefulDiam6.ShiftReflect
