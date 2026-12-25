import GracefulDiam6.SD62Gap
import GracefulDiam6.SD62Arch
import GracefulDiam6.SD62DuoEO
import GracefulDiam6.SD62RelayEO

/-! Concrete table-free `HasZero` lifting theorems powered by `SD62Gap.Gap.share`.
    Any `Forest` skeleton with `c > 0` and a single star at `x` holding `2*d` reserve
    leaves absorbs arbitrary even numbers of level-2 leaves (and replaces empty center
    leaves with arbitrary even shallow branches `starsB`) across every root within
    distance `d` of `n - y`, without altering a single fixed edge or Stage-2 walk step. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover Slide

namespace GapLift

variable {T : RootedH3Tree} {p : Block} {x y c d : Nat} {ps qs : List Nat}

/-- Package any valid `Forest` layout directly as a `Gap`. -/
theorem ofForest (h : Forest (profile T) p)
    (size : p.size + 1 = x + y + 2 * c)
    (labels : ∀ j, 0 < j → j ≤ T.numEdges →
      j < c + x ∨ T.numEdges < j + y + c → Marked p j)
    (weights : ∀ d, 0 < d → d ≤ T.numEdges →
      d < c ∨ T.numEdges < d + x + y + c → Weighed p d) :
    Gap T x y c p.due :=
  ⟨p, h.build, .refl _, size, labels, weights⟩

private theorem lookup {s : List (V T × Nat)} (nd : (s.map Prod.fst).Nodup) :
    ∃ f : V T → Nat, Agrees f s ∧ ∀ v ∉ s.map Prod.fst, f v = 0 := by
  induction s with
  | nil => exact ⟨fun _ => 0, by simp [Agrees], by simp⟩
  | cons z s ih =>
    rw [map_cons, nodup_cons] at nd
    obtain ⟨f, ok, no⟩ := ih nd.2
    refine ⟨fun u => if u = z.1 then z.2 else f u, ?_, ?_⟩
    · intro y hy
      rcases mem_cons.mp hy with rfl | m
      · simp
      · have ne : y.1 ≠ z.1 := fun e => nd.1 (e ▸ mem_map_of_mem (f := Prod.fst) m)
        simp only [ite_eq_right ne, ok y m]
    · intro v h
      simp only [map_cons, mem_cons, not_or] at h
      simp only [ite_eq_right h.1, no v h.2]

/-- Automatically discharge the `room` arithmetic bound of `Gap.share` / `Gap.mirror`
    from the underlying `Built` vertex bijection. -/
theorem Gap.room_of_due (h : Gap T x y c ps) :
    x + y + 2 * c + ps.length = T.numEdges + 1 := by
  obtain ⟨p, b, perm, size, _, _⟩ := h
  obtain ⟨s, t, m, l, _, w⟩ := b
  have len := m.length_eq
  rw [length_append, length_map, l, T.nonRootVertices_length] at len
  have nd := nodup_append.mp (m.symm.nodup T.nonRootVertices_nodup)
  have out : (.center : V T) ∉ s.map Prod.fst ++ t :=
    fun a => (T.mem_nonRootVertices_iff _).mp (m.mem_iff.mp a) rfl
  simp only [mem_append, not_or] at out
  obtain ⟨f, ok, no⟩ := lookup nd.1
  have hc : f .center = 0 := no _ out.1
  have hdue : t.length = ps.length := by
    have hp := (w f hc ok).2
    have hlt : t.length = p.due.length := by
      have := congrArg List.length hp
      simpa only [length_map] using this
    exact hlt.trans perm.length_eq
  omega

/-- `Gap.share` with `room` discharged automatically from `Gap.room_of_due`. -/
theorem Gap.shareAuto (h : Gap T x y c (qs ++ qs ++ replicate (2 * d) x ++ ps))
    (pos : 0 < c)
    (bound : ∀ q ∈ qs, T.numEdges - y ≤ q + d ∧ q ≤ T.numEdges - y + d) :
    Gap T x y (c + (qs.length + d)) ps := by
  have hr := Gap.room_of_due h
  simp only [length_append, length_replicate] at hr
  exact h.share (by omega) pos bound

/-- `Gap.mirror` with `room` discharged automatically from `Gap.room_of_due`. -/
theorem Gap.mirrorAuto (h : Gap T x y c (qs ++ qs ++ replicate (2 * d) (T.numEdges - y) ++ ps))
    (pos : 0 < c)
    (bound : ∀ q ∈ qs, x ≤ q + d ∧ q ≤ x + d) :
    Gap T x y (c + (qs.length + d)) ps := by
  have hr := Gap.room_of_due h
  simp only [length_append, length_replicate] at hr
  exact h.mirror (by omega) pos bound

private theorem even_sub_mul (d : Nat) (h : Even w) (hl : 2 * d + 2 ≤ w) : Even (w - 2 * d) := by
  unfold Even at h ⊢
  omega

private theorem replicate_split_even (w d : Nat) (hl : 2 * d ≤ w) (v : Nat) :
    replicate w v = replicate (2 * d) v ++ replicate (w - 2 * d) v := by
  rw [replicate_append_replicate, Nat.add_sub_of_le hl]

/-! ### 1. `Arch` lifted by `Gap.share`: $r = 0$ (even shallow branch `starsB = [2*s]`) and $r = 1$ (`[]`) -/

/-- Mixed odd/even `Arch` family lifted by `Gap.share`:
    - When `s = 0`: `r = 1` direct center leaf (`[]`), plus arbitrary even level-2 leaves `2*z₁, 2*z₂`.
    - When `s > 0`: `r = 0` direct center leaves with an even shallow branch `[0^{2*s}]` in `starsB`,
      plus arbitrary even level-2 leaves `2*z₁, 2*z₂` on two deep rows. -/
theorem arch_zeros {xs ys es : List Nat} {a b h w s z₁ z₂ : Nat}
    (lx : xs.length = 2 * a + 2) (ly : ys.length = 2 * b + 2) (lz : es.length = 4 * h + 2)
    (px : All Odd xs) (py : All Odd ys) (pz : All Even es)
    (hw : Even w) (hw4 : 4 ≤ w) :
    Free [replicate (2 * s) 0, xs, ys ++ replicate (2 * z₁) 0, es ++ replicate (2 * z₂) 0, [w]] := by
  obtain ⟨i, x, rfl, hi, l, gx⟩ := uncons (a := 2 * a + 1) lx px
  obtain ⟨j, x', rfl, hj, l', gx'⟩ := uncons (a := 2 * a) l gx
  obtain ⟨al, ah, rfl, la, ha, pa, qa⟩ := split_list (a := a) (b := a) (by omega) gx'
  obtain ⟨f, y, rfl, hf, m, gy⟩ := uncons (a := 2 * b + 1) ly py
  obtain ⟨g, y', rfl, hg, m', gy'⟩ := uncons (a := 2 * b) m gy
  obtain ⟨bl, bh, rfl, lb, hb, pb, qb⟩ := split_list (a := b) (b := b) (by omega) gy'
  obtain ⟨u, z, rfl, p, l, gz⟩ := uncons (a := 4 * h + 1) lz pz
  obtain ⟨v, s', rfl, q, ls, gs⟩ := uncons (a := 4 * h) l gz
  obtain ⟨el, eh, rfl, le, he, pe, qe⟩ := split_list (a := 2 * h) (b := 2 * h) (by omega) gs
  intro T slots
  let n := T.numEdges
  have left := (Slots.star 1 (n - 3) i).join ((Slots.star 1 (n - (5 + a + b)) j).join
    ((Slots.strip 1 n true 6 al).join (Slots.strip 1 n false 5 ah)))
  have rightCore := (Slots.star n 3 f).join ((Slots.star n 5 g).join
    ((Slots.strip n n true (6 + a) bl).join (Slots.strip n n false (5 + a) bh)))
  have right := rightCore.join (Slots.zeros n (2 * z₁))
  have centerCore := (Slots.star (n - 1) (n - 4) u).join ((Slots.star (n - 1) (6 + a + b + 2 * h) v).join
    ((Slots.strip (n - 1) n true (6 + a + b) el).join (Slots.strip (n - 1) n false (6 + a + b) eh)))
  have center := centerCore.join (Slots.zeros (n - 1) (2 * z₂))
  have tree := Forest.cons (Slots.zeros (n - 2) (2 * s))
    (Forest.cons left (Forest.cons right (Forest.cons center (Forest.cons (Slots.star 4 2 w) Forest.nil))))
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join, attach, star, strip, owed, blank, la, ha, lb, hb, le, he] at limit
  change _ ≤ n at limit
  have hgap := ofForest forest (x := 2) (y := 1) (c := a + b + 2 * h + 5)
    (by simp only [join, attach, star, strip, owed, blank, la, ha, lb, hb, le, he]; omega)
    (by
      intro k pos small outside
      change k ≤ n at small
      change k < a + b + 2 * h + 5 + 2 ∨ n < k + 1 + (a + b + 2 * h + 5) at outside
      simp only [star, mark_join, mark_attach, mark_blank, mark_owed, mark_strip, inside,
        Bool.false_eq_true, ite_false, ite_true, la, ha, lb, hb, le, he, or_false]
      omega)
    (by
      intro d' pos small outside
      change d' ≤ n at small
      change d' < a + b + 2 * h + 5 ∨ n < d' + 2 + 1 + (a + b + 2 * h + 5) at outside
      simp (disch := omega) only [star, weight_join, weight_attach, weight_blank, weight_owed,
        weightLL, weightLH, weightHL, weightHH, weightNL, weightNH, weight_root, la, ha, lb, hb, le, he, or_false]
      simp only [dist_iff]
      omega)
  let qs : List Nat := replicate s (n - 2) ++ replicate z₁ n ++ replicate z₂ (n - 1)
  let baseDue : List Nat :=
    (replicate i (n - 3) ++ replicate j (n - (5 + a + b)) ++
      (price n true 6 al ++ price n false 5 ah)) ++
    ((replicate f 3 ++ replicate g 5 ++
      (price n true (6 + a) bl ++ price n false (5 + a) bh)) ++
     ((replicate u (n - 4) ++ replicate v (6 + a + b + 2 * h) ++
       (price n true (6 + a + b) el ++ price n false (6 + a + b) eh)) ++
      replicate (w - 2) 2))
  have hshared := Gap.shareAuto (qs := qs) (d := 1) (ps := baseDue)
    (hgap.reorder (by
      simp only [join, attach, star, strip, owed, blank, append_nil, qs, baseDue]
      rw [replicate_split_even w 1 (by omega) 2,
        show 2 * s = s + s by omega, show 2 * z₁ = z₁ + z₁ by omega, show 2 * z₂ = z₂ + z₂ by omega,
        ← replicate_append_replicate, ← replicate_append_replicate, ← replicate_append_replicate]
      simp only [Nat.mul_one]
      apply perm_iff_count.mpr
      intro t
      simp only [count_append]
      omega))
    (by omega)
    (by
      intro q hq
      simp only [qs, mem_append, mem_replicate] at hq
      rcases hq with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  exact hshared.close (Arch.pay la ha lb hb le he pa qa pb qb pe qe p q
    (even_sub_mul 1 hw (by omega)) hi hj hf hg n)

/-! ### 2. `Duo.eo` lifted by `Gap.share`: $r = 3$ with arbitrary even zeros on BOTH deep rows -/

private theorem duoE2_zeros {xs ys : List Nat} {a b u z₁ z₂ : Nat}
    (lx : xs.length = 4 * a + 2) (ly : ys.length = 2 * b + 1)
    (px : All Even xs) (py : All Odd ys) (hu_mem : u ∈ xs) (hu4 : 4 ≤ u) :
    Free [[], xs ++ replicate (2 * z₁) 0, ys ++ replicate (2 * z₂) 0] := by
  have hp : (u :: xs.erase u).Perm xs := (perm_cons_erase hu_mem).symm
  have hu : Even u := px u hu_mem
  have hxs' : All Even (xs.erase u) := fun v hv => px v (mem_of_mem_erase hv)
  have lxs' : (xs.erase u).length = 4 * a + 1 := by
    have := hp.length_eq; simp only [length_cons] at this; omega
  obtain ⟨v, rest, heq, q, lr, pr⟩ := uncons (a := 4 * a) lxs' hxs'
  obtain ⟨al, ah, hsp, la, ha, pa, qa⟩ := split_list (a := 2 * a) (b := 2 * a) (by omega) pr
  have hpermRow : ([u] ++ ([v] ++ (al ++ ah)) ++ replicate (2 * z₁) 0).Perm
      (xs ++ replicate (2 * z₁) 0) := by
    have h1 : [u] ++ ([v] ++ (al ++ ah)) = u :: xs.erase u := by
      rw [heq, hsp]; rfl
    rw [h1]
    exact hp.append_right _
  obtain ⟨w, bl, bh, rfl, r, lb, hb, pb, qb⟩ := Duo.single ly py
  intro T slots
  let n := T.numEdges
  let j := 2 + 2 * a
  have leftCore := (Slots.star (n - 1) 1 u).join ((Slots.star (n - 1) (n - j) v).join
    ((Slots.strip (n - 1) n true 2 al).join (Slots.strip (n - 1) n false 2 ah)))
  have left := (leftCore.join (Slots.zeros (n - 1) (2 * z₁))).perm hpermRow
  have rightCore := (Slots.star n (j + 1 + b) w).join
    ((Slots.strip n n true (j + 1) bl).join (Slots.strip n n false (j + 1) bh))
  have right := rightCore.join (Slots.zeros n (2 * z₂))
  have tree := Forest.cons (Slots.nil j) (Forest.cons left (Forest.cons right Forest.nil))
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join, attach, star, strip, owed, blank, la, ha, lb, hb] at limit
  change _ ≤ n at limit
  have hgap := ofForest forest (x := 1) (y := 0) (c := j + 1 + b)
    (by simp only [join, attach, star, strip, owed, blank, la, ha, lb, hb]; omega)
    (by
      intro k pos small outside
      change k ≤ n at small
      change k < j + 1 + b + 1 ∨ n < k + 0 + (j + 1 + b) at outside
      simp only [star, mark_join, mark_attach, mark_blank, mark_owed, mark_strip, inside,
        Bool.false_eq_true, ite_false, ite_true, la, ha, lb, hb, or_false]
      omega)
    (by
      intro d' pos small outside
      change d' ≤ n at small
      change d' < j + 1 + b ∨ n < d' + 1 + 0 + (j + 1 + b) at outside
      simp (disch := omega) only [star, weight_join, weight_attach, weight_blank, weight_owed,
        weightHL, weightHH, weightNL, weightNH, weight_root, la, ha, lb, hb, or_false]
      simp only [dist_iff]
      omega)
  let qs : List Nat := replicate z₁ (n - 1) ++ replicate z₂ n
  let baseDue : List Nat :=
    (replicate (u - 2) 1 ++ (replicate v (n - j) ++ (price n true 2 al ++ price n false 2 ah))) ++
    (replicate w (j + 1 + b) ++ (price n true (j + 1) bl ++ price n false (j + 1) bh))
  have hshared := Gap.shareAuto (qs := qs) (d := 1) (ps := baseDue)
    (hgap.reorder (by
      simp only [join, attach, star, strip, owed, blank, append_nil, nil_append, qs, baseDue]
      rw [replicate_split_even u 1 (by omega) 1,
        show 2 * z₁ = z₁ + z₁ by omega, show 2 * z₂ = z₂ + z₂ by omega,
        ← replicate_append_replicate, ← replicate_append_replicate]
      simp only [Nat.mul_one]
      apply perm_iff_count.mpr
      intro t
      simp only [count_append]
      omega))
    (by omega)
    (by
      intro q hq
      simp only [qs, mem_append, mem_replicate] at hq
      rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
  have tail : Reach n (j + 1 + b) (j + b) (replicate w (j + 1 + b) ++ []) :=
    Reach.oddU .stop r
  have z := Duo.body la ha lb hb pa qa pb qb (even_sub_mul 1 hu (by omega)) q (show j = 2 + 2 * a by rfl) tail
  apply hshared.close
  apply z.reorder
  simp only [baseDue, append_nil, append_assoc, Nat.mul_one]
  apply perm_iff_count.mpr
  intro t
  simp only [count_append]
  omega

private theorem duoE4_zeros {xs ys : List Nat} {a b u z₁ z₂ : Nat}
    (lx : xs.length = 4 * a + 4) (ly : ys.length = 2 * b + 1)
    (px : All Even xs) (py : All Odd ys) (hu_mem : u ∈ xs) (hu4 : 4 ≤ u) :
    Free [[], [], [], xs ++ replicate (2 * z₁) 0, ys ++ replicate (2 * z₂) 0] := by
  have hp : (u :: xs.erase u).Perm xs := (perm_cons_erase hu_mem).symm
  have hu : Even u := px u hu_mem
  have hxs' : All Even (xs.erase u) := fun v hv => px v (mem_of_mem_erase hv)
  have lxs' : (xs.erase u).length = 4 * a + 3 := by
    have := hp.length_eq; simp only [length_cons] at this; omega
  obtain ⟨s, ls, heq1, hs, l, f⟩ := uncons (a := 4 * a + 2) lxs' hxs'
  obtain ⟨t, lt, heq2, ht, l', g⟩ := uncons (a := 4 * a + 1) l f
  obtain ⟨v, rest, heq3, q, lr, pr⟩ := uncons (a := 4 * a) l' g
  obtain ⟨al, ah, hsp, la, ha, pa, qa⟩ := split_list (a := 2 * a) (b := 2 * a) (by omega) pr
  have hpermRow : ([s] ++ ([t] ++ ([u] ++ ([v] ++ (al ++ ah)))) ++ replicate (2 * z₁) 0).Perm
      (xs ++ replicate (2 * z₁) 0) := by
    apply Perm.append_right
    have h1 : u :: xs.erase u = u :: s :: t :: v :: (al ++ ah) := by
      rw [heq1, heq2, heq3, hsp]
    have hswap : (s :: t :: u :: v :: (al ++ ah)).Perm (u :: s :: t :: v :: (al ++ ah)) :=
      (Perm.cons s (Perm.swap u t _)).trans (Perm.swap u s _)
    exact hswap.trans (h1 ▸ hp)
  obtain ⟨w, bl, bh, rfl, r, lb, hb, pb, qb⟩ := Duo.single ly py
  intro T slots
  let n := T.numEdges
  let j := 2 + 2 * a
  have core := (Slots.star (n - 1) 1 u).join ((Slots.star (n - 1) (n - j) v).join
    ((Slots.strip (n - 1) n true 2 al).join (Slots.strip (n - 1) n false 2 ah)))
  have leftCore := (Slots.star (n - 1) (j + 1 + b) s).join
    ((Slots.star (n - 1) (n - (j + b + 2)) t).join core)
  have left := (leftCore.join (Slots.zeros (n - 1) (2 * z₁))).perm hpermRow
  have rightCore := (Slots.star n (j + 1 + b + 2) w).join
    ((Slots.strip n n true (j + 1) bl).join (Slots.strip n n false (j + 1) bh))
  have right := rightCore.join (Slots.zeros n (2 * z₂))
  have tree := Forest.cons (Slots.nil j) (Forest.cons (Slots.nil (j + b + 2))
    (Forest.cons (Slots.nil (n - (j + 1 + b))) (Forest.cons left (Forest.cons right Forest.nil))))
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join, attach, star, strip, owed, blank, la, ha, lb, hb] at limit
  change _ ≤ n at limit
  have hgap := ofForest forest (x := 1) (y := 0) (c := j + 3 + b)
    (by simp only [join, attach, star, strip, owed, blank, la, ha, lb, hb]; omega)
    (by
      intro k pos small outside
      change k ≤ n at small
      change k < j + 3 + b + 1 ∨ n < k + 0 + (j + 3 + b) at outside
      simp only [star, mark_join, mark_attach, mark_blank, mark_owed, mark_strip, inside,
        Bool.false_eq_true, ite_false, ite_true, la, ha, lb, hb, or_false]
      omega)
    (by
      intro d' pos small outside
      change d' ≤ n at small
      change d' < j + 3 + b ∨ n < d' + 1 + 0 + (j + 3 + b) at outside
      simp (disch := omega) only [star, weight_join, weight_attach, weight_blank, weight_owed,
        weightHL, weightHH, weightNL, weightNH, weight_root, la, ha, lb, hb, or_false]
      simp only [dist_iff]
      omega)
  let qs : List Nat := replicate z₁ (n - 1) ++ replicate z₂ n
  let baseDue : List Nat :=
    (replicate s (j + 1 + b) ++ replicate t (n - (j + b + 2)) ++
      (replicate (u - 2) 1 ++ (replicate v (n - j) ++ (price n true 2 al ++ price n false 2 ah)))) ++
    (replicate w (j + 1 + b + 2) ++ (price n true (j + 1) bl ++ price n false (j + 1) bh))
  have hshared := Gap.shareAuto (qs := qs) (d := 1) (ps := baseDue)
    (hgap.reorder (by
      simp only [join, attach, star, strip, owed, blank, append_nil, nil_append, qs, baseDue]
      rw [replicate_split_even u 1 (by omega) 1,
        show 2 * z₁ = z₁ + z₁ by omega, show 2 * z₂ = z₂ + z₂ by omega,
        ← replicate_append_replicate, ← replicate_append_replicate]
      simp only [Nat.mul_one]
      apply perm_iff_count.mpr
      intro t'
      simp only [count_append]
      omega))
    (by omega)
    (by
      intro q hq
      simp only [qs, mem_append, mem_replicate] at hq
      rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
  have endp : Reach n (j + 1 + b + 2) (j + b + 2) (replicate w (j + 1 + b + 2) ++ []) :=
    Reach.oddU .stop r
  have tail := upRight endp hs ht
  have z := Duo.body la ha lb hb pa qa pb qb (even_sub_mul 1 hu (by omega)) q (show j = 2 + 2 * a by rfl) tail
  apply hshared.close
  apply z.reorder
  simp only [baseDue, append_nil, append_assoc, Nat.mul_one]
  apply perm_iff_count.mpr
  intro t'
  simp only [count_append]
  omega

/-- `r = 3` mixed-parity `HasZero` family with arbitrary even level-2 leaves on both deep rows,
    requiring only one positive even star of size `≥ 4` to fund `Gap.share`. -/
theorem duoEO_zeros {xs ys : List Nat} {z₁ z₂ : Nat}
    (lx : xs.length % 2 = 0) (nz : 0 < xs.length) (ly : ys.length % 2 = 1)
    (px : All Even xs) (py : All Odd ys) (h4 : ∃ u ∈ xs, 4 ≤ u) :
    Free [[], [], [], xs ++ replicate (2 * z₁) 0, ys ++ replicate (2 * z₂) 0] := by
  obtain ⟨u, hu_mem, hu4⟩ := h4
  by_cases g : xs.length % 4 = 2
  · exact (duoE2_zeros (a := xs.length / 4) (b := ys.length / 2)
      (by omega) (by omega) px py hu_mem hu4).more.more
  · exact duoE4_zeros (a := xs.length / 4 - 1) (b := ys.length / 2)
      (by omega) (by omega) px py hu_mem hu4

/-! ### 3. Unbounded-degree (`D = 2*q + 7`) `Relay.eo` lifted by `Gap.share` -/

/-- A fan of single-star rows each carrying an arbitrary even number `2*z` of level-2 leaves. -/
def zeroSingles (xs : List (Nat × Nat)) : Rows :=
  xs.map fun p => p.1 :: replicate (2 * p.2) 0

def fanZeroDue (n : Nat) (s : Bool) (f : Nat → Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (_, z) :: rest => replicate z (host n (!s) (f 0)) ++ fanZeroDue n s (fun u => f (u + 1)) rest

def fanWithZeros (n : Nat) (s : Bool) (k : Nat) (f : Nat → Nat) (xs : List (Nat × Nat)) : Block :=
  let base := fan n s k f (xs.map Prod.fst)
  ⟨base.size, base.edge,
    (xs.zipIdx.flatMap fun (p, u) =>
      replicate p.1 (host n s (k + u)) ++ replicate (2 * p.2) (host n (!s) (f u)))⟩

private theorem fanZeroDue_mem (n : Nat) (s : Bool) (f : Nat → Nat) (xs : List (Nat × Nat))
    {q : Nat} (hq : q ∈ fanZeroDue n s f xs) :
    ∃ u, u < xs.length ∧ q = host n (!s) (f u) := by
  induction xs generalizing f with
  | nil => simp [fanZeroDue] at hq
  | cons p rest ih =>
    simp only [fanZeroDue, mem_append, mem_replicate] at hq
    rcases hq with ⟨_, rfl⟩ | hr
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := ih (fun i => f (i + 1)) hr
      exact ⟨u + 1, by simp; omega, rfl⟩

private def withDue (p : Block) (d : List Nat) : Block :=
  ⟨p.size, p.edge, d⟩

private theorem withDue_size (p : Block) (d : List Nat) : (withDue p d).size = p.size := rfl
private theorem withDue_due (p : Block) (d : List Nat) : (withDue p d).due = d := rfl
private theorem mark_withDue {p : Block} {d : List Nat} {k : Nat} :
    Marked (withDue p d) k ↔ Marked p k := Iff.rfl
private theorem weight_withDue {p : Block} {d : List Nat} {k : Nat} :
    Weighed (withDue p d) k ↔ Weighed p k := Iff.rfl

private theorem forest_fanWithZeros (n : Nat) (s : Bool) (k : Nat) (f : Nat → Nat)
    (xs : List (Nat × Nat)) :
    ∃ due : List Nat,
      Forest (zeroSingles xs) (withDue (fan n s k f (xs.map Prod.fst)) due) ∧
      due.Perm (fanZeroDue n s f xs ++ fanZeroDue n s f xs ++ price n s k (xs.map Prod.fst)) := by
  induction xs generalizing k f with
  | nil =>
    refine ⟨[], Forest.nil.weaken rfl (fun _ _ h => by obtain ⟨_, l, _⟩ := h; simp at l) rfl, .nil⟩
  | cons p rest ih =>
    obtain ⟨dueRest, hRest, hPermRest⟩ := ih (k + 1) (fun u => f (u + 1))
    have hSlot := (Slots.star (host n (!s) (f 0)) (host n s k) p.1).join
      (Slots.zeros (host n (!s) (f 0)) (2 * p.2))
    have hCons := Forest.cons hSlot hRest
    refine ⟨(join (attach 0 (host n (!s) (f 0))
      (join (star (host n (!s) (f 0)) (host n s k) p.1) (owed (host n (!s) (f 0)) (2 * p.2))))
      (withDue (fan n s (k + 1) (fun u => f (u + 1)) (rest.map Prod.fst)) dueRest)).due, ?_, ?_⟩
    · refine hCons.weaken
        (by simp only [join, attach, star, owed, withDue_size, fan, length_map, length_cons]; omega) ?_ rfl
      rintro i j ⟨u, l, g⟩
      cases u with
      | zero => exact .inl (g.imp_right fun h => Or.inl (Or.inl h))
      | succ u =>
        refine .inr ⟨u, by rw [length_map]; simp only [length_map, length_cons] at l; omega, ?_⟩
        rwa [show k + 1 + u = k + u.succ by omega]
    · simp only [join, attach, star, owed, withDue_due, fanZeroDue, map_cons, price]
      rw [show 2 * p.2 = p.2 + p.2 by omega, ← replicate_append_replicate]
      apply Perm.trans (Perm.append_left _ hPermRest)
      apply perm_iff_count.mpr
      intro t
      simp only [count_append]
      omega

/-- Unbounded-degree (`D = 2*q + 7` for `r = 3`, and arbitrary `r` via `Free.many`) table-free
    `HasZero` theorem built by lifting `Relay.eo` via `Gap.share`:
    - One even-star row `u :: xs` (`2a + 2` even stars, first star `u ≥ 2*q + 6`) with `2*z₀` level-2 leaves;
    - Two odd-star branches `[w, 0^{2*zw}]`, `[s, 0^{2*zs}]` and one `[t]`;
    - `q` odd-star branches `bl` each carrying arbitrary even level-2 leaves `2*z_i`, plus `q` odd-star branches `bh`.
    Simultaneously absorbs arbitrary pairs of level-2 leaves across `q + 3` distinct branches! -/
theorem relayEO_zeros {xs bh : List Nat} {bl : List (Nat × Nat)}
    {a q u w s t z₀ zw zs : Nat}
    (lx : xs.length = 2 * a + 1) (lb : bl.length = q) (lh : bh.length = q)
    (hu : Even u) (hu_res : 2 * q + 6 ≤ u) (px : All Even xs)
    (hw : Odd w) (hs : Odd s) (ht : Odd t)
    (pb : All Odd (bl.map Prod.fst)) (ph : All Odd bh) :
    Free (((u :: xs) ++ replicate (2 * z₀) 0) ::
      (w :: replicate (2 * zw) 0) :: (s :: replicate (2 * zs) 0) :: [t] ::
      (zeroSingles bl ++ singles bh)) := by
  obtain ⟨v, rest, rfl, hv, lr, pr⟩ := uncons (a := 2 * a) lx px
  obtain ⟨al, ah, rfl, la, ha, pa, qa⟩ := split_list (a := a) (b := a) (by omega) pr
  have lbl : (bl.map Prod.fst).length = q := by rw [length_map]; exact lb
  intro T slots
  let n := T.numEdges
  let j := q + 5 + a
  obtain ⟨blDue, hBlForest, hBlPerm⟩ := forest_fanWithZeros n true j (straight 3) bl
  have bodyCore := (Slots.star (n - 2) (q + 2) u).join ((Slots.star (n - 2) (q + 4) v).join
    ((Slots.strip (n - 2) n true (q + 5) al).join (Slots.strip (n - 2) n false (q + 5) ah)))
  have body := bodyCore.join (Slots.zeros (n - 2) (2 * z₀))
  have bw := (Slots.star n (q + 3) w).join (Slots.zeros n (2 * zw))
  have bs := (Slots.star (n - 1) (n - (q + 3)) s).join (Slots.zeros (n - 1) (2 * zs))
  have restF := hBlForest.join (Forest.fan n false j (straight 2) bh)
  have tree := Forest.cons body (Forest.cons bw
    (Forest.cons bs (Forest.cons (Slots.star 1 (n - (q + 4)) t) restF)))
  have forest := tree.perm slots
  have limit := forest.bound
  simp only [join, attach, star, strip, owed, withDue_size, fan, la, ha, lbl, lh] at limit
  change _ ≤ n at limit
  have hgap := ofForest forest (x := q + 2) (y := q + 2) (c := q + a + 3)
    (by simp only [join, attach, star, strip, owed, withDue_size, fan, la, ha, lbl, lh]; omega)
    (by
      intro k pos small outside
      change k ≤ n at small
      change k < q + a + 3 + (q + 2) ∨ n < k + (q + 2) + (q + a + 3) at outside
      simp (disch := omega) only [star, mark_join, mark_attach, mark_owed, mark_strip,
        mark_withDue, mark_straight, inside, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, la, ha, lbl, lh, or_false]
      omega)
    (by
      intro d' pos small outside
      change d' ≤ n at small
      change d' < q + a + 3 ∨ n < d' + (q + 2) + (q + 2) + (q + a + 3) at outside
      simp (disch := omega) only [star, weight_join, weight_attach, weight_owed,
        weight_withDue, weightHL, weightHH, weight_root, weight_straight,
        Bool.not_false, Bool.not_true, inside, Bool.false_eq_true, ite_false, ite_true,
        la, ha, lbl, lh, or_false]
      simp only [dist_iff, stripe]
      omega)
  let qs : List Nat :=
    replicate z₀ (n - 2) ++ replicate zw n ++ replicate zs (n - 1) ++
    fanZeroDue n true (straight 3) bl
  let baseDue : List Nat :=
    replicate (u - 2 * (q + 2)) (q + 2) ++
    (replicate v (q + 4) ++
      (replicate w (q + 3) ++ (replicate s (n - (q + 3)) ++ (replicate t (n - (q + 4)) ++
        (price n true (q + 5) al ++ price n false (q + 5) ah ++
          price n true j (bl.map Prod.fst) ++ price n false j bh)))))
  have hshared := Gap.shareAuto (qs := qs) (d := q + 2) (ps := baseDue)
    (hgap.reorder (by
      simp only [join, attach, star, strip, owed, withDue_due, fan, qs, baseDue]
      rw [replicate_split_even u (q + 2) (by omega) (q + 2),
        show 2 * z₀ = z₀ + z₀ by omega, show 2 * zw = zw + zw by omega, show 2 * zs = zs + zs by omega,
        ← replicate_append_replicate, ← replicate_append_replicate, ← replicate_append_replicate]
      apply Perm.trans (Perm.append_left _ (Perm.append_left _ (Perm.append_left _
        (Perm.append_left _ (Perm.append_right _ hBlPerm)))))
      apply perm_iff_count.mpr
      intro t'
      simp only [count_append]
      omega))
    (by omega)
    (by
      intro r hr
      simp only [qs, mem_append, mem_replicate] at hr
      rcases hr with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | hfan
      · omega
      · omega
      · omega
      · obtain ⟨idx, hidx, rfl⟩ := fanZeroDue_mem n true (straight 3) bl hfan
        simp only [host, straight, Bool.not_true, Bool.false_eq_true, ite_false]
        omega)
  have tail := Relay.runs la ha lbl lh pa qa pb ph n (q + 4)
  have z := Relay.eoStart (x := q + 2) (even_sub_mul (q + 2) hu (by omega)) hv hw hs ht tail
  apply hshared.close
  apply z.reorder
  simp only [baseDue, j, show q + 2 + 2 = q + 4 by rfl, show q + 2 + 1 = q + 3 by rfl,
    show q + 4 + 1 = q + 5 by rfl]
  exact Perm.refl _

/-- Concrete `r = 3` Superdock 6.2 `Diam6Tree` instantiation of `relayEO_zeros`:
    unbounded degree `D = 2*q + 7`, mixed even/odd stars, arbitrary even zeros across `q + 3` branches. -/
theorem relayEO_zeros_r3 {xs bh : List Nat} {bl : List (Nat × Nat)}
    {a q u w s t z₀ zw zs : Nat}
    (lx : xs.length = 2 * a + 1) (lb : bl.length = q) (lh : bh.length = q)
    (hu : Even u) (hu_res : 2 * q + 6 ≤ u) (px : All Even xs)
    (hw : Odd w) (hs : Odd s) (ht : Odd t)
    (pb : All Odd (bl.map Prod.fst)) (ph : All Odd bh) :
    Free ([] :: [] :: [] :: ((u :: xs) ++ replicate (2 * z₀) 0) ::
      (w :: replicate (2 * zw) 0) :: (s :: replicate (2 * zs) 0) :: [t] ::
      (zeroSingles bl ++ singles bh)) :=
  (relayEO_zeros lx lb lh hu hu_res px hw hs ht pb ph).more.more.more

/-- Structural `HasZero` witnesses lifted via `SD62Gap.Gap.share`. -/
inductive Witness (T : RootedH3Tree) : Prop where
  | arch {xs ys es : List Nat} {a b h w s z₁ z₂ : Nat}
      (lx : xs.length = 2 * a + 2) (ly : ys.length = 2 * b + 2) (lz : es.length = 4 * h + 2)
      (px : All Odd xs) (py : All Odd ys) (pz : All Even es)
      (hw : Even w) (hw4 : 4 ≤ w)
      (slots : [replicate (2 * s) 0, xs, ys ++ replicate (2 * z₁) 0,
        es ++ replicate (2 * z₂) 0, [w]].Perm (profile T)) : Witness T
  | duo {xs ys : List Nat} {z₁ z₂ : Nat}
      (lx : xs.length % 2 = 0) (nz : 0 < xs.length) (ly : ys.length % 2 = 1)
      (px : All Even xs) (py : All Odd ys) (h4 : ∃ u ∈ xs, 4 ≤ u)
      (slots : [[], [], [], xs ++ replicate (2 * z₁) 0,
        ys ++ replicate (2 * z₂) 0].Perm (profile T)) : Witness T
  | relay {xs bh : List Nat} {bl : List (Nat × Nat)} {a q u w s t z₀ zw zs : Nat}
      (lx : xs.length = 2 * a + 1) (lb : bl.length = q) (lh : bh.length = q)
      (hu : Even u) (hu_res : 2 * q + 6 ≤ u) (px : All Even xs)
      (hw : Odd w) (hs : Odd s) (ht : Odd t)
      (pb : All Odd (bl.map Prod.fst)) (ph : All Odd bh)
      (slots : ([] :: [] :: [] :: ((u :: xs) ++ replicate (2 * z₀) 0) ::
        (w :: replicate (2 * zw) 0) :: (s :: replicate (2 * zs) 0) :: [t] ::
        (zeroSingles bl ++ singles bh)).Perm (profile T)) : Witness T

theorem Witness.zero {T : RootedH3Tree} (w : Witness T) : Zero T := by
  cases w with
  | arch lx ly lz px py pz hw hw4 slots => exact arch_zeros lx ly lz px py pz hw hw4 slots
  | duo lx nz ly px py h4 slots => exact duoEO_zeros lx nz ly px py h4 slots
  | relay lx lb lh hu hu_res px hw hs ht pb ph slots =>
      exact relayEO_zeros_r3 lx lb lh hu hu_res px hw hs ht pb ph slots

end GapLift
end GracefulDiam6.SD62.Flex
