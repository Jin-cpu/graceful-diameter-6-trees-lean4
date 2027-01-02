import GracefulDiam6.Superdock62DoubleGap

/-! Generalized unbounded Double-Gap (`UDUR`) for any odd number of all-even
    positive rows (`full.length % 2 = 1`, total active star count `4*g + 1`)
    plus two sparse single-odd rows with even terminal counts `≥ 2`. -/
namespace GracefulDiam6.SD62
open Ranks
namespace DoubleGapExt
open List
variable {T : RootedH3Tree}

private abbrev wt (x : V T) := (third x).length

private def zeroSecond : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: 0 :: rest

private theorem perm_four_pull (A B C D E F G : List Nat) :
    (A ++ (B ++ (C ++ (D ++ (E ++ (F ++ G)))))).Perm
      (B ++ (D ++ (A ++ (E ++ (C ++ (F ++ G)))))) := by
  have p1 : (A ++ (B ++ (C ++ (D ++ (E ++ (F ++ G)))))).Perm
      (B ++ (A ++ (C ++ (D ++ (E ++ (F ++ G)))))) := perm_append_comm_assoc A B _
  apply p1.trans
  apply Perm.append_left
  have p2 : (A ++ (C ++ (D ++ (E ++ (F ++ G))))).Perm
      (A ++ (D ++ (C ++ (E ++ (F ++ G))))) :=
    (perm_append_comm_assoc C D _).append_left A
  apply p2.trans
  have p3 : (A ++ (D ++ (C ++ (E ++ (F ++ G))))).Perm
      (D ++ (A ++ (C ++ (E ++ (F ++ G))))) := perm_append_comm_assoc A D _
  apply p3.trans
  apply Perm.append_left
  apply Perm.append_left
  exact perm_append_comm_assoc C E _

private theorem even_shifted_core (n k a b : Nat) (ws : List Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hlen : ws.length % 4 = 0) (he : ∀ v ∈ ws, 0 < v ∧ v % 2 = 0) :
    Reach n (k + 4) (k + 1) (charges n (2*k + 4) (zeroSecond ws ++ [a, 0, 0, b])) := by
  match ws with
  | [] =>
    have hhigh : label n (2*k + 4) = n - (k + 2) := by unfold label; split <;> omega
    have hlow : label n (2*k + 4 + 1 + 1 + 1) = k + 4 := by unfold label; split <;> omega
    simp only [zeroSecond, nil_append, charges, hhigh, hlow, replicate_zero, append_nil]
    have step := (Reach.stop (n := n) (x := k + 5) (y := k + 2)).oddR ha
    have step2 := step.oddU hb
    rw [show (k + 1) + 1 = k + 2 by omega, append_nil] at step2
    exact step2.reorder perm_append_comm
  | [_] | [_, _] | [_, _, _] => simp at hlen
  | e1 :: e2 :: e3 :: e4 :: rest =>
    have h1 := he e1 (by simp)
    have h3 := he e3 (by simp)
    have h4 := he e4 (by simp)
    have hrest_len : rest.length % 4 = 0 := by simp only [length_cons] at hlen; omega
    have hrest_e : ∀ v ∈ rest, 0 < v ∧ v % 2 = 0 := fun v hv => he v (by simp [hv])
    have ih := even_shifted_core n (k + 2) a b rest ha hb hrest_len hrest_e
    have l0 : label n (2*k + 4) = n - (k + 2) := by unfold label; split <;> omega
    have l2 : label n (2*k + 4 + 1 + 1) = n - (k + 3) := by unfold label; split <;> omega
    have l3 : label n (2*k + 4 + 1 + 1 + 1) = k + 4 := by unfold label; split <;> omega
    have l4 : 2*k + 4 + 1 + 1 + 1 + 1 = 2*(k + 2) + 4 := by omega
    match rest with
    | [] =>
      simp only [zeroSecond, cons_append, nil_append, charges, l0, l2, l3, l4,
        replicate_zero, nil_append] at ih ⊢
      have step := ih.four (e4/2 - 1) (e1/2) 0 (e3/2 - 1)
      rw [show 2*(e4/2 - 1) + 2 = e4 by omega, show 2*(e1/2) = e1 by omega,
          show 2*0 = 0 by omega, show 2*(e3/2 - 1) + 2 = e3 by omega,
          replicate_zero, nil_append, show (k + 1) + 1 = k + 2 by omega,
          show (k + 1) + 2 = k + 3 by omega] at step
      apply step.reorder
      have q := perm_four_pull (replicate e4 (k + 4)) (replicate e1 (n - (k + 2))) []
        (replicate e3 (n - (k + 3))) (replicate a (label n (2*(k + 2) + 4))) []
        (replicate b (label n (2*(k + 2) + 4 + 1 + 1 + 1)))
      simpa only [nil_append, append_nil] using q
    | [_] | [_, _] | [_, _, _] => simp at hrest_len
    | e5 :: e6 :: e7 :: e8 :: rest' =>
      have h6 := hrest_e e6 (by simp)
      have l5 : label n (2*(k + 2) + 4 + 1) = k + 5 := by unfold label; split <;> omega
      simp only [zeroSecond, cons_append, charges, l0, l2, l3, l4, l5,
        replicate_zero, nil_append] at ih ⊢
      have step := ih.four (e4/2 - 1) (e1/2) (e6/2) (e3/2 - 1)
      rw [show 2*(e4/2 - 1) + 2 = e4 by omega, show 2*(e1/2) = e1 by omega,
          show 2*(e6/2) = e6 by omega, show 2*(e3/2 - 1) + 2 = e3 by omega,
          show (k + 1) + 1 = k + 2 by omega, show (k + 1) + 2 = k + 3 by omega,
          show (k + 4) + 1 = k + 5 by omega] at step
      apply step.reorder
      exact perm_four_pull (replicate e4 (k + 4)) (replicate e1 (n - (k + 2)))
        (replicate e6 (k + 5)) (replicate e3 (n - (k + 3)))
        (replicate e5 (label n (2*(k + 2) + 4)))
        (replicate e7 (label n (2*(k + 2) + 4 + 1 + 1)))
        (replicate e8 (label n (2*(k + 2) + 4 + 1 + 1 + 1)) ++
          charges n (2*(k + 2) + 4 + 1 + 1 + 1 + 1) (rest' ++ [a, 0, 0, b]))

private theorem even_shifted_rem1 (n k a b : Nat) (ws : List Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hlen : ws.length % 4 = 1) (he : ∀ v ∈ ws, 0 < v ∧ v % 2 = 0) :
    Reach n (k + 2) (k + 1)
      (replicate 2 (n - (k + 1)) ++ charges n (2*k + 3) (ws ++ [a, 0, 0, b])) := by
  match ws with
  | [] => simp at hlen
  | e0 :: rest =>
    have h0 := he e0 (by simp)
    have hrl : rest.length % 4 = 0 := by simp only [length_cons] at hlen; omega
    have hre : ∀ v ∈ rest, 0 < v ∧ v % 2 = 0 := fun v hv => he v (by simp [hv])
    have core := even_shifted_core n k a b rest ha hb hrl hre
    have l0 : label n (2*k + 3) = k + 2 := by unfold label; split <;> omega
    match rest with
    | [] =>
      have step := ((core.r).r).low (e0 / 2)
      rw [show 2*(e0/2) = e0 by omega] at step
      simp only [zeroSecond, cons_append, nil_append, charges, l0] at core step ⊢
      have step' : Reach n (k + 2) (k + 1)
          (replicate e0 (k + 2) ++ (replicate 2 (n - (k + 1)) ++
            charges n (2*k + 3 + 1) [a, 0, 0, b])) := by
        simpa only [show 2*k + 3 + 1 = 2*k + 4 by omega, charges, replicate_succ, replicate_zero,
          cons_append, nil_append] using step
      exact step'.reorder (perm_append_comm_assoc _ _ _)
    | [_] | [_, _] | [_, _, _] => simp at hrl
    | e1 :: e2 :: e3 :: e4 :: rest' =>
      have h2 := hre e2 (by simp)
      have l2 : label n (2*k + 3 + 1 + 1) = k + 3 := by unfold label; split <;> omega
      have step := (((core.r).low (e2 / 2)).r).low (e0 / 2)
      rw [show 2*(e0/2) = e0 by omega, show 2*(e2/2) = e2 by omega] at step
      simp only [zeroSecond, cons_append, charges, l0, l2, replicate_zero, nil_append] at core step ⊢
      rw [show 2*k + 3 + 1 = 2*k + 4 by omega] at ⊢
      apply step.reorder
      have p1 : (replicate e0 (k + 2) ++ ((n - (k + 1)) :: (replicate e2 (k + 3) ++
          ((n - (k + 1)) :: (replicate e1 (label n (2*k + 4)) ++
            charges n (2*k + 4 + 1 + 1) (e3 :: e4 :: (rest' ++ [a, 0, 0, b]))))))).Perm
          (replicate 2 (n - (k + 1)) ++ (replicate e0 (k + 2) ++ (replicate e1 (label n (2*k + 4)) ++
            (replicate e2 (k + 3) ++
              charges n (2*k + 4 + 1 + 1) (e3 :: e4 :: (rest' ++ [a, 0, 0, b])))))) := by
        have q1 := (List.perm_middle (a := n - (k + 1)) (l₁ := replicate e2 (k + 3))
          (l₂ := replicate e1 (label n (2*k + 4)) ++
            charges n (2*k + 4 + 1 + 1) (e3 :: e4 :: (rest' ++ [a, 0, 0, b])))).cons (n - (k + 1))
        have q2 := q1.append_left (replicate e0 (k + 2))
        apply q2.trans
        have q3 : (replicate e0 (k + 2) ++
            ((n - (k + 1)) :: (n - (k + 1)) :: (replicate e2 (k + 3) ++
              (replicate e1 (label n (2*k + 4)) ++
                charges n (2*k + 4 + 1 + 1) (e3 :: e4 :: (rest' ++ [a, 0, 0, b])))))).Perm
            (replicate 2 (n - (k + 1)) ++ (replicate e0 (k + 2) ++
              (replicate e2 (k + 3) ++ (replicate e1 (label n (2*k + 4)) ++
                charges n (2*k + 4 + 1 + 1) (e3 :: e4 :: (rest' ++ [a, 0, 0, b])))))) :=
          perm_append_comm_assoc (replicate e0 (k + 2)) (replicate 2 (n - (k + 1))) _
        apply q3.trans
        apply Perm.append_left
        apply Perm.append_left
        exact perm_append_comm_assoc _ _ _
      exact p1

private theorem advance_k {n k : Nat} {ps : List Nat}
    (h : Reach n (k + 2) (k + 1) (replicate 2 (n - (k + 1)) ++ ps))
    (z w : Nat) (ez : z % 2 = 0) (ew : w % 2 = 0)
    (enough : 2 ≤ w) (room : z = 0 ∨ 4 ≤ w) :
    Reach n (k + 2) (k + 1) (replicate z (k + 1) ++ (replicate w (n - (k + 1)) ++ ps)) := by
  by_cases e : z = 0
  · subst z
    have t := h.high (w/2 - 1)
    rw [show w = 2*(w/2 - 1) + 2 by omega, ← replicate_append_replicate, List.append_assoc]
    simpa only [replicate_zero, nil_append] using t
  · have t := (((h.r).low (z/2)).l).high (w/2 - 2)
    rw [show 2*(z/2) = z by omega] at t
    have u : Reach n (k + 2) (k + 1)
        (replicate (2*(w/2 - 2) + 1) (n - (k + 1)) ++
          (replicate z (k + 1) ++ (replicate 3 (n - (k + 1)) ++ ps))) := by
      rw [← replicate_append_replicate, List.append_assoc]
      simpa only [replicate_succ, replicate_zero, cons_append, nil_append] using t
    apply u.reorder
    have eq : replicate w (n - (k + 1)) =
        replicate (2*(w/2 - 2) + 1) (n - (k + 1)) ++ replicate 3 (n - (k + 1)) := by
      rw [replicate_append_replicate, show 2*(w/2 - 2) + 1 + 3 = w by omega]
    rw [eq, List.append_assoc]
    exact perm_append_comm_assoc _ _ _

private theorem run_odd_row {r : V T → Nat} {k : Nat} {x : V T} (hx : r x = k)
    (xs : List (V T)) (p : ∀ v ∈ xs, v.parent = x) (ho : xs.length % 2 = 1) :
    Run r k (k + 1) (xs.map H3Vertex.parent) := by
  match xs with
  | [] => simp at ho
  | [u] =>
    rw [map_singleton, p u (by simp)]
    exact .forward hx (.nil _)
  | u :: v :: tail =>
    have ih := run_odd_row hx tail (fun z hz => p z (by simp [hz]))
      (by simp only [length_cons] at ho; omega)
    rw [map_cons, map_cons, p u (by simp), p v (by simp)]
    exact .forward hx (.back hx ih)

private theorem run_full_rows {r : V T → Nat} {k : Nat} (full : List (V T))
    (hs : Span r k full) (ho : ∀ x ∈ full, (active x).length % 2 = 1) :
    Run r k (k + full.length) ((full.flatMap active).map H3Vertex.parent) := by
  induction full generalizing k with
  | nil => simp; exact .nil _
  | cons x xs ih =>
    rw [Span] at hs
    rw [flatMap_cons, map_append, length_cons, show k + (xs.length + 1) = (k + 1) + xs.length by omega]
    exact (run_odd_row hs.1 (active x) (fun v hv => children_parent x v (mem_append.mpr (.inl hv)))
      (ho x (by simp))).join (ih hs.2 (fun y hy => ho y (by simp [hy])))

private theorem lastOwner (v : V T) (u : V T) (h : u ∈ third v) : u.parent = v := by
  cases v <;> simp [third] at h
  obtain ⟨i, _, rfl⟩ := h
  rfl

private theorem zeroTerminal (x : V T) (z : V T) (h : z ∈ terminal x) : third z = [] := by
  cases x <;> simp [terminal] at h <;>
    obtain ⟨i, _, rfl⟩ := h <;> rfl

private theorem split {α : Type} (xs : List α) (h : 0 < xs.length) :
    ∃ a as, xs = a :: as := by
  cases xs with
  | nil => simp at h
  | cons a as => exact ⟨a, as, rfl⟩

/-- Unbounded Double-Gap plan (`rem = 1`): an odd number of all-even positive
    rows whose total active star count is `4*g + 1`, plus two sparse single-odd
    rows `wa, wb` with even terminal counts `≥ 2` (`za = 2 ∨ 4 ≤ zb`). -/
def Plan (T : RootedH3Tree) : Prop :=
  ∃ (full : List (V T)) (wa wb : V T),
    (full ++ [wa, wb]).Perm (roots T) ∧
    full.length % 2 = 1 ∧
    (∀ r ∈ full, terminal r = [] ∧ ∀ v ∈ active r, 0 < (third v).length ∧ (third v).length % 2 = 0) ∧
    (full.flatMap active).length % 4 = 1 ∧
    (active wa).length = 1 ∧ (active wb).length = 1 ∧
    (∀ v ∈ active wa ++ active wb, (third v).length % 2 = 1) ∧
    2 ≤ (terminal wa).length ∧ 2 ≤ (terminal wb).length ∧
    ((terminal wa).length = 2 ∨ 4 ≤ (terminal wb).length)

theorem zero (hc : T.centerLeaves = 0)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨full, wa, wb, p, hfull_odd, hfull, hmod4, hwa1, hwb1, hodd, hza, hzb, hroom⟩ := plan
  obtain ⟨a, as, ha_eq⟩ := split (active wa) (by omega)
  rw [ha_eq, length_cons] at hwa1
  rw [eq_nil_of_length_eq_zero (show as.length = 0 by omega)] at ha_eq
  obtain ⟨b, bs, hb_eq⟩ := split (active wb) (by omega)
  rw [hb_eq, length_cons] at hwb1
  rw [eq_nil_of_length_eq_zero (show bs.length = 0 by omega)] at hb_eq
  obtain ⟨z1, zz, hzx⟩ := split (terminal wa) (by omega)
  rw [hzx, length_cons] at hza
  obtain ⟨z2, zs, hzz⟩ := split zz (by omega)
  rw [hzz] at hzx
  let rs := full ++ [wa, wb]
  let slots := full.flatMap active ++ [a, z1, z2, b]
  let extra := zs ++ terminal wb
  have hlen_wa := lens wa (p.mem_iff.mp (by simp))
  have hlen_wb := lens wb (p.mem_iff.mp (by simp))
  simp only [children, ha_eq, hb_eq, hzx, length_append, length_cons, length_nil] at hlen_wa hlen_wb
  have ez : zs.length % 2 = 0 := by omega
  have ew : (terminal wb).length % 2 = 0 := by omega
  have hroom' : zs.length = 0 ∨ 4 ≤ (terminal wb).length := by
    rw [hzx, length_cons, length_cons] at hroom; omega
  have part : (slots ++ extra).Perm (rs.flatMap children) := by
    have hf : full.flatMap children = full.flatMap active := by
      clear p hfull_odd hmod4 hroom'
      induction full with
      | nil => rfl
      | cons r rs' ih =>
        rw [flatMap_cons, flatMap_cons, children, (hfull r (by simp)).1, append_nil,
          ih (fun x hx => hfull x (by simp [hx]))]
    simp only [rs, slots, extra, flatMap_append, flatMap_cons, flatMap_nil, append_nil, hf]
    rw [List.append_assoc]
    apply Perm.append_left
    simp only [children, ha_eq, hb_eq, hzx, cons_append, nil_append]
    have q : (a :: z1 :: z2 :: b :: (zs ++ terminal wb)).Perm
        (a :: z1 :: z2 :: (zs ++ (b :: terminal wb))) := by
      apply Perm.cons; apply Perm.cons; apply Perm.cons
      exact perm_middle.symm
    exact q
  have no : extra.flatMap third = [] := by
    apply eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨u, hu, hm⟩ := mem_flatMap.mp hv
    rcases mem_append.mp hu with l | q
    · simp [zeroTerminal wa u (by rw [hzx]; simp [l])] at hm
    · simp [zeroTerminal wb u q] at hm
  have lp := part.flatMap_right third
  rw [flatMap_append, no, append_nil] at lp
  have fullPerm : (rs ++ slots ++ (extra ++ slots.flatMap third)).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    have q := (children_group rs).trans (p.flatMap_right row)
    simpa only [List.append_assoc, extra, rs] using
      ((part.append lp).append_left rs).trans (by simpa only [List.append_assoc, rs] using q)
  have owner (v : V T) (h : v ∈ slots ++ extra) : v.parent ∈ rs := by
    obtain ⟨t, ht, m⟩ := mem_flatMap.mp (part.mem_iff.mp h)
    rw [children_parent _ _ m]
    exact ht
  let m := full.length / 2
  have hm : full.length = 2*m + 1 := by omega
  apply realize_remaining (rs := rs) (slots := slots) (rest := extra ++ slots.flatMap third)
    (t := 2*m + 3) fullPerm (fun v h => roots_parent v (p.mem_iff.mp h))
    (by simp [rs, length_append]; omega)
    (fun v h => owner v (mem_append.mpr (.inl h)))
    (by
      intro v h
      rcases mem_append.mp h with h1 | h1
      · exact mem_append.mpr (.inl (owner v (mem_append.mpr (.inr h1))))
      · obtain ⟨u, hu, hvu⟩ := mem_flatMap.mp h1
        rw [lastOwner _ _ hvu]
        exact mem_append.mpr (.inr hu))
  · intro f s
    obtain ⟨sfull, sw⟩ := span_append.mp s
    rw [Nat.zero_add, hm] at sw
    have hwa_r : f wa = 2*m + 1 := sw.1
    have hwb_r : f wb = 2*m + 2 := sw.2.1
    have hfull_run : Run f 0 (2*m + 1) ((full.flatMap active).map H3Vertex.parent) := by
      have h := run_full_rows full sfull (fun x hx => by
        have hl := lens x (p.mem_iff.mp (by simp [hx]))
        simp [children, (hfull x hx).1] at hl; exact hl)
      simpa only [Nat.zero_add, hm] using h
    have pa : a.parent = wa := children_parent wa a (mem_append.mpr (.inl (by simp [ha_eq])))
    have pz1 : z1.parent = wa := children_parent wa z1 (mem_append.mpr (.inr (by simp [hzx])))
    have pz2 : z2.parent = wa := children_parent wa z2 (mem_append.mpr (.inr (by simp [hzx])))
    have pb : b.parent = wb := children_parent wb b (mem_append.mpr (.inl (by simp [hb_eq])))
    simp only [slots, map_append, map_cons, map_nil, pa, pz1, pz2, pb]
    exact hfull_run.join (.forward hwa_r (.back hwa_r (.forward hwa_r (.forward hwb_r (.nil _)))))
  · intro n f s
    obtain ⟨hr, hs⟩ := span_append.mp s
    rw [Nat.zero_add] at hs
    obtain ⟨sfull, sw⟩ := span_append.mp hr
    rw [Nat.zero_add, hm] at sw
    have hwa_r : f wa = 2*m + 1 := sw.1
    have hwb_r : f wb = 2*m + 2 := sw.2.1
    have hwa_l : label n (f wa) = m + 1 := by rw [hwa_r]; unfold label; split <;> omega
    have hwb_l : label n (f wb) = n - (m + 1) := by rw [hwb_r]; unfold label; split <;> omega
    have lzs : zs.map (label n ∘ f ∘ H3Vertex.parent) = replicate zs.length (m + 1) := by
      apply map_eq_replicate_iff.mpr
      intro v hv
      simp only [Function.comp_apply,
        children_parent wa v (mem_append.mpr (.inr (by rw [hzx]; simp [hv]))), hwa_l]
    have lts : (terminal wb).map (label n ∘ f ∘ H3Vertex.parent) =
        replicate (terminal wb).length (n - (m + 1)) := by
      apply map_eq_replicate_iff.mpr
      intro v hv
      simp only [Function.comp_apply, children_parent wb v (mem_append.mpr (.inr hv)), hwb_l]
    have rank := charges_eq hs n wt
    have ident := map_map (l := slots.flatMap third) (f := H3Vertex.parent) (g := label n ∘ f)
    rw [parents lastOwner, rank] at ident
    have hrs_len : rs.length = 2*m + 3 := by simp [rs, length_append]; omega
    rw [hrs_len] at ident
    change charges n (2*m + 3) (slots.map wt) =
      (slots.flatMap third).map (label n ∘ f ∘ H3Vertex.parent) at ident
    rw [map_append, show extra = zs ++ terminal wb from rfl, map_append, lzs, lts,
        List.append_assoc, ← ident]
    have hz1 : wt z1 = 0 := by simp [wt, zeroTerminal wa z1 (by simp [hzx])]
    have hz2 : wt z2 = 0 := by simp [wt, zeroTerminal wa z2 (by simp [hzx])]
    have hws_len : ((full.flatMap active).map wt).length % 4 = 1 := by
      rw [length_map]; exact hmod4
    have hws_e : ∀ v ∈ (full.flatMap active).map wt, 0 < v ∧ v % 2 = 0 := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      obtain ⟨r, hr, hur⟩ := mem_flatMap.mp hu
      exact (hfull r hr).2 u hur
    have hta : wt a % 2 = 1 := hodd a (by simp [ha_eq])
    have htb : wt b % 2 = 1 := hodd b (by simp [hb_eq])
    have hcore := even_shifted_rem1 n m (wt a) (wt b) ((full.flatMap active).map wt)
      hta htb hws_len hws_e
    have hadv := advance_k hcore zs.length (terminal wb).length ez ew hzb hroom'
    rw [show (2*m + 3 + 1)/2 = m + 2 by omega, show (2*m + 3)/2 = m + 1 by omega]
    simpa only [slots, map_append, map_cons, map_nil, hz1, hz2] using hadv

/-! ### `rem = 3` (`UDUL`) branch -/

private theorem even_shifted_rem3 (n k a b : Nat) (ws : List Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hlen : ws.length % 4 = 3) (he : ∀ v ∈ ws, 0 < v ∧ v % 2 = 0) :
    Reach n (k + 2) (k + 1)
      (charges n (2*k + 3) (ws ++ [a, 0, 0]) ++ replicate b (n - (k + 2*(ws.length/4) + 5))) := by
  match ws with
  | [] | [_] | [_, _] => simp at hlen
  | [e0, e1, e2] =>
    have h0 := he e0 (by simp)
    have h1 := he e1 (by simp)
    have h2 := he e2 (by simp)
    have l0 : label n (2*k + 3) = k + 2 := by unfold label; split <;> omega
    have l1 : label n (2*k + 3 + 1) = n - (k + 2) := by unfold label; split <;> omega
    have l2 : label n (2*k + 3 + 1 + 1) = k + 3 := by unfold label; split <;> omega
    have l3 : label n (2*k + 3 + 1 + 1 + 1) = n - (k + 3) := by unfold label; split <;> omega
    simp only [cons_append, nil_append, charges, l0, l1, l2, l3, replicate_zero, append_nil,
      length_cons, length_nil]
    rw [show k + 2 * ((0 + 1 + 1 + 1) / 4) + 5 = k + 5 by omega]
    -- UURUUR from (k+2, k+1) to (k+4, k+5):
    -- R at (k+3, k+5) -> oddR hb
    have s1 : Reach n (k + 3) (k + 5) (replicate b (n - (k + 5))) := by
      simpa only [append_nil] using (Reach.stop (n := n) (x := k + 4) (y := k + 5)).oddR hb
    -- UU at (k+3, k+3) -> (k+3, k+5) with e2 copies of k+3
    have s2 : Reach n (k + 3) (k + 3) (replicate e2 (k + 3) ++ replicate b (n - (k + 5))) := by
      have t := (s1.u.u).low (e2 / 2 - 1)
      rw [show (k + 3) :: (k + 3) :: replicate b (n - (k + 5)) =
            replicate 2 (k + 3) ++ replicate b (n - (k + 5)) from rfl,
          ← append_assoc, replicate_append_replicate,
          show 2 * (e2 / 2 - 1) + 2 = e2 by omega] at t
      exact t
    -- R at (k+2, k+3) -> (k+3, k+3) with a copies of n-(k+3)
    have s3 : Reach n (k + 2) (k + 3)
        (replicate a (n - (k + 3)) ++ (replicate e2 (k + 3) ++ replicate b (n - (k + 5)))) :=
      s2.oddR ha
    -- U at (k+2, k+2) -> (k+2, k+3), high (e1/2) at (k+2, k+2), U at (k+2, k+1) -> (k+2, k+2), low (e0/2-1)
    have s4 : Reach n (k + 2) (k + 1)
        (replicate (2 * (e0 / 2 - 1)) (k + 2) ++
          ((k + 2) :: (replicate (2 * (e1 / 2)) (n - (k + 2)) ++
            ((k + 2) :: (replicate a (n - (k + 3)) ++
              (replicate e2 (k + 3) ++ replicate b (n - (k + 5)))))))) :=
      (((s3.u).high (e1 / 2)).u).low (e0 / 2 - 1)
    rw [show 2 * (e1 / 2) = e1 by omega] at s4
    apply s4.reorder
    have q1 := (List.perm_middle (a := k + 2) (l₁ := replicate e1 (n - (k + 2)))
      (l₂ := replicate a (n - (k + 3)) ++
        (replicate e2 (k + 3) ++ replicate b (n - (k + 5))))).cons (k + 2)
    have q2 := q1.append_left (replicate (2 * (e0 / 2 - 1)) (k + 2))
    apply q2.trans
    have eq0 : replicate (2 * (e0 / 2 - 1)) (k + 2) ++
        ((k + 2) :: (k + 2) :: (replicate e1 (n - (k + 2)) ++
          (replicate a (n - (k + 3)) ++ (replicate e2 (k + 3) ++ replicate b (n - (k + 5)))))) =
        replicate e0 (k + 2) ++ (replicate e1 (n - (k + 2)) ++
          (replicate a (n - (k + 3)) ++ (replicate e2 (k + 3) ++ replicate b (n - (k + 5))))) := by
      have h2' : (k + 2) :: (k + 2) :: (replicate e1 (n - (k + 2)) ++
          (replicate a (n - (k + 3)) ++ (replicate e2 (k + 3) ++ replicate b (n - (k + 5))))) =
          replicate 2 (k + 2) ++ (replicate e1 (n - (k + 2)) ++
          (replicate a (n - (k + 3)) ++ (replicate e2 (k + 3) ++ replicate b (n - (k + 5))))) := rfl
      rw [h2', ← append_assoc, replicate_append_replicate, show 2 * (e0 / 2 - 1) + 2 = e0 by omega]
    rw [eq0]
    simp only [append_assoc]
    apply Perm.append_left
    apply Perm.append_left
    exact perm_append_comm_assoc (replicate a (n - (k + 3))) (replicate e2 (k + 3))
      (replicate b (n - (k + 5)))
  | e0 :: e1 :: e2 :: e3 :: rest =>
    have h0 := he e0 (by simp)
    have h1 := he e1 (by simp)
    have h2 := he e2 (by simp)
    have h3 := he e3 (by simp)
    have hrl : rest.length % 4 = 3 := by simp only [length_cons] at hlen; omega
    have hre : ∀ v ∈ rest, 0 < v ∧ v % 2 = 0 := fun v hv => he v (by simp [hv])
    have ih := even_shifted_rem3 n (k + 2) a b rest ha hb hrl hre
    have l0 : label n (2*k + 3) = k + 2 := by unfold label; split <;> omega
    have l1 : label n (2*k + 3 + 1) = n - (k + 2) := by unfold label; split <;> omega
    have l2 : label n (2*k + 3 + 1 + 1) = k + 3 := by unfold label; split <;> omega
    have l3 : label n (2*k + 3 + 1 + 1 + 1) = n - (k + 3) := by unfold label; split <;> omega
    have l4 : 2*k + 3 + 1 + 1 + 1 + 1 = 2*(k + 2) + 3 := by omega
    have hlen_eq : k + 2 + 2 * (rest.length / 4) + 5 =
        k + 2 * ((e0 :: e1 :: e2 :: e3 :: rest).length / 4) + 5 := by
      simp only [length_cons]; omega
    rw [hlen_eq] at ih
    -- UURR from (k+2, k+1) to (k+4, k+3) via Reach.four:
    have step := ih.four (e0 / 2 - 1) (e1 / 2) (e2 / 2) (e3 / 2 - 1)
    rw [show 2*(e0/2 - 1) + 2 = e0 by omega, show 2*(e1/2) = e1 by omega,
        show 2*(e2/2) = e2 by omega, show 2*(e3/2 - 1) + 2 = e3 by omega,
        show (k + 1) + 1 = k + 2 by omega, show (k + 1) + 2 = k + 3 by omega,
        show (k + 2) + 1 = k + 3 by omega] at step
    simp only [cons_append, charges, l0, l1, l2, l3, l4, append_assoc]
    simpa only [append_assoc] using step

private theorem advance_k_rem3 {n k : Nat} {ps : List Nat}
    (h : Reach n (k + 2) (k + 1) ps)
    (z w : Nat) (ez : z % 2 = 0) (ew : w % 2 = 0) (enough : 2 ≤ w) :
    Reach n k (k + 1) (replicate z (k + 1) ++ (replicate w (n - (k + 1)) ++ ps)) := by
  have t := (((h.r).low (z / 2)).high (w / 2 - 1)).r
  rw [show 2 * (z / 2) = z by omega] at t
  have u : Reach n k (k + 1)
      (replicate (2 * (w / 2 - 1) + 1) (n - (k + 1)) ++
        (replicate z (k + 1) ++ ((n - (k + 1)) :: ps))) := by
    simpa only [replicate_succ, cons_append] using t
  apply u.reorder
  have p1 : (replicate (2 * (w / 2 - 1) + 1) (n - (k + 1)) ++
      (replicate z (k + 1) ++ ((n - (k + 1)) :: ps))).Perm
      (replicate z (k + 1) ++ (replicate (2 * (w / 2 - 1) + 1) (n - (k + 1)) ++
        ((n - (k + 1)) :: ps))) :=
    perm_append_comm_assoc _ _ _
  apply p1.trans
  apply Perm.append_left
  have eq : replicate (2 * (w / 2 - 1) + 1) (n - (k + 1)) ++ ((n - (k + 1)) :: ps) =
      replicate w (n - (k + 1)) ++ ps := by
    have h1 : (n - (k + 1)) :: ps = replicate 1 (n - (k + 1)) ++ ps := rfl
    rw [h1, ← append_assoc, replicate_append_replicate,
        show 2 * (w / 2 - 1) + 1 + 1 = w by omega]
  rw [eq]

/-- Unbounded Double-Gap plan (`rem = 3`, `UDUL`): an odd number of all-even
    positive rows whose total active star count is `4*g + 3`, plus two sparse
    single-odd rows `wa, wb` with even terminal counts `≥ 2`. -/
def PlanRem3 (T : RootedH3Tree) : Prop :=
  ∃ (full : List (V T)) (wa wb : V T),
    (full ++ [wa, wb]).Perm (roots T) ∧
    full.length % 2 = 1 ∧
    (∀ r ∈ full, terminal r = [] ∧ ∀ v ∈ active r, 0 < (third v).length ∧ (third v).length % 2 = 0) ∧
    (full.flatMap active).length % 4 = 3 ∧
    (active wa).length = 1 ∧ (active wb).length = 1 ∧
    (∀ v ∈ active wa ++ active wb, (third v).length % 2 = 1) ∧
    2 ≤ (terminal wa).length ∧ 2 ≤ (terminal wb).length

theorem zero_rem3 (hc : T.centerLeaves = 0)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : PlanRem3 T) : Zero T := by
  obtain ⟨full, wa, wb, p, hfull_odd, hfull, hmod4, hwa1, hwb1, hodd, hza, hzb⟩ := plan
  obtain ⟨a, as, ha_eq⟩ := split (active wa) (by omega)
  rw [ha_eq, length_cons] at hwa1
  rw [eq_nil_of_length_eq_zero (show as.length = 0 by omega)] at ha_eq
  obtain ⟨b, bs, hb_eq⟩ := split (active wb) (by omega)
  rw [hb_eq, length_cons] at hwb1
  rw [eq_nil_of_length_eq_zero (show bs.length = 0 by omega)] at hb_eq
  obtain ⟨z1, zz, hzx⟩ := split (terminal wa) (by omega)
  rw [hzx, length_cons] at hza
  obtain ⟨z2, zs, hzz⟩ := split zz (by omega)
  rw [hzz] at hzx
  let rs := full ++ [wa, wb]
  let slots0 := full.flatMap active ++ [a, z1, z2]
  let extra := zs ++ terminal wb
  let rest := extra ++ slots0.flatMap third ++ third b
  have hlen_wa := lens wa (p.mem_iff.mp (by simp))
  have hlen_wb := lens wb (p.mem_iff.mp (by simp))
  simp only [children, ha_eq, hb_eq, hzx, length_append, length_cons, length_nil] at hlen_wa hlen_wb
  have ez : zs.length % 2 = 0 := by omega
  have ew : (terminal wb).length % 2 = 0 := by omega
  have part : ((slots0 ++ [b]) ++ extra).Perm (rs.flatMap children) := by
    have hf : full.flatMap children = full.flatMap active := by
      clear p hfull_odd hmod4
      induction full with
      | nil => rfl
      | cons r rs' ih =>
        rw [flatMap_cons, flatMap_cons, children, (hfull r (by simp)).1, append_nil,
          ih (fun x hx => hfull x (by simp [hx]))]
    simp only [rs, slots0, extra, flatMap_append, flatMap_cons, flatMap_nil, append_nil, hf]
    rw [List.append_assoc, List.append_assoc]
    apply Perm.append_left
    simp only [children, ha_eq, hb_eq, hzx, cons_append, nil_append]
    have q : (a :: z1 :: z2 :: b :: (zs ++ terminal wb)).Perm
        (a :: z1 :: z2 :: (zs ++ (b :: terminal wb))) := by
      apply Perm.cons; apply Perm.cons; apply Perm.cons
      exact perm_middle.symm
    exact q
  have no : extra.flatMap third = [] := by
    apply eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨u, hu, hm⟩ := mem_flatMap.mp hv
    rcases mem_append.mp hu with l | q
    · simp [zeroTerminal wa u (by rw [hzx]; simp [l])] at hm
    · simp [zeroTerminal wb u q] at hm
  have lp := part.flatMap_right third
  rw [flatMap_append, no, append_nil, flatMap_append, flatMap_cons, flatMap_nil, append_nil] at lp
  have fullPerm : (rs ++ slots0 ++ (b :: rest)).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    have q := (children_group rs).trans (p.flatMap_right row)
    have h1 : (rs ++ slots0 ++ (b :: rest)).Perm
        (rs ++ ((slots0 ++ [b]) ++ extra) ++ (slots0.flatMap third ++ third b)) := by
      simp only [rest, append_assoc, cons_append, nil_append]
      apply Perm.append_left
      apply Perm.append_left
      exact Perm.refl _
    have h2 : (rs ++ ((slots0 ++ [b]) ++ extra) ++ (slots0.flatMap third ++ third b)).Perm
        (rs ++ rs.flatMap children ++ (rs.flatMap children).flatMap third) := by
      simpa only [append_assoc] using (part.append lp).append_left rs
    exact h1.trans (h2.trans q)
  have nd := List.nodup_append.mp (fullPerm.symm.nodup T.nonRootVertices_nodup)
  have nd_b := List.nodup_cons.mp nd.2.1
  have size : T.numEdges = rs.length + (slots0.length + (rest.length + 1)) := by
    have := fullPerm.length_eq.symm
    simp only [T.nonRootVertices_length, length_append, length_cons] at this
    omega
  have owner (v : V T) (h : v ∈ (slots0 ++ [b]) ++ extra) : v.parent ∈ rs := by
    obtain ⟨t, ht, m⟩ := mem_flatMap.mp (part.mem_iff.mp h)
    rw [children_parent _ _ m]
    exact ht
  let m := full.length / 2
  have hm : full.length = 2*m + 1 := by omega
  apply sound (roots := rs) (vs := slots0) (m := rest.length + 1) (t := 2*m + 2)
    nd.1 size (fun v h => roots_parent v (p.mem_iff.mp h))
    (by simp [rs, length_append]; omega)
  · intro f s
    obtain ⟨sfull, sw⟩ := span_append.mp (span_append.mp s).1
    rw [Nat.zero_add, hm] at sw
    have hwa_r : f wa = 2*m + 1 := sw.1
    have hfull_run : Run f 0 (2*m + 1) ((full.flatMap active).map H3Vertex.parent) := by
      have h := run_full_rows full sfull (fun x hx => by
        have hl := lens x (p.mem_iff.mp (by simp [hx]))
        simp [children, (hfull x hx).1] at hl; exact hl)
      simpa only [Nat.zero_add, hm] using h
    have pa : a.parent = wa := children_parent wa a (mem_append.mpr (.inl (by simp [ha_eq])))
    have pz1 : z1.parent = wa := children_parent wa z1 (mem_append.mpr (.inr (by simp [hzx])))
    have pz2 : z2.parent = wa := children_parent wa z2 (mem_append.mpr (.inr (by simp [hzx])))
    simp only [slots0, map_append, map_cons, map_nil, pa, pz1, pz2]
    exact hfull_run.join (.forward hwa_r (.back hwa_r (.forward hwa_r (.nil _))))
  · intro f s
    let n := T.numEdges
    let a0 := (rs.length + slots0.length) / 2 + 1
    let c0 := (rs.length + slots0.length - (2*m + 2)) / 2 + 1
    let f0 : V T → Nat := fun x =>
      if x = .center then 0
      else if x = b then a0 + rest.length
      else label n (f x)
    have hnot_b_in_rs : ∀ x ∈ rs ++ slots0, x ≠ b := fun x hx hxb =>
      nd.2.2 x hx b (by simp) hxb
    have hknown : ∀ x ∈ rs ++ slots0, f0 x = label n (f x) := by
      intro x hx
      have hnc : x ≠ .center := (T.mem_nonRootVertices_iff x).mp
        (fullPerm.mem_iff.mp (mem_append.mpr (.inl hx)))
      simp [f0, hnc, hnot_b_in_rs x hx]
    have hcenter_not_b : b ≠ .center := (T.mem_nonRootVertices_iff b).mp
      (fullPerm.mem_iff.mp (mem_append.mpr (.inr (by simp))))
    have hb_val : f0 b = a0 + rest.length := by simp [f0, hcenter_not_b]
    have hpb : b.parent = wb := children_parent wb b (mem_append.mpr (.inl (by simp [hb_eq])))
    have hwb_in_rs : wb ∈ rs := by simp [rs]
    have hrest_parent : ∀ x ∈ rest, x.parent ∈ (rs ++ slots0) ∨ x.parent = b := by
      intro x hx
      rcases mem_append.mp hx with h1 | h1
      · rcases mem_append.mp h1 with h2 | h2
        · exact .inl (mem_append.mpr (.inl (owner x (mem_append.mpr (.inr h2)))))
        · obtain ⟨u, hu, hxu⟩ := mem_flatMap.mp h2
          rw [lastOwner _ _ hxu]
          exact .inl (mem_append.mpr (.inr hu))
      · rw [lastOwner _ _ h1]
        exact .inr rfl
    have external : ∀ x ∈ rest, x.parent ∉ rest := by
      intro x hx hmem
      rcases hrest_parent x hx with hp | hp
      · exact nd.2.2 _ hp _ (mem_cons_of_mem b hmem) rfl
      · rw [hp] at hmem; exact nd_b.1 hmem
    obtain ⟨hr, hs⟩ := span_append.mp s
    rw [Nat.zero_add] at hs
    obtain ⟨sfull, sw⟩ := span_append.mp hr
    rw [Nat.zero_add, hm] at sw
    have hwa_r : f wa = 2*m + 1 := sw.1
    have hwb_r : f wb = 2*m + 2 := sw.2.1
    have hwa_l : label n (f wa) = m + 1 := by rw [hwa_r]; unfold label; split <;> omega
    have hwb_l : label n (f wb) = n - (m + 1) := by rw [hwb_r]; unfold label; split <;> omega
    have hrs_len : rs.length = 2*m + 3 := by simp [rs, length_append]; omega
    have hslots0_len : slots0.length = (full.flatMap active).length + 3 := by
      simp [slots0, length_append]
    have hga_eq : a0 + rest.length = n - (m + 2 * ((full.flatMap active).length / 4) + 5) := by
      change (rs.length + slots0.length) / 2 + 1 + rest.length = _
      omega
    have lzs : zs.map (fun x => f0 x.parent) = replicate zs.length (m + 1) := by
      apply map_eq_replicate_iff.mpr
      intro v hv
      have hp : v.parent = wa := children_parent wa v (mem_append.mpr (.inr (by rw [hzx]; simp [hv])))
      rw [hp, hknown wa (mem_append.mpr (.inl (by simp [rs]))), hwa_l]
    have lts : (terminal wb).map (fun x => f0 x.parent) =
        replicate (terminal wb).length (n - (m + 1)) := by
      apply map_eq_replicate_iff.mpr
      intro v hv
      have hp : v.parent = wb := children_parent wb v (mem_append.mpr (.inr hv))
      rw [hp, hknown wb (mem_append.mpr (.inl hwb_in_rs)), hwb_l]
    have ltb : (third b).map (fun x => f0 x.parent) =
        replicate (wt b) (n - (m + 2 * ((full.flatMap active).length / 4) + 5)) := by
      apply map_eq_replicate_iff.mpr
      intro v hv
      rw [lastOwner b v hv, hb_val, hga_eq]
    have lslots : (slots0.flatMap third).map (fun x => f0 x.parent) =
        charges n (2*m + 3) (slots0.map wt) := by
      have hcongr : (slots0.flatMap third).map (fun x => f0 x.parent) =
          (slots0.flatMap third).map (label n ∘ f ∘ H3Vertex.parent) := by
        apply List.map_congr_left
        intro v hv
        obtain ⟨u, hu, hvu⟩ := mem_flatMap.mp hv
        simp only [Function.comp_apply, lastOwner u v hvu, hknown u (mem_append.mpr (.inr hu))]
      rw [hcongr]
      have rank := charges_eq hs n wt
      have ident := map_map (l := slots0.flatMap third) (f := H3Vertex.parent) (g := label n ∘ f)
      rw [parents lastOwner, rank, hrs_len] at ident
      exact ident.symm
    have hmap : rest.map (fun x => f0 x.parent) =
        replicate zs.length (m + 1) ++
          (replicate (terminal wb).length (n - (m + 1)) ++
            (charges n (2*m + 3) (slots0.map wt) ++
              replicate (wt b) (n - (m + 2 * ((full.flatMap active).length / 4) + 5)))) := by
      simp only [rest, extra, map_append, lzs, lts, lslots, ltb, append_assoc]
    have hz1 : wt z1 = 0 := by simp [wt, zeroTerminal wa z1 (by simp [hzx])]
    have hz2 : wt z2 = 0 := by simp [wt, zeroTerminal wa z2 (by simp [hzx])]
    have hws_len : ((full.flatMap active).map wt).length % 4 = 3 := by
      rw [length_map]; exact hmod4
    have hws_e : ∀ v ∈ (full.flatMap active).map wt, 0 < v ∧ v % 2 = 0 := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      obtain ⟨r, hr, hur⟩ := mem_flatMap.mp hu
      exact (hfull r hr).2 u hur
    have hta : wt a % 2 = 1 := hodd a (by simp [ha_eq])
    have htb : wt b % 2 = 1 := hodd b (by simp [hb_eq])
    have hcore := even_shifted_rem3 n m (wt a) (wt b) ((full.flatMap active).map wt)
      hta htb hws_len hws_e
    rw [length_map] at hcore
    have hadv := advance_k_rem3 hcore zs.length (terminal wb).length ez ew hzb
    have hreach : Reach n m (m + 1) (rest.map fun x => f0 x.parent) := by
      rw [hmap]
      simpa only [slots0, map_append, map_cons, map_nil, hz1, hz2] using hadv
    obtain ⟨g, same, filled⟩ := Reach.fill nd_b.2 external hreach
      (a := a0) (c := c0 + 1) (by omega) (by omega)
    have hkept : ∀ x ∈ rs ++ slots0, g x = label n (f x) := by
      intro x hx
      have hnot : x ∉ rest := fun hm => nd.2.2 x hx x (mem_cons_of_mem b hm) rfl
      exact (same x hnot).trans (hknown x hx)
    have hc_not_rest : H3Vertex.center ∉ rest := fun hm =>
      (T.mem_nonRootVertices_iff _).mp
        (fullPerm.mem_iff.mp (mem_append.mpr (.inr (mem_cons_of_mem b hm)))) rfl
    refine ⟨g, by rw [same _ hc_not_rest]; simp [f0],
      fun x hx => hkept x (mem_append.mpr (.inl hx)),
      fun x hx => ⟨hkept x (mem_append.mpr (.inr hx)),
        hkept x.parent (mem_append.mpr (.inl (owner x (mem_append.mpr (.inl (mem_append.mpr (.inl hx)))))))⟩,
      ?_⟩
    have hat_b : IntervalCover.At g (n - (m + 1)) (a0 + rest.length) := by
      refine ⟨b, ?_, ?_⟩
      · rw [same b nd_b.1, hb_val]
      · rw [hpb, hkept wb (mem_append.mpr (.inl hwb_in_rs)), hwb_l]
    exact SD62.left hat_b (by dsimp only [a0, c0, n]; omega) filled

/-- Unified unbounded Double-Gap plan covering BOTH `rem = 1` (`UDUR`) and
    `rem = 3` (`UDUL`) — i.e., 100% of odd-count all-even positive rows plus
    two sparse single-odd rows with even terminal counts `≥ 2`. -/
def PlanAll (T : RootedH3Tree) : Prop :=
  ∃ (full : List (V T)) (wa wb : V T),
    (full ++ [wa, wb]).Perm (roots T) ∧
    full.length % 2 = 1 ∧
    (∀ r ∈ full, terminal r = [] ∧ ∀ v ∈ active r, 0 < (third v).length ∧ (third v).length % 2 = 0) ∧
    (active wa).length = 1 ∧ (active wb).length = 1 ∧
    (∀ v ∈ active wa ++ active wb, (third v).length % 2 = 1) ∧
    2 ≤ (terminal wa).length ∧ 2 ≤ (terminal wb).length ∧
    ((full.flatMap active).length % 4 = 3 ∨ (terminal wa).length = 2 ∨ 4 ≤ (terminal wb).length)

private theorem flatMap_mod2 (full : List (V T))
    (he : ∀ r ∈ full, (active r).length % 2 = 1) :
    (full.flatMap active).length % 2 = full.length % 2 := by
  induction full with
  | nil => simp
  | cons r rs ih =>
    have hr := he r (by simp)
    have hih := ih (fun x hx => he x (by simp [hx]))
    simp only [flatMap_cons, length_append, length_cons]
    omega

theorem zero_all (hc : T.centerLeaves = 0)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : PlanAll T) : Zero T := by
  obtain ⟨full, wa, wb, p, hfull_odd, hfull, hwa1, hwb1, hodd, hza, hzb, hcond⟩ := plan
  have hodd_sum : (full.flatMap active).length % 2 = 1 := by
    rw [flatMap_mod2 full (fun r hr => by
      have hl := lens r (p.mem_iff.mp (by simp [hr]))
      simp [children, (hfull r hr).1] at hl
      exact hl), hfull_odd]
  have hmod : (full.flatMap active).length % 4 = 1 ∨ (full.flatMap active).length % 4 = 3 := by
    omega
  rcases hmod with h1 | h3
  · have hroom : (terminal wa).length = 2 ∨ 4 ≤ (terminal wb).length := by
      rcases hcond with h3' | hr
      · omega
      · exact hr
    exact zero hc lens ⟨full, wa, wb, p, hfull_odd, hfull, h1, hwa1, hwb1, hodd, hza, hzb, hroom⟩
  · exact zero_rem3 hc lens ⟨full, wa, wb, p, hfull_odd, hfull, h3, hwa1, hwb1, hodd, hza, hzb⟩

end DoubleGapExt

theorem four_double_gap_ext (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : DoubleGapExt.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 _ odd => DoubleGapExt.zero h0 odd plan)

theorem four_double_gap_ext_rem3 (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : DoubleGapExt.PlanRem3 {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 _ odd => DoubleGapExt.zero_rem3 h0 odd plan)

theorem four_double_gap_ext_all (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : DoubleGapExt.PlanAll {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 _ odd => DoubleGapExt.zero_all h0 odd plan)

/-! ### Non-vacuity check on a concrete `rem = 3` `Diam6Tree` -/

/-- Concrete `rem = 3` (`UDUL`) tree: `[]×4, [2,2,2], [0,0,1], [0,0,1]`. -/
def doubleGapExtRem3Example : Diam6Tree where
  branchesA := [
    ⟨0, [2, 2, 2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

theorem doubleGapExtRem3Example_result : Result doubleGapExtRem3Example := by
  apply four_double_gap_ext_rem3 doubleGapExtRem3Example ⟨by decide, by decide⟩ rfl
  refine ⟨[H3Vertex.aRoot ⟨0, by decide⟩],
    H3Vertex.aRoot ⟨1, by decide⟩, H3Vertex.aRoot ⟨2, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Perm.refl _
  · decide
  · intro r hr; simp at hr; subst hr; exact ⟨rfl, by decide⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end GracefulDiam6.SD62