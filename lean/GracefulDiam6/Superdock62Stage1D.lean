import GracefulDiam6.Superdock62DoubleGap

/-! Unbounded `Stage1D` dual-phase (`URULUR` / `UUR`+`UURDR`) theorem for arbitrary
    odd `D = 2*h + 1 ≥ 5` (`h ≥ 2`): one all-even positive row `E` (any odd length,
    both `rem = 1` phase 0 and `rem = 3` phase 1) plus `2*h` sparse single-odd rows
    `[0^z_i, odd_i]` with even `z_i ≥ 2` (and one `z_ret ≥ 4` when `h ≥ 4`), with
    `r = 4` direct center leaves. -/
namespace GracefulDiam6.SD62
open Ranks
namespace Stage1D
open List
variable {T : RootedH3Tree}

private abbrev wt (x : V T) := (third x).length

/-! ### 1. Extra `Reach` primitives (`oddD`, `oddL`, `twoU`, `twoD`, `twoR`, `twoL`) -/

private theorem oddD {n x y a : Nat} {ps : List Nat}
    (h : Reach n x y ps) (ha : a % 2 = 1) :
    Reach n x (y + 1) (replicate a x ++ ps) := by
  have t := (h.d).low (a / 2)
  rw [show x :: ps = replicate 1 x ++ ps from rfl, ← append_assoc,
      replicate_append_replicate, show 2 * (a / 2) + 1 = a by omega] at t
  exact t

private theorem oddL {n x y a : Nat} {ps : List Nat}
    (h : Reach n x y ps) (ha : a % 2 = 1) :
    Reach n (x + 1) y (replicate a (n - y) ++ ps) := by
  have t := (h.l).high (a / 2)
  rw [show (n - y) :: ps = replicate 1 (n - y) ++ ps from rfl, ← append_assoc,
      replicate_append_replicate, show 2 * (a / 2) + 1 = a by omega] at t
  exact t

private theorem twoU {n x y a : Nat} {ps : List Nat}
    (h : Reach n x (y + 2) ps) (ha : 2 ≤ a ∧ a % 2 = 0) :
    Reach n x y (replicate a x ++ ps) := by
  have t := (h.u.u).low (a / 2 - 1)
  rw [show x :: x :: ps = replicate 2 x ++ ps from rfl, ← append_assoc,
      replicate_append_replicate, show 2 * (a / 2 - 1) + 2 = a by omega] at t
  exact t

private theorem twoD {n x y a : Nat} {ps : List Nat}
    (h : Reach n x y ps) (ha : 2 ≤ a ∧ a % 2 = 0) :
    Reach n x (y + 2) (replicate a x ++ ps) := by
  have t := (h.d.d).low (a / 2 - 1)
  rw [show x :: x :: ps = replicate 2 x ++ ps from rfl, ← append_assoc,
      replicate_append_replicate, show 2 * (a / 2 - 1) + 2 = a by omega] at t
  exact t

private theorem twoR {n x y a : Nat} {ps : List Nat}
    (h : Reach n (x + 2) y ps) (ha : 2 ≤ a ∧ a % 2 = 0) :
    Reach n x y (replicate a (n - y) ++ ps) := by
  have t := (h.r.r).high (a / 2 - 1)
  rw [show (n - y) :: (n - y) :: ps = replicate 2 (n - y) ++ ps from rfl, ← append_assoc,
      replicate_append_replicate, show 2 * (a / 2 - 1) + 2 = a by omega] at t
  exact t

private theorem twoL {n x y a : Nat} {ps : List Nat}
    (h : Reach n x y ps) (ha : 2 ≤ a ∧ a % 2 = 0) :
    Reach n (x + 2) y (replicate a (n - y) ++ ps) := by
  have t := (h.l.l).high (a / 2 - 1)
  rw [show (n - y) :: (n - y) :: ps = replicate 2 (n - y) ++ ps from rfl, ← append_assoc,
      replicate_append_replicate, show 2 * (a / 2 - 1) + 2 = a by omega] at t
  exact t

private theorem charges_append (n i : Nat) (xs ys : List Nat) :
    charges n i (xs ++ ys) = charges n i xs ++ charges n (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [charges]
  | cons x xs ih =>
    simp only [cons_append, charges, ih, length_cons, append_assoc]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

/-! ### 2. Dual-phase `Stage1D` tail (`E` of any odd length + 4 odd stars `o3, o2, o1, o0`) -/

/-- Phase 0 ending (`URULUR`): from `(Y + 1, Y)` consuming `[e0, o3, o2, o1]` at
    ranks `2*Y + 1, ..., 2*Y + 4` plus `o0` at label `n - (Y + 3)`. -/
private theorem stage1d_end_phase0 (n Y e0 o3 o2 o1 o0 : Nat)
    (he0 : 0 < e0 ∧ e0 % 2 = 0)
    (ho3 : o3 % 2 = 1) (ho2 : o2 % 2 = 1) (ho1 : o1 % 2 = 1) (ho0 : o0 % 2 = 1) :
    Reach n (Y + 1) Y
      (replicate e0 (Y + 1) ++ (replicate o3 (n - (Y + 1)) ++ (replicate o2 (Y + 2) ++
        (replicate o1 (n - (Y + 2)) ++ replicate o0 (n - (Y + 3)))))) := by
  have s1 : Reach n (Y + 1) (Y + 3) (replicate o0 (n - (Y + 3))) := by
    simpa only [append_nil] using (Reach.stop (n := n) (x := Y + 2) (y := Y + 3)).oddR ho0
  have s2 : Reach n (Y + 1) (Y + 2)
      (replicate (2 * (e0 / 2 - 1)) (Y + 1) ++ ((Y + 1) :: replicate o0 (n - (Y + 3)))) :=
    (s1.u).low (e0 / 2 - 1)
  have s3 : Reach n (Y + 2) (Y + 2)
      (replicate o1 (n - (Y + 2)) ++
        (replicate (2 * (e0 / 2 - 1)) (Y + 1) ++ ((Y + 1) :: replicate o0 (n - (Y + 3))))) :=
    oddL s2 ho1
  have s4 : Reach n (Y + 2) (Y + 1)
      (replicate o2 (Y + 2) ++ (replicate o1 (n - (Y + 2)) ++
        (replicate (2 * (e0 / 2 - 1)) (Y + 1) ++ ((Y + 1) :: replicate o0 (n - (Y + 3)))))) :=
    s3.oddU ho2
  have s5 : Reach n (Y + 1) (Y + 1)
      (replicate o3 (n - (Y + 1)) ++ (replicate o2 (Y + 2) ++ (replicate o1 (n - (Y + 2)) ++
        (replicate (2 * (e0 / 2 - 1)) (Y + 1) ++ ((Y + 1) :: replicate o0 (n - (Y + 3))))))) :=
    s4.oddR ho3
  have s6 := s5.u
  apply s6.reorder
  have heq : replicate (2 * (e0 / 2 - 1)) (Y + 1) ++ ((Y + 1) :: replicate o0 (n - (Y + 3))) =
      replicate (2 * (e0 / 2 - 1) + 1) (Y + 1) ++ replicate o0 (n - (Y + 3)) := by
    rw [show (Y + 1) :: replicate o0 (n - (Y + 3)) =
          replicate 1 (Y + 1) ++ replicate o0 (n - (Y + 3)) from rfl,
        ← append_assoc, replicate_append_replicate]
  rw [heq]
  have p1 : (replicate o3 (n - (Y + 1)) ++ (replicate o2 (Y + 2) ++ (replicate o1 (n - (Y + 2)) ++
      (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1) ++ replicate o0 (n - (Y + 3)))))).Perm
      (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1) ++ (replicate o3 (n - (Y + 1)) ++
        (replicate o2 (Y + 2) ++ (replicate o1 (n - (Y + 2)) ++ replicate o0 (n - (Y + 3)))))) := by
    have q1 := perm_append_comm_assoc (replicate o1 (n - (Y + 2)))
      (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1)) (replicate o0 (n - (Y + 3)))
    have q2 := (q1.append_left (replicate o2 (Y + 2))).trans
      (perm_append_comm_assoc (replicate o2 (Y + 2)) (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1)) _)
    exact (q2.append_left (replicate o3 (n - (Y + 1)))).trans
      (perm_append_comm_assoc (replicate o3 (n - (Y + 1))) (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1)) _)
  have p2 := p1.cons (Y + 1)
  have he0' : (Y + 1) :: (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1) ++
      (replicate o3 (n - (Y + 1)) ++ (replicate o2 (Y + 2) ++
        (replicate o1 (n - (Y + 2)) ++ replicate o0 (n - (Y + 3)))))) =
      replicate e0 (Y + 1) ++ (replicate o3 (n - (Y + 1)) ++ (replicate o2 (Y + 2) ++
        (replicate o1 (n - (Y + 2)) ++ replicate o0 (n - (Y + 3))))) := by
    rw [show (Y + 1) :: (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1) ++ _) =
          replicate 1 (Y + 1) ++ (replicate (2 * (e0 / 2 - 1) + 1) (Y + 1) ++ _) from rfl,
        ← append_assoc, replicate_append_replicate,
        show 1 + (2 * (e0 / 2 - 1) + 1) = e0 by omega]
  rwa [he0'] at p2

/-- Phase 1 ending (`UUR` + `UURDR`): from `(Y + 1, Y)` consuming `[e0, e1, e2, o3, o2, o1]`
    at ranks `2*Y + 1, ..., 2*Y + 6` plus `o0` at label `n - (Y + 4)`. -/
private theorem stage1d_end_phase1 (n Y e0 e1 e2 o3 o2 o1 o0 : Nat)
    (he0 : 0 < e0 ∧ e0 % 2 = 0) (he1 : 0 < e1 ∧ e1 % 2 = 0) (he2 : 0 < e2 ∧ e2 % 2 = 0)
    (ho3 : o3 % 2 = 1) (ho2 : o2 % 2 = 1) (ho1 : o1 % 2 = 1) (ho0 : o0 % 2 = 1) :
    Reach n (Y + 1) Y
      (replicate e0 (Y + 1) ++ (replicate e1 (n - (Y + 1)) ++ (replicate e2 (Y + 2) ++
        (replicate o3 (n - (Y + 2)) ++ (replicate o2 (Y + 3) ++
          (replicate o1 (n - (Y + 3)) ++ replicate o0 (n - (Y + 4)))))))) := by
  have s1 : Reach n (Y + 3) (Y + 3) (replicate o1 (n - (Y + 3))) := by
    simpa only [append_nil] using (Reach.stop (n := n) (x := Y + 4) (y := Y + 3)).oddR ho1
  have s2 : Reach n (Y + 3) (Y + 4) (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3))) :=
    oddD s1 ho2
  have s3 : Reach n (Y + 2) (Y + 4)
      (replicate o0 (n - (Y + 4)) ++ (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3)))) :=
    s2.oddR ho0
  have s4 : Reach n (Y + 2) (Y + 2)
      (replicate e2 (Y + 2) ++ (replicate o0 (n - (Y + 4)) ++
        (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3))))) :=
    twoU s3 (by omega)
  have s5 : Reach n (Y + 1) (Y + 2)
      (replicate o3 (n - (Y + 2)) ++ (replicate e2 (Y + 2) ++ (replicate o0 (n - (Y + 4)) ++
        (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3)))))) :=
    s4.oddR ho3
  have s6 : Reach n (Y + 1) Y
      (replicate (2 * (e0 / 2 - 1)) (Y + 1) ++
        ((Y + 1) :: (replicate (2 * (e1 / 2)) (n - (Y + 1)) ++
          ((Y + 1) :: (replicate o3 (n - (Y + 2)) ++ (replicate e2 (Y + 2) ++
            (replicate o0 (n - (Y + 4)) ++ (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3)))))))))) :=
    (((s5.u).high (e1 / 2)).u).low (e0 / 2 - 1)
  rw [show 2 * (e1 / 2) = e1 by omega] at s6
  apply s6.reorder
  have q1 := (List.perm_middle (a := Y + 1) (l₁ := replicate e1 (n - (Y + 1)))
    (l₂ := replicate o3 (n - (Y + 2)) ++ (replicate e2 (Y + 2) ++
      (replicate o0 (n - (Y + 4)) ++ (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3))))))).cons (Y + 1)
  have q2 := q1.append_left (replicate (2 * (e0 / 2 - 1)) (Y + 1))
  apply q2.trans
  have eq0 : replicate (2 * (e0 / 2 - 1)) (Y + 1) ++
      ((Y + 1) :: (Y + 1) :: (replicate e1 (n - (Y + 1)) ++
        (replicate o3 (n - (Y + 2)) ++ (replicate e2 (Y + 2) ++
          (replicate o0 (n - (Y + 4)) ++ (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3)))))))) =
      replicate e0 (Y + 1) ++ (replicate e1 (n - (Y + 1)) ++
        (replicate o3 (n - (Y + 2)) ++ (replicate e2 (Y + 2) ++
          (replicate o0 (n - (Y + 4)) ++ (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3))))))) := by
    have h2' : (Y + 1) :: (Y + 1) :: (replicate e1 (n - (Y + 1)) ++
        (replicate o3 (n - (Y + 2)) ++ (replicate e2 (Y + 2) ++
          (replicate o0 (n - (Y + 4)) ++ (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3))))))) =
        replicate 2 (Y + 1) ++ (replicate e1 (n - (Y + 1)) ++
        (replicate o3 (n - (Y + 2)) ++ (replicate e2 (Y + 2) ++
          (replicate o0 (n - (Y + 4)) ++ (replicate o2 (Y + 3) ++ replicate o1 (n - (Y + 3))))))) := rfl
    rw [h2', ← append_assoc, replicate_append_replicate, show 2 * (e0 / 2 - 1) + 2 = e0 by omega]
  rw [eq0]
  apply Perm.append_left
  apply Perm.append_left
  apply (perm_append_comm_assoc (replicate o3 (n - (Y + 2))) (replicate e2 (Y + 2)) _).trans
  apply Perm.append_left
  apply Perm.append_left
  exact (perm_append_comm_assoc (replicate o0 (n - (Y + 4))) (replicate o2 (Y + 3))
    (replicate o1 (n - (Y + 3)))).trans
    ((perm_append_comm (l₁ := replicate o0 (n - (Y + 4))) (l₂ := replicate o1 (n - (Y + 3)))).append_left _)

/-- Arbitrary odd-length all-even positive row `es` + 4 odd stars `o3, o2, o1, o0`. -/
private theorem stage1d_even_tail (n Y o3 o2 o1 o0 : Nat) (es : List Nat)
    (hlen : es.length % 2 = 1) (he : ∀ v ∈ es, 0 < v ∧ v % 2 = 0)
    (ho3 : o3 % 2 = 1) (ho2 : o2 % 2 = 1) (ho1 : o1 % 2 = 1) (ho0 : o0 % 2 = 1) :
    Reach n (Y + 1) Y
      (charges n (2 * Y + 1) (es ++ [o3, o2, o1]) ++
        replicate o0 (n - (Y + 2 + (es.length + 1) / 2))) := by
  match es with
  | [] => simp at hlen
  | [e0] =>
    have h0 := he e0 (by simp)
    have l0 : label n (2 * Y + 1) = Y + 1 := by unfold label; split <;> omega
    have l1 : label n (2 * Y + 1 + 1) = n - (Y + 1) := by unfold label; split <;> omega
    have l2 : label n (2 * Y + 1 + 1 + 1) = Y + 2 := by unfold label; split <;> omega
    have l3 : label n (2 * Y + 1 + 1 + 1 + 1) = n - (Y + 2) := by unfold label; split <;> omega
    simp only [cons_append, nil_append, charges, l0, l1, l2, l3, length_cons, length_nil,
      append_nil, append_assoc]
    rw [show Y + 2 + (0 + 1 + 1) / 2 = Y + 3 by omega]
    exact stage1d_end_phase0 n Y e0 o3 o2 o1 o0 h0 ho3 ho2 ho1 ho0
  | [_, _] => simp at hlen
  | [e0, e1, e2] =>
    have h0 := he e0 (by simp)
    have h1 := he e1 (by simp)
    have h2 := he e2 (by simp)
    have l0 : label n (2 * Y + 1) = Y + 1 := by unfold label; split <;> omega
    have l1 : label n (2 * Y + 1 + 1) = n - (Y + 1) := by unfold label; split <;> omega
    have l2 : label n (2 * Y + 1 + 1 + 1) = Y + 2 := by unfold label; split <;> omega
    have l3 : label n (2 * Y + 1 + 1 + 1 + 1) = n - (Y + 2) := by unfold label; split <;> omega
    have l4 : label n (2 * Y + 1 + 1 + 1 + 1 + 1) = Y + 3 := by unfold label; split <;> omega
    have l5 : label n (2 * Y + 1 + 1 + 1 + 1 + 1 + 1) = n - (Y + 3) := by unfold label; split <;> omega
    simp only [cons_append, nil_append, charges, l0, l1, l2, l3, l4, l5, length_cons, length_nil,
      append_nil, append_assoc]
    rw [show Y + 2 + (0 + 1 + 1 + 1 + 1) / 2 = Y + 4 by omega]
    exact stage1d_end_phase1 n Y e0 e1 e2 o3 o2 o1 o0 h0 h1 h2 ho3 ho2 ho1 ho0
  | e0 :: e1 :: e2 :: e3 :: rest =>
    have h0 := he e0 (by simp)
    have h1 := he e1 (by simp)
    have h2 := he e2 (by simp)
    have h3 := he e3 (by simp)
    have hrl : rest.length % 2 = 1 := by simp only [length_cons] at hlen; omega
    have hre : ∀ v ∈ rest, 0 < v ∧ v % 2 = 0 := fun v hv => he v (by simp [hv])
    have ih := stage1d_even_tail n (Y + 2) o3 o2 o1 o0 rest hrl hre ho3 ho2 ho1 ho0
    have l0 : label n (2 * Y + 1) = Y + 1 := by unfold label; split <;> omega
    have l1 : label n (2 * Y + 1 + 1) = n - (Y + 1) := by unfold label; split <;> omega
    have l2 : label n (2 * Y + 1 + 1 + 1) = Y + 2 := by unfold label; split <;> omega
    have l3 : label n (2 * Y + 1 + 1 + 1 + 1) = n - (Y + 2) := by unfold label; split <;> omega
    have l4 : 2 * Y + 1 + 1 + 1 + 1 + 1 = 2 * (Y + 2) + 1 := by omega
    have hlen_eq : Y + 2 + 2 + (rest.length + 1) / 2 =
        Y + 2 + ((e0 :: e1 :: e2 :: e3 :: rest).length + 1) / 2 := by
      simp only [length_cons]; omega
    rw [hlen_eq] at ih
    have step := ih.four (e0 / 2 - 1) (e1 / 2) (e2 / 2) (e3 / 2 - 1)
    rw [show 2 * (e0 / 2 - 1) + 2 = e0 by omega, show 2 * (e1 / 2) = e1 by omega,
        show 2 * (e2 / 2) = e2 by omega, show 2 * (e3 / 2 - 1) + 2 = e3 by omega,
        show Y + 1 + 1 = Y + 2 by omega] at step
    simp only [cons_append, charges, l0, l1, l2, l3, l4, append_assoc]
    simpa only [append_assoc] using step

/-! ### 3. Prefix odd-star climb (`UR` repeated `k` times) -/

private theorem stage1d_prefix_odd (n Y : Nat) (os : List Nat) (ps : List Nat)
    (heven : os.length % 2 = 0) (hodd : ∀ v ∈ os, v % 2 = 1)
    (tail : Reach n (Y + os.length / 2 + 1) (Y + os.length / 2) ps) :
    Reach n (Y + 1) Y (charges n (2 * Y + 1) os ++ ps) := by
  match os with
  | [] => simpa only [length_nil, Nat.zero_div, Nat.add_zero, charges, nil_append] using tail
  | [_] => simp at heven
  | a :: b :: rest =>
    have ha : a % 2 = 1 := hodd a (by simp)
    have hb : b % 2 = 1 := hodd b (by simp)
    have hrl : rest.length % 2 = 0 := by simp only [length_cons] at heven; omega
    have hro : ∀ v ∈ rest, v % 2 = 1 := fun v hv => hodd v (by simp [hv])
    have tail' : Reach n (Y + 1 + rest.length / 2 + 1) (Y + 1 + rest.length / 2) ps := by
      simpa only [length_cons, show Y + 1 + rest.length / 2 = Y + (rest.length + 1 + 1) / 2 by omega]
        using tail
    have ih := stage1d_prefix_odd n (Y + 1) rest ps hrl hro tail'
    have l0 : label n (2 * Y + 1) = Y + 1 := by unfold label; split <;> omega
    have l1 : label n (2 * Y + 1 + 1) = n - (Y + 1) := by unfold label; split <;> omega
    have l2 : 2 * Y + 1 + 1 + 1 = 2 * (Y + 1) + 1 := by omega
    simp only [charges, l0, l1, l2, append_assoc]
    exact (ih.oddR hb).oddU ha

/-! ### 4. Terminal-leaf excursions (`DURR` for `h = 2`, `DRDDLL + (LD)^k + (UR)^k + UURURR` for `h ≥ 3`) -/

/-- `h = 2` (`m_below = 0`): `DURR` from `(1, 2)` to `(3, 2)`. -/
private theorem stage1d_excursion_h2 (n z3 z2 z1 z0 : Nat) (ps : List Nat)
    (hz3 : 2 ≤ z3 ∧ z3 % 2 = 0) (hz2 : 2 ≤ z2 ∧ z2 % 2 = 0)
    (hz1 : 2 ≤ z1 ∧ z1 % 2 = 0) (hz0 : 2 ≤ z0 ∧ z0 % 2 = 0)
    (tail : Reach n 3 2 ps) :
    Reach n 1 2
      (replicate z3 1 ++ (replicate z2 (n - 1) ++
        (replicate z1 2 ++ (replicate z0 (n - 2) ++ ps)))) := by
  have s1 : Reach n 1 2
      ((n - 2) :: (replicate (2 * (z0 / 2 - 1)) (n - 2) ++
        (replicate (2 * (z1 / 2)) 2 ++ ((n - 2) :: ps)))) :=
    (((tail.r).low (z1 / 2)).high (z0 / 2 - 1)).r
  rw [show 2 * (z1 / 2) = z1 by omega] at s1
  have s1' : Reach n 1 2 (replicate z1 2 ++ (replicate z0 (n - 2) ++ ps)) := by
    apply s1.reorder
    have q1 := (List.perm_middle (a := n - 2) (l₁ := replicate z1 2) (l₂ := ps)).append_left
      (replicate (2 * (z0 / 2 - 1)) (n - 2))
    have q2 := q1.cons (n - 2)
    apply q2.trans
    have heq : (n - 2) :: (replicate (2 * (z0 / 2 - 1)) (n - 2) ++
        ((n - 2) :: (replicate z1 2 ++ ps))) =
        replicate z0 (n - 2) ++ (replicate z1 2 ++ ps) := by
      have q3 : replicate (2 * (z0 / 2 - 1)) (n - 2) ++ ((n - 2) :: (replicate z1 2 ++ ps)) =
          replicate (2 * (z0 / 2 - 1) + 1) (n - 2) ++ (replicate z1 2 ++ ps) := by
        rw [show (n - 2) :: (replicate z1 2 ++ ps) =
              replicate 1 (n - 2) ++ (replicate z1 2 ++ ps) from rfl,
            ← append_assoc, replicate_append_replicate]
      rw [q3, show (n - 2) :: (replicate (2 * (z0 / 2 - 1) + 1) (n - 2) ++ _) =
            replicate 1 (n - 2) ++ (replicate (2 * (z0 / 2 - 1) + 1) (n - 2) ++ _) from rfl,
          ← append_assoc, replicate_append_replicate,
          show 1 + (2 * (z0 / 2 - 1) + 1) = z0 by omega]
    rw [heq]
    exact perm_append_comm_assoc _ _ _
  have s2 : Reach n 1 2
      (1 :: (replicate (2 * (z3 / 2 - 1)) 1 ++
        (replicate (2 * (z2 / 2)) (n - 1) ++
          (1 :: (replicate z1 2 ++ (replicate z0 (n - 2) ++ ps)))))) :=
    (((s1'.u).high (z2 / 2)).low (z3 / 2 - 1)).d
  rw [show 2 * (z2 / 2) = z2 by omega] at s2
  apply s2.reorder
  have q1 := (List.perm_middle (a := 1) (l₁ := replicate z2 (n - 1))
    (l₂ := replicate z1 2 ++ (replicate z0 (n - 2) ++ ps))).append_left
    (replicate (2 * (z3 / 2 - 1)) 1)
  have q2 := q1.cons 1
  apply q2.trans
  have heq : 1 :: (replicate (2 * (z3 / 2 - 1)) 1 ++
      (1 :: (replicate z2 (n - 1) ++ (replicate z1 2 ++ (replicate z0 (n - 2) ++ ps))))) =
      replicate z3 1 ++ (replicate z2 (n - 1) ++ (replicate z1 2 ++ (replicate z0 (n - 2) ++ ps))) := by
    let tail0 := replicate z2 (n - 1) ++ (replicate z1 2 ++ (replicate z0 (n - 2) ++ ps))
    change 1 :: (replicate (2 * (z3 / 2 - 1)) 1 ++ (1 :: tail0)) = replicate z3 1 ++ tail0
    have q3 : replicate (2 * (z3 / 2 - 1)) 1 ++ (1 :: tail0) =
        replicate (2 * (z3 / 2 - 1) + 1) 1 ++ tail0 := by
      rw [show 1 :: tail0 = replicate 1 1 ++ tail0 from rfl,
          ← append_assoc, replicate_append_replicate]
    rw [q3, show 1 :: (replicate (2 * (z3 / 2 - 1) + 1) 1 ++ tail0) =
          replicate 1 1 ++ (replicate (2 * (z3 / 2 - 1) + 1) 1 ++ tail0) from rfl,
        ← append_assoc, replicate_append_replicate,
        show 1 + (2 * (z3 / 2 - 1) + 1) = z3 by omega]
  rw [heq]

private theorem list_split_last2 {α : Type} (zs : List α) (k : Nat) (hlen : zs.length = 2 * k + 2) :
    zs = zs.take (2 * k) ++ [zs[2 * k]'(by omega), zs[2 * k + 1]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    by_cases hi : i < 2 * k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen_t : (zs.take (2 * k)).length = 2 * k := by simp; omega
      have hi' : i = 2 * k ∨ i = 2 * k + 1 := by omega
      rcases hi' with rfl | rfl
      · simp [hlen_t]
      · simp [hlen_t]

/-- Retreat loop `(LD)^k + (UR)^k` from `(k + 1, k)` down to `(1, 0)` and back
    to `(k + 1, k)`. Consumes `charges n 0 zs` (`zs.length = 2*k`, all even `≥ 2`)
    plus `2` copies of `n - k` when `k ≥ 1`. -/
private theorem stage1d_retreat (n k : Nat) (zs : List Nat) (ps : List Nat)
    (hlen : zs.length = 2 * k)
    (hz : ∀ v ∈ zs, 2 ≤ v ∧ v % 2 = 0)
    (tail : Reach n (k + 1) k ps) :
    Reach n (k + 1) k (replicate (if k = 0 then 0 else 2) (n - k) ++ (charges n 0 zs ++ ps)) := by
  induction k generalizing zs ps with
  | zero =>
    cases zs with
    | nil => simpa only [↓reduceIte, replicate_zero, nil_append, charges] using tail
    | cons _ _ => simp at hlen
  | succ k ih =>
    let init := zs.take (2 * k)
    let za := zs[2 * k]'(by omega)
    let zb := zs[2 * k + 1]'(by omega)
    have hzs_eq : zs = init ++ [za, zb] := list_split_last2 zs k (by omega)
    have hinit_len : init.length = 2 * k := by simp [init]; omega
    have hinit_z : ∀ v ∈ init, 2 ≤ v ∧ v % 2 = 0 := fun v hv => hz v (by rw [hzs_eq]; simp [hv])
    have hza : 2 ≤ za ∧ za % 2 = 0 := hz za (by rw [hzs_eq]; simp)
    have hzb : 2 ≤ zb ∧ zb % 2 = 0 := hz zb (by rw [hzs_eq]; simp)
    have t1 : Reach n (k + 1) k ((k + 1) :: ((n - (k + 1)) :: ps)) := (tail.r).u
    have t2 := ih init _ hinit_len hinit_z t1
    have t3 : Reach n (k + 1) k
        (replicate za (n - k) ++ (charges n 0 init ++ ((k + 1) :: ((n - (k + 1)) :: ps)))) := by
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, replicate_zero, nil_append] at t2
        have s := t2.high (za / 2)
        rwa [show 2 * (za / 2) = za by omega] at s
      · simp only [hk, ↓reduceIte] at t2
        have s := t2.high (za / 2 - 1)
        rw [← append_assoc, replicate_append_replicate,
            show 2 * (za / 2 - 1) + 2 = za by omega] at s
        exact s
    have t4 := ((t3.low (zb / 2 - 1)).d).l
    apply t4.reorder
    rw [hzs_eq, charges_append, hinit_len, Nat.zero_add]
    have l0 : label n (2 * k) = n - k := by unfold label; split <;> omega
    have l1 : label n (2 * k + 1) = k + 1 := by unfold label; split <;> omega
    simp only [charges, l0, l1, append_nil, show (k + 1 = 0) = False by simp, ↓reduceIte]
    -- Reorder `(n-(k+1)) :: (k+1) :: replicate (2*(zb/2-1)) (k+1) ++ (replicate za (n-k) ++ (charges n 0 init ++ (k+1) :: (n-(k+1)) :: ps))`
    -- to `replicate 2 (n-(k+1)) ++ (charges n 0 init ++ (replicate za (n-k) ++ replicate zb (k+1)) ++ ps)`
    have hstep1 : ((n - (k + 1)) :: (k + 1) :: (replicate (2 * (zb / 2 - 1)) (k + 1) ++
        (replicate za (n - k) ++ (charges n 0 init ++ ((k + 1) :: ((n - (k + 1)) :: ps)))))).Perm
        (replicate 2 (n - (k + 1)) ++ (replicate zb (k + 1) ++
          (replicate za (n - k) ++ (charges n 0 init ++ ps)))) := by
      have p1 := (List.perm_middle (a := k + 1)
        (l₁ := replicate za (n - k) ++ charges n 0 init)
        (l₂ := (n - (k + 1)) :: ps)).append_left (replicate (2 * (zb / 2 - 1)) (k + 1))
      have p2 := (p1.cons (k + 1)).cons (n - (k + 1))
      rw [← append_assoc (replicate za (n - k))]
      apply p2.trans
      rw [show (k + 1) :: (replicate (2 * (zb / 2 - 1)) (k + 1) ++
            ((k + 1) :: ((replicate za (n - k) ++ charges n 0 init) ++ ((n - (k + 1)) :: ps)))) =
            (replicate 1 (k + 1) ++ replicate (2 * (zb / 2 - 1)) (k + 1)) ++
              (replicate 1 (k + 1) ++ ((replicate za (n - k) ++ charges n 0 init) ++ ((n - (k + 1)) :: ps)))
            by simp [append_assoc],
          replicate_append_replicate, append_assoc, ← append_assoc (replicate _ _),
          replicate_append_replicate, show 1 + 2 * (zb / 2 - 1) + 1 = zb by omega]
      have p3 := (List.perm_middle (a := n - (k + 1))
        (l₁ := replicate zb (k + 1) ++ (replicate za (n - k) ++ charges n 0 init))
        (l₂ := ps)).cons (n - (k + 1))
      simpa only [replicate_succ, replicate_zero, cons_append, nil_append, append_assoc] using p3
    apply hstep1.trans
    apply Perm.append_left
    have p4 := perm_append_comm_assoc (replicate zb (k + 1)) (replicate za (n - k)) (charges n 0 init ++ ps)
    apply p4.trans
    have p5 : (replicate za (n - k) ++ (replicate zb (k + 1) ++ (charges n 0 init ++ ps))).Perm
        (charges n 0 init ++ (replicate za (n - k) ++ (replicate zb (k + 1) ++ ps))) := by
      have q := perm_append_comm_assoc (replicate za (n - k) ++ replicate zb (k + 1))
        (charges n 0 init) ps
      simpa only [append_assoc] using q
    simpa only [append_assoc] using p5

/-- `h = k + 3 ≥ 3` (`m_below = 2*k + 2`): `DRDDLL + (LD)^k + (UR)^k + UURURR`
    from `(k + 2, k + 3)` to `(k + 4, k + 3)`. -/
private theorem stage1d_excursion_hge3 (n k z_ret z_last z3 z2 z1 z0 : Nat)
    (zs_init : List Nat) (ps : List Nat)
    (hlen : zs_init.length = 2 * k)
    (hz_init : ∀ v ∈ zs_init, 2 ≤ v ∧ v % 2 = 0)
    (hz_ret : (if k = 0 then 2 else 4) ≤ z_ret ∧ z_ret % 2 = 0)
    (hz_last : 2 ≤ z_last ∧ z_last % 2 = 0)
    (hz3 : 2 ≤ z3 ∧ z3 % 2 = 0) (hz2 : 2 ≤ z2 ∧ z2 % 2 = 0)
    (hz1 : 2 ≤ z1 ∧ z1 % 2 = 0) (hz0 : 2 ≤ z0 ∧ z0 % 2 = 0)
    (tail : Reach n (k + 4) (k + 3) ps) :
    Reach n (k + 2) (k + 3)
      (charges n 0 (zs_init ++ [z_ret, z_last]) ++
        (replicate z3 (k + 2) ++ (replicate z2 (n - (k + 2)) ++
          (replicate z1 (k + 3) ++ (replicate z0 (n - (k + 3)) ++ ps))))) := by
  -- 1. RR at (k+2, k+3) -> (k+4, k+3) with z0
  have s1 : Reach n (k + 2) (k + 3) (replicate z0 (n - (k + 3)) ++ ps) :=
    twoR tail hz0
  -- 2. U at (k+2, k+2) -> (k+2, k+3) + low (z3/2 - 1)
  have s2 := (s1.u).low (z3 / 2 - 1)
  -- 3. R at (k+1, k+2) -> (k+2, k+2) + high (z2/2 - 1)
  have s3 := (s2.r).high (z2 / 2 - 1)
  -- 4. UU at (k+1, k) -> (k+1, k+2) with z_last
  have s4 := twoU s3 hz_last
  -- 5. Retreat `(LD)^k + (UR)^k` at `(k+1, k)`
  have s5 := stage1d_retreat n k zs_init _ hlen hz_init s4
  -- 6. LL at (k+3, k) -> (k+1, k) with `z_ret - (if k = 0 then 0 else 2)`
  have hz_rem : 2 ≤ z_ret - (if k = 0 then 0 else 2) ∧ (z_ret - (if k = 0 then 0 else 2)) % 2 = 0 := by
    split <;> simp_all <;> omega
  have s6 := twoL s5 hz_rem
  -- 7. DD at (k+3, k+2) -> (k+3, k) with z1
  have s7 := twoD s6 hz1
  -- 8. R at (k+2, k+2) -> (k+3, k+2), then D at (k+2, k+3) -> (k+2, k+2)
  have s8 := (s7.r).d
  apply s8.reorder
  rw [charges_append, hlen, Nat.zero_add]
  have l0 : label n (2 * k) = n - k := by unfold label; split <;> omega
  have l1 : label n (2 * k + 1) = k + 1 := by unfold label; split <;> omega
  simp only [charges, l0, l1, append_nil, append_assoc]
  -- Combine `replicate (z_ret - if k=0 then 0 else 2) (n-k) ++ replicate (if k=0 then 0 else 2) (n-k)`
  have hret_eq : replicate (z_ret - (if k = 0 then 0 else 2)) (n - k) ++
      replicate (if k = 0 then 0 else 2) (n - k) = replicate z_ret (n - k) := by
    rw [replicate_append_replicate]; split <;> simp_all <;> omega
  -- Helper: pull `replicate a x ++ (x :: rest)` -> `replicate (a + 1) x ++ rest`
  have pull_one : ∀ (a x : Nat) (l : List Nat),
      replicate a x ++ (x :: l) = replicate (a + 1) x ++ l := fun a x l => by
    rw [show x :: l = replicate 1 x ++ l from rfl, ← append_assoc, replicate_append_replicate]
  rw [pull_one (2 * (z3 / 2 - 1)) (k + 2), pull_one (2 * (z2 / 2 - 1)) (n - (k + 2)),
      ← append_assoc (replicate (z_ret - _) (n - k)), hret_eq]
  -- Now we have:
  -- `(k+2) :: (n-(k+2)) :: replicate z1 (k+3) ++ replicate z_ret (n-k) ++ charges n 0 zs_init ++
  --  replicate z_last (k+1) ++ replicate (2*(z2/2-1)+1) (n-(k+2)) ++ replicate (2*(z3/2-1)+1) (k+2) ++
  --  replicate z0 (n-(k+3)) ++ ps`
  -- Pull `(k+2)` and `(n-(k+2))` to join their replicates, then reorder blocks!
  have h_z3 : (k + 2) :: replicate (2 * (z3 / 2 - 1) + 1) (k + 2) = replicate z3 (k + 2) := by
    rw [← replicate_succ, show 2 * (z3 / 2 - 1) + 1 + 1 = z3 by omega]
  have h_z2 : (n - (k + 2)) :: replicate (2 * (z2 / 2 - 1) + 1) (n - (k + 2)) = replicate z2 (n - (k + 2)) := by
    rw [← replicate_succ, show 2 * (z2 / 2 - 1) + 1 + 1 = z2 by omega]
  -- Step A: move `(n-(k+2))` right after `replicate z_last (k+1)`
  have pA : ((n - (k + 2)) :: (replicate z1 (k + 3) ++ (replicate z_ret (n - k) ++
      (charges n 0 zs_init ++ (replicate z_last (k + 1) ++
        (replicate (2 * (z2 / 2 - 1) + 1) (n - (k + 2)) ++
          (replicate (2 * (z3 / 2 - 1) + 1) (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps)))))))).Perm
      (replicate z1 (k + 3) ++ (replicate z_ret (n - k) ++ (charges n 0 zs_init ++
        (replicate z_last (k + 1) ++ (replicate z2 (n - (k + 2)) ++
          (replicate (2 * (z3 / 2 - 1) + 1) (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps))))))) := by
    have q := (List.perm_middle (a := n - (k + 2))
      (l₁ := replicate z1 (k + 3) ++ replicate z_ret (n - k) ++ charges n 0 zs_init ++ replicate z_last (k + 1))
      (l₂ := replicate (2 * (z2 / 2 - 1) + 1) (n - (k + 2)) ++
        (replicate (2 * (z3 / 2 - 1) + 1) (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps)))).symm
    rw [show (n - (k + 2)) :: (replicate (2 * (z2 / 2 - 1) + 1) (n - (k + 2)) ++ _) =
          replicate z2 (n - (k + 2)) ++ _ by rw [← cons_append, h_z2]] at q
    simpa only [append_assoc] using q
  apply (pA.cons (k + 2)).trans
  -- Step B: move `(k+2)` right after `replicate z2 (n-(k+2))`
  have pB : ((k + 2) :: (replicate z1 (k + 3) ++ (replicate z_ret (n - k) ++
      (charges n 0 zs_init ++ (replicate z_last (k + 1) ++ (replicate z2 (n - (k + 2)) ++
        (replicate (2 * (z3 / 2 - 1) + 1) (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps)))))))).Perm
      (replicate z1 (k + 3) ++ (replicate z_ret (n - k) ++ (charges n 0 zs_init ++
        (replicate z_last (k + 1) ++ (replicate z2 (n - (k + 2)) ++
          (replicate z3 (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps))))))) := by
    have q := (List.perm_middle (a := k + 2)
      (l₁ := replicate z1 (k + 3) ++ replicate z_ret (n - k) ++ charges n 0 zs_init ++
        replicate z_last (k + 1) ++ replicate z2 (n - (k + 2)))
      (l₂ := replicate (2 * (z3 / 2 - 1) + 1) (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps))).symm
    rw [show (k + 2) :: (replicate (2 * (z3 / 2 - 1) + 1) (k + 2) ++ _) =
          replicate z3 (k + 2) ++ _ by rw [← cons_append, h_z3]] at q
    simpa only [append_assoc] using q
  apply pB.trans
  -- Step C: reorder `z1, z_ret, zs_init, z_last, z2, z3, z0, ps` -> `zs_init, z_ret, z_last, z3, z2, z1, z0, ps`
  have pC1 := perm_append_comm_assoc (replicate z_ret (n - k)) (charges n 0 zs_init)
    (replicate z_last (k + 1) ++ (replicate z2 (n - (k + 2)) ++ (replicate z3 (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps))))
  apply (pC1.append_left (replicate z1 (k + 3))).trans
  have pC2 := perm_append_comm_assoc (replicate z1 (k + 3))
    (charges n 0 zs_init ++ replicate z_ret (n - k) ++ replicate z_last (k + 1))
    (replicate z2 (n - (k + 2)) ++ (replicate z3 (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps)))
  have pC2' : (replicate z1 (k + 3) ++ (charges n 0 zs_init ++ (replicate z_ret (n - k) ++
      (replicate z_last (k + 1) ++ (replicate z2 (n - (k + 2)) ++
        (replicate z3 (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps))))))).Perm
      (charges n 0 zs_init ++ (replicate z_ret (n - k) ++ (replicate z_last (k + 1) ++
        (replicate z1 (k + 3) ++ (replicate z2 (n - (k + 2)) ++
          (replicate z3 (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps))))))) := by
    simpa only [append_assoc] using pC2
  apply pC2'.trans
  apply Perm.append_left; apply Perm.append_left; apply Perm.append_left
  have pC3 := perm_append_comm_assoc (replicate z1 (k + 3))
    (replicate z2 (n - (k + 2)) ++ replicate z3 (k + 2))
    (replicate z0 (n - (k + 3)) ++ ps)
  have pC3' : (replicate z1 (k + 3) ++ (replicate z2 (n - (k + 2)) ++
      (replicate z3 (k + 2) ++ (replicate z0 (n - (k + 3)) ++ ps)))).Perm
      (replicate z2 (n - (k + 2)) ++ (replicate z3 (k + 2) ++
        (replicate z1 (k + 3) ++ (replicate z0 (n - (k + 3)) ++ ps)))) := by
    simpa only [append_assoc] using pC3
  apply pC3'.trans
  exact perm_append_comm_assoc (replicate z2 (n - (k + 2))) (replicate z3 (k + 2)) _

/-! ### 5. Tree-level `Plan`, `zero`, and `four_stage1d` -/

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

private inductive ZipParent : List (V T) → List (V T) → Prop where
  | nil : ZipParent [] []
  | cons {a x : V T} {as xs : List (V T)} : a.parent = x → ZipParent as xs → ZipParent (a :: as) (x :: xs)

private theorem run_single_rows {r : V T → Nat} {k : Nat} (xs : List (V T)) (as : List (V T))
    (hs : Span r k xs) (hzip : ZipParent as xs) :
    Run r k (k + xs.length) (as.map H3Vertex.parent) := by
  induction hzip generalizing k with
  | nil => simp; exact .nil _
  | @cons a x as xs' hp _ ih =>
    rw [Span] at hs
    rw [map_cons, hp, length_cons, show k + (xs'.length + 1) = (k + 1) + xs'.length by omega]
    exact .forward hs.1 (ih hs.2)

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

/-- Unbounded `Stage1D` plan for arbitrary odd `D = 2*h + 1 ≥ 5` (`h ≥ 2`):
    - `pref`: `2*m` sparse single-odd rows (`m = h - 2`, so `pref = []` for `D = 5`,
      or `pref = prefInit ++ [pRet, pLast]` for `D ≥ 7`), each with `active.length = 1`
      (odd star) and even `terminal.length ≥ 2`, plus `4 ≤ (terminal pRet).length` when `h ≥ 4`;
    - `eRow`: one all-even positive row (`terminal eRow = []`, any odd length `rem = 1` or `3`);
    - `w3, w2, w1, w0`: four sparse single-odd rows, each with even `terminal.length ≥ 2`. -/
def Plan (T : RootedH3Tree) : Prop :=
  ∃ (pref : List (V T)) (eRow w3 w2 w1 w0 : V T),
    (pref ++ [eRow, w3, w2, w1, w0]).Perm (roots T) ∧
    pref.length % 2 = 0 ∧
    (∀ x ∈ pref, (active x).length = 1 ∧ (∀ v ∈ active x, (third v).length % 2 = 1) ∧
      2 ≤ (terminal x).length) ∧
    (∀ (k : Nat) (hk : pref.length = 2 * k + 4), ∃ x ∈ pref,
      pref[2 * k + 2]'(by omega) = x ∧ 4 ≤ (terminal x).length) ∧
    terminal eRow = [] ∧
    (∀ v ∈ active eRow, 0 < (third v).length ∧ (third v).length % 2 = 0) ∧
    (∀ x ∈ [w3, w2, w1, w0], (active x).length = 1 ∧
      (∀ v ∈ active x, (third v).length % 2 = 1) ∧ 2 ≤ (terminal x).length)

private theorem extract_actives (xs : List (V T))
    (h1 : ∀ x ∈ xs, (active x).length = 1) :
    ∃ as : List (V T), as = xs.flatMap active ∧
      as.length = xs.length ∧
      ZipParent as xs := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, .nil⟩
  | cons x xs ih =>
    obtain ⟨as, heq, hlen, hzip⟩ := ih (fun y hy => h1 y (by simp [hy]))
    have hx1 := h1 x (by simp)
    obtain ⟨a, tail, ha⟩ := split (active x) (by omega)
    rw [ha, length_cons] at hx1
    rw [eq_nil_of_length_eq_zero (show tail.length = 0 by omega)] at ha
    refine ⟨a :: as, ?_, ?_, ?_⟩
    · simp [flatMap_cons, ha, heq]
    · simp [hlen]
    · exact .cons (children_parent x a (mem_append.mpr (.inl (by simp [ha])))) hzip

theorem zero (hc : T.centerLeaves = 0)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨pref, eRow, w3, w2, w1, w0, p, hpref_even, hpref, hret4, he_term, he_act, hw⟩ := plan
  obtain ⟨prefAct, hprefAct_eq, hprefAct_len, hprefAct_zip⟩ :=
    extract_actives pref (fun x hx => (hpref x hx).1)
  have hw_act1 : ∀ x ∈ [w3, w2, w1, w0], (active x).length = 1 := fun x hx => (hw x hx).1
  obtain ⟨a3, as3, ha3⟩ := split (active w3) (by have := hw_act1 w3 (by simp); omega)
  have : as3 = [] := eq_nil_of_length_eq_zero (by have := hw_act1 w3 (by simp); rw [ha3, length_cons] at this; omega)
  rw [this] at ha3
  obtain ⟨a2, as2, ha2⟩ := split (active w2) (by have := hw_act1 w2 (by simp); omega)
  have : as2 = [] := eq_nil_of_length_eq_zero (by have := hw_act1 w2 (by simp); rw [ha2, length_cons] at this; omega)
  rw [this] at ha2
  obtain ⟨a1, as1, ha1⟩ := split (active w1) (by have := hw_act1 w1 (by simp); omega)
  have : as1 = [] := eq_nil_of_length_eq_zero (by have := hw_act1 w1 (by simp); rw [ha1, length_cons] at this; omega)
  rw [this] at ha1
  obtain ⟨a0, as0, ha0⟩ := split (active w0) (by have := hw_act1 w0 (by simp); omega)
  have : as0 = [] := eq_nil_of_length_eq_zero (by have := hw_act1 w0 (by simp); rw [ha0, length_cons] at this; omega)
  rw [this] at ha0
  let rs := pref ++ [eRow, w3, w2, w1, w0]
  let slots0 := prefAct ++ active eRow ++ [a3, a2, a1]
  let extra := pref.flatMap terminal ++ terminal w3 ++ terminal w2 ++ terminal w1 ++ terminal w0
  let rest := extra ++ slots0.flatMap third ++ third a0
  have part : ((slots0 ++ [a0]) ++ extra).Perm (rs.flatMap children) := by
    have hpref_ch : (prefAct ++ pref.flatMap terminal).Perm (pref.flatMap children) := by
      rw [hprefAct_eq]
      clear p hpref_even hret4 hprefAct_eq hprefAct_len hprefAct_zip
      induction pref with
      | nil => simp
      | cons x xs ih =>
        simp only [flatMap_cons, children, append_assoc]
        have hih := ih (fun y hy => hpref y (by simp [hy]))
        have q1 := perm_append_comm_assoc (xs.flatMap active) (terminal x) (xs.flatMap terminal)
        have q2 := q1.append_left (active x)
        have q2' : (active x ++ (xs.flatMap active ++ (terminal x ++ xs.flatMap terminal))).Perm
            (active x ++ (terminal x ++ (xs.flatMap active ++ xs.flatMap terminal))) := q2
        have q3 : (active x ++ (terminal x ++ (xs.flatMap active ++ xs.flatMap terminal))).Perm
            (active x ++ (terminal x ++ xs.flatMap children)) :=
          (hih.append_left (terminal x)).append_left (active x)
        exact q2'.trans q3
    simp only [rs, slots0, extra, flatMap_append, flatMap_cons, flatMap_nil, append_nil,
      children, he_term, ha3, ha2, ha1, ha0]
    simp only [cons_append, nil_append, append_assoc]
    -- Reorder `prefAct ++ active eRow ++ a3 :: a2 :: a1 :: a0 :: pref.flatMap terminal ++ terminal w3 ++ terminal w2 ++ terminal w1 ++ terminal w0`
    -- to `pref.flatMap children ++ active eRow ++ a3 :: terminal w3 ++ a2 :: terminal w2 ++ a1 :: terminal w1 ++ a0 :: terminal w0`
    have p1 : (prefAct ++ (active eRow ++ (a3 :: a2 :: a1 :: a0 ::
        (pref.flatMap terminal ++ (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ terminal w0))))))).Perm
        ((prefAct ++ pref.flatMap terminal) ++ (active eRow ++ (a3 :: a2 :: a1 :: a0 ::
          (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ terminal w0)))))) := by
      have q := (perm_append_comm_assoc (active eRow ++ [a3, a2, a1, a0])
        (pref.flatMap terminal) (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ terminal w0)))).append_left prefAct
      simpa only [cons_append, nil_append, append_assoc] using q
    apply p1.trans
    apply Perm.append hpref_ch
    apply Perm.append_left
    -- `a3 :: a2 :: a1 :: a0 :: (t3 ++ t2 ++ t1 ++ t0)` ~ `a3 :: (t3 ++ a2 :: (t2 ++ a1 :: (t1 ++ a0 :: t0)))`
    apply Perm.cons
    have q2 := (List.perm_middle (a := a2) (l₁ := terminal w3)
      (l₂ := terminal w2 ++ (terminal w1 ++ terminal w0))).symm
    have q1 := (List.perm_middle (a := a1) (l₁ := terminal w3 ++ terminal w2)
      (l₂ := terminal w1 ++ terminal w0)).symm
    have q0 := (List.perm_middle (a := a0) (l₁ := terminal w3 ++ terminal w2 ++ terminal w1)
      (l₂ := terminal w0)).symm
    have step0 : (a2 :: a1 :: a0 :: (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ terminal w0)))).Perm
        (a2 :: a1 :: (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ (a0 :: terminal w0))))) := by
      have q0' : (a0 :: (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ terminal w0)))).Perm
          (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ (a0 :: terminal w0)))) := by
        simpa only [append_assoc] using q0
      exact (q0'.cons a1).cons a2
    apply step0.trans
    have step1 : (a2 :: a1 :: (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ (a0 :: terminal w0))))).Perm
        (a2 :: (terminal w3 ++ (terminal w2 ++ (a1 :: (terminal w1 ++ (a0 :: terminal w0)))))) := by
      have q1' : (a1 :: (terminal w3 ++ (terminal w2 ++ (terminal w1 ++ (a0 :: terminal w0))))).Perm
          (terminal w3 ++ (terminal w2 ++ (a1 :: (terminal w1 ++ (a0 :: terminal w0))))) := by
        simpa only [append_assoc] using (List.perm_middle (a := a1)
          (l₁ := terminal w3 ++ terminal w2) (l₂ := terminal w1 ++ (a0 :: terminal w0))).symm
      exact q1'.cons a2
    apply step1.trans
    simpa only [append_assoc] using (List.perm_middle (a := a2) (l₁ := terminal w3)
      (l₂ := terminal w2 ++ (a1 :: (terminal w1 ++ (a0 :: terminal w0))))).symm
  have no : extra.flatMap third = [] := by
    apply eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨u, hu, hm⟩ := mem_flatMap.mp hv
    simp only [extra, mem_append] at hu
    rcases hu with (((h1 | h2) | h3) | h4) | h5
    · obtain ⟨x, _, hux⟩ := mem_flatMap.mp h1
      simp [zeroTerminal x u hux] at hm
    · simp [zeroTerminal w3 u h2] at hm
    · simp [zeroTerminal w2 u h3] at hm
    · simp [zeroTerminal w1 u h4] at hm
    · simp [zeroTerminal w0 u h5] at hm
  have lp := part.flatMap_right third
  rw [flatMap_append, no, append_nil, flatMap_append, flatMap_cons, flatMap_nil, append_nil] at lp
  have fullPerm : (rs ++ slots0 ++ (a0 :: rest)).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    have q := (children_group rs).trans (p.flatMap_right row)
    have h1 : (rs ++ slots0 ++ (a0 :: rest)).Perm
        (rs ++ ((slots0 ++ [a0]) ++ extra) ++ (slots0.flatMap third ++ third a0)) := by
      simp only [rest, append_assoc, cons_append, nil_append]
      exact Perm.refl _
    have h2 : (rs ++ ((slots0 ++ [a0]) ++ extra) ++ (slots0.flatMap third ++ third a0)).Perm
        (rs ++ rs.flatMap children ++ (rs.flatMap children).flatMap third) := by
      simpa only [append_assoc] using (part.append lp).append_left rs
    exact h1.trans (h2.trans q)
  have nd := List.nodup_append.mp (fullPerm.symm.nodup T.nonRootVertices_nodup)
  have nd_a0 := List.nodup_cons.mp nd.2.1
  have size : T.numEdges = rs.length + (slots0.length + (rest.length + 1)) := by
    have := fullPerm.length_eq.symm
    simp only [T.nonRootVertices_length, length_append, length_cons] at this
    omega
  have owner (v : V T) (h : v ∈ (slots0 ++ [a0]) ++ extra) : v.parent ∈ rs := by
    obtain ⟨t, ht, m⟩ := mem_flatMap.mp (part.mem_iff.mp h)
    rw [children_parent _ _ m]
    exact ht
  let m := pref.length / 2
  have hm : pref.length = 2 * m := by omega
  let h := m + 2
  apply sound (roots := rs) (vs := slots0) (m := rest.length + 1) (t := 2 * h)
    nd.1 size (fun v h => roots_parent v (p.mem_iff.mp h))
    (by simp [rs, length_append]; omega)
  · intro f s
    obtain ⟨spref, sw⟩ := span_append.mp (span_append.mp s).1
    rw [Nat.zero_add, hm] at sw
    have he_r : f eRow = 2 * m := sw.1
    have hw3_r : f w3 = 2 * m + 1 := sw.2.1
    have hw2_r : f w2 = 2 * m + 2 := sw.2.2.1
    have hw1_r : f w1 = 2 * m + 3 := sw.2.2.2.1
    have hpref_run : Run f 0 (2 * m) (prefAct.map H3Vertex.parent) := by
      have hr := run_single_rows pref prefAct spref hprefAct_zip
      simpa only [Nat.zero_add, hm] using hr
    have he_len : (active eRow).length % 2 = 1 := by
      have hl := lens eRow (p.mem_iff.mp (by simp))
      simp [children, he_term] at hl; exact hl
    have he_run : Run f (2 * m) (2 * m + 1) ((active eRow).map H3Vertex.parent) :=
      run_odd_row he_r (active eRow) (fun v hv => children_parent eRow v (mem_append.mpr (.inl hv))) he_len
    have pa3 : a3.parent = w3 := children_parent w3 a3 (mem_append.mpr (.inl (by simp [ha3])))
    have pa2 : a2.parent = w2 := children_parent w2 a2 (mem_append.mpr (.inl (by simp [ha2])))
    have pa1 : a1.parent = w1 := children_parent w1 a1 (mem_append.mpr (.inl (by simp [ha1])))
    simp only [slots0, map_append, map_cons, map_nil, pa3, pa2, pa1]
    rw [show 2 * h = 2 * m + 4 by omega]
    exact (hpref_run.join he_run).join (.forward hw3_r (.forward hw2_r (.forward hw1_r (.nil _))))
  · intro f s
    let n := T.numEdges
    let a0_val := (rs.length + slots0.length) / 2 + 1
    let c0_val := (rs.length + slots0.length - 2 * h) / 2 + 1
    let f0 : V T → Nat := fun x =>
      if x = .center then 0
      else if x = a0 then a0_val + rest.length
      else label n (f x)
    have hnot_a0_in_rs : ∀ x ∈ rs ++ slots0, x ≠ a0 := fun x hx hxa =>
      nd.2.2 x hx a0 (by simp) hxa
    have hknown : ∀ x ∈ rs ++ slots0, f0 x = label n (f x) := by
      intro x hx
      have hnc : x ≠ .center := (T.mem_nonRootVertices_iff x).mp
        (fullPerm.mem_iff.mp (mem_append.mpr (.inl hx)))
      simp [f0, hnc, hnot_a0_in_rs x hx]
    have hcenter_not_a0 : a0 ≠ .center := (T.mem_nonRootVertices_iff a0).mp
      (fullPerm.mem_iff.mp (mem_append.mpr (.inr (by simp))))
    have ha0_val : f0 a0 = a0_val + rest.length := by simp [f0, hcenter_not_a0]
    have hpa0 : a0.parent = w0 := children_parent w0 a0 (mem_append.mpr (.inl (by simp [ha0])))
    have hw0_in_rs : w0 ∈ rs := by simp [rs]
    have hrest_parent : ∀ x ∈ rest, x.parent ∈ (rs ++ slots0) ∨ x.parent = a0 := by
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
      · exact nd.2.2 _ hp _ (mem_cons_of_mem a0 hmem) rfl
      · rw [hp] at hmem; exact nd_a0.1 hmem
    obtain ⟨hr, hs⟩ := span_append.mp s
    rw [Nat.zero_add] at hs
    obtain ⟨spref, sw⟩ := span_append.mp hr
    rw [Nat.zero_add, hm] at sw
    have hw3_r : f w3 = 2 * m + 1 := sw.2.1
    have hw2_r : f w2 = 2 * m + 2 := sw.2.2.1
    have hw1_r : f w1 = 2 * m + 3 := sw.2.2.2.1
    have hw0_r : f w0 = 2 * m + 4 := sw.2.2.2.2.1
    have hw3_l : label n (f w3) = m + 1 := by rw [hw3_r]; unfold label; split <;> omega
    have hw2_l : label n (f w2) = n - (m + 1) := by rw [hw2_r]; unfold label; split <;> omega
    have hw1_l : label n (f w1) = m + 2 := by rw [hw1_r]; unfold label; split <;> omega
    have hw0_l : label n (f w0) = n - (m + 2) := by rw [hw0_r]; unfold label; split <;> omega
    have hrs_len : rs.length = 2 * h + 1 := by simp [rs, length_append]; omega
    have he_len_odd : (active eRow).length % 2 = 1 := by
      have hl := lens eRow (p.mem_iff.mp (by simp))
      simp [children, he_term] at hl; exact hl
    have hslots0_len : slots0.length = 2 * m + (active eRow).length + 3 := by
      simp [slots0, length_append, hprefAct_len]; omega
    have ha0_eq : a0_val + rest.length = n - (h + m + 2 + ((active eRow).length + 1) / 2) := by
      change (rs.length + slots0.length) / 2 + 1 + rest.length = _
      omega
    -- Map of `extra`
    have hterm_par : ∀ (u v : V T), v ∈ terminal u → v.parent = u := fun u v hvu =>
      children_parent u v (mem_append.mpr (.inr hvu))
    have lpref_term : (pref.flatMap terminal).map (fun x => f0 x.parent) =
        charges n 0 (pref.map fun x => (terminal x).length) := by
      have hcongr : (pref.flatMap terminal).map (fun x => f0 x.parent) =
          (pref.flatMap terminal).map (label n ∘ f ∘ H3Vertex.parent) := by
        apply List.map_congr_left
        intro v hv
        obtain ⟨u, hu, hvu⟩ := mem_flatMap.mp hv
        simp only [Function.comp_apply, hterm_par u v hvu,
          hknown u (mem_append.mpr (.inl (by simp [rs, hu])))]
      rw [hcongr]
      have rank := charges_eq spref n (fun x => (terminal x).length)
      have ident := map_map (l := pref.flatMap terminal) (f := H3Vertex.parent) (g := label n ∘ f)
      rw [parents hterm_par, rank] at ident
      exact ident.symm
    have lt3 : (terminal w3).map (fun x => f0 x.parent) = replicate (terminal w3).length (m + 1) := by
      apply map_eq_replicate_iff.mpr; intro v hv
      rw [hterm_par w3 v hv, hknown w3 (mem_append.mpr (.inl (by simp [rs]))), hw3_l]
    have lt2 : (terminal w2).map (fun x => f0 x.parent) = replicate (terminal w2).length (n - (m + 1)) := by
      apply map_eq_replicate_iff.mpr; intro v hv
      rw [hterm_par w2 v hv, hknown w2 (mem_append.mpr (.inl (by simp [rs]))), hw2_l]
    have lt1 : (terminal w1).map (fun x => f0 x.parent) = replicate (terminal w1).length (m + 2) := by
      apply map_eq_replicate_iff.mpr; intro v hv
      rw [hterm_par w1 v hv, hknown w1 (mem_append.mpr (.inl (by simp [rs]))), hw1_l]
    have lt0 : (terminal w0).map (fun x => f0 x.parent) = replicate (terminal w0).length (n - (m + 2)) := by
      apply map_eq_replicate_iff.mpr; intro v hv
      rw [hterm_par w0 v hv, hknown w0 (mem_append.mpr (.inl hw0_in_rs)), hw0_l]
    have lslots : (slots0.flatMap third).map (fun x => f0 x.parent) =
        charges n (2 * h + 1) (slots0.map wt) := by
      have hcongr : (slots0.flatMap third).map (fun x => f0 x.parent) =
          (slots0.flatMap third).map (label n ∘ f ∘ H3Vertex.parent) := by
        apply List.map_congr_left; intro v hv
        obtain ⟨u, hu, hvu⟩ := mem_flatMap.mp hv
        simp only [Function.comp_apply, lastOwner u v hvu, hknown u (mem_append.mpr (.inr hu))]
      rw [hcongr]
      have rank := charges_eq hs n wt
      have ident := map_map (l := slots0.flatMap third) (f := H3Vertex.parent) (g := label n ∘ f)
      rw [parents lastOwner, rank, hrs_len] at ident
      exact ident.symm
    have lta0 : (third a0).map (fun x => f0 x.parent) =
        replicate (wt a0) (n - (h + m + 2 + ((active eRow).length + 1) / 2)) := by
      apply map_eq_replicate_iff.mpr; intro v hv
      rw [lastOwner a0 v hv, ha0_val, ha0_eq]
    -- Build the tail Reach from `(h + 1, h)`
    have hta3 : wt a3 % 2 = 1 := (hw w3 (by simp)).2.1 a3 (by simp [ha3])
    have hta2 : wt a2 % 2 = 1 := (hw w2 (by simp)).2.1 a2 (by simp [ha2])
    have hta1 : wt a1 % 2 = 1 := (hw w1 (by simp)).2.1 a1 (by simp [ha1])
    have hta0 : wt a0 % 2 = 1 := (hw w0 (by simp)).2.1 a0 (by simp [ha0])
    have he_ws_len : ((active eRow).map wt).length % 2 = 1 := by rw [length_map]; exact he_len_odd
    have he_ws_e : ∀ v ∈ (active eRow).map wt, 0 < v ∧ v % 2 = 0 := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := mem_map.mp hv; exact he_act u hu
    have htail_even := stage1d_even_tail n (h + m) (wt a3) (wt a2) (wt a1) (wt a0)
      ((active eRow).map wt) he_ws_len he_ws_e hta3 hta2 hta1 hta0
    rw [length_map] at htail_even
    have hpref_odd_len : (prefAct.map wt).length % 2 = 0 := by rw [length_map, hprefAct_len]; omega
    have hpref_odd_v : ∀ v ∈ prefAct.map wt, v % 2 = 1 := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      rw [hprefAct_eq] at hu
      obtain ⟨x, hx, hux⟩ := mem_flatMap.mp hu
      exact (hpref x hx).2.1 u hux
    have htail_pref : Reach n (h + 1) h
        (charges n (2 * h + 1) (prefAct.map wt) ++
          (charges n (2 * (h + m) + 1) ((active eRow).map wt ++ [wt a3, wt a2, wt a1]) ++
            replicate (wt a0) (n - (h + m + 2 + ((active eRow).length + 1) / 2)))) := by
      apply stage1d_prefix_odd n h (prefAct.map wt) _ hpref_odd_len hpref_odd_v
      simpa only [length_map, hprefAct_len, show h + pref.length / 2 = h + m by omega] using htail_even
    have htail : Reach n (h + 1) h
        (charges n (2 * h + 1) (slots0.map wt) ++
          replicate (wt a0) (n - (h + m + 2 + ((active eRow).length + 1) / 2))) := by
      have hch : charges n (2 * h + 1) (slots0.map wt) =
          charges n (2 * h + 1) (prefAct.map wt) ++
            charges n (2 * (h + m) + 1) ((active eRow).map wt ++ [wt a3, wt a2, wt a1]) := by
        simp only [slots0, map_append, map_cons, map_nil, append_assoc]
        rw [charges_append, length_map, hprefAct_len,
            show 2 * h + 1 + pref.length = 2 * (h + m) + 1 by omega]
      rw [hch, append_assoc]
      exact htail_pref
    -- Parity of terminal counts
    have hterm_even : ∀ x ∈ [w3, w2, w1, w0], 2 ≤ (terminal x).length ∧ (terminal x).length % 2 = 0 := by
      intro x hx
      have hl := lens x (p.mem_iff.mp (by simp [hx]))
      have ha1' := (hw x hx).1
      have hge := (hw x hx).2.2
      simp only [children, length_append, ha1'] at hl
      exact ⟨hge, by omega⟩
    have hz3 := hterm_even w3 (by simp)
    have hz2 := hterm_even w2 (by simp)
    have hz1 := hterm_even w1 (by simp)
    have hz0 := hterm_even w0 (by simp)
    -- Build the full Reach from `(h - 1, h)`
    have hreach : Reach n (h - 1) h (rest.map fun x => f0 x.parent) := by
      have hmap : rest.map (fun x => f0 x.parent) =
          charges n 0 (pref.map fun x => (terminal x).length) ++
            (replicate (terminal w3).length (m + 1) ++
              (replicate (terminal w2).length (n - (m + 1)) ++
                (replicate (terminal w1).length (m + 2) ++
                  (replicate (terminal w0).length (n - (m + 2)) ++
                    (charges n (2 * h + 1) (slots0.map wt) ++
                      replicate (wt a0) (n - (h + m + 2 + ((active eRow).length + 1) / 2))))))) := by
        simp only [rest, extra, map_append, lpref_term, lt3, lt2, lt1, lt0, lslots, lta0, append_assoc]
      rw [hmap]
      cases hm_case : m with
      | zero =>
        have hpref_nil : pref = [] := eq_nil_of_length_eq_zero (by omega)
        subst hpref_nil
        have hh2 : h = 2 := by omega
        simp only [map_nil, charges, nil_append, hh2, show 2 - 1 = 1 by omega,
          show 0 + 1 = 1 by omega, show 0 + 2 = 2 by omega]
        exact stage1d_excursion_h2 n _ _ _ _ _ hz3 hz2 hz1 hz0 (by simpa [hh2, hm_case] using htail)
      | succ k =>
        -- `m = k + 1`, so `h = k + 3`, `pref.length = 2 * k + 2`
        let zs := pref.map fun x => (terminal x).length
        have hzs_len : zs.length = 2 * k + 2 := by simp [zs]; omega
        have hzs_e : ∀ v ∈ zs, 2 ≤ v ∧ v % 2 = 0 := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
          have hl := lens x (p.mem_iff.mp (by simp [hx]))
          have ha1' := (hpref x hx).1
          have hge := (hpref x hx).2.2
          simp only [children, length_append, ha1'] at hl
          exact ⟨hge, by omega⟩
        let zs_init := zs.take (2 * k)
        let z_ret := zs[2 * k]'(by omega)
        let z_last := zs[2 * k + 1]'(by omega)
        have hzs_eq : zs = zs_init ++ [z_ret, z_last] := list_split_last2 zs k hzs_len
        have hret_cond : (if k = 0 then 2 else 4) ≤ z_ret ∧ z_ret % 2 = 0 := by
          have hz_r := hzs_e z_ret (by rw [hzs_eq]; simp)
          refine ⟨?_, hz_r.2⟩
          cases k with
          | zero => exact hz_r.1
          | succ k' =>
            obtain ⟨x, _, hx_eq, hx4⟩ := hret4 k' (by omega)
            have : z_ret = (terminal x).length := by
              simp only [z_ret, zs, List.getElem_map]
              have hidx : pref[2 * (k' + 1)]'(by omega) = pref[2 * k' + 2]'(by omega) := by
                congr 1
              rw [hidx, hx_eq]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            omega
        have hex := stage1d_excursion_hge3 n k z_ret z_last
          (terminal w3).length (terminal w2).length (terminal w1).length (terminal w0).length
          zs_init _ (by simp [zs_init]; omega)
          (fun v hv => hzs_e v (by rw [hzs_eq]; simp [hv]))
          hret_cond (hzs_e z_last (by rw [hzs_eq]; simp))
          hz3 hz2 hz1 hz0 (by simpa only [show h = k + 3 by omega, hm_case] using htail)
        rw [← hzs_eq] at hex
        have hh_eq : h = k + 3 := by omega
        have hh1_eq : h - 1 = k + 2 := by omega
        rw [hh1_eq, hh_eq]
        simpa only [zs, show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, hm_case] using hex
    obtain ⟨g, same, filled⟩ := Reach.fill nd_a0.2 external hreach
      (a := a0_val) (c := c0_val + 1) (by dsimp only [a0_val, c0_val]; omega)
      (by dsimp only [a0_val, c0_val, n]; omega)
    have hkept : ∀ x ∈ rs ++ slots0, g x = label n (f x) := by
      intro x hx
      have hnot : x ∉ rest := fun hm => nd.2.2 x hx x (mem_cons_of_mem a0 hm) rfl
      exact (same x hnot).trans (hknown x hx)
    have hc_not_rest : H3Vertex.center ∉ rest := fun hm =>
      (T.mem_nonRootVertices_iff _).mp
        (fullPerm.mem_iff.mp (mem_append.mpr (.inr (mem_cons_of_mem a0 hm)))) rfl
    refine ⟨g, by rw [same _ hc_not_rest]; simp [f0],
      fun x hx => hkept x (mem_append.mpr (.inl hx)),
      fun x hx => ⟨hkept x (mem_append.mpr (.inr hx)),
        hkept x.parent (mem_append.mpr (.inl (owner x (mem_append.mpr (.inl (mem_append.mpr (.inl hx)))))))⟩,
      ?_⟩
    have hat_a0 : IntervalCover.At g (n - (m + 2)) (a0_val + rest.length) := by
      refine ⟨a0, ?_, ?_⟩
      · rw [same a0 nd_a0.1, ha0_val]
      · rw [hpa0, hkept w0 (mem_append.mpr (.inl hw0_in_rs)), hw0_l]
    exact SD62.left hat_a0 (by dsimp only [a0_val, c0_val, n]; omega) filled

end Stage1D

theorem four_stage1d (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : Stage1D.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 _ odd => Stage1D.zero h0 odd plan)

/-! ### 6. Concrete non-vacuity checks (`D = 5` and `D = 7`, both Phase 0 and Phase 1) -/

/-- `D = 5` (`h = 2`), Phase 0 (`[2]`) + four `[0, 0, 1]` rows. -/
def stage1dD5Phase0 : Diam6Tree where
  branchesA := [
    ⟨0, [2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

theorem stage1dD5Phase0_result : Result stage1dD5Phase0 := by
  apply four_stage1d stage1dD5Phase0 ⟨by decide, by decide⟩ rfl
  refine ⟨[], H3Vertex.aRoot ⟨0, by decide⟩, H3Vertex.aRoot ⟨1, by decide⟩,
    H3Vertex.aRoot ⟨2, by decide⟩, H3Vertex.aRoot ⟨3, by decide⟩, H3Vertex.aRoot ⟨4, by decide⟩,
    List.Perm.refl _, rfl, by decide, by intro k hk; simp at hk, rfl, by decide, by decide⟩

/-- `D = 5` (`h = 2`), Phase 1 (`[2, 2, 2]`) + four `[0, 0, 1]` rows. -/
def stage1dD5Phase1 : Diam6Tree where
  branchesA := [
    ⟨0, [2, 2, 2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

theorem stage1dD5Phase1_result : Result stage1dD5Phase1 := by
  apply four_stage1d stage1dD5Phase1 ⟨by decide, by decide⟩ rfl
  refine ⟨[], H3Vertex.aRoot ⟨0, by decide⟩, H3Vertex.aRoot ⟨1, by decide⟩,
    H3Vertex.aRoot ⟨2, by decide⟩, H3Vertex.aRoot ⟨3, by decide⟩, H3Vertex.aRoot ⟨4, by decide⟩,
    List.Perm.refl _, rfl, by decide, by intro k hk; simp at hk, rfl, by decide, by decide⟩

/-- `D = 7` (`h = 3`), Phase 0 (`[2]`) + six `[0, 0, 1]` rows (with one `[0, 0, 0, 0, 1]`). -/
def stage1dD7Phase0 : Diam6Tree where
  branchesA := [
    ⟨4, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨0, [2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

theorem stage1dD7Phase0_result : Result stage1dD7Phase0 := by
  apply four_stage1d stage1dD7Phase0 ⟨by decide, by decide⟩ rfl
  refine ⟨[H3Vertex.aRoot ⟨0, by decide⟩, H3Vertex.aRoot ⟨1, by decide⟩],
    H3Vertex.aRoot ⟨2, by decide⟩, H3Vertex.aRoot ⟨3, by decide⟩,
    H3Vertex.aRoot ⟨4, by decide⟩, H3Vertex.aRoot ⟨5, by decide⟩, H3Vertex.aRoot ⟨6, by decide⟩,
    List.Perm.refl _, rfl, by decide, by intro k hk; simp at hk, rfl, by decide, by decide⟩

/-- `D = 7` (`h = 3`), Phase 1 (`[2, 2, 2]`) + six sparse single-odd rows. -/
def stage1dD7Phase1 : Diam6Tree where
  branchesA := [
    ⟨4, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨0, [2, 2, 2], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩,
    ⟨2, [1], by decide, by decide⟩
  ]
  starsB := []
  starsB_pos := by decide
  centerLeaves := 4
  m_ge_two := by decide

theorem stage1dD7Phase1_result : Result stage1dD7Phase1 := by
  apply four_stage1d stage1dD7Phase1 ⟨by decide, by decide⟩ rfl
  refine ⟨[H3Vertex.aRoot ⟨0, by decide⟩, H3Vertex.aRoot ⟨1, by decide⟩],
    H3Vertex.aRoot ⟨2, by decide⟩, H3Vertex.aRoot ⟨3, by decide⟩,
    H3Vertex.aRoot ⟨4, by decide⟩, H3Vertex.aRoot ⟨5, by decide⟩, H3Vertex.aRoot ⟨6, by decide⟩,
    List.Perm.refl _, rfl, by decide, by intro k hk; simp at hk, rfl, by decide, by decide⟩

end GracefulDiam6.SD62