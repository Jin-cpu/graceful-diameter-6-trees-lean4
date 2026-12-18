import GracefulDiam6.KCutClosure
import GracefulDiam6.DoubledForest

/-!
# Shift-Reflect Mod-2 Theorems & Boundary/Rewrite Corollaries E1–E5 (`ShiftReflect`)

Machine-checked zero-Mathlib Lean 4.36.0 formalization of the closed-form Shift-Reflect Mod-2
construction (`c = 0`) for diameter-6 trees:
1. **Shift-Reflect Partition Calculus & Elementary `O(1)` Transitions (`SRPart`)**:
   Formalizes the 6 core transitions (`rule_B0_2`, `rule_A0_2`, `rule_B0_M`, `rule_drop_a0`,
   `rule_drop_b0_d0`, `rule_drop_b0_d1`) plus `rule_B0_1` (`δ + 1 → δ`) and the 3 macro-steps
   (`macro_even_a0_d0`, `macro_odd_even_d0`, `macro_odd_odd_d1`), with zero lookup tables.
2. **Outer-Shell Peeling & Closed-Form SR Partitions**:
   Generic shell-lifting theorem (`srPart_lift_shell`), all 5 outer-shell steps (`(0,1)`, `(1,0)`,
   `(q,q)` at `δ ∈ {0,1}`, `(q,q+1)` at `δ ∈ {0,1}`, `(q+1,q)` at `δ = 0`), inductive even-arm
   peeling (`peel_even_d0`, `peel_even_d1`), `uniform_11` (`[[1,1]] * D` for all `D ≥ 2`),
   universal 2-state `E ≥ 1` automaton (`sr_universal_Ege1_part`), `δ = +1` automaton
   (`sr_delta1_part`), all-odd `D = 4t` closed form (`sr_E0_4t_base_part`, `sr_all_odd_D4t_part`),
   and pinned families (`sr_pinned_2k_part`, `sr_odd_center_A0_part`).
3. **Even-Shift & Odd-Shift Mod-2 Embeddings on `RootedH3Tree`**:
   `sr_even_shift_graceful`, `sr_odd_shift_graceful`, and `sr_odd_shallow_graceful` (embedding
   an odd shallow star `[0]^{2h+1}` at `a_0 = 0` via `δ = +1` while keeping `f(.center) = 0`),
   yielding `uniform11_graceful`, `pure_s1_Ege1_graceful`, and `pure_s1_D4t_graceful`.
4. **Corollaries E1–E5**:
   - **E1 (`sr_e1_b0_kcut_graceful`)**: exact `(1, 2M + 1)`-cut at `b_0 = 2M + 1` attaching
     arbitrary `p_0 ≥ 1` `L_2`-leaves while keeping `f(.center) = 0` and max label;
   - **E2 (`sr_e2_wrap_starB`, `sr_e2_wrap_caterpillar`, `sr_e2_max_arm_leaves`)**: free center
     leaves, shallow/caterpillar `α`-wrapping on `c = 0`, and max-arm `L_2`-leaf attachment;
   - **E3 (`sr_e3_transfer_graceful`, `sr_e3_family_graceful`)**: `(1,1) → (2,0)` Type-1 leaf
     transfer under `u + 3v = 2M + 3`, proving `[[2, 1^{a_0-2}, 0^{2h+2}]] + [even]^{2k-1}`;
   - **E4 (`sr_e4_twin_pump_graceful`, `sr_e4_family_graceful`)**: `t = 2(M + h)` even-cut
     twin-star pumping `[1,1] → [1+q, 1+q]` when `{1, M} ⊆ B_0`, proving
     `[[1+q, 1+q, 0^{2h}]] + [[1,1]]^{2k-1}`;
   - **E5 (`sr_e5_uniform_kcut`)**: exact interior `(6q, 4q - 1)`-cut at `L_2`-star `w = 2q + 1`
     on `[[1,1]] * (2q)` (`q ≥ 2`), proving `[[1+t, 1]] + [[1,1]]^{2q-1}` with `f(.center) = 0`.
-/

namespace GracefulDiam6
namespace ShiftReflect

open IntervalCover KCutClosure DoubledForest

/-! ## 1. Shift-Reflect Partition Structure & Elementary `O(1)` Transitions -/

/-- Functional representation of a Shift-Reflect partition `SR(a, b; δ)` on `M = a.sum + b.sum`
    elements (`δ : Nat`). Slot `(p, j)` (`p < a.length, j < a[p]`) holds `uA p j ∈ [1, M]`
    producing difference `M + 1 + δ + p - uA p j`, and slot `(r, j)` (`r < b.length, j < b[r]`)
    holds `uB r j ∈ [1, M]` producing difference `r + uB r j`. -/
structure SRPart (a b : List Nat) (delta : Nat) where
  uA : Nat → Nat → Nat
  uB : Nat → Nat → Nat
  a_bound : ∀ p (hp : p < a.length) j (_ : j < a[p]'hp),
    1 ≤ uA p j ∧ uA p j ≤ a.sum + b.sum ∧ uA p j ≤ a.sum + b.sum + delta + p
  b_bound : ∀ r (hr : r < b.length) j (_ : j < b[r]'hr),
    1 ≤ uB r j ∧ uB r j ≤ a.sum + b.sum
  u_hit : ∀ u, 1 ≤ u → u ≤ a.sum + b.sum →
    (∃ (p : Nat) (hp : p < a.length) (j : Nat) (_ : j < a[p]'hp), uA p j = u) ∨
    (∃ (r : Nat) (hr : r < b.length) (j : Nat) (_ : j < b[r]'hr), uB r j = u)
  d_hit : ∀ d, 1 ≤ d → d ≤ a.sum + b.sum →
    (∃ (p : Nat) (hp : p < a.length) (j : Nat) (_ : j < a[p]'hp), a.sum + b.sum + 1 + delta + p - uA p j = d) ∨
    (∃ (r : Nat) (hr : r < b.length) (j : Nat) (_ : j < b[r]'hr), r + uB r j = d)

private theorem list_sum_eq_zero_of_all_zero :
    ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → xs.sum = 0
  | [], _ => rfl
  | x :: xs, hz => by
    have hx : x = 0 := hz x List.mem_cons_self
    have hxs : xs.sum = 0 := list_sum_eq_zero_of_all_zero xs (fun y hy => hz y (List.mem_cons_of_mem _ hy))
    simp [hx, hxs]

private theorem le_sum_of_mem_nat {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have ih := le_sum_of_mem_nat hr; omega

/-- Base case 1: All-zero arm vectors (`M = 0`) trivially satisfy `SRPart` for any `δ`. -/
def srPart_all_zero (a b : List Nat) (delta : Nat)
    (ha : ∀ x ∈ a, x = 0) (hb : ∀ y ∈ b, y = 0) : SRPart a b delta where
  uA _ _ := 0
  uB _ _ := 0
  a_bound p hp _ hj := by
    have h0 : a[p]'hp = 0 := ha _ (List.getElem_mem hp)
    omega
  b_bound r hr _ hj := by
    have h0 : b[r]'hr = 0 := hb _ (List.getElem_mem hr)
    omega
  u_hit _ hu1 hu2 := by
    rw [list_sum_eq_zero_of_all_zero a ha, list_sum_eq_zero_of_all_zero b hb] at hu2
    omega
  d_hit _ hd1 hd2 := by
    rw [list_sum_eq_zero_of_all_zero a ha, list_sum_eq_zero_of_all_zero b hb] at hd2
    omega

/-- Base case 2: Single `B`-arm `a = [], b = [m]` (`uB 0 j = j + 1`) satisfies `SRPart` for any `δ`. -/
def srPart_single_b (m delta : Nat) : SRPart [] [m] delta where
  uA _ _ := 0
  uB _ j := j + 1
  a_bound _ hp _ _ := by simp at hp
  b_bound r hr j hj := by
    cases r with
    | zero => simp at hj ⊢; omega
    | succ _ => simp at hr
  u_hit u hu1 hu2 := by
    simp at hu2
    exact Or.inr ⟨0, by simp, u - 1, by simp; omega, by omega⟩
  d_hit d hd1 hd2 := by
    simp at hd2
    exact Or.inr ⟨0, by simp, d - 1, by simp; omega, by omega⟩

/-- Transport `SRPart` across propositionally equal arm lists and `δ`. -/
def SRPart.cast {a a' b b' : List Nat} {d d' : Nat}
    (ha : a = a') (hb : b = b') (hd : d = d') (S : SRPart a b d) : SRPart a' b' d' :=
  ha ▸ hb ▸ hd ▸ S

theorem SRPart_cast_uA {a a' b b' : List Nat} {d d' : Nat}
    (ha : a = a') (hb : b = b') (hd : d = d') (S : SRPart a b d) (p j : Nat) :
    (S.cast ha hb hd).uA p j = S.uA p j := by
  subst ha; subst hb; subst hd; rfl

theorem SRPart_cast_uB {a a' b b' : List Nat} {d d' : Nat}
    (ha : a = a') (hb : b = b') (hd : d = d') (S : SRPart a b d) (r j : Nat) :
    (S.cast ha hb hd).uB r j = S.uB r j := by
  subst ha; subst hb; subst hd; rfl

/-- **Rule 1 (`B0_2`)**: Assign `{1, M}` to `B_0`, shifting inner values by `+1` (`b_0 ← b_0 + 2`,
    `δ` unchanged). -/
def rule_B0_2 {a bs : List Nat} {b0 delta : Nat}
    (S : SRPart a (b0 :: bs) delta) : SRPart a ((b0 + 2) :: bs) delta where
  uA p j := S.uA p j + 1
  uB r j :=
    match r, j with
    | 0, 0 => 1
    | 0, 1 => a.sum + (b0 :: bs).sum + 2
    | 0, j' + 2 => S.uB 0 j' + 1
    | r' + 1, j' => S.uB (r' + 1) j' + 1
  a_bound p hp j hj := by
    have hb := S.a_bound p hp j hj
    simp only [List.sum_cons] at hb ⊢
    omega
  b_bound r hr j hj := by
    cases r with
    | zero =>
      simp only [List.length_cons, List.getElem_cons_zero, List.sum_cons] at hr hj ⊢
      match j with
      | 0 => dsimp; omega
      | 1 => dsimp; omega
      | j' + 2 =>
        have hb := S.b_bound 0 (by simp) j' (by simp; omega)
        simp only [List.sum_cons] at hb
        dsimp; omega
    | succ r' =>
      simp only [List.length_cons, List.getElem_cons_succ, List.sum_cons] at hr hj ⊢
      have hb := S.b_bound (r' + 1) (by simp; omega) j (by simpa using hj)
      simp only [List.sum_cons] at hb
      omega
  u_hit u hu1 hu2 := by
    simp only [List.sum_cons] at hu2
    by_cases h1 : u = 1
    · subst h1
      exact Or.inr ⟨0, by simp, 0, by simp, rfl⟩
    · by_cases htop : u = a.sum + (b0 + bs.sum) + 2
      · subst htop
        exact Or.inr ⟨0, by simp, 1, by simp, rfl⟩
      · rcases S.u_hit (u - 1) (by omega) (by simp [List.sum_cons]; omega) with
          ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
        · exact Or.inl ⟨p, hp, j, hj, by omega⟩
        · cases r with
          | zero =>
            simp at hj
            exact Or.inr ⟨0, by simp, j + 2, by simp; omega, by dsimp; omega⟩
          | succ r' =>
            simp at hr hj
            exact Or.inr ⟨r' + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩
  d_hit d hd1 hd2 := by
    simp only [List.sum_cons] at hd2
    by_cases h1 : d = 1
    · subst h1
      exact Or.inr ⟨0, by simp, 0, by simp, rfl⟩
    · by_cases htop : d = a.sum + (b0 + bs.sum) + 2
      · subst htop
        exact Or.inr ⟨0, by simp, 1, by simp, by simp [List.sum_cons]⟩
      · rcases S.d_hit (d - 1) (by omega) (by simp [List.sum_cons]; omega) with
          ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
        · have hb := S.a_bound p hp j hj
          simp only [List.sum_cons] at hb heq
          exact Or.inl ⟨p, hp, j, hj, by simp only [List.sum_cons]; omega⟩
        · cases r with
          | zero =>
            simp at hj heq
            exact Or.inr ⟨0, by simp, j + 2, by simp; omega, by dsimp; omega⟩
          | succ r' =>
            simp at hr hj heq
            exact Or.inr ⟨r' + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩

/-- **Rule 2 (`A0_2`)**: At `δ = 0`, assign `{1, M}` to `A_0`, shifting inner values by `+1`
    (`a_0 ← a_0 + 2`, `δ = 0`). -/
def rule_A0_2 {as b : List Nat} {a0 : Nat}
    (S : SRPart (a0 :: as) b 0) : SRPart ((a0 + 2) :: as) b 0 where
  uA p j :=
    match p, j with
    | 0, 0 => 1
    | 0, 1 => (a0 :: as).sum + b.sum + 2
    | 0, j' + 2 => S.uA 0 j' + 1
    | p' + 1, j' => S.uA (p' + 1) j' + 1
  uB r j := S.uB r j + 1
  a_bound p hp j hj := by
    cases p with
    | zero =>
      simp only [List.length_cons, List.getElem_cons_zero] at hp hj ⊢
      match j with
      | 0 => dsimp; omega
      | 1 => simp only [List.sum_cons]; omega
      | j' + 2 =>
        have hb := S.a_bound 0 (by simp) j' (by simp; omega)
        simp only [List.sum_cons] at hb
        dsimp; omega
    | succ p' =>
      simp only [List.length_cons, List.getElem_cons_succ] at hp hj
      have hb := S.a_bound (p' + 1) (by simp; omega) j (by simpa using hj)
      simp only [List.sum_cons] at hb ⊢
      omega
  b_bound r hr j hj := by
    have hb := S.b_bound r hr j hj
    simp only [List.sum_cons] at hb ⊢
    omega
  u_hit u hu1 hu2 := by
    simp only [List.sum_cons] at hu2
    by_cases h1 : u = 1
    · subst h1
      exact Or.inl ⟨0, by simp, 0, by simp, rfl⟩
    · by_cases htop : u = (a0 + as.sum) + b.sum + 2
      · subst htop
        exact Or.inl ⟨0, by simp, 1, by simp, by simp [List.sum_cons]⟩
      · rcases S.u_hit (u - 1) (by omega) (by simp [List.sum_cons]; omega) with
          ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
        · cases p with
          | zero =>
            simp at hj
            exact Or.inl ⟨0, by simp, j + 2, by simp; omega, by dsimp; omega⟩
          | succ p' =>
            simp at hp hj
            exact Or.inl ⟨p' + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩
        · exact Or.inr ⟨r, hr, j, hj, by omega⟩
  d_hit d hd1 hd2 := by
    simp only [List.sum_cons] at hd2
    by_cases h1 : d = 1
    · subst h1
      exact Or.inl ⟨0, by simp, 1, by simp, by simp only [List.sum_cons]; omega⟩
    · by_cases htop : d = (a0 + as.sum) + b.sum + 2
      · subst htop
        exact Or.inl ⟨0, by simp, 0, by simp, by simp only [List.sum_cons]; omega⟩
      · rcases S.d_hit (d - 1) (by omega) (by simp [List.sum_cons]; omega) with
          ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
        · have hb := S.a_bound p hp j hj
          simp only [List.sum_cons] at hb heq
          cases p with
          | zero =>
            simp at hj
            exact Or.inl ⟨0, by simp, j + 2, by simp; omega, by simp only [List.sum_cons]; omega⟩
          | succ p' =>
            simp at hp hj
            exact Or.inl ⟨p' + 1, by simp; omega, j, by simpa using hj, by simp only [List.sum_cons]; omega⟩
        · exact Or.inr ⟨r, hr, j, hj, by omega⟩

/-- **Rule 3 (`B0_M`)**: Assign `M` to `B_0` (`b_0 ← b_0 + 1`, shifting `δ + 1 → δ`). -/
def rule_B0_M {a bs : List Nat} {b0 delta : Nat}
    (S : SRPart a (b0 :: bs) (delta + 1)) : SRPart a ((b0 + 1) :: bs) delta where
  uA := S.uA
  uB r j :=
    match r, j with
    | 0, 0 => a.sum + (b0 :: bs).sum + 1
    | 0, j' + 1 => S.uB 0 j'
    | r' + 1, j' => S.uB (r' + 1) j'
  a_bound p hp j hj := by
    have hb := S.a_bound p hp j hj
    simp only [List.sum_cons] at hb ⊢
    omega
  b_bound r hr j hj := by
    cases r with
    | zero =>
      simp only [List.length_cons, List.getElem_cons_zero, List.sum_cons] at hr hj ⊢
      match j with
      | 0 => dsimp; omega
      | j' + 1 =>
        have hb := S.b_bound 0 (by simp) j' (by simp; omega)
        simp only [List.sum_cons] at hb
        dsimp; omega
    | succ r' =>
      simp only [List.length_cons, List.getElem_cons_succ, List.sum_cons] at hr hj ⊢
      have hb := S.b_bound (r' + 1) (by simp; omega) j (by simpa using hj)
      simp only [List.sum_cons] at hb
      omega
  u_hit u hu1 hu2 := by
    simp only [List.sum_cons] at hu2
    by_cases htop : u = a.sum + (b0 + bs.sum) + 1
    · subst htop
      exact Or.inr ⟨0, by simp, 0, by simp, rfl⟩
    · rcases S.u_hit u hu1 (by simp [List.sum_cons]; omega) with
        ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · exact Or.inl ⟨p, hp, j, hj, heq⟩
      · cases r with
        | zero =>
          simp at hj
          exact Or.inr ⟨0, by simp, j + 1, by simp; omega, heq⟩
        | succ r' =>
          simp at hr hj
          exact Or.inr ⟨r' + 1, by simp; omega, j, by simpa using hj, heq⟩
  d_hit d hd1 hd2 := by
    simp only [List.sum_cons] at hd2
    by_cases htop : d = a.sum + (b0 + bs.sum) + 1
    · subst htop
      exact Or.inr ⟨0, by simp, 0, by simp, by simp [List.sum_cons]⟩
    · rcases S.d_hit d hd1 (by simp [List.sum_cons]; omega) with
        ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · simp only [List.sum_cons] at heq
        exact Or.inl ⟨p, hp, j, hj, by simp only [List.sum_cons]; omega⟩
      · cases r with
        | zero =>
          simp at hj
          exact Or.inr ⟨0, by simp, j + 1, by simp; omega, heq⟩
        | succ r' =>
          simp at hr hj
          exact Or.inr ⟨r' + 1, by simp; omega, j, by simpa using hj, heq⟩

/-- **Rule 4 (`B0_1`)**: Assign `1` to `B_0`, shifting inner values by `+1`
    (`b_0 ← b_0 + 1`, shifting `δ → δ + 1`). -/
def rule_B0_1 {a bs : List Nat} {b0 delta : Nat}
    (S : SRPart a (b0 :: bs) delta) : SRPart a ((b0 + 1) :: bs) (delta + 1) where
  uA p j := S.uA p j + 1
  uB r j :=
    match r, j with
    | 0, 0 => 1
    | 0, j' + 1 => S.uB 0 j' + 1
    | r' + 1, j' => S.uB (r' + 1) j' + 1
  a_bound p hp j hj := by
    have hb := S.a_bound p hp j hj
    simp only [List.sum_cons] at hb ⊢
    omega
  b_bound r hr j hj := by
    cases r with
    | zero =>
      simp only [List.length_cons, List.getElem_cons_zero, List.sum_cons] at hr hj ⊢
      match j with
      | 0 => dsimp; omega
      | j' + 1 =>
        have hb := S.b_bound 0 (by simp) j' (by simp; omega)
        simp only [List.sum_cons] at hb
        dsimp; omega
    | succ r' =>
      simp only [List.length_cons, List.getElem_cons_succ, List.sum_cons] at hr hj ⊢
      have hb := S.b_bound (r' + 1) (by simp; omega) j (by simpa using hj)
      simp only [List.sum_cons] at hb
      omega
  u_hit u hu1 hu2 := by
    simp only [List.sum_cons] at hu2
    by_cases h1 : u = 1
    · subst h1
      exact Or.inr ⟨0, by simp, 0, by simp, rfl⟩
    · rcases S.u_hit (u - 1) (by omega) (by simp [List.sum_cons]; omega) with
        ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · exact Or.inl ⟨p, hp, j, hj, by omega⟩
      · cases r with
        | zero =>
          simp at hj
          exact Or.inr ⟨0, by simp, j + 1, by simp; omega, by dsimp; omega⟩
        | succ r' =>
          simp at hr hj
          exact Or.inr ⟨r' + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩
  d_hit d hd1 hd2 := by
    simp only [List.sum_cons] at hd2
    by_cases h1 : d = 1
    · subst h1
      exact Or.inr ⟨0, by simp, 0, by simp, rfl⟩
    · rcases S.d_hit (d - 1) (by omega) (by simp [List.sum_cons]; omega) with
        ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · have hb := S.a_bound p hp j hj
        simp only [List.sum_cons] at hb heq
        exact Or.inl ⟨p, hp, j, hj, by simp only [List.sum_cons]; omega⟩
      · cases r with
        | zero =>
          simp at hj
          exact Or.inr ⟨0, by simp, j + 1, by simp; omega, by dsimp; omega⟩
        | succ r' =>
          simp at hr hj
          exact Or.inr ⟨r' + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩

/-- **Rule 5 (`drop_a0`)**: Prepend an empty `A_0` (`a_0 = 0`), shifting `δ + 1 → δ`. -/
def rule_drop_a0 {as b : List Nat} {delta : Nat}
    (S : SRPart as b (delta + 1)) : SRPart (0 :: as) b delta where
  uA p j :=
    match p with
    | 0 => 0
    | p' + 1 => S.uA p' j
  uB := S.uB
  a_bound p hp j hj := by
    cases p with
    | zero => simp at hj
    | succ p' =>
      simp only [List.length_cons, List.getElem_cons_succ, List.sum_cons] at hp hj ⊢
      have hb := S.a_bound p' (by omega) j hj
      omega
  b_bound r hr j hj := by
    simp only [List.sum_cons]
    have hb := S.b_bound r hr j hj
    omega
  u_hit u hu1 hu2 := by
    simp only [List.sum_cons, Nat.zero_add] at hu2
    rcases S.u_hit u hu1 hu2 with ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
    · exact Or.inl ⟨p + 1, by simp; omega, j, by simpa using hj, heq⟩
    · exact Or.inr ⟨r, hr, j, hj, heq⟩
  d_hit d hd1 hd2 := by
    simp only [List.sum_cons, Nat.zero_add] at hd2
    rcases S.d_hit d hd1 hd2 with ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
    · exact Or.inl ⟨p + 1, by simp; omega, j, by simpa using hj, by simp only [List.sum_cons]; omega⟩
    · exact Or.inr ⟨r, hr, j, hj, heq⟩

/-- **Rule 6 (`drop_b0_d0`)**: At `δ = 0`, prepend `b_0 = 0` and assign `M` to `A_0`
    (`a_0 ← a_0 + 1`, `δ = 0`). -/
def rule_drop_b0_d0 {as bs : List Nat} {a0 : Nat}
    (S : SRPart (a0 :: as) bs 0) : SRPart ((a0 + 1) :: as) (0 :: bs) 0 where
  uA p j :=
    match p, j with
    | 0, 0 => (a0 :: as).sum + bs.sum + 1
    | 0, j' + 1 => S.uA 0 j'
    | p' + 1, j' => S.uA (p' + 1) j'
  uB r j :=
    match r with
    | 0 => 0
    | r' + 1 => S.uB r' j
  a_bound p hp j hj := by
    cases p with
    | zero =>
      simp only [List.length_cons, List.getElem_cons_zero] at hp hj ⊢
      match j with
      | 0 => simp only [List.sum_cons]; omega
      | j' + 1 =>
        have hb := S.a_bound 0 (by simp) j' (by simp; omega)
        simp only [List.sum_cons] at hb
        dsimp; omega
    | succ p' =>
      simp only [List.length_cons, List.getElem_cons_succ] at hp hj
      have hb := S.a_bound (p' + 1) (by simp; omega) j (by simpa using hj)
      simp only [List.sum_cons] at hb ⊢
      omega
  b_bound r hr j hj := by
    cases r with
    | zero => simp at hj
    | succ r' =>
      simp only [List.length_cons, List.getElem_cons_succ] at hr hj
      have hb := S.b_bound r' (by omega) j hj
      simp only [List.sum_cons] at hb ⊢
      omega
  u_hit u hu1 hu2 := by
    simp only [List.sum_cons] at hu2
    by_cases htop : u = (a0 + as.sum) + bs.sum + 1
    · subst htop
      exact Or.inl ⟨0, by simp, 0, by simp, rfl⟩
    · rcases S.u_hit u hu1 (by simp [List.sum_cons]; omega) with
        ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · cases p with
        | zero =>
          simp at hj
          exact Or.inl ⟨0, by simp, j + 1, by simp; omega, heq⟩
        | succ p' =>
          simp at hp hj
          exact Or.inl ⟨p' + 1, by simp; omega, j, by simpa using hj, heq⟩
      · exact Or.inr ⟨r + 1, by simp; omega, j, by simpa using hj, heq⟩
  d_hit d hd1 hd2 := by
    simp only [List.sum_cons] at hd2
    by_cases h1 : d = 1
    · subst h1
      exact Or.inl ⟨0, by simp, 0, by simp, by simp only [List.sum_cons]; omega⟩
    · rcases S.d_hit (d - 1) (by omega) (by simp [List.sum_cons]; omega) with
        ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
      · have hb := S.a_bound p hp j hj
        simp only [List.sum_cons] at hb heq
        cases p with
        | zero =>
          simp at hj
          exact Or.inl ⟨0, by simp, j + 1, by simp; omega, by simp only [List.sum_cons]; omega⟩
        | succ p' =>
          simp at hp hj
          exact Or.inl ⟨p' + 1, by simp; omega, j, by simpa using hj, by simp only [List.sum_cons]; omega⟩
      · exact Or.inr ⟨r + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩

/-- **Rule 7 (`drop_b0_d1`)**: From `δ = 0`, prepend `b_0 = 1` (`B_0 = {1}`), assign `M` to `A_0`
    (`a_0 ← a_0 + 1`), and shift inner values by `+1`, producing `δ = 1`. -/
def rule_drop_b0_d1 {as bs : List Nat} {a0 : Nat}
    (S : SRPart (a0 :: as) bs 0) : SRPart ((a0 + 1) :: as) (1 :: bs) 1 where
  uA p j :=
    match p, j with
    | 0, 0 => (a0 :: as).sum + bs.sum + 2
    | 0, j' + 1 => S.uA 0 j' + 1
    | p' + 1, j' => S.uA (p' + 1) j' + 1
  uB r j :=
    match r with
    | 0 => 1
    | r' + 1 => S.uB r' j + 1
  a_bound p hp j hj := by
    cases p with
    | zero =>
      simp only [List.length_cons, List.getElem_cons_zero] at hp hj ⊢
      match j with
      | 0 => simp only [List.sum_cons]; omega
      | j' + 1 =>
        have hb := S.a_bound 0 (by simp) j' (by simp; omega)
        simp only [List.sum_cons] at hb
        dsimp; omega
    | succ p' =>
      simp only [List.length_cons, List.getElem_cons_succ] at hp hj
      have hb := S.a_bound (p' + 1) (by simp; omega) j (by simpa using hj)
      simp only [List.sum_cons] at hb ⊢
      omega
  b_bound r hr j hj := by
    cases r with
    | zero =>
      simp only [List.sum_cons]
      omega
    | succ r' =>
      simp only [List.length_cons, List.getElem_cons_succ] at hr hj
      have hb := S.b_bound r' (by omega) j hj
      simp only [List.sum_cons] at hb ⊢
      omega
  u_hit u hu1 hu2 := by
    simp only [List.sum_cons] at hu2
    by_cases h1 : u = 1
    · subst h1
      exact Or.inr ⟨0, by simp, 0, by simp, rfl⟩
    · by_cases htop : u = (a0 + as.sum) + bs.sum + 2
      · subst htop
        exact Or.inl ⟨0, by simp, 0, by simp, rfl⟩
      · rcases S.u_hit (u - 1) (by omega) (by simp [List.sum_cons]; omega) with
          ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
        · cases p with
          | zero =>
            simp at hj
            exact Or.inl ⟨0, by simp, j + 1, by simp; omega, by dsimp; omega⟩
          | succ p' =>
            simp at hp hj
            exact Or.inl ⟨p' + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩
        · exact Or.inr ⟨r + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩
  d_hit d hd1 hd2 := by
    simp only [List.sum_cons] at hd2
    by_cases h1 : d = 1
    · subst h1
      exact Or.inr ⟨0, by simp, 0, by simp, rfl⟩
    · by_cases h2 : d = 2
      · subst h2
        exact Or.inl ⟨0, by simp, 0, by simp, by simp only [List.sum_cons]; omega⟩
      · rcases S.d_hit (d - 2) (by omega) (by simp [List.sum_cons]; omega) with
          ⟨p, hp, j, hj, heq⟩ | ⟨r, hr, j, hj, heq⟩
        · have hb := S.a_bound p hp j hj
          simp only [List.sum_cons] at hb heq
          cases p with
          | zero =>
            simp at hj
            exact Or.inl ⟨0, by simp, j + 1, by simp; omega, by simp only [List.sum_cons]; omega⟩
          | succ p' =>
            simp at hp hj
            exact Or.inl ⟨p' + 1, by simp; omega, j, by simpa using hj, by simp only [List.sum_cons]; omega⟩
        · exact Or.inr ⟨r + 1, by simp; omega, j, by simpa using hj, by dsimp; omega⟩

/-- Iterate `rule_B0_2` `k` times (`b_0 ← b_0 + 2k`). -/
def iter_B0_2 : ∀ (k : Nat) {a bs : List Nat} {b0 delta : Nat},
    SRPart a (b0 :: bs) delta → SRPart a ((b0 + 2 * k) :: bs) delta
  | 0, _, _, _, _, S => S.cast rfl (by simp) rfl
  | k + 1, _, _, _, _, S =>
    (rule_B0_2 (iter_B0_2 k S)).cast rfl (congrArg (· :: _) (by omega)) rfl

/-- Iterate `rule_A0_2` `k` times at `δ = 0` (`a_0 ← a_0 + 2k`). -/
def iter_A0_2 : ∀ (k : Nat) {as b : List Nat} {a0 : Nat},
    SRPart (a0 :: as) b 0 → SRPart ((a0 + 2 * k) :: as) b 0
  | 0, _, _, _, S => S.cast (by simp) rfl rfl
  | k + 1, _, _, _, S =>
    (rule_A0_2 (iter_A0_2 k S)).cast (congrArg (· :: _) (by omega)) rfl rfl

/-- **Macro-Step 1 (`drop_even_a0_d0`)**: Prepends an even `a_0 = 2k` (`δ : 1 → 0`). -/
def macro_even_a0_d0 (k : Nat) {as b : List Nat}
    (S : SRPart as b 1) : SRPart ((2 * k) :: as) b 0 :=
  (iter_A0_2 k (rule_drop_a0 S)).cast (by simp) rfl rfl

/-- **Macro-Step 2 (`drop_odd_even_d0`)**: Prepends `(a_0 = 2ka + 1, b_0 = 2kb)` (`δ : 1 → 0`). -/
def macro_odd_even_d0 (ka kb : Nat) {as bs : List Nat}
    (S : SRPart as bs 1) : SRPart ((2 * ka + 1) :: as) ((2 * kb) :: bs) 0 := by
  have S1 : SRPart ((2 * ka) :: as) bs 0 := macro_even_a0_d0 ka S
  have S2 : SRPart ((2 * ka + 1) :: as) (0 :: bs) 0 := rule_drop_b0_d0 S1
  exact (iter_B0_2 kb S2).cast rfl (by simp) rfl

/-- **Macro-Step 3 (`drop_odd_odd_d1`)**: Prepends `(a_0 = 2ka + 1, b_0 = 2kb + 1)` (`δ : 1 → 1`). -/
def macro_odd_odd_d1 (ka kb : Nat) {as bs : List Nat}
    (S : SRPart as bs 1) : SRPart ((2 * ka + 1) :: as) ((2 * kb + 1) :: bs) 1 := by
  have S1 : SRPart ((2 * ka) :: as) bs 0 := macro_even_a0_d0 ka S
  have S2 : SRPart ((2 * ka + 1) :: as) (1 :: bs) 1 := rule_drop_b0_d1 S1
  exact (iter_B0_2 kb S2).cast rfl (congrArg (· :: bs) (by omega)) rfl

/-- Iterate `macro_odd_odd_d1` across equal-length lists of odd half-quotas `kas` and `kbs`. -/
def iter_odd_odd_d1 : ∀ (kas kbs : List Nat) (_ : kas.length = kbs.length) {as bs : List Nat},
    SRPart as bs 1 → SRPart (kas.map (fun k => 2 * k + 1) ++ as) (kbs.map (fun k => 2 * k + 1) ++ bs) 1
  | [], [], _, _, _, S => S
  | ka :: kas, kb :: kbs, hlen, _, _, S =>
    macro_odd_odd_d1 ka kb (iter_odd_odd_d1 kas kbs (by simp at hlen; exact hlen) S)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

/-! ## 2. Outer-Shell Peeling & Closed-Form Shift-Reflect Partitions -/

/-- Add `+ 2` to the first `q` entries of `xs`. -/
def add2Pre : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | q + 1, x :: xs => (x + 2) :: add2Pre q xs

private theorem add2Pre_length : ∀ (q : Nat) (xs : List Nat), (add2Pre q xs).length = xs.length
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | q + 1, _ :: xs => by simp [add2Pre, add2Pre_length q xs]

private theorem add2Pre_getElem :
    ∀ (q : Nat) (xs : List Nat) (i : Nat) (hi : i < (add2Pre q xs).length),
      (add2Pre q xs)[i]'hi = (xs[i]'(by rw [← add2Pre_length q xs]; exact hi)) + (if i < q then 2 else 0)
  | 0, _, _, _ => by simp [add2Pre]
  | _ + 1, [], _, hi => by simp [add2Pre] at hi
  | q + 1, x :: xs, 0, _ => by simp [add2Pre]
  | q + 1, _ :: xs, i + 1, hi => by
    simp only [add2Pre, List.getElem_cons_succ]
    rw [add2Pre_getElem q xs i (by simp [add2Pre] at hi; exact hi)]
    by_cases h : i < q <;> (have h2 : (i + 1 < q + 1) = (i < q) := propext ⟨by omega, by omega⟩; simp [h, h2])

private theorem add2Pre_sum :
    ∀ (q : Nat) (xs : List Nat), q ≤ xs.length → (add2Pre q xs).sum = xs.sum + 2 * q
  | 0, _, _ => by simp [add2Pre]
  | _ + 1, [], hle => by simp at hle
  | q + 1, x :: xs, hle => by
    simp only [add2Pre, List.sum_cons, List.length_cons] at hle ⊢
    have ih := add2Pre_sum q xs (by omega)
    omega

/-- Generic outer-shell lifting theorem: given an inner `SRPart a b delta` on `M' = a.sum + b.sum`
    and outer pairs `(oA0 p, oA1 p)` (`p < qa`) and `(oB0 r, oB1 r)` (`r < qb`) covering
    `[1, s] ∪ [M - s + 1, M]` (`s = qa + qb`, `M = M' + 2s`) in both `u` and `d`, produces
    `SRPart (add2Pre qa a) (add2Pre qb b) delta`. -/
def srPart_lift_shell {a b : List Nat} {delta qa qb : Nat}
    (hqa : qa ≤ a.length) (hqb : qb ≤ b.length)
    (S : SRPart a b delta)
    (oA0 oA1 oB0 oB1 : Nat → Nat)
    (hoA : ∀ p, p < qa →
      (1 ≤ oA0 p ∧ oA0 p ≤ a.sum + b.sum + 2 * (qa + qb) ∧ oA0 p ≤ a.sum + b.sum + 2 * (qa + qb) + delta + p) ∧
      (1 ≤ oA1 p ∧ oA1 p ≤ a.sum + b.sum + 2 * (qa + qb) ∧ oA1 p ≤ a.sum + b.sum + 2 * (qa + qb) + delta + p))
    (hoB : ∀ r, r < qb →
      (1 ≤ oB0 r ∧ oB0 r ≤ a.sum + b.sum + 2 * (qa + qb)) ∧
      (1 ≤ oB1 r ∧ oB1 r ≤ a.sum + b.sum + 2 * (qa + qb)))
    (hou_hit : ∀ u, (1 ≤ u ∧ u ≤ qa + qb) ∨ (a.sum + b.sum + (qa + qb) + 1 ≤ u ∧ u ≤ a.sum + b.sum + 2 * (qa + qb)) →
      (∃ p, p < qa ∧ (oA0 p = u ∨ oA1 p = u)) ∨
      (∃ r, r < qb ∧ (oB0 r = u ∨ oB1 r = u)))
    (hod_hit : ∀ d, (1 ≤ d ∧ d ≤ qa + qb) ∨ (a.sum + b.sum + (qa + qb) + 1 ≤ d ∧ d ≤ a.sum + b.sum + 2 * (qa + qb)) →
      (∃ p, p < qa ∧ (a.sum + b.sum + 2 * (qa + qb) + 1 + delta + p - oA0 p = d ∨
                       a.sum + b.sum + 2 * (qa + qb) + 1 + delta + p - oA1 p = d)) ∨
      (∃ r, r < qb ∧ (r + oB0 r = d ∨ r + oB1 r = d))) :
    SRPart (add2Pre qa a) (add2Pre qb b) delta where
  uA p j :=
    if p < qa then
      match j with
      | 0 => oA0 p
      | 1 => oA1 p
      | j' + 2 => (qa + qb) + S.uA p j'
    else
      (qa + qb) + S.uA p j
  uB r j :=
    if r < qb then
      match j with
      | 0 => oB0 r
      | 1 => oB1 r
      | j' + 2 => (qa + qb) + S.uB r j'
    else
      (qa + qb) + S.uB r j
  a_bound p hp j hj := by
    have hsumA := add2Pre_sum qa a hqa
    have hsumB := add2Pre_sum qb b hqb
    have hge := add2Pre_getElem qa a p hp
    have hp' : p < a.length := by rw [← add2Pre_length qa a]; exact hp
    rw [hsumA, hsumB]
    by_cases hlt : p < qa
    · simp only [hlt, ite_true] at hge ⊢
      match j with
      | 0 => have h := (hoA p hlt).1; dsimp; omega
      | 1 => have h := (hoA p hlt).2; dsimp; omega
      | j' + 2 =>
        have hb := S.a_bound p hp' j' (by omega)
        dsimp; omega
    · simp only [hlt, ite_false] at hge ⊢
      have hb := S.a_bound p hp' j (by omega)
      omega
  b_bound r hr j hj := by
    have hsumA := add2Pre_sum qa a hqa
    have hsumB := add2Pre_sum qb b hqb
    have hge := add2Pre_getElem qb b r hr
    have hr' : r < b.length := by rw [← add2Pre_length qb b]; exact hr
    rw [hsumA, hsumB]
    by_cases hlt : r < qb
    · simp only [hlt, ite_true] at hge ⊢
      match j with
      | 0 => have h := (hoB r hlt).1; dsimp; omega
      | 1 => have h := (hoB r hlt).2; dsimp; omega
      | j' + 2 =>
        have hb := S.b_bound r hr' j' (by omega)
        dsimp; omega
    · simp only [hlt, ite_false] at hge ⊢
      have hb := S.b_bound r hr' j (by omega)
      omega
  u_hit u hu1 hu2 := by
    have hsumA := add2Pre_sum qa a hqa
    have hsumB := add2Pre_sum qb b hqb
    rw [hsumA, hsumB] at hu2
    by_cases hout : u ≤ qa + qb ∨ a.sum + b.sum + (qa + qb) + 1 ≤ u
    · rcases hou_hit u (by rcases hout with h1 | h2; exact Or.inl ⟨hu1, h1⟩; exact Or.inr ⟨h2, by omega⟩) with
        ⟨p, hp_lt, h01⟩ | ⟨r, hr_lt, h01⟩
      · have hp : p < (add2Pre qa a).length := by rw [add2Pre_length]; omega
        have hge := add2Pre_getElem qa a p hp
        rcases h01 with h0 | h1
        · exact Or.inl ⟨p, hp, 0, by simp [hp_lt] at hge; omega, by simp [hp_lt, h0]⟩
        · exact Or.inl ⟨p, hp, 1, by simp [hp_lt] at hge; omega, by simp [hp_lt, h1]⟩
      · have hr : r < (add2Pre qb b).length := by rw [add2Pre_length]; omega
        have hge := add2Pre_getElem qb b r hr
        rcases h01 with h0 | h1
        · exact Or.inr ⟨r, hr, 0, by simp [hr_lt] at hge; omega, by simp [hr_lt, h0]⟩
        · exact Or.inr ⟨r, hr, 1, by simp [hr_lt] at hge; omega, by simp [hr_lt, h1]⟩
    · rcases S.u_hit (u - (qa + qb)) (by omega) (by omega) with
        ⟨p, hp', j, hj', heq⟩ | ⟨r, hr', j, hj', heq⟩
      · have hp : p < (add2Pre qa a).length := by rw [add2Pre_length]; exact hp'
        have hge := add2Pre_getElem qa a p hp
        by_cases hlt : p < qa
        · exact Or.inl ⟨p, hp, j + 2, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩
        · exact Or.inl ⟨p, hp, j, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩
      · have hr : r < (add2Pre qb b).length := by rw [add2Pre_length]; exact hr'
        have hge := add2Pre_getElem qb b r hr
        by_cases hlt : r < qb
        · exact Or.inr ⟨r, hr, j + 2, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩
        · exact Or.inr ⟨r, hr, j, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩
  d_hit d hd1 hd2 := by
    have hsumA := add2Pre_sum qa a hqa
    have hsumB := add2Pre_sum qb b hqb
    rw [hsumA, hsumB] at hd2 ⊢
    by_cases hout : d ≤ qa + qb ∨ a.sum + b.sum + (qa + qb) + 1 ≤ d
    · rcases hod_hit d (by rcases hout with h1 | h2; exact Or.inl ⟨hd1, h1⟩; exact Or.inr ⟨h2, by omega⟩) with
        ⟨p, hp_lt, h01⟩ | ⟨r, hr_lt, h01⟩
      · have hp : p < (add2Pre qa a).length := by rw [add2Pre_length]; omega
        have hge := add2Pre_getElem qa a p hp
        rcases h01 with h0 | h1
        · exact Or.inl ⟨p, hp, 0, by simp [hp_lt] at hge; omega, by simp [hp_lt]; omega⟩
        · exact Or.inl ⟨p, hp, 1, by simp [hp_lt] at hge; omega, by simp [hp_lt]; omega⟩
      · have hr : r < (add2Pre qb b).length := by rw [add2Pre_length]; omega
        have hge := add2Pre_getElem qb b r hr
        rcases h01 with h0 | h1
        · exact Or.inr ⟨r, hr, 0, by simp [hr_lt] at hge; omega, by simp [hr_lt]; omega⟩
        · exact Or.inr ⟨r, hr, 1, by simp [hr_lt] at hge; omega, by simp [hr_lt]; omega⟩
    · rcases S.d_hit (d - (qa + qb)) (by omega) (by omega) with
        ⟨p, hp', j, hj', heq⟩ | ⟨r, hr', j, hj', heq⟩
      · have hb := S.a_bound p hp' j hj'
        have hp : p < (add2Pre qa a).length := by rw [add2Pre_length]; exact hp'
        have hge := add2Pre_getElem qa a p hp
        by_cases hlt : p < qa
        · exact Or.inl ⟨p, hp, j + 2, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩
        · exact Or.inl ⟨p, hp, j, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩
      · have hr : r < (add2Pre qb b).length := by rw [add2Pre_length]; exact hr'
        have hge := add2Pre_getElem qb b r hr
        by_cases hlt : r < qb
        · exact Or.inr ⟨r, hr, j + 2, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩
        · exact Or.inr ⟨r, hr, j, by simp [hlt] at hge; omega, by simp [hlt]; omega⟩

/-- Outer shell `(0, 1)` (any `δ`): `B_0 ← {1, M}`. -/
def shell_01 {a b : List Nat} {delta : Nat} (hqb : 1 ≤ b.length)
    (S : SRPart a b delta) : SRPart (add2Pre 0 a) (add2Pre 1 b) delta := by
  refine srPart_lift_shell (Nat.zero_le _) hqb S (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (fun _ => a.sum + b.sum + 2)
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ _ => ⟨by omega, by omega⟩)
    (fun u hu => Or.inr ⟨0, Nat.zero_lt_one, by omega⟩)
    (fun d hd => Or.inr ⟨0, Nat.zero_lt_one, by omega⟩)

/-- Outer shell `(1, 0)` at `δ = 0`: `A_0 ← {1, M}`. -/
def shell_10_d0 {a b : List Nat} (hqa : 1 ≤ a.length)
    (S : SRPart a b 0) : SRPart (add2Pre 1 a) (add2Pre 0 b) 0 := by
  refine srPart_lift_shell hqa (Nat.zero_le _) S
    (fun _ => 1) (fun _ => a.sum + b.sum + 2) (fun _ => 0) (fun _ => 0)
    (fun _ _ => ⟨by omega, by omega⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun u hu => Or.inl ⟨0, Nat.zero_lt_one, by omega⟩)
    (fun d hd => Or.inl ⟨0, Nat.zero_lt_one, by omega⟩)

/-- Outer shell `(q, q)` at `δ = 0` (`q ≥ 1`): `B_r = {1 + r, M - 2q + 2 + r}`,
    `A_0 = {2q, M - 2q + 1}`, `A_p = {2q - p, M + 1 - p}` (`1 ≤ p < q`). -/
def shell_qq_d0 {a b : List Nat} {q : Nat} (hq : 1 ≤ q)
    (hqa : q ≤ a.length) (hqb : q ≤ b.length)
    (S : SRPart a b 0) : SRPart (add2Pre q a) (add2Pre q b) 0 := by
  let M := a.sum + b.sum + 2 * (q + q)
  let oA0 : Nat → Nat := fun p => 2 * q - p
  let oA1 : Nat → Nat := fun p => if p = 0 then M - 2 * q + 1 else M + 1 - p
  let oB0 : Nat → Nat := fun r => 1 + r
  let oB1 : Nat → Nat := fun r => M - 2 * q + 2 + r
  refine srPart_lift_shell hqa hqb S oA0 oA1 oB0 oB1 ?_ ?_ ?_ ?_
  · intro p hp
    dsimp [oA0, oA1, M]; split <;> omega
  · intro r hr
    dsimp [oB0, oB1, M]; omega
  · intro u hu
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · by_cases hlow : u ≤ q
      · exact Or.inr ⟨u - 1, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · exact Or.inl ⟨2 * q - u, by omega, Or.inl (by dsimp [oA0]; omega)⟩
    · by_cases heq1 : u = a.sum + b.sum + 2 * q + 1
      · exact Or.inl ⟨0, hq, Or.inr (by dsimp [oA1, M]; omega)⟩
      · by_cases hmid : u ≤ a.sum + b.sum + 3 * q + 1
        · exact Or.inr ⟨u - (a.sum + b.sum + 2 * q + 2), by omega, Or.inr (by dsimp [oB1, M]; omega)⟩
        · refine Or.inl ⟨a.sum + b.sum + 4 * q + 1 - u, by omega, Or.inr ?_⟩
          dsimp [oA1, M]; split <;> omega
  · intro d hd
    rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · by_cases hpar : d % 2 = 1
      · exact Or.inr ⟨(d - 1) / 2, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · by_cases htop : d = 2 * q
        · exact Or.inl ⟨0, hq, Or.inr (by dsimp [oA1, M]; omega)⟩
        · refine Or.inl ⟨d / 2, by omega, Or.inr ?_⟩
          dsimp [oA1, M]; split <;> omega
    · let off := d - (a.sum + b.sum + 2 * q + 1)
      by_cases hpar : off % 2 = 0
      · by_cases h0 : off = 0
        · exact Or.inl ⟨0, hq, Or.inl (by dsimp [oA0]; omega)⟩
        · exact Or.inl ⟨off / 2, by omega, Or.inl (by dsimp [oA0]; omega)⟩
      · exact Or.inr ⟨(off - 1) / 2, by omega, Or.inr (by dsimp [oB1, M]; omega)⟩

/-- Outer shell `(q, q)` at `δ = 1` (`q ≥ 1`): `B_r = {1 + r, M - 2q + 1 + r}`,
    `A_p = {2q - p, M - p}`. -/
def shell_qq_d1 {a b : List Nat} {q : Nat} (_hq : 1 ≤ q)
    (hqa : q ≤ a.length) (hqb : q ≤ b.length)
    (S : SRPart a b 1) : SRPart (add2Pre q a) (add2Pre q b) 1 := by
  let M := a.sum + b.sum + 2 * (q + q)
  let oA0 : Nat → Nat := fun p => 2 * q - p
  let oA1 : Nat → Nat := fun p => M - p
  let oB0 : Nat → Nat := fun r => 1 + r
  let oB1 : Nat → Nat := fun r => M - 2 * q + 1 + r
  refine srPart_lift_shell hqa hqb S oA0 oA1 oB0 oB1 ?_ ?_ ?_ ?_
  · intro p hp; dsimp [oA0, oA1, M]; omega
  · intro r hr; dsimp [oB0, oB1, M]; omega
  · intro u hu
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · by_cases hlow : u ≤ q
      · exact Or.inr ⟨u - 1, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · exact Or.inl ⟨2 * q - u, by omega, Or.inl (by dsimp [oA0]; omega)⟩
    · by_cases hmid : u ≤ a.sum + b.sum + 3 * q
      · exact Or.inr ⟨u - (a.sum + b.sum + 2 * q + 1), by omega, Or.inr (by dsimp [oB1, M]; omega)⟩
      · exact Or.inl ⟨a.sum + b.sum + 4 * q - u, by omega, Or.inr (by dsimp [oA1, M]; omega)⟩
  · intro d hd
    rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · by_cases hpar : d % 2 = 1
      · exact Or.inr ⟨(d - 1) / 2, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · exact Or.inl ⟨d / 2 - 1, by omega, Or.inr (by dsimp [oA1, M]; omega)⟩
    · let off := d - (a.sum + b.sum + 2 * q + 1)
      by_cases hpar : off % 2 = 0
      · exact Or.inr ⟨off / 2, by omega, Or.inr (by dsimp [oB1, M]; omega)⟩
      · exact Or.inl ⟨(off - 1) / 2, by omega, Or.inl (by dsimp [oA0]; omega)⟩

/-- Outer shell `(q, q + 1)` at `δ = 1` (`q ≥ 1`): `B_r = {1 + r, M - 2q + r}`,
    `A_p = {2q + 1 - p, M - p}`. -/
def shell_qq1_d1 {a b : List Nat} {q : Nat} (_hq : 1 ≤ q)
    (hqa : q ≤ a.length) (hqb : q + 1 ≤ b.length)
    (S : SRPart a b 1) : SRPart (add2Pre q a) (add2Pre (q + 1) b) 1 := by
  let M := a.sum + b.sum + 2 * (q + (q + 1))
  let oA0 : Nat → Nat := fun p => 2 * q + 1 - p
  let oA1 : Nat → Nat := fun p => M - p
  let oB0 : Nat → Nat := fun r => 1 + r
  let oB1 : Nat → Nat := fun r => M - 2 * q + r
  refine srPart_lift_shell hqa hqb S oA0 oA1 oB0 oB1 ?_ ?_ ?_ ?_
  · intro p hp; dsimp [oA0, oA1, M]; omega
  · intro r hr; dsimp [oB0, oB1, M]; omega
  · intro u hu
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · by_cases hlow : u ≤ q + 1
      · exact Or.inr ⟨u - 1, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · exact Or.inl ⟨2 * q + 1 - u, by omega, Or.inl (by dsimp [oA0]; omega)⟩
    · by_cases hmid : u ≤ a.sum + b.sum + 3 * q + 2
      · exact Or.inr ⟨u - (a.sum + b.sum + 2 * q + 2), by omega, Or.inr (by dsimp [oB1, M]; omega)⟩
      · exact Or.inl ⟨a.sum + b.sum + 4 * q + 2 - u, by omega, Or.inr (by dsimp [oA1, M]; omega)⟩
  · intro d hd
    rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · by_cases hpar : d % 2 = 1
      · exact Or.inr ⟨(d - 1) / 2, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · exact Or.inl ⟨d / 2 - 1, by omega, Or.inr (by dsimp [oA1, M]; omega)⟩
    · let off := d - (a.sum + b.sum + 2 * q + 2)
      by_cases hpar : off % 2 = 0
      · exact Or.inr ⟨off / 2, by omega, Or.inr (by dsimp [oB1, M]; omega)⟩
      · exact Or.inl ⟨(off - 1) / 2, by omega, Or.inl (by dsimp [oA0]; omega)⟩

/-- Outer shell `(q, q + 1)` at `δ = 0` (`q ≥ 1`, solving `[[1, 1]] * (2q + 1)`). -/
def shell_qq1_d0 {a b : List Nat} {q : Nat} (hq : 1 ≤ q)
    (hqa : q ≤ a.length) (hqb : q + 1 ≤ b.length)
    (S : SRPart a b 0) : SRPart (add2Pre q a) (add2Pre (q + 1) b) 0 := by
  let M := a.sum + b.sum + 2 * (q + (q + 1))
  let base := M - 2 * q
  let oA0 : Nat → Nat := fun p => 2 * q + 1 - p
  let oA1 : Nat → Nat := fun p => if p = 0 then M - 2 * q + 1 else M + 1 - p
  let oB0 : Nat → Nat := fun r => 1 + r
  let oB1 : Nat → Nat := fun r =>
    if q % 2 = 0 then
      if r = q then base + q
      else if r % 2 = 0 then base + 3 + r
      else base + (r - 1)
    else
      if r + 1 = q then base + q + 1
      else if r = q then base + q - 1
      else if r % 2 = 0 then base + 3 + r
      else base + (r - 1)
  refine srPart_lift_shell hqa hqb S oA0 oA1 oB0 oB1 ?_ ?_ ?_ ?_
  · intro p hp; dsimp [oA0, oA1, M]; split <;> omega
  · intro r hr; dsimp [oB0, oB1, base, M]; repeat (first | split | omega)
  · intro u hu
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · by_cases hlow : u ≤ q + 1
      · exact Or.inr ⟨u - 1, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · exact Or.inl ⟨2 * q + 1 - u, by omega, Or.inl (by dsimp [oA0]; omega)⟩
    · by_cases ha1_0 : u = base + 1
      · exact Or.inl ⟨0, hq, Or.inr (by dsimp [oA1, base, M] at ha1_0 ⊢; omega)⟩
      · by_cases ha1_hi : base + q + 2 ≤ u
        · refine Or.inl ⟨M + 1 - u, by dsimp [base, M] at ha1_hi; omega, Or.inr ?_⟩
          dsimp [oA1, base, M] at ha1_hi ⊢; split <;> omega
        · by_cases hqpar : q % 2 = 0
          · by_cases hmid : u = base + q
            · refine Or.inr ⟨q, by omega, Or.inr ?_⟩
              dsimp [oB1]; simp [hqpar, hmid]
            · by_cases hupar : (u - base) % 2 = 0
              · refine Or.inr ⟨(u - base) + 1, by dsimp [base, M] at hu1 ha1_hi; omega, Or.inr ?_⟩
                dsimp [oB1]; split <;> repeat (first | split | omega)
              · refine Or.inr ⟨(u - base) - 3, by dsimp [base, M] at hu1 ha1_0; omega, Or.inr ?_⟩
                dsimp [oB1]; split <;> repeat (first | split | omega)
          · by_cases htop1 : u = base + q + 1
            · refine Or.inr ⟨q - 1, by omega, Or.inr ?_⟩
              dsimp [oB1]; split <;> repeat (first | split | omega)
            · by_cases htop2 : u = base + q - 1
              · refine Or.inr ⟨q, by omega, Or.inr ?_⟩
                dsimp [oB1]; split <;> repeat (first | split | omega)
              · by_cases hupar : (u - base) % 2 = 0
                · refine Or.inr ⟨(u - base) + 1, by dsimp [base, M] at hu1 ha1_hi; omega, Or.inr ?_⟩
                  dsimp [oB1]; split <;> repeat (first | split | omega)
                · refine Or.inr ⟨(u - base) - 3, by dsimp [base, M] at hu1 ha1_0; omega, Or.inr ?_⟩
                  dsimp [oB1]; split <;> repeat (first | split | omega)
  · intro d hd
    rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · by_cases hpar : d % 2 = 1
      · exact Or.inr ⟨(d - 1) / 2, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · by_cases htop : d = 2 * q
        · exact Or.inl ⟨0, hq, Or.inr (by dsimp [oA1, M]; omega)⟩
        · refine Or.inl ⟨d / 2, by omega, Or.inr ?_⟩
          dsimp [oA1, M]; split <;> omega
    · let off := d - base
      by_cases htopM : d = M
      · by_cases hqpar : q % 2 = 0
        · refine Or.inr ⟨q, by omega, Or.inr ?_⟩
          dsimp [oB1, base, M]; split <;> repeat (first | split | omega)
        · refine Or.inr ⟨q - 1, by omega, Or.inr ?_⟩
          dsimp [oB1, base, M]; split <;> repeat (first | split | omega)
      · by_cases hpar : off % 2 = 0
        · exact Or.inl ⟨off / 2, by dsimp [off, base, M] at *; omega, Or.inl (by dsimp [oA0, off, base, M] at *; omega)⟩
        · by_cases hqodd_top : q % 2 = 1 ∧ d = M - 1
          · refine Or.inr ⟨q, by omega, Or.inr ?_⟩
            dsimp [oB1, base, M]; split <;> repeat (first | split | omega)
          · by_cases hmod4 : off % 4 = 1
            · refine Or.inr ⟨(off - 1) / 2 + 1, by dsimp [off, base, M] at *; omega, Or.inr ?_⟩
              dsimp [oB1, off, base, M] at *; split <;> repeat (first | split | omega)
            · refine Or.inr ⟨(off - 3) / 2, by dsimp [off, base, M] at *; omega, Or.inr ?_⟩
              dsimp [oB1, off, base, M] at *; split <;> repeat (first | split | omega)

/-- Outer shell `(q + 1, q)` at `δ = 0` (`q ≥ 1`): `B_r = {1 + r, M - 2q + 1 + r}`,
    `A_0 = {2q + 1, M - 2q}`, `A_p = {2q + 1 - p, M + 1 - p}` (`1 ≤ p ≤ q`). -/
def shell_q1q_d0 {a b : List Nat} {q : Nat} (_hq : 1 ≤ q)
    (hqa : q + 1 ≤ a.length) (hqb : q ≤ b.length)
    (S : SRPart a b 0) : SRPart (add2Pre (q + 1) a) (add2Pre q b) 0 := by
  let M := a.sum + b.sum + 2 * ((q + 1) + q)
  let oA0 : Nat → Nat := fun p => 2 * q + 1 - p
  let oA1 : Nat → Nat := fun p => if p = 0 then M - 2 * q else M + 1 - p
  let oB0 : Nat → Nat := fun r => 1 + r
  let oB1 : Nat → Nat := fun r => M - 2 * q + 1 + r
  refine srPart_lift_shell hqa hqb S oA0 oA1 oB0 oB1 ?_ ?_ ?_ ?_
  · intro p hp; dsimp [oA0, oA1, M]; split <;> omega
  · intro r hr; dsimp [oB0, oB1, M]; omega
  · intro u hu
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · by_cases hlow : u ≤ q
      · exact Or.inr ⟨u - 1, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · exact Or.inl ⟨2 * q + 1 - u, by omega, Or.inl (by dsimp [oA0]; omega)⟩
    · by_cases heq0 : u = M - 2 * q
      · exact Or.inl ⟨0, by omega, Or.inr (by dsimp [oA1, M] at heq0 ⊢; omega)⟩
      · by_cases hmid : u ≤ M - q
        · exact Or.inr ⟨u - (M - 2 * q + 1), by dsimp [M] at *; omega, Or.inr (by dsimp [oB1, M] at *; omega)⟩
        · refine Or.inl ⟨M + 1 - u, by dsimp [M] at *; omega, Or.inr ?_⟩
          dsimp [oA1, M] at *; split <;> omega
  · intro d hd
    rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · by_cases hpar : d % 2 = 1
      · by_cases htop : d = 2 * q + 1
        · exact Or.inl ⟨0, by omega, Or.inr (by dsimp [oA1, M]; omega)⟩
        · exact Or.inr ⟨(d - 1) / 2, by omega, Or.inl (by dsimp [oB0]; omega)⟩
      · refine Or.inl ⟨d / 2, by omega, Or.inr ?_⟩
        dsimp [oA1, M]; split <;> omega
    · let off := d - (M - 2 * q)
      by_cases hpar : off % 2 = 0
      · exact Or.inl ⟨off / 2, by dsimp [off, M] at *; omega, Or.inl (by dsimp [oA0, off, M] at *; omega)⟩
      · exact Or.inr ⟨(off - 1) / 2, by dsimp [off, M] at *; omega, Or.inr (by dsimp [oB1, off, M] at *; omega)⟩

/-- Subtract `2` from all nonzero entries of `xs`, counting how many entries were `≥ 2`. -/
def sub2Pos : List Nat → List Nat
  | [] => []
  | x :: xs => (if 2 ≤ x then x - 2 else x) :: sub2Pos xs

def countGe2 : List Nat → Nat
  | [] => 0
  | x :: xs => (if 2 ≤ x then 1 else 0) + countGe2 xs

/-- Predicate that `(b, a)` comes from alternating a monotone non-increasing list of even numbers:
    `b.length = a.length` or `b.length = a.length + 1`, all entries are even, and
    `b_0 ≥ a_0 ≥ b_1 ≥ a_1 ≥ ...`. -/
inductive InterleavedEven : List Nat → List Nat → Prop where
  | nil : InterleavedEven [] []
  | single (y : Nat) : y % 2 = 0 → InterleavedEven [y] []
  | cons (y x : Nat) (ys xs : List Nat) :
      y % 2 = 0 → x % 2 = 0 → x ≤ y → (∀ y1 ∈ ys.head?, y1 ≤ x) →
      InterleavedEven ys xs → InterleavedEven (y :: ys) (x :: xs)

private theorem nonIncr_le_zero :
    ∀ (xs : List Nat), (∀ i (hi : i + 1 < xs.length), (xs[i + 1]'hi) ≤ (xs[i]'(by omega))) →
      ∀ k (hk : k < xs.length), (xs[k]'hk) ≤ (xs[0]'(by omega))
  | _, _, 0, _ => Nat.le_refl _
  | xs, hmon, k + 1, hk =>
    Nat.le_trans (hmon k hk) (nonIncr_le_zero xs hmon k (by omega))

private theorem nonIncr_le_head (x : Nat) (xs : List Nat)
    (hmon : ∀ i (hi : i + 1 < (x :: xs).length), ((x :: xs)[i + 1]'hi) ≤ ((x :: xs)[i]'(by omega)))
    (k : Nat) (hk : k < (x :: xs).length) : ((x :: xs)[k]'hk) ≤ x :=
  nonIncr_le_zero (x :: xs) hmon k hk

private theorem countGe2_eq_zero_of_all_zero :
    ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → countGe2 xs = 0
  | [], _ => rfl
  | x :: xs, hz => by
    rw [countGe2, hz x List.mem_cons_self,
      countGe2_eq_zero_of_all_zero xs (fun y hy => hz y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem sub2Pos_eq_self_of_all_zero :
    ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → sub2Pos xs = xs
  | [], _ => rfl
  | x :: xs, hz => by
    have hx : x = 0 := hz x List.mem_cons_self
    rw [sub2Pos, hx,
      sub2Pos_eq_self_of_all_zero xs (fun y hy => hz y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem interleaved_nonIncr_b :
    ∀ {b a : List Nat}, InterleavedEven b a →
      ∀ i (hi : i + 1 < b.length), (b[i + 1]'hi) ≤ (b[i]'(by omega))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .single _ _, _, hi => by simp at hi
  | _, _, .cons _ _ [] _ _ _ _ _ _, _, hi => by simp at hi
  | _, _, .cons y x (y1 :: ys) xs _ _ hxy hh _, 0, _ => by
    have hy1 : y1 ≤ x := hh y1 rfl
    simp; omega
  | _, _, .cons _ _ (y1 :: ys) xs _ _ _ _ hrest, i + 1, hi => by
    have hi' : i + 1 < (y1 :: ys).length := by simp at hi ⊢; omega
    exact interleaved_nonIncr_b hrest i hi'

private theorem interleaved_nonIncr_a :
    ∀ {b a : List Nat}, InterleavedEven b a →
      ∀ i (hi : i + 1 < a.length), (a[i + 1]'hi) ≤ (a[i]'(by omega))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .single _ _, _, hi => by simp at hi
  | _, _, .cons _ _ _ [] _ _ _ _ _, _, hi => by simp at hi
  | _, _, .cons _ _ [] (_ :: _) _ _ _ _ hrest, _, _ => by cases hrest
  | _, _, .cons _ x (y1 :: ys) (x1 :: xs) _ _ _ hh hrest, 0, _ => by
    cases hrest with
    | cons _ _ _ _ _ _ hx1 _ _ =>
      have hy1 : y1 ≤ x := hh y1 rfl
      simp; omega
  | _, _, .cons _ _ (y1 :: ys) (x1 :: xs) _ _ _ _ hrest, i + 1, hi => by
    have hi' : i + 1 < (x1 :: xs).length := by simp at hi ⊢; omega
    exact interleaved_nonIncr_a hrest i hi'

private theorem prefix_add2_sub2 :
    ∀ (xs : List Nat), (∀ x ∈ xs, x % 2 = 0) →
      (∀ i (hi : i + 1 < xs.length), (xs[i + 1]'hi) ≤ (xs[i]'(by omega))) →
      countGe2 xs ≤ xs.length ∧ add2Pre (countGe2 xs) (sub2Pos xs) = xs
  | [], _, _ => ⟨Nat.le_refl 0, rfl⟩
  | x :: xs, hev, hmon => by
    have hx_ev : x % 2 = 0 := hev x List.mem_cons_self
    have hxs_ev : ∀ y ∈ xs, y % 2 = 0 := fun y hy => hev y (List.mem_cons_of_mem _ hy)
    have hxs_mon : ∀ i (hi : i + 1 < xs.length), (xs[i + 1]'hi) ≤ (xs[i]'(by omega)) :=
      fun i hi => by
        have h1 := hmon (i + 1) (by simp; omega)
        simpa using h1
    have ⟨hle, heq⟩ := prefix_add2_sub2 xs hxs_ev hxs_mon
    by_cases hx2 : 2 ≤ x
    · refine ⟨by simp [countGe2, hx2]; omega, ?_⟩
      simp only [countGe2, sub2Pos, hx2, ite_true, Nat.one_add, add2Pre]
      rw [heq]; simp; omega
    · have hx0 : x = 0 := by omega
      have hzero : ∀ y ∈ xs, y = 0 := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        have hle0 := nonIncr_le_zero (x :: xs) hmon (k + 1) (by simp; omega)
        simp [hx0] at hle0; exact hle0
      rw [countGe2, sub2Pos, countGe2_eq_zero_of_all_zero xs hzero,
          sub2Pos_eq_self_of_all_zero xs hzero]
      simp [hx2, add2Pre]

private theorem interleaved_props :
    ∀ {b a : List Nat}, InterleavedEven b a →
      (∀ y ∈ b, y % 2 = 0) ∧ (∀ x ∈ a, x % 2 = 0) ∧
      (countGe2 b = countGe2 a ∨ countGe2 b = countGe2 a + 1) ∧
      InterleavedEven (sub2Pos b) (sub2Pos a)
  | _, _, .nil => ⟨by simp, by simp, Or.inl rfl, .nil⟩
  | _, _, .single y hy => by
    refine ⟨fun z hz => by simp at hz; subst hz; exact hy, by simp, ?_, ?_⟩
    · dsimp [countGe2]; by_cases h2 : 2 ≤ y <;> simp [h2]
    · dsimp [sub2Pos]; apply InterleavedEven.single; split <;> omega
  | _, _, .cons y x ys xs hy hx hxy hh hrest => by
    have ⟨hb_ev, ha_ev, hcnt, hsub⟩ := interleaved_props hrest
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz; rcases List.mem_cons.mp hz with rfl | h; exact hy; exact hb_ev z h
    · intro z hz; rcases List.mem_cons.mp hz with rfl | h; exact hx; exact ha_ev z h
    · by_cases hx2 : 2 ≤ x
      · have hy2 : 2 ≤ y := by omega
        simp [countGe2, hx2, hy2]; omega
      · have hx0 : x = 0 := by omega
        have hys0 : countGe2 ys = 0 := by
          cases ys with
          | nil => rfl
          | cons y1 ys' =>
            have hy1 : y1 ≤ x := hh y1 rfl
            have hy1_0 : y1 = 0 := by omega
            have hmon := interleaved_nonIncr_b hrest
            have hall : ∀ z ∈ y1 :: ys', z = 0 := by
              intro z hz
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
              have hle := nonIncr_le_head y1 ys' hmon k hk
              omega
            exact countGe2_eq_zero_of_all_zero _ hall
        have hxs0 : countGe2 xs = 0 := by
          rcases hcnt with hc | hc <;> (rw [hys0] at hc; omega)
        dsimp [countGe2]
        by_cases hy2 : 2 ≤ y <;> simp [hy2, hx2, hys0, hxs0]
    · dsimp [sub2Pos]
      refine InterleavedEven.cons _ _ _ _ (by split <;> omega) (by split <;> omega)
        (by split <;> split <;> omega) ?_ hsub
      intro z hz
      cases ys with
      | nil => simp [sub2Pos] at hz
      | cons y1 ys' =>
        simp [sub2Pos] at hz
        have hy1 : y1 ≤ x := hh y1 rfl
        have hy1_ev : y1 % 2 = 0 := hb_ev y1 List.mem_cons_self
        subst hz; split <;> split <;> omega

private theorem interleaved_qb_pos_of_sum_pos {b a : List Nat}
    (hint : InterleavedEven b a) (hpos : 0 < a.sum + b.sum) : 1 ≤ countGe2 b := by
  cases hint with
  | nil => simp at hpos
  | single y hy =>
    simp only [List.sum_nil, Nat.zero_add, List.sum_cons] at hpos
    dsimp [countGe2]
    have hy2 : 2 ≤ y := by omega
    simp [hy2]
  | cons y x ys xs hy hx hxy hh hrest =>
    by_cases hy2 : 2 ≤ y
    · dsimp [countGe2]; simp [hy2]
    · have hy0 : y = 0 := by omega
      have hx0 : x = 0 := by omega
      have hmon_b := interleaved_nonIncr_b (.cons y x ys xs hy hx hxy hh hrest)
      have hmon_a := interleaved_nonIncr_a (.cons y x ys xs hy hx hxy hh hrest)
      have hb0 : ∀ z ∈ y :: ys, z = 0 := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
        have hle := nonIncr_le_head y ys hmon_b k hk
        omega
      have ha0 : ∀ z ∈ x :: xs, z = 0 := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
        have hle := nonIncr_le_head x xs hmon_a k hk
        omega
      rw [list_sum_eq_zero_of_all_zero _ ha0, list_sum_eq_zero_of_all_zero _ hb0] at hpos
      omega

/-- **Inductive Even-Arm Peeling (`peel_even_d01`)**: For every `δ ∈ {0, 1}` and every
    `InterleavedEven b a`, `SRPart a b delta` holds. -/
def peel_even_d01 : ∀ (fuel : Nat) (a b : List Nat) (delta : Nat)
    (_hdel : delta = 0 ∨ delta = 1) (_hsum : a.sum + b.sum ≤ fuel)
    (_hint : InterleavedEven b a), SRPart a b delta
  | 0, a, b, delta, _, hsum, _ => by
    have ha0 : ∀ x ∈ a, x = 0 := fun x hx => by have := le_sum_of_mem_nat hx; omega
    have hb0 : ∀ y ∈ b, y = 0 := fun y hy => by have := le_sum_of_mem_nat hy; omega
    exact srPart_all_zero a b delta ha0 hb0
  | fuel + 1, a, b, delta, hdel, hsum, hint => by
    by_cases hzero : a.sum + b.sum = 0
    · have ha0 : ∀ x ∈ a, x = 0 := fun x hx => by have := le_sum_of_mem_nat hx; omega
      have hb0 : ∀ y ∈ b, y = 0 := fun y hy => by have := le_sum_of_mem_nat hy; omega
      exact srPart_all_zero a b delta ha0 hb0
    · have ⟨hb_ev, ha_ev, hcnt, hsub⟩ := interleaved_props hint
      have ⟨hqa_le, ha_eq⟩ := prefix_add2_sub2 a ha_ev (interleaved_nonIncr_a hint)
      have ⟨hqb_le, hb_eq⟩ := prefix_add2_sub2 b hb_ev (interleaved_nonIncr_b hint)
      let qa := countGe2 a
      let qb := countGe2 b
      have hqb_pos : 1 ≤ qb := interleaved_qb_pos_of_sum_pos hint (by omega)
      have hqa_sub : qa ≤ (sub2Pos a).length := by
        rw [← add2Pre_length qa (sub2Pos a), ha_eq]; exact hqa_le
      have hqb_sub : qb ≤ (sub2Pos b).length := by
        rw [← add2Pre_length qb (sub2Pos b), hb_eq]; exact hqb_le
      have hsum_sub : (sub2Pos a).sum + (sub2Pos b).sum ≤ fuel := by
        have hsA := add2Pre_sum qa (sub2Pos a) hqa_sub
        have hsB := add2Pre_sum qb (sub2Pos b) hqb_sub
        rw [ha_eq] at hsA; rw [hb_eq] at hsB
        omega
      have S_in := peel_even_d01 fuel (sub2Pos a) (sub2Pos b) delta hdel hsum_sub hsub
      by_cases hqa0 : qa = 0
      · have hqb1 : qb = 1 := by dsimp [qa, qb] at *; omega
        have S_out := shell_01 (by omega) S_in
        exact S_out.cast (by rw [← hqa0]; exact ha_eq) (by rw [← hqb1]; exact hb_eq) rfl
      · by_cases heq_q : qb = qa
        · by_cases hd0 : delta = 0
          · subst hd0
            have S_out := shell_qq_d0 (q := qa) (by omega) hqa_sub (by omega) S_in
            exact S_out.cast ha_eq (by rw [← heq_q]; exact hb_eq) rfl
          · have hd1 : delta = 1 := by omega
            subst hd1
            have S_out := shell_qq_d1 (q := qa) (by omega) hqa_sub (by omega) S_in
            exact S_out.cast ha_eq (by rw [← heq_q]; exact hb_eq) rfl
        · have hsucc_q : qb = qa + 1 := by dsimp [qa, qb] at *; omega
          by_cases hd0 : delta = 0
          · subst hd0
            have S_out := shell_qq1_d0 (q := qa) (by omega) hqa_sub (by omega) S_in
            exact S_out.cast ha_eq (by rw [← hsucc_q]; exact hb_eq) rfl
          · have hd1 : delta = 1 := by omega
            subst hd1
            have S_out := shell_qq1_d1 (q := qa) (by omega) hqa_sub (by omega) S_in
            exact S_out.cast ha_eq (by rw [← hsucc_q]; exact hb_eq) rfl

def peel_even_d0 (a b : List Nat) (hint : InterleavedEven b a) : SRPart a b 0 :=
  peel_even_d01 (a.sum + b.sum) a b 0 (Or.inl rfl) (Nat.le_refl _) hint

def peel_even_d1 (a b : List Nat) (hint : InterleavedEven b a) : SRPart a b 1 :=
  peel_even_d01 (a.sum + b.sum) a b 1 (Or.inr rfl) (Nat.le_refl _) hint

/-- `repTwos k` produces `[2, ..., 2]` of length `k`. -/
def repTwos : Nat → List Nat
  | 0 => []
  | k + 1 => 2 :: repTwos k

theorem repTwos_length : ∀ k, (repTwos k).length = k
  | 0 => rfl
  | k + 1 => by simp [repTwos, repTwos_length k]

theorem repTwos_sum : ∀ k, (repTwos k).sum = 2 * k
  | 0 => rfl
  | k + 1 => by simp [repTwos, repTwos_sum k]; omega

theorem repTwos_pos : ∀ k x, x ∈ repTwos k → 1 ≤ x
  | 0, _, h => by simp [repTwos] at h
  | k + 1, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · exact repTwos_pos k x h'

theorem repTwos_getElem :
    ∀ (k i : Nat) (hi : i < (repTwos k).length), (repTwos k)[i]'hi = 2
  | 0, _, hi => by simp [repTwos] at hi
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, hi => repTwos_getElem k i (by simp [repTwos] at hi; exact hi)

private theorem interleaved_repTwos_eq : ∀ q : Nat, InterleavedEven (repTwos q) (repTwos q)
  | 0 => .nil
  | q + 1 => by
    dsimp [repTwos]
    refine InterleavedEven.cons 2 2 (repTwos q) (repTwos q) rfl rfl (Nat.le_refl 2) ?_
      (interleaved_repTwos_eq q)
    intro y1 hy1
    cases q with
    | zero => simp [repTwos] at hy1
    | succ _ => simp [repTwos] at hy1; omega

private theorem interleaved_repTwos_succ : ∀ q : Nat, InterleavedEven (repTwos (q + 1)) (repTwos q)
  | 0 => .single 2 rfl
  | q + 1 => by
    dsimp [repTwos]
    refine InterleavedEven.cons 2 2 (repTwos (q + 1)) (repTwos q) rfl rfl (Nat.le_refl 2) ?_
      (interleaved_repTwos_succ q)
    intro y1 hy1
    dsimp [repTwos] at hy1
    simp at hy1; omega

/-- Closed-form SR partition for `[[1, 1]] * D` (`D ≥ 2`): `a = [2]^{D/2}, b = [2]^{(D+1)/2}`. -/
def sr_uniform11_part (D : Nat) (_hD : 2 ≤ D) :
    SRPart (repTwos (D / 2)) (repTwos ((D + 1) / 2)) 0 := by
  by_cases hpar : D % 2 = 0
  · have heq : (D + 1) / 2 = D / 2 := by omega
    rw [heq]
    exact peel_even_d0 _ _ (interleaved_repTwos_eq (D / 2))
  · have heq : (D + 1) / 2 = D / 2 + 1 := by omega
    rw [heq]
    exact peel_even_d0 _ _ (interleaved_repTwos_succ (D / 2))

/-! ### Closed-Form `E = 0, D = 4t` Base & Arbitrary All-Odd `D = 4t` Partitions -/

def baseB4t (t r : Nat) : Nat :=
  if r < t then 1 + r else 2 + r

def baseA4t_odd (t p : Nat) : Nat :=
  if p = t - 1 then t + 1
  else if p = 1 then 2 * t + 2
  else if p = t then 3 * t + 3
  else if t + 1 ≤ p then 4 * t + 2 - p
  else if p % 2 = 0 then 4 * t - 1 - p
  else 4 * t + 3 - p

def baseA4t_ev_sodd (t p : Nat) : Nat :=
  if p = t - 2 then 3 * t + 1
  else if p = t then 3 * t + 5
  else if p % 4 = 0 then 4 * t - 3 - p
  else 4 * t + 5 - p

def baseA4t_ev_seven (t p : Nat) : Nat :=
  if p = t - 4 then 3 * t + 1
  else if p = t - 2 then 3 * t + 7
  else if p = t then 3 * t + 3
  else if p % 4 = 0 then 4 * t - 3 - p
  else 4 * t + 5 - p

def baseA4t_even (t p : Nat) : Nat :=
  if p = t - 1 then t + 1
  else if p = 2 then 2 * t + 2
  else if t + 2 ≤ p then 4 * t + 2 - p
  else if p = 1 then 4 * t
  else if p = t + 1 then 3 * t + 2
  else if p % 2 = 1 then 4 * t + 1 - p
  else if p = 0 then 4 * t - 3
  else if t = 4 then 3 * t + 3
  else if t % 4 = 2 then baseA4t_ev_sodd t p
  else baseA4t_ev_seven t p

def baseA4t (t p : Nat) : Nat :=
  if t = 1 then
    if p = 0 then 2 else 4
  else if t = 2 then
    if p = 0 then 7 else if p = 1 then 3 else if p = 2 then 6 else 8
  else if t % 2 = 1 then
    baseA4t_odd t p
  else
    baseA4t_even t p

private theorem baseA4t_odd_bound (t p : Nat) (ht : 3 ≤ t) (hp : p < 2 * t) :
    1 ≤ baseA4t_odd t p ∧ baseA4t_odd t p ≤ 4 * t := by
  unfold baseA4t_odd
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split <;> omega

private theorem baseA4t_ev_sodd_bound (t p : Nat) (ht : 6 ≤ t) (hp4 : 4 ≤ p) (hpe : p % 2 = 0) (hp : p ≤ t) :
    1 ≤ baseA4t_ev_sodd t p ∧ baseA4t_ev_sodd t p ≤ 4 * t := by
  unfold baseA4t_ev_sodd
  split; · omega
  split; · omega
  split <;> omega

private theorem baseA4t_ev_seven_bound (t p : Nat) (ht : 8 ≤ t) (hp4 : 4 ≤ p) (hpe : p % 2 = 0) (hp : p ≤ t) :
    1 ≤ baseA4t_ev_seven t p ∧ baseA4t_ev_seven t p ≤ 4 * t := by
  unfold baseA4t_ev_seven
  split; · omega
  split; · omega
  split; · omega
  split <;> omega

private theorem baseA4t_even_bound (t p : Nat) (ht : 4 ≤ t) (hev : t % 2 = 0) (hp : p < 2 * t) :
    1 ≤ baseA4t_even t p ∧ baseA4t_even t p ≤ 4 * t := by
  unfold baseA4t_even
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  split
  · exact baseA4t_ev_sodd_bound t p (by omega) (by omega) (by omega) (by omega)
  · exact baseA4t_ev_seven_bound t p (by omega) (by omega) (by omega) (by omega)

private theorem baseA4t_bound (t p : Nat) (ht : 1 ≤ t) (hp : p < 2 * t) :
    1 ≤ baseA4t t p ∧ baseA4t t p ≤ 4 * t := by
  unfold baseA4t
  split
  · split <;> omega
  · split
    · split; · omega
      split; · omega
      split <;> omega
    · split
      · exact baseA4t_odd_bound t p (by omega) hp
      · exact baseA4t_even_bound t p (by omega) (by omega) hp

theorem sr_repOnes_length : ∀ k : Nat, (repOnes k).length = k
  | 0 => rfl
  | k + 1 => by simp [repOnes, sr_repOnes_length k]

theorem sr_repOnes_sum : ∀ k : Nat, (repOnes k).sum = k
  | 0 => rfl
  | k + 1 => by simp [repOnes, sr_repOnes_sum k]; omega

theorem sr_repOnes_pos : ∀ (k x : Nat), x ∈ repOnes k → 1 ≤ x
  | 0, _, h => by simp [repOnes] at h
  | k + 1, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · exact sr_repOnes_pos k x h'

theorem sr_repOnes_ne_nil {k : Nat} (hk : 1 ≤ k) : repOnes k ≠ [] := by
  cases k with
  | zero => omega
  | succ _ => simp [repOnes]

theorem sr_repOnes_getElem :
    ∀ (k i : Nat) (hi : i < (repOnes k).length), (repOnes k)[i]'hi = 1
  | 0, _, hi => by simp [repOnes] at hi
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, hi => sr_repOnes_getElem k i (by simp [repOnes] at hi; exact hi)

private theorem base4t_u_hit_odd (t u : Nat) (ht : 3 ≤ t) (htodd : t % 2 = 1)
    (hlo : 2 * t + 2 ≤ u) (hu2 : u ≤ 4 * t) :
    ∃ p, p < 2 * t ∧ baseA4t_odd t p = u := by
  by_cases hu2t2 : u = 2 * t + 2
  · refine ⟨1, by omega, ?_⟩
    unfold baseA4t_odd; split; · omega
    split <;> omega
  · by_cases hu_hi1 : u ≤ 3 * t + 1
    · refine ⟨4 * t + 2 - u, by omega, ?_⟩
      unfold baseA4t_odd
      split; · omega
      split; · omega
      split; · omega
      split <;> omega
    · by_cases hu3t3 : u = 3 * t + 3
      · refine ⟨t, by omega, ?_⟩
        unfold baseA4t_odd
        split; · omega
        split; · omega
        split <;> omega
      · by_cases hpar_u : u ≤ 4 * t - 1 ∧ (4 * t - 1 - u) % 2 = 0 ∧ 4 * t - 1 - u ≤ t - 3
        · refine ⟨4 * t - 1 - u, by omega, ?_⟩
          unfold baseA4t_odd
          split; · omega
          split; · omega
          split; · omega
          split; · omega
          split <;> omega
        · refine ⟨4 * t + 3 - u, by omega, ?_⟩
          unfold baseA4t_odd
          split; · omega
          split; · omega
          split; · omega
          split; · omega
          split <;> omega

theorem ite_true_sr {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp [hc]
  · exact absurd h hc

theorem ite_false_sr {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact absurd hc h
  · simp [hc]

private theorem baseA4t_even_tm1 (t : Nat) : baseA4t_even t (t - 1) = t + 1 := by
  unfold baseA4t_even; rw [ite_true_sr rfl]

private theorem baseA4t_even_two (t : Nat) (ht : 4 ≤ t) : baseA4t_even t 2 = 2 * t + 2 := by
  unfold baseA4t_even; rw [ite_false_sr (by omega), ite_true_sr rfl]

private theorem baseA4t_even_ge_t2 (t p : Nat) (ht : 4 ≤ t) (hp : t + 2 ≤ p) :
    baseA4t_even t p = 4 * t + 2 - p := by
  unfold baseA4t_even; rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_true_sr hp]

private theorem baseA4t_even_one (t : Nat) (ht : 4 ≤ t) : baseA4t_even t 1 = 4 * t := by
  unfold baseA4t_even
  rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_false_sr (by omega), ite_true_sr rfl]

private theorem baseA4t_even_t1 (t : Nat) (ht : 4 ≤ t) : baseA4t_even t (t + 1) = 3 * t + 2 := by
  unfold baseA4t_even
  rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_false_sr (by omega),
      ite_false_sr (by omega), ite_true_sr rfl]

private theorem baseA4t_even_odd (t p : Nat) (ht : 4 ≤ t) (hp3 : 3 ≤ p) (hpt : p ≤ t - 1)
    (hnpm1 : p ≠ t - 1) (hodd : p % 2 = 1) : baseA4t_even t p = 4 * t + 1 - p := by
  unfold baseA4t_even
  rw [ite_false_sr hnpm1, ite_false_sr (by omega), ite_false_sr (by omega),
      ite_false_sr (by omega), ite_false_sr (by omega), ite_true_sr hodd]

private theorem baseA4t_even_zero (t : Nat) (ht : 4 ≤ t) : baseA4t_even t 0 = 4 * t - 3 := by
  unfold baseA4t_even
  rw [ite_false_sr (by omega), ite_false_sr (by omega), ite_false_sr (by omega),
      ite_false_sr (by omega), ite_false_sr (by omega), ite_false_sr (by omega), ite_true_sr rfl]

private theorem baseA4t_even_tail (t p : Nat)
    (h1 : p ≠ t - 1) (h2 : p ≠ 2) (h3 : ¬(t + 2 ≤ p)) (h4 : p ≠ 1)
    (h5 : p ≠ t + 1) (h6 : ¬(p % 2 = 1)) (h7 : p ≠ 0) (h8 : t ≠ 4) :
    baseA4t_even t p = if t % 4 = 2 then baseA4t_ev_sodd t p else baseA4t_ev_seven t p := by
  unfold baseA4t_even
  rw [ite_false_sr h1, ite_false_sr h2, ite_false_sr h3, ite_false_sr h4,
      ite_false_sr h5, ite_false_sr h6, ite_false_sr h7, ite_false_sr h8]

private theorem base4t_u_hit_ev_sodd (t u : Nat) (ht : 6 ≤ t) (hsodd : t % 4 = 2)
    (hlo : 3 * t + 1 ≤ u) (hu2 : u ≤ 4 * t - 1) (hne3 : u ≠ 4 * t - 3) (huodd : u % 2 = 1) :
    ∃ p, 4 ≤ p ∧ p ≤ t ∧ p % 2 = 0 ∧ baseA4t_ev_sodd t p = u := by
  by_cases hu3t1 : u = 3 * t + 1
  · refine ⟨t - 2, by omega, by omega, by omega, ?_⟩
    unfold baseA4t_ev_sodd; split <;> omega
  · by_cases hu3t5 : u = 3 * t + 5
    · refine ⟨t, by omega, by omega, by omega, ?_⟩
      unfold baseA4t_ev_sodd
      split; · omega
      split <;> omega
    · by_cases hm4 : (4 * t - 3 - u) % 4 = 0 ∧ 4 ≤ 4 * t - 3 - u ∧ 4 * t - 3 - u ≤ t - 6
      · refine ⟨4 * t - 3 - u, by omega, by omega, by omega, ?_⟩
        unfold baseA4t_ev_sodd
        split; · omega
        split; · omega
        split <;> omega
      · refine ⟨4 * t + 5 - u, by omega, by omega, by omega, ?_⟩
        unfold baseA4t_ev_sodd
        split; · omega
        split; · omega
        split <;> omega

private theorem base4t_u_hit_ev_seven (t u : Nat) (ht : 8 ≤ t) (hseven : t % 4 = 0)
    (hlo : 3 * t + 1 ≤ u) (hu2 : u ≤ 4 * t - 1) (hne3 : u ≠ 4 * t - 3) (huodd : u % 2 = 1) :
    ∃ p, 4 ≤ p ∧ p ≤ t ∧ p % 2 = 0 ∧ baseA4t_ev_seven t p = u := by
  by_cases hu3t1 : u = 3 * t + 1
  · refine ⟨t - 4, by omega, by omega, by omega, ?_⟩
    unfold baseA4t_ev_seven; split <;> omega
  · by_cases hu3t7 : u = 3 * t + 7
    · refine ⟨t - 2, by omega, by omega, by omega, ?_⟩
      unfold baseA4t_ev_seven
      split; · omega
      split <;> omega
    · by_cases hu3t3 : u = 3 * t + 3
      · refine ⟨t, by omega, by omega, by omega, ?_⟩
        unfold baseA4t_ev_seven
        split; · omega
        split; · omega
        split <;> omega
      · by_cases hm4 : (4 * t - 3 - u) % 4 = 0 ∧ 4 ≤ 4 * t - 3 - u ∧ 4 * t - 3 - u ≤ t - 8
        · refine ⟨4 * t - 3 - u, by omega, by omega, by omega, ?_⟩
          unfold baseA4t_ev_seven
          split; · omega
          split; · omega
          split; · omega
          split <;> omega
        · refine ⟨4 * t + 5 - u, by omega, by omega, by omega, ?_⟩
          unfold baseA4t_ev_seven
          split; · omega
          split; · omega
          split; · omega
          split <;> omega

private theorem base4t_u_hit_even (t u : Nat) (ht : 4 ≤ t) (htev : t % 2 = 0)
    (hlo : 2 * t + 2 ≤ u) (hu2 : u ≤ 4 * t) :
    ∃ p, p < 2 * t ∧ baseA4t_even t p = u := by
  by_cases hu2t2 : u = 2 * t + 2
  · refine ⟨2, by omega, ?_⟩
    rw [baseA4t_even_two t ht]; omega
  · by_cases hu3t : u ≤ 3 * t
    · refine ⟨4 * t + 2 - u, by omega, ?_⟩
      rw [baseA4t_even_ge_t2 t (4 * t + 2 - u) ht (by omega)]; omega
    · by_cases hu3t2 : u = 3 * t + 2
      · refine ⟨t + 1, by omega, ?_⟩
        rw [baseA4t_even_t1 t ht]; omega
      · by_cases hu4t : u = 4 * t
        · refine ⟨1, by omega, ?_⟩
          rw [baseA4t_even_one t ht]; omega
        · by_cases hu4tm3 : u = 4 * t - 3
          · refine ⟨0, by omega, ?_⟩
            rw [baseA4t_even_zero t ht]; omega
          · by_cases hu_odd_p : (4 * t + 1 - u) % 2 = 1 ∧ 3 ≤ 4 * t + 1 - u ∧ 4 * t + 1 - u ≤ t - 3
            · refine ⟨4 * t + 1 - u, by omega, ?_⟩
              rw [baseA4t_even_odd t (4 * t + 1 - u) ht (by omega) (by omega) (by omega) (by omega)]; omega
            · by_cases ht4 : t = 4
              · have hu15 : u = 15 := by omega
                subst ht4; subst hu15
                exact ⟨4, by omega, rfl⟩
              · by_cases hsodd : t % 4 = 2
                · obtain ⟨p, hp4, hpt, hpev, heq⟩ :=
                    base4t_u_hit_ev_sodd t u (by omega) hsodd (by omega) (by omega) hu4tm3 (by omega)
                  refine ⟨p, by omega, ?_⟩
                  rw [baseA4t_even_tail t p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht4,
                      ite_true_sr hsodd, heq]
                · obtain ⟨p, hp4, hpt, hpev, heq⟩ :=
                    base4t_u_hit_ev_seven t u (by omega) (by omega) (by omega) (by omega) hu4tm3 (by omega)
                  refine ⟨p, by omega, ?_⟩
                  rw [baseA4t_even_tail t p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht4,
                      ite_false_sr hsodd, heq]

private theorem base4t_d_hit_odd (t d : Nat) (ht : 3 ≤ t) (htodd : t % 2 = 1)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 4 * t)
    (hnb1 : ¬(d ≤ 2 * t ∧ d % 2 = 1)) (hnb2 : ¬(2 * t < d ∧ d % 2 = 0)) :
    ∃ p, p < 2 * t ∧ 4 * t + 1 + p - baseA4t_odd t p = d := by
  by_cases hd_top : d = 4 * t - 1
  · refine ⟨t - 1, by omega, ?_⟩
    unfold baseA4t_odd; split <;> omega
  · by_cases hd_2t : d = 2 * t
    · refine ⟨1, by omega, ?_⟩
      unfold baseA4t_odd; split; · omega
      split <;> omega
    · by_cases hd_2tm2 : d = 2 * t - 2
      · refine ⟨t, by omega, ?_⟩
        unfold baseA4t_odd
        split; · omega
        split; · omega
        split <;> omega
      · by_cases hd_ge : 2 * t + 1 ≤ d
        · refine ⟨(d + 1) / 2, by omega, ?_⟩
          unfold baseA4t_odd
          split; · omega
          split; · omega
          split; · omega
          split <;> omega
        · by_cases hm4 : (d - 2) % 4 = 0
          · refine ⟨(d - 2) / 2, by omega, ?_⟩
            unfold baseA4t_odd
            split; · omega
            split; · omega
            split; · omega
            split; · omega
            split <;> omega
          · refine ⟨d / 2 + 1, by omega, ?_⟩
            unfold baseA4t_odd
            split; · omega
            split; · omega
            split; · omega
            split; · omega
            split <;> omega

private theorem base4t_d_hit_ev_sodd (t d : Nat) (ht : 6 ≤ t) (hsodd : t % 4 = 2)
    (hd6 : 6 ≤ d) (hd2 : d ≤ 2 * t - 2) (hdev : d % 2 = 0) (hnm : ¬(d % 4 = 2 ∧ d ≤ 2 * t - 6)) :
    ∃ p, 4 ≤ p ∧ p ≤ t ∧ p % 2 = 0 ∧ 4 * t + 1 + p - baseA4t_ev_sodd t p = d := by
  by_cases hd2tm2 : d = 2 * t - 2
  · refine ⟨t - 2, by omega, by omega, by omega, ?_⟩
    unfold baseA4t_ev_sodd; split <;> omega
  · by_cases hd2tm4 : d = 2 * t - 4
    · refine ⟨t, by omega, by omega, by omega, ?_⟩
      unfold baseA4t_ev_sodd
      split; · omega
      split <;> omega
    · by_cases hm8 : d % 8 = 4
      · refine ⟨(d - 4) / 2, by omega, by omega, by omega, ?_⟩
        unfold baseA4t_ev_sodd
        split; · omega
        split; · omega
        split <;> omega
      · refine ⟨(d + 4) / 2, by omega, by omega, by omega, ?_⟩
        unfold baseA4t_ev_sodd
        split; · omega
        split; · omega
        split <;> omega

private theorem base4t_d_hit_ev_seven (t d : Nat) (ht : 8 ≤ t) (hseven : t % 4 = 0)
    (hd6 : 6 ≤ d) (hd2 : d ≤ 2 * t - 2) (hdev : d % 2 = 0) (hnm : ¬(d % 4 = 2 ∧ d ≤ 2 * t - 6)) :
    ∃ p, 4 ≤ p ∧ p ≤ t ∧ p % 2 = 0 ∧ 4 * t + 1 + p - baseA4t_ev_seven t p = d := by
  by_cases hd2tm2 : d = 2 * t - 2
  · refine ⟨t, by omega, by omega, by omega, ?_⟩
    unfold baseA4t_ev_seven
    split; · omega
    split; · omega
    split <;> omega
  · by_cases hd2tm4 : d = 2 * t - 4
    · refine ⟨t - 4, by omega, by omega, by omega, ?_⟩
      unfold baseA4t_ev_seven; split <;> omega
    · by_cases hd2tm8 : d = 2 * t - 8
      · refine ⟨t - 2, by omega, by omega, by omega, ?_⟩
        unfold baseA4t_ev_seven
        split; · omega
        split <;> omega
      · by_cases hm8 : d % 8 = 4
        · refine ⟨(d - 4) / 2, by omega, by omega, by omega, ?_⟩
          unfold baseA4t_ev_seven
          split; · omega
          split; · omega
          split; · omega
          split <;> omega
        · refine ⟨(d + 4) / 2, by omega, by omega, by omega, ?_⟩
          unfold baseA4t_ev_seven
          split; · omega
          split; · omega
          split; · omega
          split <;> omega

private theorem base4t_d_hit_even (t d : Nat) (ht : 4 ≤ t) (htev : t % 2 = 0)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 4 * t)
    (hnb1 : ¬(d ≤ 2 * t ∧ d % 2 = 1)) (hnb2 : ¬(2 * t < d ∧ d % 2 = 0)) :
    ∃ p, p < 2 * t ∧ 4 * t + 1 + p - baseA4t_even t p = d := by
  by_cases hd_top : d = 4 * t - 1
  · refine ⟨t - 1, by omega, ?_⟩
    rw [baseA4t_even_tm1 t]; omega
  · by_cases hd_2t1 : d = 2 * t + 1
    · refine ⟨2, by omega, ?_⟩
      rw [baseA4t_even_two t ht]; omega
    · by_cases hd_ge : 2 * t + 3 ≤ d
      · refine ⟨(d + 1) / 2, by omega, ?_⟩
        rw [baseA4t_even_ge_t2 t ((d + 1) / 2) ht (by omega)]; omega
      · by_cases hd2' : d = 2
        · refine ⟨1, by omega, ?_⟩
          rw [baseA4t_even_one t ht]; omega
        · by_cases hd4' : d = 4
          · refine ⟨0, by omega, ?_⟩
            rw [baseA4t_even_zero t ht]; omega
          · by_cases hd2t : d = 2 * t
            · refine ⟨t + 1, by omega, ?_⟩
              rw [baseA4t_even_t1 t ht]; omega
            · by_cases ht4 : t = 4
              · have hd6 : d = 6 := by omega
                subst ht4; subst hd6
                exact ⟨4, by omega, rfl⟩
              · by_cases hmod4_2 : d % 4 = 2 ∧ d ≤ 2 * t - 6
                · refine ⟨d / 2, by omega, ?_⟩
                  rw [baseA4t_even_odd t (d / 2) ht (by omega) (by omega) (by omega) (by omega)]; omega
                · by_cases hsodd : t % 4 = 2
                  · obtain ⟨p, hp4, hpt, hpev, heq⟩ :=
                      base4t_d_hit_ev_sodd t d (by omega) hsodd (by omega) (by omega) (by omega) hmod4_2
                    refine ⟨p, by omega, ?_⟩
                    rw [baseA4t_even_tail t p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht4,
                        ite_true_sr hsodd, heq]
                  · obtain ⟨p, hp4, hpt, hpev, heq⟩ :=
                      base4t_d_hit_ev_seven t d (by omega) (by omega) (by omega) (by omega) (by omega) hmod4_2
                    refine ⟨p, by omega, ?_⟩
                    rw [baseA4t_even_tail t p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht4,
                        ite_false_sr hsodd, heq]

/-- Exact closed-form Shift-Reflect partition for `a = [1]^{2t}, b = [1]^{2t}` (`M = 4t`)
    at `δ = 0`, valid for every `t ≥ 1`. -/
def sr_E0_4t_base_part (t : Nat) (ht : 1 ≤ t) :
    SRPart (repOnes (2 * t)) (repOnes (2 * t)) 0 where
  uA p _ := baseA4t t p
  uB r _ := baseB4t t r
  a_bound p hp _ _ := by
    rw [sr_repOnes_length] at hp
    rw [sr_repOnes_sum]
    have hb := baseA4t_bound t p ht hp
    omega
  b_bound r hr _ _ := by
    rw [sr_repOnes_length] at hr
    rw [sr_repOnes_sum]
    dsimp [baseB4t]; split <;> omega
  u_hit u hu1 hu2 := by
    rw [sr_repOnes_sum] at hu2
    have h1 : ∀ idx (hidx : idx < 2 * t), 0 < (repOnes (2 * t))[idx]'(by rw [sr_repOnes_length]; exact hidx) := by
      intro idx hidx; rw [sr_repOnes_getElem]; omega
    by_cases h_b1 : u ≤ t
    · refine Or.inr ⟨u - 1, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
      dsimp [baseB4t]; split <;> omega
    · by_cases h_at1 : u = t + 1
      · refine Or.inl ⟨t - 1, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
        unfold baseA4t baseA4t_odd baseA4t_even
        by_cases ht1 : t = 1
        · simp [ht1, h_at1]
        · by_cases ht2 : t = 2
          · simp [ht2, h_at1]
          · by_cases hto : t % 2 = 1 <;> simp [ht1, ht2, hto, h_at1]
      · by_cases h_b2 : u ≤ 2 * t + 1
        · refine Or.inr ⟨u - 2, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
          dsimp [baseB4t]; split <;> omega
        · by_cases ht1 : t = 1
          · refine Or.inl ⟨1, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
            simp [baseA4t, ht1]; omega
          · by_cases ht2 : t = 2
            · by_cases hu6 : u = 6
              · refine Or.inl ⟨2, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
                simp [baseA4t, ht2, hu6]
              · by_cases hu7 : u = 7
                · refine Or.inl ⟨0, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
                  simp [baseA4t, ht2, hu7]
                · refine Or.inl ⟨3, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
                  simp [baseA4t, ht2]; omega
            · by_cases htodd : t % 2 = 1
              · obtain ⟨p, hp, heq⟩ := base4t_u_hit_odd t u (by omega) htodd (by omega) (by omega)
                refine Or.inl ⟨p, by rw [sr_repOnes_length]; exact hp, 0, h1 _ hp, ?_⟩
                simp only [baseA4t, ht1, ht2, htodd, ite_true, ite_false]
                exact heq
              · obtain ⟨p, hp, heq⟩ := base4t_u_hit_even t u (by omega) (by omega) (by omega) (by omega)
                refine Or.inl ⟨p, by rw [sr_repOnes_length]; exact hp, 0, h1 _ hp, ?_⟩
                simp only [baseA4t, ht1, ht2, htodd, ite_false]
                exact heq
  d_hit d hd1 hd2 := by
    rw [sr_repOnes_sum] at hd2 ⊢
    have h1 : ∀ idx (hidx : idx < 2 * t), 0 < (repOnes (2 * t))[idx]'(by rw [sr_repOnes_length]; exact hidx) := by
      intro idx hidx; rw [sr_repOnes_getElem]; omega
    by_cases hb_lo : d ≤ 2 * t ∧ d % 2 = 1
    · refine Or.inr ⟨(d - 1) / 2, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
      dsimp [baseB4t]; split <;> omega
    · by_cases hb_hi : 2 * t < d ∧ d % 2 = 0
      · refine Or.inr ⟨(d - 2) / 2, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
        dsimp [baseB4t]; split <;> omega
      · by_cases ht1 : t = 1
        · by_cases hd2' : d = 2
          · refine Or.inl ⟨1, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
            simp [baseA4t, ht1, hd2']
          · refine Or.inl ⟨0, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
            simp [baseA4t, ht1]; omega
        · by_cases ht2 : t = 2
          · by_cases h2 : d = 2
            · refine Or.inl ⟨0, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
              simp [baseA4t, ht2, h2]
            · by_cases h4 : d = 4
              · refine Or.inl ⟨3, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
                simp [baseA4t, ht2, h4]
              · by_cases h5 : d = 5
                · refine Or.inl ⟨2, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
                  simp [baseA4t, ht2, h5]
                · refine Or.inl ⟨1, by rw [sr_repOnes_length]; omega, 0, h1 _ (by omega), ?_⟩
                  simp [baseA4t, ht2]; omega
          · by_cases htodd : t % 2 = 1
            · obtain ⟨p, hp, heq⟩ := base4t_d_hit_odd t d (by omega) htodd hd1 (by omega) hb_lo hb_hi
              refine Or.inl ⟨p, by rw [sr_repOnes_length]; exact hp, 0, h1 _ hp, ?_⟩
              simp only [baseA4t, ht1, ht2, htodd, ite_true, ite_false]
              omega
            · obtain ⟨p, hp, heq⟩ := base4t_d_hit_even t d (by omega) (by omega) hd1 (by omega) hb_lo hb_hi
              refine Or.inl ⟨p, by rw [sr_repOnes_length]; exact hp, 0, h1 _ hp, ?_⟩
              simp only [baseA4t, ht1, ht2, htodd, ite_false]
              omega

private theorem addOne_repOnes :
    ∀ (xs : List Nat) (n : Nat), xs.length = n →
      xs.map (fun x => x + 1) = List.zipWith (· + ·) xs (repOnes n)
  | [], 0, _ => rfl
  | x :: xs, n + 1, hlen => by
    simp only [List.map_cons, repOnes, List.zipWith_cons_cons]
    rw [addOne_repOnes xs n (by simp at hlen; exact hlen)]
  | [], _ + 1, hlen => by simp at hlen
  | _ :: _, 0, hlen => by simp at hlen

private theorem add2Pre_map_add1 :
    ∀ (q : Nat) (xs : List Nat), add2Pre q (xs.map (fun x => x + 1)) = (add2Pre q xs).map (fun x => x + 1)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | q + 1, x :: xs => by
    simp only [List.map_cons, add2Pre]
    rw [add2Pre_map_add1 q xs]

private theorem map_add1_eq_repOnes_of_all_zero :
    ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → xs.map (· + 1) = repOnes xs.length
  | [], _ => rfl
  | x :: xs, hz => by
    simp only [List.map_cons, List.length_cons, repOnes, hz x List.mem_cons_self]
    exact congrArg (1 :: ·) (map_add1_eq_repOnes_of_all_zero xs (fun y hy => hz y (List.mem_cons_of_mem _ hy)))

/-- All-odd `D = 4t` (`t ≥ 1`): for ANY `InterleavedEven b_ev a_ev` of equal length `2t`,
    `(a_ev.map (· + 1), b_ev.map (· + 1))` admits a closed-form `SRPart` at `δ = 0`. -/
def sr_all_odd_D4t_part (t : Nat) (ht : 1 ≤ t) (a_ev b_ev : List Nat)
    (ha_len : a_ev.length = 2 * t) (hb_len : b_ev.length = 2 * t)
    (hint : InterleavedEven b_ev a_ev) :
    SRPart (a_ev.map (· + 1)) (b_ev.map (· + 1)) 0 := by
  let rec go (fuel : Nat) (ae be : List Nat) (hae : ae.length = 2 * t) (hbe : be.length = 2 * t)
      (hsum : ae.sum + be.sum ≤ fuel) (hi : InterleavedEven be ae) :
      SRPart (ae.map (· + 1)) (be.map (· + 1)) 0 := by
    cases fuel with
    | zero =>
      have ha0 : ∀ x ∈ ae, x = 0 := fun x hx => by have := le_sum_of_mem_nat hx; omega
      have hb0 : ∀ y ∈ be, y = 0 := fun y hy => by have := le_sum_of_mem_nat hy; omega
      have ha_rep : ae.map (· + 1) = repOnes (2 * t) := by
        rw [map_add1_eq_repOnes_of_all_zero ae ha0, hae]
      have hb_rep : be.map (· + 1) = repOnes (2 * t) := by
        rw [map_add1_eq_repOnes_of_all_zero be hb0, hbe]
      exact (sr_E0_4t_base_part t ht).cast ha_rep.symm hb_rep.symm rfl
    | succ fuel' =>
      by_cases hzero : ae.sum + be.sum = 0
      · exact go 0 ae be hae hbe (by omega) hi
      · have ⟨hb_ev', ha_ev', hcnt, hsub⟩ := interleaved_props hi
        have ⟨hqa_le, ha_eq⟩ := prefix_add2_sub2 ae ha_ev' (interleaved_nonIncr_a hi)
        have ⟨hqb_le, hb_eq⟩ := prefix_add2_sub2 be hb_ev' (interleaved_nonIncr_b hi)
        let qa := countGe2 ae
        let qb := countGe2 be
        have hqb_pos : 1 ≤ qb := interleaved_qb_pos_of_sum_pos hi (by omega)
        have hlen_subA : (sub2Pos ae).length = 2 * t := by
          rw [← add2Pre_length qa (sub2Pos ae), ha_eq, hae]
        have hlen_subB : (sub2Pos be).length = 2 * t := by
          rw [← add2Pre_length qb (sub2Pos be), hb_eq, hbe]
        have hqa_sub : qa ≤ ((sub2Pos ae).map (· + 1)).length := by simp [hlen_subA]; omega
        have hqb_sub : qb ≤ ((sub2Pos be).map (· + 1)).length := by simp [hlen_subB]; omega
        have hsum_sub : (sub2Pos ae).sum + (sub2Pos be).sum ≤ fuel' := by
          have hsA := add2Pre_sum qa (sub2Pos ae) (by rw [hlen_subA]; omega)
          have hsB := add2Pre_sum qb (sub2Pos be) (by rw [hlen_subB]; omega)
          rw [ha_eq] at hsA; rw [hb_eq] at hsB; omega
        have S_in := go fuel' (sub2Pos ae) (sub2Pos be) hlen_subA hlen_subB hsum_sub hsub
        by_cases hqa0 : qa = 0
        · have hqb1 : qb = 1 := by dsimp [qa, qb] at *; omega
          have S_out := shell_01 (by simp [hlen_subB]; omega) S_in
          exact S_out.cast
            (by rw [add2Pre_map_add1, ← hqa0, ha_eq])
            (by rw [add2Pre_map_add1, ← hqb1, hb_eq]) rfl
        · by_cases heq_q : qb = qa
          · have S_out := shell_qq_d0 (q := qa) (by omega) hqa_sub
              (by rw [heq_q] at hqb_sub; exact hqb_sub) S_in
            exact S_out.cast
              (by rw [add2Pre_map_add1, ha_eq])
              (by rw [add2Pre_map_add1, ← heq_q, hb_eq]) rfl
          · have hsucc_q : qb = qa + 1 := by dsimp [qa, qb] at *; omega
            have S_out := shell_qq1_d0 (q := qa) (by omega) hqa_sub
              (by rw [← hsucc_q]; exact hqb_sub) S_in
            exact S_out.cast
              (by rw [add2Pre_map_add1, ha_eq])
              (by rw [add2Pre_map_add1, ← hsucc_q, hb_eq]) rfl
  exact go (a_ev.sum + b_ev.sum) a_ev b_ev ha_len hb_len (Nat.le_refl _) hint

/-- **Universal 2-State `E ≥ 1` Automaton (`sr_universal_Ege1_part`)**:
    Covers all 5 `(O, E)` parity branches of `solve_sr_universal_Ege1` with `E ≥ 1, D ≥ 2`:
    - Branch 0 (`O = 0`): `peel_even_d0`;
    - Branch 1 (`O = 2t + 1, E ≥ 1`): `macro_odd_even_d0` + `t × macro_odd_odd_d1` + `peel_even_d1`;
    - Branch 2 (`O = 2t + 2, E = 1`): `rule_B0_M` + `(t + 1) × macro_odd_odd_d1` + `srPart_single_b`;
    - Branch 3 (`O = 2t + 2, E = 2s ≥ 2`): `macro_even_a0_d0` + `(t + 1) × macro_odd_odd_d1` + `peel_even_d1`;
    - Branch 4 (`O = 2t + 2, E = 2s + 1 ≥ 3`): `macro_odd_even_d0` + `t × macro_odd_odd_d1` +
      `iter_B0_2` + `rule_drop_b0_d1` + `macro_odd_even_d0` + `peel_even_d1`. -/
def sr_Ege1_branch1 (ka0 kb0 : Nat) (kas kbs remA remB : List Nat)
    (hlen : kas.length = kbs.length) (hint : InterleavedEven remB remA) :
    SRPart ((2 * ka0 + 1) :: (kas.map (fun k => 2 * k + 1) ++ remA))
           ((2 * kb0) :: (kbs.map (fun k => 2 * k + 1) ++ remB)) 0 :=
  macro_odd_even_d0 ka0 kb0 (iter_odd_odd_d1 kas kbs hlen (peel_even_d1 remA remB hint))

def sr_Ege1_branch2 (ka0 kb0 klast : Nat) (kas kbs : List Nat) (hlen : kas.length = kbs.length) :
    SRPart ((2 * ka0 + 1) :: kas.map (fun k => 2 * k + 1))
           ((2 * kb0 + 2) :: (kbs.map (fun k => 2 * k + 1) ++ [2 * klast + 1])) 0 := by
  have S0 : SRPart [] [2 * klast + 1] 1 := srPart_single_b (2 * klast + 1) 1
  have S1 := iter_odd_odd_d1 (ka0 :: kas) (kb0 :: kbs) (by simp [hlen]) S0
  simp only [List.map_cons, List.cons_append, List.append_nil] at S1
  exact rule_B0_M S1

def sr_Ege1_branch3 (ke0 : Nat) (kas kbs remA remB : List Nat)
    (hlen : kas.length = kbs.length) (hint : InterleavedEven remB remA) :
    SRPart ((2 * ke0) :: (kas.map (fun k => 2 * k + 1) ++ remA))
           (kbs.map (fun k => 2 * k + 1) ++ remB) 0 :=
  macro_even_a0_d0 ke0 (iter_odd_odd_d1 kas kbs hlen (peel_even_d1 remA remB hint))

def sr_Ege1_branch4 (ka0 ke0 ke1 ke2 klast : Nat) (kas kbs remA remB : List Nat)
    (hlen : kas.length = kbs.length) (hint : InterleavedEven remB remA) :
    SRPart ((2 * ka0 + 1) :: (kas.map (fun k => 2 * k + 1) ++ ((2 * ke1 + 2) :: remA)))
           ((2 * ke0) :: (kbs.map (fun k => 2 * k + 1) ++ ((2 * klast + 1) :: (2 * ke2) :: remB))) 0 := by
  have S0 : SRPart remA remB 1 := peel_even_d1 remA remB hint
  have S1 : SRPart ((2 * ke1 + 1) :: remA) ((2 * ke2) :: remB) 0 := macro_odd_even_d0 ke1 ke2 S0
  have S2 : SRPart ((2 * ke1 + 2) :: remA) (1 :: (2 * ke2) :: remB) 1 := rule_drop_b0_d1 S1
  have S3 : SRPart ((2 * ke1 + 2) :: remA) ((2 * klast + 1) :: (2 * ke2) :: remB) 1 :=
    (iter_B0_2 klast S2).cast rfl (congrArg (· :: _) (by omega)) rfl
  have S4 := iter_odd_odd_d1 kas kbs hlen S3
  exact macro_odd_even_d0 ka0 ke0 S4

/-! ### `δ = +1` Automaton Branches (`solve_sr_delta1`) -/

def sr_delta1_evenO (kas kbs remA remB : List Nat)
    (hlen : kas.length = kbs.length) (hint : InterleavedEven remB remA) :
    SRPart (kas.map (fun k => 2 * k + 1) ++ remA)
           (kbs.map (fun k => 2 * k + 1) ++ remB) 1 :=
  iter_odd_odd_d1 kas kbs hlen (peel_even_d1 remA remB hint)

def sr_delta1_oddO_E0 (klast : Nat) (kas kbs : List Nat) (hlen : kas.length = kbs.length) :
    SRPart (kas.map (fun k => 2 * k + 1))
           (kbs.map (fun k => 2 * k + 1) ++ [2 * klast + 1]) 1 := by
  have S0 : SRPart [] [2 * klast + 1] 1 := srPart_single_b (2 * klast + 1) 1
  have S1 := iter_odd_odd_d1 kas kbs hlen S0
  simpa using S1

def sr_delta1_oddO_evenE (ke0 ke1 klast : Nat) (kas kbs remA remB : List Nat)
    (hlen : kas.length = kbs.length) (hint : InterleavedEven remB remA) :
    SRPart ((2 * ke0 + 2) :: (kas.map (fun k => 2 * k + 1) ++ remA))
           ((2 * klast + 1) :: (2 * ke1) :: (kbs.map (fun k => 2 * k + 1) ++ remB)) 1 := by
  have S0 : SRPart remA remB 1 := peel_even_d1 remA remB hint
  have S1 := iter_odd_odd_d1 kas kbs hlen S0
  have S2 := macro_odd_even_d0 ke0 ke1 S1
  have S3 := rule_drop_b0_d1 S2
  exact (iter_B0_2 klast S3).cast rfl (congrArg (· :: _) (by omega)) rfl

def sr_delta1_oddO_oddE (ka0 ke0 ke1 : Nat) (kas kbs remA remB : List Nat)
    (hlen : kas.length = kbs.length) (hint : InterleavedEven remB remA) :
    SRPart ((2 * ke1) :: (2 * ka0 + 1) :: (kas.map (fun k => 2 * k + 1) ++ remA))
           ((2 * ke0 + 2) :: (kbs.map (fun k => 2 * k + 1) ++ remB)) 1 := by
  have S0 : SRPart remA remB 1 := peel_even_d1 remA remB hint
  have S1 := iter_odd_odd_d1 (ka0 :: kas) (ke0 :: kbs) (by simp [hlen]) S0
  simp only [List.map_cons, List.cons_append] at S1
  have S2 := macro_even_a0_d0 ke1 S1
  exact rule_B0_1 S2

/-! ### Pinned Families for Corollaries E4 (`{1, 4k} ⊆ B_0`) and E3 (`{mid, mid + 1} ⊆ A_0`) -/

/-- Closed-form SR partition for `a = [2]^k, b = [2]^k` (`k ≥ 2`, `M = 4k`) with
    `uB 0 0 = 1` and `uB 0 1 = 4k` (`{1, M} ⊆ B_0`). -/
def sr_pinned_2k_part (k : Nat) (hk : 2 ≤ k) :
    SRPart (repTwos k) (repTwos k) 0 where
  uA p j := if j = 0 then 2 * k - p else 4 * k - 1 - p
  uB r j := if j = 0 then 1 + r else if r = 0 then 4 * k else 2 * k + r
  a_bound p hp j hj := by
    rw [repTwos_length] at hp
    rw [repTwos_sum]
    split <;> omega
  b_bound r hr j hj := by
    rw [repTwos_length] at hr
    rw [repTwos_sum]
    split
    · omega
    · split <;> omega
  u_hit u hu1 hu2 := by
    rw [repTwos_sum] at hu2
    by_cases h1 : u ≤ k
    · refine Or.inr ⟨u - 1, by rw [repTwos_length]; omega, 0, by rw [repTwos_getElem]; omega, ?_⟩
      simp; omega
    · by_cases h2 : u ≤ 2 * k
      · refine Or.inl ⟨2 * k - u, by rw [repTwos_length]; omega, 0, by rw [repTwos_getElem]; omega, ?_⟩
        simp; omega
      · by_cases h3 : u ≤ 3 * k - 1
        · refine Or.inr ⟨u - 2 * k, by rw [repTwos_length]; omega, 1, by rw [repTwos_getElem]; omega, ?_⟩
          have hne : u - 2 * k ≠ 0 := by omega
          simp [hne]; omega
        · by_cases h4 : u ≤ 4 * k - 1
          · refine Or.inl ⟨4 * k - 1 - u, by rw [repTwos_length]; omega, 1, by rw [repTwos_getElem]; omega, ?_⟩
            simp; omega
          · refine Or.inr ⟨0, by rw [repTwos_length]; omega, 1, by rw [repTwos_getElem]; omega, ?_⟩
            simp; omega
  d_hit d hd1 hd2 := by
    rw [repTwos_sum] at hd2 ⊢
    by_cases hlow : d ≤ 2 * k
    · by_cases hodd : d % 2 = 1
      · refine Or.inr ⟨(d - 1) / 2, by rw [repTwos_length]; omega, 0, by rw [repTwos_getElem]; omega, ?_⟩
        simp; omega
      · refine Or.inl ⟨d / 2 - 1, by rw [repTwos_length]; omega, 1, by rw [repTwos_getElem]; omega, ?_⟩
        simp; omega
    · by_cases hodd : d % 2 = 1
      · refine Or.inl ⟨(d - (2 * k + 1)) / 2, by rw [repTwos_length]; omega, 0, by rw [repTwos_getElem]; omega, ?_⟩
        simp; omega
      · by_cases htop : d = 4 * k
        · refine Or.inr ⟨0, by rw [repTwos_length]; omega, 1, by rw [repTwos_getElem]; omega, ?_⟩
          simp; omega
        · refine Or.inr ⟨(d - 2 * k) / 2, by rw [repTwos_length]; omega, 1, by rw [repTwos_getElem]; omega, ?_⟩
          have hne : (d - 2 * k) / 2 ≠ 0 := by omega
          simp [hne]; omega

def repZeros : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: repZeros k

theorem repZeros_length : ∀ k, (repZeros k).length = k
  | 0 => rfl
  | k + 1 => by simp [repZeros, repZeros_length k]

theorem repZeros_sum : ∀ k, (repZeros k).sum = 0
  | 0 => rfl
  | k + 1 => by simp [repZeros, repZeros_sum k]

theorem repZeros_all_zero : ∀ k x, x ∈ repZeros k → x = 0
  | 0, _, h => by simp [repZeros] at h
  | k + 1, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · rfl
    · exact repZeros_all_zero k x h'

/-- Base `SRPart` for `(1 :: repZeros k', repZeros k)` (`M = 1, A_0 = {1}`). -/
def srPart_single_a0 (k' k : Nat) : SRPart (1 :: repZeros k') (repZeros k) 0 where
  uA p j := if p = 0 ∧ j = 0 then 1 else 0
  uB _ _ := 0
  a_bound p hp j hj := by
    cases p with
    | zero =>
      simp [repZeros_sum] at hj ⊢
      subst hj; simp
    | succ p' =>
      simp only [List.length_cons, List.getElem_cons_succ] at hp hj
      have h0 : (repZeros k')[p']'(by omega) = 0 :=
        repZeros_all_zero k' _ (List.getElem_mem (by omega))
      omega
  b_bound r hr _ hj := by
    have h0 : (repZeros k)[r]'hr = 0 := repZeros_all_zero k _ (List.getElem_mem hr)
    omega
  u_hit u hu1 hu2 := by
    simp [repZeros_sum] at hu2
    have hu : u = 1 := by omega
    subst hu
    exact Or.inl ⟨0, by simp, 0, by simp, by simp⟩
  d_hit d hd1 hd2 := by
    simp [repZeros_sum] at hd2
    have hd : d = 1 := by omega
    subst hd
    exact Or.inl ⟨0, by simp, 0, by simp, by simp [repZeros_sum]⟩

/-- Add `+ 1` to the head of a nonempty list. -/
def incHead : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: xs

theorem incHead_length : ∀ xs, (incHead xs).length = xs.length
  | [] => rfl
  | _ :: _ => rfl

theorem incHead_sum : ∀ xs, xs ≠ [] → (incHead xs).sum = xs.sum + 1
  | [], h => absurd rfl h
  | x :: xs, _ => by simp [incHead]; omega

private theorem add2Pre_incHead :
    ∀ (qa : Nat) (xs : List Nat), 1 ≤ qa → add2Pre qa (incHead xs) = incHead (add2Pre qa xs)
  | 0, _, h => by omega
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, _ => rfl

private theorem eq_repZeros_of_all_zero :
    ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → xs = repZeros xs.length
  | [], _ => rfl
  | x :: xs, hz => by
    simp only [List.length_cons, repZeros, hz x List.mem_cons_self]
    exact congrArg (0 :: ·) (eq_repZeros_of_all_zero xs (fun y hy => hz y (List.mem_cons_of_mem _ hy)))

/-- Closed-form SR partition for `incHead cur_a` (`a_0` odd `≥ 3`, remaining entries of `cur_a`
    and `cur_b` even) when `InterleavedEven cur_a cur_b` and `2 ≤ cur_a[0]`, together with explicit
    center-slot witnesses `j1 ≠ j2 < a[0]` satisfying `2 * uA 0 j2 = M + 1` and `uA 0 j1 = uA 0 j2 + 1`
    (so `uA 0 j1 + 3 * uA 0 j2 = 2M + 3`, enabling the `(1, 1) → (2, 0)` Type-1 transfer in **E3**). -/
private def sr_odd_center_data :
    ∀ (fuel : Nat) (ca cb : List Nat) (_hca_ne : ca ≠ [])
      (_hca2 : 2 ≤ ca.headD 0) (_hsum : ca.sum + cb.sum ≤ fuel)
      (_hi : InterleavedEven ca cb),
      SRPart (incHead ca) cb 0
  | 0, ca, _, hca_ne, hca2, hsum, _ =>
      False.elim (by
        cases ca with
        | nil => exact hca_ne rfl
        | cons x xs => simp at hca2 hsum; omega)
  | fuel' + 1, ca, cb, hca_ne, hca2, hsum, hi =>
      let props := interleaved_props hi
      let pa := prefix_add2_sub2 ca props.1 (interleaved_nonIncr_b hi)
      let pb := prefix_add2_sub2 cb props.2.1 (interleaved_nonIncr_a hi)
      let qa := countGe2 ca
      let qb := countGe2 cb
      have hqa_pos : 1 ≤ qa := by
        cases ca with
        | nil => exact absurd rfl hca_ne
        | cons x xs =>
          dsimp [List.headD] at hca2
          dsimp [qa, countGe2]; split <;> omega
      have hsub_ne : sub2Pos ca ≠ [] := by
        cases ca with
        | nil => exact absurd rfl hca_ne
        | cons _ _ => simp [sub2Pos]
      have hqa_sub : qa ≤ (incHead (sub2Pos ca)).length := by
        rw [incHead_length, ← add2Pre_length qa (sub2Pos ca), pa.2]; exact pa.1
      have hqb_sub : qb ≤ (sub2Pos cb).length := by
        rw [← add2Pre_length qb (sub2Pos cb), pb.2]; exact pb.1
      have ha_inc_eq : add2Pre qa (incHead (sub2Pos ca)) = incHead ca := by
        rw [add2Pre_incHead qa _ hqa_pos, pa.2]
      if hinner : (sub2Pos ca).sum + (sub2Pos cb).sum = 0 then
        have hca0 : ∀ x ∈ sub2Pos ca, x = 0 := fun x hx => by have := le_sum_of_mem_nat hx; omega
        have hcb0 : ∀ y ∈ sub2Pos cb, y = 0 := fun y hy => by have := le_sum_of_mem_nat hy; omega
        have hca_rep : incHead (sub2Pos ca) = 1 :: repZeros ((sub2Pos ca).length - 1) := by
          cases hsca : sub2Pos ca with
          | nil => exact absurd hsca hsub_ne
          | cons z zs =>
            have hz0 : z = 0 := hca0 z (by rw [hsca]; exact List.mem_cons_self)
            have hzs0 : ∀ w ∈ zs, w = 0 := fun w hw => hca0 w (by rw [hsca]; exact List.mem_cons_of_mem _ hw)
            simp only [incHead, hz0, List.length_cons, Nat.add_sub_cancel]
            exact congrArg (1 :: ·) (eq_repZeros_of_all_zero zs hzs0)
        have hcb_rep : sub2Pos cb = repZeros (sub2Pos cb).length :=
          eq_repZeros_of_all_zero (sub2Pos cb) hcb0
        let S_base : SRPart (incHead (sub2Pos ca)) (sub2Pos cb) 0 :=
          (srPart_single_a0 ((sub2Pos ca).length - 1) (sub2Pos cb).length).cast hca_rep.symm hcb_rep.symm rfl
        if hqb0 : qb = 0 then
          have hqa1 : qa = 1 := by have hcnt := props.2.2.1; dsimp [qa, qb] at *; omega
          (shell_10_d0 (by rw [← hqa1]; exact hqa_sub) S_base).cast
            (by rw [← hqa1]; exact ha_inc_eq) (by rw [← hqb0]; exact pb.2) rfl
        else if heq_q : qa = qb then
          (shell_qq_d0 (q := qa) hqa_pos hqa_sub (by rw [heq_q]; exact hqb_sub) S_base).cast
            ha_inc_eq (by rw [heq_q]; exact pb.2) rfl
        else
          have hqa_eq : qa = qb + 1 := by have hcnt := props.2.2.1; dsimp [qa, qb] at *; omega
          (shell_q1q_d0 (q := qb) (by omega) (by rw [← hqa_eq]; exact hqa_sub) hqb_sub S_base).cast
            (by rw [← hqa_eq]; exact ha_inc_eq) pb.2 rfl
      else
        have hcnt_sub : 1 ≤ countGe2 (sub2Pos ca) :=
          interleaved_qb_pos_of_sum_pos props.2.2.2 (by omega)
        have hsub_head2 : 2 ≤ (sub2Pos ca).headD 0 := by
          cases hsca : sub2Pos ca with
          | nil => exact absurd hsca hsub_ne
          | cons z zs =>
            rw [hsca] at hcnt_sub
            dsimp [List.headD]
            by_cases hz2 : 2 ≤ z
            · exact hz2
            · have hsub_mon := interleaved_nonIncr_b props.2.2.2
              rw [hsca] at hsub_mon
              have hall0 : ∀ w ∈ zs, w = 0 := by
                intro w hw
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                have hle : zs[k]'hk ≤ z := nonIncr_le_head z zs hsub_mon (k + 1) (by simp; omega)
                have hev_z := (interleaved_props props.2.2.2).1 z (by rw [hsca]; exact List.mem_cons_self)
                omega
              rw [countGe2, countGe2_eq_zero_of_all_zero zs hall0] at hcnt_sub
              simp [hz2] at hcnt_sub
        have hsum_sub : (sub2Pos ca).sum + (sub2Pos cb).sum ≤ fuel' := by
          have hsA := add2Pre_sum qa (sub2Pos ca) (by rw [← add2Pre_length qa (sub2Pos ca), pa.2]; exact pa.1)
          have hsB := add2Pre_sum qb (sub2Pos cb) hqb_sub
          rw [pa.2] at hsA; rw [pb.2] at hsB; omega
        let S_in := sr_odd_center_data fuel' (sub2Pos ca) (sub2Pos cb) hsub_ne hsub_head2 hsum_sub props.2.2.2
        if hqb0 : qb = 0 then
          have hqa1 : qa = 1 := by have hcnt := props.2.2.1; dsimp [qa, qb] at *; omega
          (shell_10_d0 (by rw [← hqa1]; exact hqa_sub) S_in).cast
            (by rw [← hqa1]; exact ha_inc_eq) (by rw [← hqb0]; exact pb.2) rfl
        else if heq_q : qa = qb then
          (shell_qq_d0 (q := qa) hqa_pos hqa_sub (by rw [heq_q]; exact hqb_sub) S_in).cast
            ha_inc_eq (by rw [heq_q]; exact pb.2) rfl
        else
          have hqa_eq : qa = qb + 1 := by have hcnt := props.2.2.1; dsimp [qa, qb] at *; omega
          (shell_q1q_d0 (q := qb) (by omega) (by rw [← hqa_eq]; exact hqa_sub) hqb_sub S_in).cast
            (by rw [← hqa_eq]; exact ha_inc_eq) pb.2 rfl

theorem dite_true_sr {α : Sort _} {c : Prop} [Decidable c] (h : c)
    (t : c → α) (e : ¬c → α) : dite c t e = t h := by
  split
  · rfl
  · next hn => exact absurd h hn

theorem dite_false_sr {α : Sort _} {c : Prop} [Decidable c] (h : ¬c)
    (t : c → α) (e : ¬c → α) : dite c t e = e h := by
  split
  · next hp => exact absurd hp h
  · rfl

private theorem sr_odd_center_spec :
    ∀ (fuel : Nat) (ca cb : List Nat) (hca_ne : ca ≠ [])
      (hca2 : 2 ≤ ca.headD 0) (hsum : ca.sum + cb.sum ≤ fuel)
      (hi : InterleavedEven ca cb),
      let S := sr_odd_center_data fuel ca cb hca_ne hca2 hsum hi
      ∃ (j1 j2 : Nat)
        (_hj1 : j1 < (incHead ca)[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hca_ne))
        (_hj2 : j2 < (incHead ca)[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hca_ne)),
        j1 ≠ j2 ∧
        2 * S.uA 0 j2 = (incHead ca).sum + cb.sum + 1 ∧
        S.uA 0 j1 = S.uA 0 j2 + 1
  | 0, ca, _, hca_ne, hca2, hsum, _ => by
      cases ca with
      | nil => exact absurd rfl hca_ne
      | cons x xs => simp at hca2 hsum; omega
  | fuel' + 1, ca, cb, hca_ne, hca2, hsum, hi => by
      dsimp only [sr_odd_center_data]
      have ⟨hca_ev, hcb_ev, hcnt, hsub⟩ := interleaved_props hi
      have pa := prefix_add2_sub2 ca hca_ev (interleaved_nonIncr_b hi)
      have pb := prefix_add2_sub2 cb hcb_ev (interleaved_nonIncr_a hi)
      let qa := countGe2 ca
      let qb := countGe2 cb
      have hqa_pos : 1 ≤ qa := by
        cases ca with
        | nil => exact absurd rfl hca_ne
        | cons x xs =>
          dsimp [List.headD] at hca2
          dsimp [qa, countGe2]; split <;> omega
      have hsub_ne : sub2Pos ca ≠ [] := by
        cases ca with
        | nil => exact absurd rfl hca_ne
        | cons _ _ => simp [sub2Pos]
      have hqa_sub : qa ≤ (incHead (sub2Pos ca)).length := by
        rw [incHead_length, ← add2Pre_length qa (sub2Pos ca), pa.2]; exact pa.1
      have hqb_sub : qb ≤ (sub2Pos cb).length := by
        rw [← add2Pre_length qb (sub2Pos cb), pb.2]; exact pb.1
      have ha_inc_eq : add2Pre qa (incHead (sub2Pos ca)) = incHead ca := by
        rw [add2Pre_incHead qa _ hqa_pos, pa.2]
      by_cases hinner : (sub2Pos ca).sum + (sub2Pos cb).sum = 0
      · rw [dite_true_sr hinner]
        have hbase_sum : (incHead (sub2Pos ca)).sum + (sub2Pos cb).sum = 1 := by
          rw [incHead_sum _ hsub_ne]; omega
        have hhead3 : 3 ≤ (incHead ca)[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hca_ne) := by
          cases ca with
          | nil => exact absurd rfl hca_ne
          | cons x xs => dsimp [List.headD] at hca2; simp [incHead]; omega
        by_cases hqb0 : qb = 0
        · rw [dite_true_sr hqb0]
          have hqa1 : qa = 1 := by dsimp [qa, qb] at *; omega
          have hsumA : (incHead ca).sum = (incHead (sub2Pos ca)).sum + 2 := by
            have h := add2Pre_sum 1 (incHead (sub2Pos ca)) (by rw [← hqa1]; exact hqa_sub)
            rw [← hqa1, ha_inc_eq] at h; omega
          have hsumB : cb.sum = (sub2Pos cb).sum := by
            have h := add2Pre_sum 0 (sub2Pos cb) (Nat.zero_le _)
            rw [← hqb0, pb.2] at h; omega
          refine ⟨1, 2, by omega, by omega, by omega, ?_, ?_⟩
          · rw [SRPart_cast_uA]; dsimp [shell_10_d0, srPart_lift_shell]; rw [SRPart_cast_uA]; dsimp [srPart_single_a0]; omega
          · rw [SRPart_cast_uA, SRPart_cast_uA]; dsimp [shell_10_d0, srPart_lift_shell]; rw [SRPart_cast_uA]; dsimp [srPart_single_a0]; omega
        · rw [dite_false_sr hqb0]
          by_cases heq_q : qa = qb
          · rw [dite_true_sr heq_q]
            have h0lt : 0 < countGe2 ca := hqa_pos
            have hsumA : (incHead ca).sum = (incHead (sub2Pos ca)).sum + 2 * qa := by
              have h := add2Pre_sum qa (incHead (sub2Pos ca)) hqa_sub
              rw [ha_inc_eq] at h; omega
            have hsumB : cb.sum = (sub2Pos cb).sum + 2 * qa := by
              have h := add2Pre_sum qa (sub2Pos cb) (by rw [heq_q]; exact hqb_sub)
              rw [heq_q, pb.2] at h; omega
            refine ⟨1, 2, by omega, by omega, by omega, ?_, ?_⟩
            · rw [SRPart_cast_uA]; dsimp [shell_qq_d0, srPart_lift_shell]; rw [ite_true_sr h0lt, SRPart_cast_uA]; dsimp [srPart_single_a0]; omega
            · rw [SRPart_cast_uA, SRPart_cast_uA]; dsimp [shell_qq_d0, srPart_lift_shell]; rw [ite_true_sr h0lt, ite_true_sr h0lt, SRPart_cast_uA]; dsimp [srPart_single_a0]; omega
          · rw [dite_false_sr heq_q]
            have hqa_eq : qa = qb + 1 := by dsimp [qa, qb] at *; omega
            have hsumA : (incHead ca).sum = (incHead (sub2Pos ca)).sum + 2 * (qb + 1) := by
              have h := add2Pre_sum (qb + 1) (incHead (sub2Pos ca)) (by rw [← hqa_eq]; exact hqa_sub)
              rw [← hqa_eq, ha_inc_eq] at h; omega
            have hsumB : cb.sum = (sub2Pos cb).sum + 2 * qb := by
              have h := add2Pre_sum qb (sub2Pos cb) hqb_sub
              rw [pb.2] at h; omega
            refine ⟨1, 2, by omega, by omega, by omega, ?_, ?_⟩
            · rw [SRPart_cast_uA]; dsimp [shell_q1q_d0, srPart_lift_shell]; rw [SRPart_cast_uA]; dsimp [srPart_single_a0]; omega
            · rw [SRPart_cast_uA, SRPart_cast_uA]; dsimp [shell_q1q_d0, srPart_lift_shell]; rw [SRPart_cast_uA]; dsimp [srPart_single_a0]; omega
      · rw [dite_false_sr hinner]
        have hcnt_sub : 1 ≤ countGe2 (sub2Pos ca) :=
          interleaved_qb_pos_of_sum_pos hsub (by omega)
        have hsub_head2 : 2 ≤ (sub2Pos ca).headD 0 := by
          cases hsca : sub2Pos ca with
          | nil => exact absurd hsca hsub_ne
          | cons z zs =>
            rw [hsca] at hcnt_sub
            dsimp [List.headD]
            by_cases hz2 : 2 ≤ z
            · exact hz2
            · have hsub_mon := interleaved_nonIncr_b hsub
              rw [hsca] at hsub_mon
              have hall0 : ∀ w ∈ zs, w = 0 := by
                intro w hw
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                have hle : zs[k]'hk ≤ z := nonIncr_le_head z zs hsub_mon (k + 1) (by simp; omega)
                have hev_z := (interleaved_props hsub).1 z (by rw [hsca]; exact List.mem_cons_self)
                omega
              rw [countGe2, countGe2_eq_zero_of_all_zero zs hall0] at hcnt_sub
              simp [hz2] at hcnt_sub
        have hsum_sub : (sub2Pos ca).sum + (sub2Pos cb).sum ≤ fuel' := by
          have hsA := add2Pre_sum qa (sub2Pos ca) (by rw [← add2Pre_length qa (sub2Pos ca), pa.2]; exact pa.1)
          have hsB := add2Pre_sum qb (sub2Pos cb) hqb_sub
          rw [pa.2] at hsA; rw [pb.2] at hsB; omega
        obtain ⟨j1, j2, hj1, hj2, hne_j, hmid_in, hnext_in⟩ :=
          sr_odd_center_spec fuel' (sub2Pos ca) (sub2Pos cb) hsub_ne hsub_head2 hsum_sub hsub
        have hhead_add2 :
            (incHead ca)[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hca_ne) =
            (incHead (sub2Pos ca))[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hsub_ne) + 2 := by
          have hge := add2Pre_getElem qa (incHead (sub2Pos ca)) 0
            (by rw [add2Pre_length, incHead_length]; exact list_length_pos_of_ne_nil hsub_ne)
          have h0lt : 0 < qa := hqa_pos
          simp [h0lt] at hge
          have hcongr : (add2Pre qa (incHead (sub2Pos ca)))[0]'(by rw [ha_inc_eq, incHead_length]; exact list_length_pos_of_ne_nil hca_ne) =
              (incHead ca)[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hca_ne) := by
            simp [ha_inc_eq]
          omega
        by_cases hqb0 : qb = 0
        · rw [dite_true_sr hqb0]
          have hqa1 : qa = 1 := by dsimp [qa, qb] at *; omega
          have hsumA : (incHead ca).sum = (incHead (sub2Pos ca)).sum + 2 := by
            have h := add2Pre_sum 1 (incHead (sub2Pos ca)) (by rw [← hqa1]; exact hqa_sub)
            rw [← hqa1, ha_inc_eq] at h; omega
          have hsumB : cb.sum = (sub2Pos cb).sum := by
            have h := add2Pre_sum 0 (sub2Pos cb) (Nat.zero_le _)
            rw [← hqb0, pb.2] at h; omega
          refine ⟨j1 + 2, j2 + 2, by omega, by omega, by omega, ?_, ?_⟩
          · rw [SRPart_cast_uA]; dsimp [shell_10_d0, srPart_lift_shell]; omega
          · rw [SRPart_cast_uA, SRPart_cast_uA]; dsimp [shell_10_d0, srPart_lift_shell]; omega
        · rw [dite_false_sr hqb0]
          by_cases heq_q : qa = qb
          · rw [dite_true_sr heq_q]
            have h0lt : 0 < countGe2 ca := hqa_pos
            have hsumA : (incHead ca).sum = (incHead (sub2Pos ca)).sum + 2 * qa := by
              have h := add2Pre_sum qa (incHead (sub2Pos ca)) hqa_sub
              rw [ha_inc_eq] at h; omega
            have hsumB : cb.sum = (sub2Pos cb).sum + 2 * qa := by
              have h := add2Pre_sum qa (sub2Pos cb) (by rw [heq_q]; exact hqb_sub)
              rw [heq_q, pb.2] at h; omega
            refine ⟨j1 + 2, j2 + 2, by omega, by omega, by omega, ?_, ?_⟩
            · rw [SRPart_cast_uA]; dsimp [shell_qq_d0, srPart_lift_shell]; rw [ite_true_sr h0lt]; omega
            · rw [SRPart_cast_uA, SRPart_cast_uA]; dsimp [shell_qq_d0, srPart_lift_shell]; rw [ite_true_sr h0lt, ite_true_sr h0lt]; omega
          · rw [dite_false_sr heq_q]
            have hqa_eq : qa = qb + 1 := by dsimp [qa, qb] at *; omega
            have hsumA : (incHead ca).sum = (incHead (sub2Pos ca)).sum + 2 * (qb + 1) := by
              have h := add2Pre_sum (qb + 1) (incHead (sub2Pos ca)) (by rw [← hqa_eq]; exact hqa_sub)
              rw [← hqa_eq, ha_inc_eq] at h; omega
            have hsumB : cb.sum = (sub2Pos cb).sum + 2 * qb := by
              have h := add2Pre_sum qb (sub2Pos cb) hqb_sub
              rw [pb.2] at h; omega
            refine ⟨j1 + 2, j2 + 2, by omega, by omega, by omega, ?_, ?_⟩
            · rw [SRPart_cast_uA]; dsimp [shell_q1q_d0, srPart_lift_shell]; omega
            · rw [SRPart_cast_uA, SRPart_cast_uA]; dsimp [shell_q1q_d0, srPart_lift_shell]; omega

def sr_odd_center_A0_part (cur_a cur_b : List Nat)
    (hne : cur_a ≠ [])
    (hge2 : 2 ≤ cur_a.headD 0)
    (hint : InterleavedEven cur_a cur_b) :
    { S : SRPart (incHead cur_a) cur_b 0 //
      ∃ (j1 j2 : Nat)
        (_hj1 : j1 < (incHead cur_a)[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hne))
        (_hj2 : j2 < (incHead cur_a)[0]'(by rw [incHead_length]; exact list_length_pos_of_ne_nil hne)),
        j1 ≠ j2 ∧
        2 * S.uA 0 j2 = (incHead cur_a).sum + cur_b.sum + 1 ∧
        S.uA 0 j1 = S.uA 0 j2 + 1 } :=
  ⟨sr_odd_center_data (cur_a.sum + cur_b.sum) cur_a cur_b hne hge2 (Nat.le_refl _) hint,
   sr_odd_center_spec (cur_a.sum + cur_b.sum) cur_a cur_b hne hge2 (Nat.le_refl _) hint⟩


end ShiftReflect
end GracefulDiam6
