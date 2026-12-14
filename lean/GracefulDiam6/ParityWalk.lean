import GracefulDiam6.Basic

/-! A parity obstruction for a centered star cut with alternating holders
    and a handover to the nearest new position across the cut. Each deposit
    records the complete number of children left on that visit. -/
namespace GracefulDiam6.ParityWalk

structure Site where
  rank : Nat
  high : Bool
  deriving DecidableEq

def Site.label (x : Site) (gap : Nat) :=
  x.rank + if x.high then gap else 0

def bit (x : Site) := (x.rank + x.high.toNat) % 2

def energy (p x : Site) := if bit x = 1 then bit p else 0

abbrev Payments := List (Site × Nat)

def score : Payments → Nat
  | [] => 0
  | (x, n) :: t => (if bit x = 1 then n else 0) + score t

def spent (u : Site) : Payments → Nat
  | [] => 0
  | (x, n) :: t => (if u = x then n else 0) + spent u t

/-- The endpoints of the active interval sum to p.label + x.label.
    Removing a left labels and b right labels changes that sum by a-b.
    At the final handover the two compressed ranks coincide. -/
inductive Run (gap : Nat) : Site → Site → Payments → Prop where
  | done {p x : Site} (endRank : p.rank = x.rank) (across : p.high ≠ x.high) :
      Run gap p x []
  | step {p x y : Site} {a b : Nat} {t : Payments}
      (across : p.high ≠ x.high) (side : p.high = y.high)
      (balance : p.label gap + a = y.label gap + b)
      (rest : Run gap x y t) : Run gap p x ((x, a+b) :: t)

theorem energy_symm (p x : Site) : energy p x = energy x p := by
  have h₁ : bit p < 2 := Nat.mod_lt _ (by decide)
  have h₂ : bit x < 2 := Nat.mod_lt _ (by decide)
  unfold energy
  split <;> split <;> omega

theorem energy_step {p x y : Site} {gap a b : Nat}
    (side : p.high = y.high) (balance : p.label gap + a = y.label gap + b) :
    (energy p x + (if bit x = 1 then a+b else 0)) % 2 = energy x y := by
  rw [energy_symm x y]
  simp only [Site.label, side] at balance
  unfold energy
  split
  · simp only [bit, side]
    omega
  · rfl

theorem energy_end {p x : Site} (h : p.rank = x.rank) (s : p.high ≠ x.high) :
    energy p x = 0 := by
  unfold energy bit
  rw [h]
  cases hp : p.high <;> cases hx : x.high <;> simp_all [Bool.toNat] <;> omega

/-- Telescoping applies to arbitrary revisits and arbitrary even slack. -/
theorem invariant {gap : Nat} {p x : Site} {t : Payments}
    (h : Run gap p x t) : (energy p x + score t) % 2 = 0 := by
  induction h with
  | done e s => simp [score, energy_end e s]
  | @step p x y a b t _ s bal _ ih =>
    have eq := energy_step (x := x) s bal
    rw [score, ← Nat.add_assoc, ← Nat.mod_add_mod, eq]
    exact ih

theorem centered {gap : Nat} {x : Site} {t : Payments}
    (h : Run gap ⟨0,false⟩ x t) : score t % 2 = 0 := by
  have e := invariant h
  have z : energy ⟨0,false⟩ x = 0 := by unfold energy; split <;> rfl
  simpa only [z, Nat.zero_add] using e

def eraseSite (u : Site) (t : Payments) := t.filter (fun e => decide (e.1 ≠ u))

private theorem erase_spent {x u : Site} (h : x ≠ u) (t : Payments) :
    spent x (eraseSite u t) = spent x t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨v,n⟩
    by_cases hu : v = u
    · subst v; simp [eraseSite, spent, h] at *
      exact ih
    · simp [eraseSite, hu, spent] at *
      exact ih

private theorem erase_score (u : Site) (t : Payments) :
    score t = (if bit u = 1 then spent u t else 0) + score (eraseSite u t) := by
  induction t with
  | nil => simp [spent, score, eraseSite]
  | cons p t ih =>
    rcases p with ⟨v,n⟩
    by_cases hu : v = u
    · subst v
      simp only [score, spent, ite_true]
      have e : eraseSite u ((u,n)::t) = eraseSite u t := by simp [eraseSite]
      rw [e, ih]
      split <;> omega
    · have e : eraseSite u ((v,n)::t) = (v,n)::eraseSite u t := by simp [eraseSite, hu]
      rw [e, score, score, spent, ite_eq_right (Ne.symm hu), Nat.zero_add, ih]
      split <;> omega

private theorem spent_self (u : Site) (t : Payments) :
    spent u (eraseSite u t) = 0 := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨v,m⟩
    by_cases hv : v = u
    · subst v; simpa [eraseSite] using ih
    · simpa [eraseSite,hv,Ne.symm hv,spent] using ih

private theorem even_remainder (t : Payments)
    (h : ∀ x, bit x = 1 → spent x t % 2 = 0) : score t % 2 = 0 := by
  match t with
  | [] => rfl
  | (u,n) :: rest =>
    have e : eraseSite u ((u,n)::rest) = eraseSite u rest := by simp [eraseSite]
    have shorter : (eraseSite u ((u,n)::rest)).length < ((u,n)::rest).length := by
      rw [e, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le ..)
    have z := even_remainder (eraseSite u ((u,n)::rest)) (by
      intro x hx
      by_cases eq : x = u
      · subst x; rw [spent_self]
      · rw [erase_spent eq]
        exact h x hx)
    rw [erase_score u]
    split
    · rename_i hx; specialize h u hx; omega
    · omega
termination_by t.length
decreasing_by exact shorter

/-- A unique odd quota at an even high rank is impossible. In the centered
    star cut on an even number D of arms, the maximum has compressed rank D.
    Removing one star from that arm makes this obstruction apply when every
    original arm has even length. -/
theorem no_even_high_exception {gap : Nat} {x : Site} {t : Payments}
    (d : Nat) (even : d % 2 = 0)
    (odd : spent ⟨d,true⟩ t % 2 = 1)
    (others : ∀ u, u ≠ ⟨d,true⟩ → spent u t % 2 = 0)
    (h : Run gap ⟨0,false⟩ x t) : False := by
  have mark : bit ⟨d,true⟩ = 1 := by simp [bit, Bool.toNat]; omega
  have z := centered h
  rw [erase_score ⟨d,true⟩, ite_eq_left mark] at z
  have rest : score (eraseSite ⟨d,true⟩ t) % 2 = 0 := by
    apply even_remainder
    intro u _
    by_cases hu : u = (⟨d,true⟩ : Site)
    · subst u; rw [spent_self]
    · rw [erase_spent hu]
      exact others u hu
  omega

/-- At odd maximum rank 1, the one-star transition satisfies the equations. -/
theorem odd_example (gap : Nat) :
    Run gap ⟨0,false⟩ ⟨1,true⟩ [(⟨1,true⟩,1)] := by
  exact Run.step (y := ⟨1,false⟩) (a := 1) (b := 0)
    (by decide) rfl rfl (Run.done rfl (by decide))

end GracefulDiam6.ParityWalk
