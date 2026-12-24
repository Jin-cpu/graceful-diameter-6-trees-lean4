import GracefulDiam6.Superdock62Grid

/-! An alternating chain of arbitrary odd demands inserted into an open cut. -/
namespace GracefulDiam6.SD62
open IntervalCover

/-- The order of the hosts in the interval 2,...,2s+2, shifted down by two. -/
def slot (s i : Nat) : Nat := if i % 2 = 0 then 2*s - i/2 else i/2

def turn (s x : Nat) : Nat := if x < s then 2*x+1 else 2*(2*s-x)

theorem slot_lt {s i : Nat} (hi : i < 2*s+1) : slot s i < 2*s+1 := by
  unfold slot
  split <;> omega

theorem turn_slot {s i : Nat} (hi : i < 2*s+1) : turn s (slot s i) = i := by
  unfold turn slot
  split <;> split <;> omega

theorem slot_turn {s x : Nat} (hx : x < 2*s+1) :
    turn s x < 2*s+1 ∧ slot s (turn s x) = x := by
  unfold slot turn
  split <;> split <;> omega

private theorem sum_perm {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) :
    l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

def spent (w : Nat → Nat) (i : Nat) := ((List.range i).map w).sum

theorem spent_step (w : Nat → Nat) (i : Nat) :
    spent w (i+1) = spent w i + w i := by
  simp [spent, List.range_succ, List.sum_append]

theorem spent_le (w : Nat → Nat) {i n : Nat} (h : i ≤ n) : spent w i ≤ spent w n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [spent_step]; omega

theorem spent_parity {w : Nat → Nat} {n : Nat} (odd : ∀ i, i < n → w i % 2 = 1)
    (i : Nat) (hi : i ≤ n) : spent w i % 2 = i % 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [spent_step]
    have := odd i (by omega)
    specialize ih (by omega)
    omega

def costs (s : Nat) (xs : List Nat) (i : Nat) : Nat :=
  xs[slot s i]?.getD 0

theorem spent_costs {s : Nat} {xs : List Nat} (len : xs.length = 2*s+1) :
    spent (costs s xs) (2*s+1) = xs.sum := by
  have nd : ((List.range (2*s+1)).map (slot s)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hij he
    exact hij ((turn_slot (List.mem_range.mp hi)).symm.trans
      ((congrArg (turn s) he).trans (turn_slot (List.mem_range.mp hj))))
  have hp : ((List.range (2*s+1)).map (slot s)).Perm (List.range (2*s+1)) := by
    apply (List.perm_ext_iff_of_nodup nd List.nodup_range).2
    intro x
    rw [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact slot_lt (List.mem_range.mp hi)
    · intro hx
      exact ⟨turn s x, List.mem_range.mpr (slot_turn hx).1, (slot_turn hx).2⟩
  let g := fun i : Nat => xs[i]?.getD 0
  have e : (List.range (2*s+1)).map g = xs := by
    apply List.ext_getElem (by simp [len])
    intro i _ hi
    simp [g, List.getElem?_eq_getElem hi]
  have h := sum_perm (hp.map g)
  rw [e, List.map_map] at h
  exact h

def lo (s : Nat) (w : Nat → Nat) (i : Nat) := s+2+(spent w i+1)/2
def hi (s m : Nat) (w : Nat → Nat) (i : Nat) := s+1+m-spent w i/2

def host (s m i : Nat) :=
  if i % 2 = 0 then 2*s+2-i/2+m else i/2+2

def payment (s m : Nat) (w : Nat → Nat) (i k : Nat) :=
  pairLabel (lo s w i) (hi s m w i) (lo s w (i+1)) (hi s m w (i+1)) k

/-- Each odd block takes its quota from the two ends. The unused interval
    reflects to the next host, including the last step to an empty interval. -/
theorem odd_gap {T : RootedH3Tree} {f : H3Vertex T → Nat} {s m : Nat} {w : Nat → Nat}
    (total : spent w (2*s+1) = m)
    (odd : ∀ i, i < 2*s+1 → w i % 2 = 1)
    (paid : ∀ i, i < 2*s+1 → ∀ k, k < w i → At f (host s m i) (payment s m w i k)) :
    Covers f (2*s+2+m) (s+2) (s+1+m) := by
  suffices go : ∀ i, i ≤ 2*s+1 → Covers f (host s m i) (lo s w i) (hi s m w i) by
    simpa [host, lo, hi, spent] using go 0 (by omega)
  intro i bound
  induction h : 2*s+1-i generalizing i with
  | zero =>
    have eq : i = 2*s+1 := by omega
    subst i
    intro x hx hx'
    unfold lo at hx
    unfold hi at hx'
    omega
  | succ n ih =>
    have lt : i < 2*s+1 := by omega
    have hm : spent w (i+1) ≤ m := total ▸ spent_le w (Nat.succ_le_of_lt lt)
    have he := spent_step w i
    have hp := spent_parity odd i bound
    have ho := odd i lt
    have hsum : lo s w (i+1) + hi s m w (i+1) = host s m i + host s m (i+1) := by
      unfold lo hi host
      split <;> split <;> omega
    refine shrink hsum ?_ (ih (i+1) (by omega) (by omega))
    intro x xl xr hx
    apply paid i lt (if x < lo s w (i+1) then x-lo s w i else
      lo s w (i+1)-lo s w i+(x-(hi s m w (i+1)+1))) (by
        unfold lo hi at *
        split <;> omega) |>.elim
    intro v hv
    refine ⟨v, ?_, hv.2⟩
    rw [hv.1]
    unfold payment pairLabel
    unfold lo hi at *
    split <;> split <;> omega

end GracefulDiam6.SD62
