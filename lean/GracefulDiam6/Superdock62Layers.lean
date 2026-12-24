import GracefulDiam6.Superdock62Ranks

/-! Layered returns over rows with even numbers of active stars.
    All statements concern arbitrary lists and arbitrary natural quotas. -/
namespace GracefulDiam6.SD62.Ranks
variable {α β : Type} {r : α → Nat} {k : Nat} {xs : List α}

theorem distribute (f g : α → List β) (xs : List α) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun x => f x ++ g x) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    exact ((List.perm_append_comm_assoc _ _ _).trans (ih.append_left _)).append_left _

def pay (xs : List α) (w : α → Nat) := xs.flatMap fun x => List.replicate (w x) x

theorem pay_congr {w v : α → Nat} (h : ∀ x ∈ xs, w x = v x) : pay xs w = pay xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold pay at *
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), ih (by
      intro y hy
      exact h y (by simp [hy]))]

theorem pay_add (xs : List α) (w v : α → Nat) :
    (pay xs w ++ pay xs v).Perm (pay xs fun x => w x + v x) := by
  unfold pay
  simpa only [List.replicate_append_replicate] using
    distribute (fun x => List.replicate (w x) x) (fun x => List.replicate (v x) x) xs

@[simp] theorem pay_zero (xs : List α) : pay xs (fun _ => 0) = [] := by
  induction xs <;> simp_all [pay]

@[simp] theorem pay_one (xs : List α) : pay xs (fun _ => 1) = xs := by
  induction xs <;> simp_all [pay, List.replicate_succ]

private theorem crossing {x : α} (hx : r x = k) (n : Nat) :
    Run r k (k+1) (List.replicate (2*n+1) x) := by
  induction n with
  | zero => exact .forward hx (.nil _)
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    exact .forward hx (.back hx ih)

theorem sweep (s : Span r k xs) {w : α → Nat} (odd : ∀ x ∈ xs, w x % 2 = 1) :
    Run r k (k+xs.length) (pay xs w) := by
  induction xs generalizing k with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [Span] at s
    have h := odd x (by simp)
    have a := crossing s.1 (w x / 2)
    rw [show 2*(w x/2)+1 = w x by omega] at a
    have b := ih s.2 (fun y hy => odd y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, show k+(xs.length+1) = k+1+xs.length by omega]
    unfold pay
    rw [List.flatMap_cons]
    exact a.join b

theorem straight (s : Span r k xs) : Run r k (k+xs.length) xs := by
  simpa using sweep s (w := fun _ => 1) (by simp)

/-- Use one visit on the way back and the remaining odd number on the way out. -/
def returnWord (xs : List α) (w : α → Nat) :=
  xs.reverse ++ pay xs (fun x => w x - 1)

theorem return_spec {w : α → Nat} (h : ∀ x ∈ xs, 0 < w x ∧ w x % 2 = 0) :
    (returnWord xs w).Perm (pay xs w) ∧
    ∀ r k, Span r k xs → Run r (k+xs.length) (k+xs.length) (returnWord xs w) := by
  constructor
  · have a := pay_add xs (fun _ => 1) (fun x => w x - 1)
    rw [pay_one, pay_congr (w := fun x => 1 + (w x - 1)) (v := w) (by intro x hx; have := h x hx; omega)] at a
    exact ((List.reverse_perm xs).append_right _).trans a
  · intro r k s
    exact (backtrack s).join (sweep s (w := fun x => w x-1)
      (by intro x hx; have := h x hx; omega))

def front (xs : List α) (w : α → Nat) (b : Nat) :=
  xs.filter fun x => decide (2*b < w x)

/-- Each nonempty layer is a prefix. -/
theorem front_span {w : α → Nat} (s : Span r k xs)
    (ordered : xs.Pairwise (fun x y => w y ≤ w x)) (b : Nat) :
    Span r k (front xs w b) := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    rw [List.pairwise_cons] at ordered
    rw [Span] at s
    by_cases hx : 2*b < w x
    · simp only [front, List.filter_cons, decide_eq_true_eq, hx, ↓reduceIte, Span]
      exact ⟨s.1, ih s.2 ordered.2⟩
    · have e : front (x::xs) w b = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨hh, he⟩ := List.mem_filter.mp hy
        have he' : 2*b < w y := of_decide_eq_true he
        rcases List.mem_cons.mp hh with rfl | h
        · omega
        · have := ordered.1 y h
          omega
      rw [e]
      trivial

def layers (xs : List α) (w : α → Nat) : Nat → List α
  | 0 => []
  | n+1 => layers xs w n ++ (front xs w n ++ (front xs w n).reverse)

theorem layers_run {w : α → Nat} (s : Span r k xs)
    (ordered : xs.Pairwise (fun x y => w y ≤ w x)) (n : Nat) :
    Run r k k (layers xs w n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have h := straight (front_span s ordered n)
    exact ih.join (h.join (backtrack (front_span s ordered n)))

private theorem front_eq (xs : List α) (w : α → Nat) (b : Nat) :
    front xs w b = pay xs (fun x => if 2*b < w x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : 2*b < w x <;> simp_all [front, pay, List.replicate_succ]

theorem layers_perm {w : α → Nat} (even : ∀ x ∈ xs, w x % 2 = 0) (n : Nat) :
    (layers xs w n).Perm (pay xs fun x => min (2*n) (w x)) := by
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    let u := fun x => if 2*n < w x then 1 else 0
    have a : (front xs w n ++ (front xs w n).reverse).Perm (pay xs fun x => u x + u x) := by
      apply (List.Perm.append_left _ (List.reverse_perm _)).trans
      rw [front_eq]
      exact pay_add xs u u
    rw [layers]
    apply (ih.append a).trans
    apply (pay_add _ _ _).trans
    apply List.Perm.of_eq
    apply pay_congr
    intro x hx
    have := even x hx
    unfold u
    split <;> omega

theorem layers_spec {w : α → Nat} (even : ∀ x ∈ xs, w x % 2 = 0)
    (ordered : xs.Pairwise (fun x y => w y ≤ w x)) :
    ∃ word, word.Perm (pay xs w) ∧ ∀ r k, Span r k xs → Run r k k word := by
  have bound : ∃ n, ∀ x ∈ xs, w x ≤ 2*n := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨n, hn⟩ := ih (by simp_all) (by simp_all)
      refine ⟨n+w x, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · omega
      · have := hn y h
        omega
  obtain ⟨n, hn⟩ := bound
  refine ⟨layers xs w n, ?_, fun _ _ s => layers_run s ordered n⟩
  apply (layers_perm even n).trans
  exact List.Perm.of_eq (pay_congr fun x hx => Nat.min_eq_right (hn x hx))

/-- Lift a permutation of the parents to a permutation of the children.
    Equal parents need not have distinguishable child sizes. -/
theorem route {f : β → α} {word : List α} {vs : List β}
    (h : word.Perm (vs.map f)) : ∃ out : List β, out.Perm vs ∧ out.map f = word := by
  generalize he : vs.map f = target at h
  induction h generalizing vs with
  | nil =>
    have e : vs = [] := by simpa using he
    subst vs
    exact ⟨[], .nil, rfl⟩
  | cons a _ ih =>
    cases vs with
    | nil => simp at he
    | cons x xs =>
      obtain ⟨rfl, e⟩ := List.cons.inj he
      obtain ⟨ys, p, g⟩ := ih e
      exact ⟨x :: ys, p.cons x, by simp [g]⟩
  | swap a b l =>
    cases vs with
    | nil => simp at he
    | cons x xs =>
      cases xs with
      | nil => simp at he
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at he
        exact ⟨y :: x :: ys, .swap _ _ _, by simp [he.1, he.2.1, he.2.2]⟩
  | trans _ _ ih ig =>
    obtain ⟨mid, p, e⟩ := ig he
    obtain ⟨out, q, g⟩ := ih e
    exact ⟨out, q.trans p, g⟩

end GracefulDiam6.SD62.Ranks
