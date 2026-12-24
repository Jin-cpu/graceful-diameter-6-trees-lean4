/-
  GracefulDiam6.OddBranchCalculus
  ===============================
  Zero-sorry Lean 4.36.0 formalization of:
  1. `BranchEquiv`: composable branch-permutation + intra-branch star-permutation equivalence
     preserving `ValidBranches`, parity counts, and `HasZeroCenteredGraceful` on `treeOfBranches`.
  2. Constructive Zero-Search **Lemma 2.1 (`oddBranches_lemma21`)**: any list of odd-length
     branches permutes (across branches and within stars) to `B'` whose Stage-2 parity sequence
     factors as `P ++ List.replicate r .e` with `NiceChain P`, `r < 4`, and
     `countPar .e P % 2 = 0`.
  3. **330th Profile Even-`E` Odd-Branch Split (`oddBranches_split_330_even_E`)**: unified
     3-way (`M_tot = 0`, `2 + 4q`, `4 + 4q`) absorption of the open `eeooo` Stage-1 tail into
     an `Attainable` suffix whenever `M_odd` is odd and `E_odd` is even.
-/

import GracefulDiam6.Stage2Atoms

namespace GracefulDiam6

/-! ## 1. `BranchEquiv` and `countPar` Algebra -/

def LPermStars.refl : (B : List (List Nat)) → LPermStars B B
  | [] => .nil
  | s :: bs => .cons (LPerm.refl s) (LPermStars.refl bs)

def LPermStars.append : {A₁ A₂ C₁ C₂ : List (List Nat)} →
    LPermStars A₁ A₂ → LPermStars C₁ C₂ → LPermStars (A₁ ++ C₁) (A₂ ++ C₂)
  | _, _, _, _, .nil, hc => hc
  | _, _, _, _, .cons hs hr, hc => .cons hs (LPermStars.append hr hc)

inductive BranchEquiv : List (List Nat) → List (List Nat) → Prop where
  | refl (B : List (List Nat)) : BranchEquiv B B
  | perm {B₁ B₂ : List (List Nat)} : LPerm B₁ B₂ → BranchEquiv B₁ B₂
  | permStars {B₁ B₂ : List (List Nat)} : LPermStars B₁ B₂ → BranchEquiv B₁ B₂
  | trans {B₁ B₂ B₃ : List (List Nat)} :
      BranchEquiv B₁ B₂ → BranchEquiv B₂ B₃ → BranchEquiv B₁ B₃

theorem BranchEquiv.append {A₁ A₂ C₁ C₂ : List (List Nat)}
    (ha : BranchEquiv A₁ A₂) (hc : BranchEquiv C₁ C₂) :
    BranchEquiv (A₁ ++ C₁) (A₂ ++ C₂) := by
  have hL : ∀ {X₁ X₂ : List (List Nat)}, BranchEquiv X₁ X₂ → ∀ Y, BranchEquiv (X₁ ++ Y) (X₂ ++ Y) := by
    intro X₁ X₂ hx
    induction hx with
    | refl _ => intro _; exact .refl _
    | perm lp => intro Y; exact .perm (LPerm.append lp (LPerm.refl Y))
    | permStars lps => intro Y; exact .permStars (LPermStars.append lps (LPermStars.refl Y))
    | trans _ _ ih1 ih2 => intro Y; exact .trans (ih1 Y) (ih2 Y)
  have hR : ∀ {Y₁ Y₂ : List (List Nat)}, BranchEquiv Y₁ Y₂ → ∀ X, BranchEquiv (X ++ Y₁) (X ++ Y₂) := by
    intro Y₁ Y₂ hy
    induction hy with
    | refl _ => intro _; exact .refl _
    | perm lp => intro X; exact .perm (LPerm.append (LPerm.refl X) lp)
    | permStars lps => intro X; exact .permStars (LPermStars.append (LPermStars.refl X) lps)
    | trans _ _ ih1 ih2 => intro X; exact .trans (ih1 X) (ih2 X)
  exact .trans (hL ha C₁) (hR hc A₂)

theorem BranchEquiv.valid {B₁ B₂ : List (List Nat)}
    (heq : BranchEquiv B₁ B₂) (hv : ValidBranches B₁) : ValidBranches B₂ := by
  induction heq with
  | refl _ => exact hv
  | perm lp => exact ValidBranches.ofPerm lp hv
  | permStars lps => exact ValidBranches.ofPermStars lps hv
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hv)

theorem BranchEquiv.length_eq {B₁ B₂ : List (List Nat)}
    (heq : BranchEquiv B₁ B₂) : B₁.length = B₂.length := by
  induction heq with
  | refl _ => rfl
  | perm lp => exact lp.length_eq
  | permStars lps => exact lps.length_eq
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem BranchEquiv.zeroCentered {B₁ B₂ : List (List Nat)}
    (h₁ : ValidBranches B₁) (h₂ : ValidBranches B₂)
    (heq : BranchEquiv B₁ B₂) :
    HasZeroCenteredGraceful (treeOfBranches B₂ h₂).numEdges (treeOfBranches B₂ h₂).toGraph .center →
    HasZeroCenteredGraceful (treeOfBranches B₁ h₁).numEdges (treeOfBranches B₁ h₁).toGraph .center := by
  induction heq with
  | refl _ => intro h; exact h
  | perm lp => intro h; exact treeOfBranches_zeroCentered_of_perm h₁ h₂ lp h
  | permStars lps => intro h; exact treeOfBranches_zeroCentered_of_permStars h₁ h₂ lps h
  | @trans _ Bm _ e1 _ ih1 ih2 =>
      intro h
      have hm : ValidBranches Bm := e1.valid h₁
      exact ih1 h₁ hm (ih2 hm h₂ h)

def parFlat (B : List (List Nat)) : List StarParity :=
  (B.flatten).map parityOf

theorem parFlat_nil : parFlat [] = [] := rfl

theorem parFlat_cons (s : List Nat) (B : List (List Nat)) :
    parFlat (s :: B) = s.map parityOf ++ parFlat B := by
  simp [parFlat]

theorem parFlat_append (A C : List (List Nat)) :
    parFlat (A ++ C) = parFlat A ++ parFlat C := by
  induction A with
  | nil => rfl
  | cons s _ ih => simp [parFlat_cons, ih, List.append_assoc]

theorem countPar_parFlat_eq (p : StarParity) : (B : List (List Nat)) →
    countPar p (parFlat B) = (B.map (fun s => countPar p (s.map parityOf))).sum
  | [] => rfl
  | s :: bs => by
      rw [parFlat_cons, countPar_append, List.map_cons, List.sum_cons, countPar_parFlat_eq p bs]

theorem BranchEquiv.countPar_eq (p : StarParity) {B₁ B₂ : List (List Nat)}
    (heq : BranchEquiv B₁ B₂) : countPar p (parFlat B₁) = countPar p (parFlat B₂) := by
  induction heq with
  | refl _ => rfl
  | perm lp =>
      rw [countPar_parFlat_eq, countPar_parFlat_eq]
      exact lp.sum_map_eq (fun s => countPar p (s.map parityOf))
  | permStars lps =>
      induction lps with
      | nil => rfl
      | cons hs _ ih =>
          rw [parFlat_cons, parFlat_cons, countPar_append, countPar_append,
              countPar_perm p (hs.map parityOf), ih]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem BranchEquiv.odd_lengths {B₁ B₂ : List (List Nat)}
    (heq : BranchEquiv B₁ B₂) (hodd : ∀ s ∈ B₁, s.length % 2 = 1) :
    ∀ s ∈ B₂, s.length % 2 = 1 := by
  induction heq with
  | refl _ => exact hodd
  | perm lp => intro s hs; exact hodd s (lp.mem_iff.mpr hs)
  | permStars lps =>
      induction lps with
      | nil => intro _ h; cases h
      | @cons s₁ _ _ _ hs _ ih =>
          intro s hmem
          cases hmem with
          | head => rw [← hs.length_eq]; exact hodd s₁ List.mem_cons_self
          | tail _ hm => exact ih (fun t ht => hodd t (List.mem_cons_of_mem _ ht)) s hm
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hodd)

theorem countPar_replicate (p q : StarParity) (n : Nat) :
    countPar p (List.replicate n q) = if q = p then n else 0 := by
  induction n with
  | zero => simp [countPar]
  | succ n ih =>
      rw [List.replicate_succ, countPar_cons, ih]
      split <;> omega

theorem countPar_repWord (p : StarParity) (w : List StarParity) (n : Nat) :
    countPar p (repWord n w) = n * countPar p w := by
  induction n with
  | zero => simp [repWord, countPar]
  | succ n ih =>
      dsimp [repWord]
      rw [countPar_append, ih, Nat.succ_mul]
      omega

private theorem replicate_split {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

theorem repWord_e4_eq_replicate (q : Nat) :
    repWord q [.e, .e, .e, .e] = List.replicate (4 * q) .e := by
  induction q with
  | zero => rfl
  | succ q ih =>
      dsimp [repWord]
      rw [ih]
      have h : 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 := by omega
      rw [h, List.replicate_succ, List.replicate_succ, List.replicate_succ, List.replicate_succ]

theorem e_tail_decomp (m : Nat) :
    List.replicate m StarParity.e =
      repWord (m / 4) [.e, .e, .e, .e] ++ List.replicate (m % 4) .e := by
  have hm : m = 4 * (m / 4) + m % 4 := by omega
  conv => lhs; rw [hm]
  rw [replicate_split, ← repWord_e4_eq_replicate]

/-! ## 2. Single-Branch Arrangement and 5-Bucket Parity Classification -/

def countO (s : List Nat) : Nat := countPar .o (s.map parityOf)
def countE (s : List Nat) : Nat := countPar .e (s.map parityOf)

theorem countO_add_countE (s : List Nat) : countO s + countE s = s.length := by
  have h := countPar_total (s.map parityOf)
  simpa [countO, countE] using h

theorem arrangeSingle (s : List Nat) (pw : List StarParity)
    (ho : countO s = countPar .o pw) (he : countE s = countPar .e pw) :
    ∃ s' : List Nat,
      BranchEquiv [s] [s'] ∧ s'.length = s.length ∧ parFlat [s'] = pw := by
  let ⟨s', lp, ⟨hmap⟩⟩ := permMatchingParities s pw ho he
  refine ⟨s', .permStars (.cons lp .nil), lp.length_eq.symm, ?_⟩
  simp [parFlat, hmap]

theorem pure_branch_parities {pw : List StarParity} (h : countPar .o pw = 0) :
    pw = List.replicate pw.length .e := by
  induction pw with
  | nil => rfl
  | cons q qs ih =>
      cases q with
      | o => simp [countPar_cons] at h
      | e =>
          simp only [countPar_cons, reduceCtorEq, ↓reduceIte, Nat.zero_add] at h
          simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
          exact ih h

theorem parFlat_pure_list : (B : List (List Nat)) →
    (∀ s ∈ B, countO s = 0) →
    parFlat B = List.replicate (countPar .e (parFlat B)) .e
  | [], _ => rfl
  | s :: bs, hp => by
      have hs0 : countPar .o (s.map parityOf) = 0 := hp s List.mem_cons_self
      have hse : s.map parityOf = List.replicate (s.map parityOf).length .e :=
        pure_branch_parities hs0
      have hce : countPar .e (s.map parityOf) = (s.map parityOf).length := by
        have ht := countPar_total (s.map parityOf); omega
      rw [parFlat_cons, countPar_append, replicate_split, hce, ← hse]
      congr 1
      exact parFlat_pure_list bs (fun t ht => hp t (List.mem_cons_of_mem _ ht))

def IsOrd0 (s : List Nat) : Prop :=
  s.length % 2 = 1 ∧ countO s % 2 = 1 ∧ (countE s % 4 = 0 ∨ 3 ≤ countO s)

def IsOrd12 (s : List Nat) : Prop :=
  s.length % 2 = 1 ∧ countO s = 1 ∧ countE s % 4 = 2

def IsOrd21 (s : List Nat) : Prop :=
  s.length % 2 = 1 ∧ countO s % 2 = 0 ∧ 2 ≤ countO s ∧ countE s % 4 = 1

def IsOrd23 (s : List Nat) : Prop :=
  s.length % 2 = 1 ∧ countO s % 2 = 0 ∧ 2 ≤ countO s ∧ countE s % 4 = 3

def IsOrd2g (s : List Nat) : Prop :=
  s.length % 2 = 1 ∧ countO s % 2 = 0 ∧ 2 ≤ countO s ∧ countE s % 2 = 1

def IsPure (s : List Nat) : Prop :=
  s.length % 2 = 1 ∧ countO s = 0 ∧ countE s % 2 = 1

/-! ## 3. `NiceEvenBlock` and Bucket Pair Cancellations -/

inductive OddPrefix : List StarParity → Prop where
  | nil : OddPrefix []
  | single : OddPrefix [.o]
  | hook : OddPrefix [.e,.o,.o,.o,.e]
  | six : OddPrefix [.e,.o,.e,.e,.o,.e]
  | ten : OddPrefix [.e,.e,.o,.e,.o,.e,.e,.o,.o,.e]
  | pairs (size : Nat) : OddPrefix ([.e,.e] ++ List.replicate (2*size) .o ++ [.e,.e])
  | append {left right} : OddPrefix left → OddPrefix right → OddPrefix (left ++ right)

theorem OddPrefix.nice {word} (blocks : OddPrefix word) : NiceChain word := by
  induction blocks with
  | nil => exact NiceChain.nil
  | single => exact nice_o
  | hook => exact nice_eoooe
  | six => exact nice_eoeeoe
  | ten => exact nice_eeoeoeeooe
  | pairs size => exact nice_ee_o2k_ee size
  | append _ _ left right => exact left.append right

theorem OddPrefix.fours (size : Nat) : OddPrefix (repWord size [.e,.e,.e,.e]) := by
  induction size with
  | zero => exact .nil
  | succ _ ih => exact (OddPrefix.pairs 0).append ih

theorem OddPrefix.odds (size : Nat) : OddPrefix (List.replicate size .o) := by
  induction size with
  | zero => exact .nil
  | succ _ ih => rw [List.replicate_succ]; exact OddPrefix.single.append ih

def NiceEvenBlock (B : List (List Nat)) : Prop :=
  ∃ (B' : List (List Nat)) (P : List StarParity),
    BranchEquiv B B' ∧
    (∀ s ∈ B', s.length % 2 = 1) ∧
    parFlat B' = P ∧
    OddPrefix P ∧
    (countPar .e P) % 2 = 0

theorem NiceEvenBlock.nil : NiceEvenBlock [] :=
  ⟨[], [], .refl [], fun _ h => by simp at h, rfl, OddPrefix.nil, rfl⟩

theorem NiceEvenBlock.append {B₁ B₂ : List (List Nat)}
    (h₁ : NiceEvenBlock B₁) (h₂ : NiceEvenBlock B₂) :
    NiceEvenBlock (B₁ ++ B₂) := by
  obtain ⟨B₁', P₁, heq₁, hodd₁, hpf₁, hnc₁, hev₁⟩ := h₁
  obtain ⟨B₂', P₂, heq₂, hodd₂, hpf₂, hnc₂, hev₂⟩ := h₂
  refine ⟨B₁' ++ B₂', P₁ ++ P₂, heq₁.append heq₂, ?_, ?_, hnc₁.append hnc₂, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hodd₁ s h
    · exact hodd₂ s h
  · rw [parFlat_append, hpf₁, hpf₂]
  · rw [countPar_append]; omega

theorem niceEvenBlock_ord0_single (s : List Nat) (h : IsOrd0 s) :
    NiceEvenBlock [s] := by
  rcases h with ⟨hslen, hao, hcase⟩
  have hab := countO_add_countE s
  by_cases hb4 : countE s % 4 = 0
  · let q := countE s / 4
    let pw := List.replicate (countO s) .o ++ repWord q [.e, .e, .e, .e]
    obtain ⟨s', heq, hlen', hpf⟩ := arrangeSingle s pw
      (by simp [pw, countPar_append, countPar_replicate, countPar_repWord, countPar])
      (by simp [pw, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q]; omega)
    refine ⟨[s'], pw, heq, ?_, hpf,
      (OddPrefix.odds (countO s)).append (OddPrefix.fours q), ?_⟩
    · intro t ht; simp at ht; subst ht; rw [hlen']; exact hslen
    · simp [pw, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega
  · have ha3 : 3 ≤ countO s := by rcases hcase with h | h; exact absurd h hb4; exact h
    have hb2 : countE s % 4 = 2 := by omega
    let q := (countE s - 2) / 4
    let pw := List.replicate (countO s - 3) .o ++ [.e, .o, .o, .o, .e] ++ repWord q [.e, .e, .e, .e]
    obtain ⟨s', heq, hlen', hpf⟩ := arrangeSingle s pw
      (by simp [pw, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
      (by simp [pw, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q]; omega)
    refine ⟨[s'], pw, heq, ?_, hpf,
      ((OddPrefix.odds _).append OddPrefix.hook).append (OddPrefix.fours q), ?_⟩
    · intro t ht; simp at ht; subst ht; rw [hlen']; exact hslen
    · simp [pw, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega

theorem niceEvenBlock_ord12_pair (s₁ s₂ : List Nat) (h₁ : IsOrd12 s₁) (h₂ : IsOrd12 s₂) :
    NiceEvenBlock [s₁, s₂] := by
  rcases h₁ with ⟨hl₁, ha₁, hb₁⟩
  rcases h₂ with ⟨hl₂, ha₂, hb₂⟩
  let q₁ := (countE s₁ - 2) / 4
  let q₂ := (countE s₂ - 2) / 4
  let pw₁ := repWord q₁ [.e, .e, .e, .e] ++ [.e, .o, .e]
  let pw₂ := [.e, .o, .e] ++ repWord q₂ [.e, .e, .e, .e]
  obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
    (by simp [pw₁, countPar_append, countPar_repWord, countPar]; omega)
    (by simp [pw₁, countPar_append, countPar_repWord, countPar]; dsimp [q₁]; omega)
  obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
    (by simp [pw₂, countPar_repWord, countPar]; omega)
    (by simp [pw₂, countPar_repWord, countPar]; dsimp [q₂]; omega)
  let P := repWord q₁ [.e, .e, .e, .e] ++ [.e, .o, .e, .e, .o, .e] ++ repWord q₂ [.e, .e, .e, .e]
  have hP : pw₁ ++ pw₂ = P := by dsimp [pw₁, pw₂, P]; simp [List.append_assoc]
  refine ⟨[s₁', s₂'], P, heq₁.append heq₂, ?_, ?_,
    ((OddPrefix.fours q₁).append OddPrefix.six).append (OddPrefix.fours q₂), ?_⟩
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> first | (rw [hlen₁']; exact hl₁) | (rw [hlen₂']; exact hl₂)
  · change parFlat ([s₁'] ++ [s₂']) = P; rw [parFlat_append, hpf₁, hpf₂, hP]
  · simp [P, countPar_append, countPar_repWord, countPar]; omega

theorem niceEvenBlock_ord21_pair (s₁ s₂ : List Nat) (h₁ : IsOrd21 s₁) (h₂ : IsOrd21 s₂) :
    NiceEvenBlock [s₁, s₂] := by
  rcases h₁ with ⟨hl₁, hao₁, ha₁, hb₁⟩
  rcases h₂ with ⟨hl₂, hao₂, ha₂, hb₂⟩
  let q₁ := (countE s₁ - 1) / 4
  let q₂ := (countE s₂ - 1) / 4
  let pw₁ := repWord q₁ [.e, .e, .e, .e] ++ List.replicate (countO s₁ - 2) .o ++ [.o, .e, .o]
  let pw₂ := [.o, .o, .e] ++ List.replicate (countO s₂ - 2) .o ++ repWord q₂ [.e, .e, .e, .e]
  obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
    (by simp [pw₁, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
    (by simp [pw₁, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q₁]; omega)
  obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
    (by simp [pw₂, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
    (by simp [pw₂, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q₂]; omega)
  let P := repWord q₁ [.e, .e, .e, .e] ++ List.replicate (countO s₁ - 1) .o ++
      [.e, .o, .o, .o, .e] ++ List.replicate (countO s₂ - 2) .o ++ repWord q₂ [.e, .e, .e, .e]
  have hP : pw₁ ++ pw₂ = P := by
    dsimp [pw₁, pw₂, P]
    have hr : List.replicate (countO s₁ - 1) StarParity.o =
        List.replicate (countO s₁ - 2) .o ++ [.o] := by
      have hadd : countO s₁ - 1 = (countO s₁ - 2) + 1 := by omega
      rw [hadd, replicate_split]; rfl
    rw [hr]; simp [List.append_assoc]
  refine ⟨[s₁', s₂'], P, heq₁.append heq₂, ?_, ?_,
    ((((OddPrefix.fours q₁).append (OddPrefix.odds _)).append OddPrefix.hook).append
      (OddPrefix.odds _)).append (OddPrefix.fours q₂), ?_⟩
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> first | (rw [hlen₁']; exact hl₁) | (rw [hlen₂']; exact hl₂)
  · change parFlat ([s₁'] ++ [s₂']) = P; rw [parFlat_append, hpf₁, hpf₂, hP]
  · simp [P, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega

theorem niceEvenBlock_ord23_pair (s₁ s₂ : List Nat) (h₁ : IsOrd23 s₁) (h₂ : IsOrd23 s₂) :
    NiceEvenBlock [s₁, s₂] := by
  rcases h₁ with ⟨hl₁, hao₁, ha₁, hb₁⟩
  rcases h₂ with ⟨hl₂, hao₂, ha₂, hb₂⟩
  let q₁ := (countE s₁ - 3) / 4
  let q₂ := (countE s₂ - 3) / 4
  let pw₁ := repWord q₁ [.e, .e, .e, .e] ++ List.replicate (countO s₁ - 2) .o ++ [.e, .e, .o, .e, .o]
  let pw₂ := [.e, .e, .o, .o, .e] ++ List.replicate (countO s₂ - 2) .o ++ repWord q₂ [.e, .e, .e, .e]
  obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
    (by simp [pw₁, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
    (by simp [pw₁, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q₁]; omega)
  obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
    (by simp [pw₂, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
    (by simp [pw₂, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q₂]; omega)
  let P := repWord q₁ [.e, .e, .e, .e] ++ List.replicate (countO s₁ - 2) .o ++
      [.e, .e, .o, .e, .o, .e, .e, .o, .o, .e] ++ List.replicate (countO s₂ - 2) .o ++
      repWord q₂ [.e, .e, .e, .e]
  have hP : pw₁ ++ pw₂ = P := by dsimp [pw₁, pw₂, P]; simp [List.append_assoc]
  refine ⟨[s₁', s₂'], P, heq₁.append heq₂, ?_, ?_,
    ((((OddPrefix.fours q₁).append (OddPrefix.odds _)).append OddPrefix.ten).append
      (OddPrefix.odds _)).append (OddPrefix.fours q₂), ?_⟩
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> first | (rw [hlen₁']; exact hl₁) | (rw [hlen₂']; exact hl₂)
  · change parFlat ([s₁'] ++ [s₂']) = P; rw [parFlat_append, hpf₁, hpf₂, hP]
  · simp [P, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega

theorem niceEvenBlock_cross21_23 (s₁ s₂ : List Nat) (h₁ : IsOrd21 s₁) (h₂ : IsOrd23 s₂) :
    NiceEvenBlock [s₁, s₂] := by
  rcases h₁ with ⟨hl₁, hao₁, ha₁, hb₁⟩
  rcases h₂ with ⟨hl₂, hao₂, ha₂, hb₂⟩
  let q₁ := (countE s₁ - 1) / 4
  let q₂ := (countE s₂ - 3) / 4
  let pw₁ := repWord q₁ [.e, .e, .e, .e] ++ List.replicate (countO s₁) .o ++ [.e]
  let pw₂ := [.e] ++ List.replicate (2 * (countO s₂ / 2)) .o ++ [.e, .e] ++ repWord q₂ [.e, .e, .e, .e]
  obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
    (by simp [pw₁, countPar_append, countPar_replicate, countPar_repWord, countPar])
    (by simp [pw₁, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q₁]; omega)
  obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
    (by simp [pw₂, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
    (by simp [pw₂, countPar_append, countPar_replicate, countPar_repWord, countPar]; dsimp [q₂]; omega)
  let P := repWord q₁ [.e, .e, .e, .e] ++ List.replicate (countO s₁) .o ++
      ([.e, .e] ++ List.replicate (2 * (countO s₂ / 2)) .o ++ [.e, .e]) ++ repWord q₂ [.e, .e, .e, .e]
  have hP : pw₁ ++ pw₂ = P := by dsimp [pw₁, pw₂, P]; simp [List.append_assoc]
  refine ⟨[s₁', s₂'], P, heq₁.append heq₂, ?_, ?_,
    (((OddPrefix.fours q₁).append (OddPrefix.odds _)).append
      (OddPrefix.pairs (countO s₂ / 2))).append (OddPrefix.fours q₂), ?_⟩
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> first | (rw [hlen₁']; exact hl₁) | (rw [hlen₂']; exact hl₂)
  · change parFlat ([s₁'] ++ [s₂']) = P; rw [parFlat_append, hpf₁, hpf₂, hP]
  · simp [P, countPar_append, countPar_replicate, countPar_repWord, countPar]; omega

/-- Generic pairwise peeler for any bucket whose pairs form `NiceEvenBlock`s! -/
private theorem peelPairs {Pred : List Nat → Prop}
    (hpair : ∀ s₁ s₂, Pred s₁ → Pred s₂ → NiceEvenBlock [s₁, s₂]) :
    ∀ (l : List (List Nat)), (∀ s ∈ l, Pred s) →
      ∃ (Bp : List (List Nat)) (rem : Option (List Nat)),
        l = Bp ++ rem.toList ∧
        Bp.length % 2 = 0 ∧
        NiceEvenBlock Bp ∧
        (∀ s ∈ rem.toList, Pred s)
  | [], _ => ⟨[], none, rfl, rfl, NiceEvenBlock.nil, fun _ h => by simp at h⟩
  | [s], hl => ⟨[], some s, rfl, rfl, NiceEvenBlock.nil, fun t ht => by simp at ht; subst ht; exact hl t List.mem_cons_self⟩
  | s₁ :: s₂ :: rest, hl => by
      have hs₁ : Pred s₁ := hl s₁ List.mem_cons_self
      have hs₂ : Pred s₂ := hl s₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨Bp, rem, heq, hlen, hnb, hrem⟩ :=
        peelPairs hpair rest (fun t ht => hl t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      refine ⟨[s₁, s₂] ++ Bp, rem, ?_, by simp; omega,
        (hpair s₁ s₂ hs₁ hs₂).append hnb, hrem⟩
      change s₁ :: s₂ :: rest = s₁ :: s₂ :: (Bp ++ rem.toList)
      rw [← heq]

/-! ## 4. 5-Bucket Core Decomposition (`reduceOddCore`) -/

private def bOrd0 (s : List Nat) : Bool :=
  (countO s % 2 == 1) && ((countE s % 4 == 0) || decide (3 ≤ countO s))
private def bOrd12 (s : List Nat) : Bool :=
  (countO s == 1) && (countE s % 4 == 2)
private def bOrd21 (s : List Nat) : Bool :=
  (countO s % 2 == 0) && decide (2 ≤ countO s) && (countE s % 4 == 1)
private def bOrd23 (s : List Nat) : Bool :=
  (countO s % 2 == 0) && decide (2 ≤ countO s) && (countE s % 4 == 3)

private theorem classify_odd_5way {s : List Nat} (hodd : s.length % 2 = 1) :
    (bOrd0 s = true ∧ IsOrd0 s) ∨
    (bOrd0 s = false ∧ bOrd12 s = true ∧ IsOrd12 s) ∨
    (bOrd0 s = false ∧ bOrd12 s = false ∧ bOrd21 s = true ∧ IsOrd21 s) ∨
    (bOrd0 s = false ∧ bOrd12 s = false ∧ bOrd21 s = false ∧ bOrd23 s = true ∧ IsOrd23 s) ∨
    (bOrd0 s = false ∧ bOrd12 s = false ∧ bOrd21 s = false ∧ bOrd23 s = false ∧ IsPure s) := by
  have hab := countO_add_countE s
  by_cases ho : countO s % 2 = 1
  · by_cases hc0 : countE s % 4 = 0 ∨ 3 ≤ countO s
    · left
      refine ⟨?_, hodd, ho, hc0⟩
      unfold bOrd0; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨ho, hc0⟩
    · right; left
      have ha1 : countO s = 1 := by omega
      have hb2 : countE s % 4 = 2 := by omega
      refine ⟨?_, ?_, hodd, ha1, hb2⟩
      · unfold bOrd0; simp [ho, hb2]; omega
      · unfold bOrd12; simp [ha1, hb2]
  · have hoe : countO s % 2 = 0 := by omega
    have hbo : countE s % 2 = 1 := by omega
    have hf0 : bOrd0 s = false := by unfold bOrd0; simp [hoe]
    have hf12 : bOrd12 s = false := by
      unfold bOrd12; simp; intro h1; omega
    by_cases ha0 : countO s = 0
    · right; right; right; right
      have hf21 : bOrd21 s = false := by unfold bOrd21; simp [ha0]
      have hf23 : bOrd23 s = false := by unfold bOrd23; simp [ha0]
      exact ⟨hf0, hf12, hf21, hf23, hodd, ha0, hbo⟩
    · have ha2 : 2 ≤ countO s := by omega
      by_cases hb1 : countE s % 4 = 1
      · right; right; left
        refine ⟨hf0, hf12, ?_, hodd, hoe, ha2, hb1⟩
        unfold bOrd21; simp [hoe, ha2, hb1]
      · right; right; right; left
        have hb3 : countE s % 4 = 3 := by omega
        refine ⟨hf0, hf12, ?_, ?_, hodd, hoe, ha2, hb3⟩
        · unfold bOrd21; simp [hb3]
        · unfold bOrd23; simp [hoe, ha2, hb3]

private theorem reduceOddCore (B : List (List Nat)) (hodd : ∀ s ∈ B, s.length % 2 = 1) :
    ∃ (Bp : List (List Nat)) (opt0 opt12 opt2g : Option (List Nat)) (lpure : List (List Nat)),
      BranchEquiv B (Bp ++ opt0.toList ++ opt12.toList ++ opt2g.toList ++ lpure) ∧
      Bp.length % 2 = 0 ∧
      NiceEvenBlock Bp ∧
      (∀ s ∈ opt0.toList, IsOrd0 s) ∧
      (∀ s ∈ opt12.toList, IsOrd12 s) ∧
      (∀ s ∈ opt2g.toList, IsOrd2g s) ∧
      (∀ s ∈ lpure, IsPure s) := by
  let l0 := B.filter bOrd0
  let r0 := B.filter (fun s => !bOrd0 s)
  let p0 : LPerm B (l0 ++ r0) := LPerm.filterPartition bOrd0 B
  let l12 := r0.filter bOrd12
  let r1 := r0.filter (fun s => !bOrd12 s)
  let p1 : LPerm r0 (l12 ++ r1) := LPerm.filterPartition bOrd12 r0
  let l21 := r1.filter bOrd21
  let r2 := r1.filter (fun s => !bOrd21 s)
  let p2 : LPerm r1 (l21 ++ r2) := LPerm.filterPartition bOrd21 r1
  let l23 := r2.filter bOrd23
  let lpure := r2.filter (fun s => !bOrd23 s)
  let p3 : LPerm r2 (l23 ++ lpure) := LPerm.filterPartition bOrd23 r2
  have hl0 : ∀ s ∈ l0, IsOrd0 s := by
    intro s hs; have ⟨hm, hb⟩ := List.mem_filter.mp hs
    rcases classify_odd_5way (hodd s hm) with h | h | h | h | h
    · exact h.2
    · rw [h.1] at hb; cases hb
    · rw [h.1] at hb; cases hb
    · rw [h.1] at hb; cases hb
    · rw [h.1] at hb; cases hb
  have hl12 : ∀ s ∈ l12, IsOrd12 s := by
    intro s hs
    have ⟨hm1, hb12⟩ := List.mem_filter.mp hs
    have ⟨hm, hb0⟩ := List.mem_filter.mp hm1
    rcases classify_odd_5way (hodd s hm) with h | h | h | h | h
    · rw [h.1] at hb0; simp at hb0
    · exact h.2.2
    · rw [h.2.1] at hb12; cases hb12
    · rw [h.2.1] at hb12; cases hb12
    · rw [h.2.1] at hb12; cases hb12
  have hl21 : ∀ s ∈ l21, IsOrd21 s := by
    intro s hs
    have ⟨hm2, hb21⟩ := List.mem_filter.mp hs
    have ⟨hm1, hb12⟩ := List.mem_filter.mp hm2
    have ⟨hm, hb0⟩ := List.mem_filter.mp hm1
    rcases classify_odd_5way (hodd s hm) with h | h | h | h | h
    · rw [h.1] at hb0; simp at hb0
    · rw [h.2.1] at hb12; simp at hb12
    · exact h.2.2.2
    · rw [h.2.2.1] at hb21; cases hb21
    · rw [h.2.2.1] at hb21; cases hb21
  have hl23 : ∀ s ∈ l23, IsOrd23 s := by
    intro s hs
    have ⟨hm3, hb23⟩ := List.mem_filter.mp hs
    have ⟨hm2, hb21⟩ := List.mem_filter.mp hm3
    have ⟨hm1, hb12⟩ := List.mem_filter.mp hm2
    have ⟨hm, hb0⟩ := List.mem_filter.mp hm1
    rcases classify_odd_5way (hodd s hm) with h | h | h | h | h
    · rw [h.1] at hb0; simp at hb0
    · rw [h.2.1] at hb12; simp at hb12
    · rw [h.2.2.1] at hb21; simp at hb21
    · exact h.2.2.2.2
    · rw [h.2.2.2.1] at hb23; cases hb23
  have hlpure : ∀ s ∈ lpure, IsPure s := by
    intro s hs
    have ⟨hm3, hb23⟩ := List.mem_filter.mp hs
    have ⟨hm2, hb21⟩ := List.mem_filter.mp hm3
    have ⟨hm1, hb12⟩ := List.mem_filter.mp hm2
    have ⟨hm, hb0⟩ := List.mem_filter.mp hm1
    rcases classify_odd_5way (hodd s hm) with h | h | h | h | h
    · rw [h.1] at hb0; simp at hb0
    · rw [h.2.1] at hb12; simp at hb12
    · rw [h.2.2.1] at hb21; simp at hb21
    · rw [h.2.2.2.1] at hb23; simp at hb23
    · exact h.2.2.2.2
  have hbe_part : BranchEquiv B (l0 ++ l12 ++ l21 ++ l23 ++ lpure) := by
    have e3 : BranchEquiv r2 (l23 ++ lpure) := .perm p3
    have e2 : BranchEquiv r1 (l21 ++ (l23 ++ lpure)) :=
      .trans (.perm p2) ((BranchEquiv.refl l21).append e3)
    have e1 : BranchEquiv r0 (l12 ++ (l21 ++ (l23 ++ lpure))) :=
      .trans (.perm p1) ((BranchEquiv.refl l12).append e2)
    have e0 : BranchEquiv B (l0 ++ (l12 ++ (l21 ++ (l23 ++ lpure)))) :=
      .trans (.perm p0) ((BranchEquiv.refl l0).append e1)
    simpa [List.append_assoc] using e0
  obtain ⟨Bp0, opt0, heq0, hlen0, hnb0, hrem0⟩ :=
    peelPairs (fun s₁ s₂ h₁ h₂ => (niceEvenBlock_ord0_single s₁ h₁).append (niceEvenBlock_ord0_single s₂ h₂)) l0 hl0
  obtain ⟨Bp12, opt12, heq12, hlen12, hnb12, hrem12⟩ :=
    peelPairs niceEvenBlock_ord12_pair l12 hl12
  obtain ⟨Bp21, opt21, heq21, hlen21, hnb21, hrem21⟩ :=
    peelPairs niceEvenBlock_ord21_pair l21 hl21
  obtain ⟨Bp23, opt23, heq23, hlen23, hnb23, hrem23⟩ :=
    peelPairs niceEvenBlock_ord23_pair l23 hl23
  -- Cross-pair `(opt21, opt23)` into `(Bp2g, opt2g)`
  have hcross : ∃ (Bp2g : List (List Nat)) (opt2g : Option (List Nat)),
      BranchEquiv (opt21.toList ++ opt23.toList) (Bp2g ++ opt2g.toList) ∧
      Bp2g.length % 2 = 0 ∧ NiceEvenBlock Bp2g ∧ (∀ s ∈ opt2g.toList, IsOrd2g s) := by
    cases opt21 with
    | none =>
        cases opt23 with
        | none => exact ⟨[], none, .refl [], rfl, NiceEvenBlock.nil, fun _ h => by simp at h⟩
        | some s23 =>
            have hs := hrem23 s23 (by simp)
            exact ⟨[], some s23, .refl [s23], rfl, NiceEvenBlock.nil, fun t ht => by
              simp at ht; subst ht; have := hs.2.2.2; exact ⟨hs.1, hs.2.1, hs.2.2.1, by omega⟩⟩
    | some s21 =>
        have hs1 := hrem21 s21 (by simp)
        cases opt23 with
        | none =>
            exact ⟨[], some s21, .refl [s21], rfl, NiceEvenBlock.nil, fun t ht => by
              simp at ht; subst ht; have := hs1.2.2.2; exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, by omega⟩⟩
        | some s23 =>
            have hs2 := hrem23 s23 (by simp)
            exact ⟨[s21, s23], none, .refl [s21, s23], by simp,
              niceEvenBlock_cross21_23 s21 s23 hs1 hs2, fun _ h => by simp at h⟩
  obtain ⟨Bp2g, opt2g, hbe2g, hlen2g, hnb2g, hrem2g⟩ := hcross
  let Bp := Bp0 ++ Bp12 ++ Bp21 ++ Bp23 ++ Bp2g
  -- Commute `(Bp0 ++ opt0) ++ (Bp12 ++ opt12) ++ (Bp21 ++ opt21) ++ (Bp23 ++ opt23) ++ lpure`
  -- to `Bp ++ opt0 ++ opt12 ++ opt2g ++ lpure` via `LPerm.appendComm`!
  have hcomm_mid : BranchEquiv
      (l0 ++ l12 ++ l21 ++ l23 ++ lpure)
      (Bp ++ opt0.toList ++ opt12.toList ++ opt2g.toList ++ lpure) := by
    rw [heq0, heq12, heq21, heq23]
    -- Helper: commute `A ++ R1 ++ B` -> `A ++ B ++ R1`
    have swapMid : ∀ (X R Y : List (List Nat)), BranchEquiv ((X ++ R) ++ Y) ((X ++ Y) ++ R) := by
      intro X R Y
      have h1 : (X ++ R) ++ Y = X ++ (R ++ Y) := by simp [List.append_assoc]
      have h2 : (X ++ Y) ++ R = X ++ (Y ++ R) := by simp [List.append_assoc]
      rw [h1, h2]
      exact (BranchEquiv.refl X).append (.perm (LPerm.appendComm R Y))
    -- First merge `(Bp21 ++ opt21) ++ (Bp23 ++ opt23)` -> `(Bp21 ++ Bp23 ++ Bp2g) ++ opt2g`
    have e21_23 : BranchEquiv ((Bp21 ++ opt21.toList) ++ (Bp23 ++ opt23.toList))
        ((Bp21 ++ Bp23 ++ Bp2g) ++ opt2g.toList) := by
      have s1 : ((Bp21 ++ opt21.toList) ++ (Bp23 ++ opt23.toList)) =
          (((Bp21 ++ opt21.toList) ++ Bp23) ++ opt23.toList) := by simp [List.append_assoc]
      rw [s1]
      have e_a := (swapMid Bp21 opt21.toList Bp23).append (BranchEquiv.refl opt23.toList)
      have s2 : (((Bp21 ++ Bp23) ++ opt21.toList) ++ opt23.toList) =
          ((Bp21 ++ Bp23) ++ (opt21.toList ++ opt23.toList)) := by simp [List.append_assoc]
      have e_b : BranchEquiv (((Bp21 ++ Bp23) ++ opt21.toList) ++ opt23.toList)
          ((Bp21 ++ Bp23) ++ (Bp2g ++ opt2g.toList)) := by
        rw [s2]; exact (BranchEquiv.refl _).append hbe2g
      have s3 : ((Bp21 ++ Bp23) ++ (Bp2g ++ opt2g.toList)) =
          ((Bp21 ++ Bp23 ++ Bp2g) ++ opt2g.toList) := by simp [List.append_assoc]
      rw [s3] at e_b
      exact .trans e_a e_b
    -- Next merge `(Bp0 ++ opt0) ++ (Bp12 ++ opt12)` -> `(Bp0 ++ Bp12) ++ (opt0 ++ opt12)`
    have e0_12 : BranchEquiv ((Bp0 ++ opt0.toList) ++ (Bp12 ++ opt12.toList))
        ((Bp0 ++ Bp12) ++ (opt0.toList ++ opt12.toList)) := by
      have s1 : ((Bp0 ++ opt0.toList) ++ (Bp12 ++ opt12.toList)) =
          (((Bp0 ++ opt0.toList) ++ Bp12) ++ opt12.toList) := by simp [List.append_assoc]
      rw [s1]
      have e_a := (swapMid Bp0 opt0.toList Bp12).append (BranchEquiv.refl opt12.toList)
      simpa [List.append_assoc] using e_a
    -- Combine both halves:
    have e_both := (e0_12.append e21_23).append (BranchEquiv.refl lpure)
    have e_swap := ((swapMid (Bp0 ++ Bp12) (opt0.toList ++ opt12.toList) (Bp21 ++ Bp23 ++ Bp2g)).append
        (BranchEquiv.refl opt2g.toList)).append (BranchEquiv.refl lpure)
    have h_assoc1 : (((Bp0 ++ opt0.toList) ++ (Bp12 ++ opt12.toList)) ++
        ((Bp21 ++ opt21.toList) ++ (Bp23 ++ opt23.toList))) ++ lpure =
        (Bp0 ++ opt0.toList) ++ (Bp12 ++ opt12.toList) ++ (Bp21 ++ opt21.toList) ++
        (Bp23 ++ opt23.toList) ++ lpure := by simp [List.append_assoc]
    have h_assoc2 : (((Bp0 ++ Bp12) ++ (opt0.toList ++ opt12.toList)) ++
        ((Bp21 ++ Bp23 ++ Bp2g) ++ opt2g.toList)) ++ lpure =
        ((((Bp0 ++ Bp12) ++ (opt0.toList ++ opt12.toList)) ++ (Bp21 ++ Bp23 ++ Bp2g)) ++
          opt2g.toList) ++ lpure := by simp [List.append_assoc]
    have h_assoc3 : ((((Bp0 ++ Bp12) ++ (Bp21 ++ Bp23 ++ Bp2g)) ++
        (opt0.toList ++ opt12.toList)) ++ opt2g.toList) ++ lpure =
        Bp ++ opt0.toList ++ opt12.toList ++ opt2g.toList ++ lpure := by
      dsimp [Bp]; simp [List.append_assoc]
    rw [← h_assoc1]
    rw [h_assoc2] at e_both
    rw [h_assoc3] at e_swap
    exact .trans e_both e_swap
  refine ⟨Bp, opt0, opt12, opt2g, lpure, .trans hbe_part hcomm_mid,
    by dsimp [Bp]; simp; omega,
    (((hnb0.append hnb12).append hnb21).append hnb23).append hnb2g,
    hrem0, hrem12, hrem2g, hlpure⟩

/-! ## 5. Constructive Lemma 2.1 (`oddBranches_lemma21_blocks`) -/

/-- Helper packing `P_nice ++ List.replicate m .e` into `(P_nice ++ repWord (m/4) e4, m % 4)`. -/
private theorem packETail (B : List (List Nat)) (B' : List (List Nat))
    (P₀ : List StarParity) (m : Nat)
    (heq : BranchEquiv B B')
    (hodd : ∀ s ∈ B', s.length % 2 = 1)
    (hpf : parFlat B' = P₀ ++ List.replicate m .e)
    (hnc : OddPrefix P₀)
    (hev : countPar .e P₀ % 2 = 0) :
    ∃ (B_out : List (List Nat)) (P : List StarParity) (r : Nat),
      BranchEquiv B B_out ∧
      (∀ s ∈ B_out, s.length % 2 = 1) ∧
      parFlat B_out = P ++ List.replicate r .e ∧
      OddPrefix P ∧ r < 4 ∧ countPar .e P % 2 = 0 := by
  let P := P₀ ++ repWord (m / 4) [.e, .e, .e, .e]
  refine ⟨B', P, m % 4, heq, hodd, ?_, hnc.append (OddPrefix.fours (m / 4)),
    Nat.mod_lt m (by decide), ?_⟩
  · rw [hpf, e_tail_decomp m]; dsimp [P]; simp [List.append_assoc]
  · dsimp [P]; rw [countPar_append, countPar_repWord]; dsimp [countPar]; omega

/-- **Constructive Zero-Search Lemma 2.1 (`oddBranches_lemma21_blocks`)**:
    Every list `B` of odd-length branches permutes (across branches and within stars) to `B'`
    whose Stage-2 parity sequence is `P ++ List.replicate r .e` with `OddPrefix P`, `r < 4`,
    and `countPar .e P % 2 = 0`. -/
theorem oddBranches_lemma21_blocks (B : List (List Nat)) (hodd : ∀ s ∈ B, s.length % 2 = 1) :
    ∃ (B' : List (List Nat)) (P : List StarParity) (r : Nat),
      BranchEquiv B B' ∧
      (∀ s ∈ B', s.length % 2 = 1) ∧
      parFlat B' = P ++ List.replicate r .e ∧
      OddPrefix P ∧ r < 4 ∧ (countPar .e P) % 2 = 0 := by
  obtain ⟨Bp, opt0, opt12, opt2g, lpure, hbe, _, hnb_p, hrem0, hrem12, hrem2g, hlpure⟩ :=
    reduceOddCore B hodd
  have hnb_0 : NiceEvenBlock opt0.toList := by
    cases opt0 with
    | none => exact NiceEvenBlock.nil
    | some s0 => exact niceEvenBlock_ord0_single s0 (hrem0 s0 (by simp))
  obtain ⟨Bpre', Ppre, hbe_pre, hodd_pre, hpf_pre, hnc_pre, hev_pre⟩ := hnb_p.append hnb_0
  have hpure_o0 : ∀ s ∈ lpure, countO s = 0 := fun s hs => (hlpure s hs).2.1
  have hpure_odd : ∀ s ∈ lpure, s.length % 2 = 1 := fun s hs => (hlpure s hs).1
  let Ep := countPar .e (parFlat lpure)
  have hpf_pure : parFlat lpure = List.replicate Ep .e := parFlat_pure_list lpure hpure_o0
  -- Endgame on `(opt12, opt2g, lpure)`
  cases opt2g with
  | none =>
      cases opt12 with
      | none =>
          have htot : BranchEquiv B (Bpre' ++ lpure) := by
            have h1 : Bp ++ opt0.toList ++ (none : Option (List Nat)).toList ++
                (none : Option (List Nat)).toList ++ lpure =
                (Bp ++ opt0.toList) ++ lpure := by simp [List.append_assoc]
            rw [h1] at hbe
            exact .trans hbe (hbe_pre.append (.refl lpure))
          exact packETail B (Bpre' ++ lpure) Ppre Ep htot
            (fun s hs => (List.mem_append.mp hs).elim (hodd_pre s) (hpure_odd s))
            (by rw [parFlat_append, hpf_pre, hpf_pure])
            hnc_pre hev_pre
      | some s₁ =>
          have ⟨hl₁, ha₁, hb₁⟩ := hrem12 s₁ (by simp)
          let q₁ := (countE s₁ - 2) / 4
          let pw₁ : List StarParity := repWord q₁ [.e, .e, .e, .e] ++ [.o, .e, .e]
          obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
            (by simp [pw₁, countPar_append, countPar_repWord, countPar]; omega)
            (by simp [pw₁, countPar_append, countPar_repWord, countPar]; dsimp [q₁]; omega)
          have htot : BranchEquiv B (Bpre' ++ [s₁'] ++ lpure) := by
            have h1 : Bp ++ opt0.toList ++ (some s₁).toList ++
                (none : Option (List Nat)).toList ++ lpure =
                (Bp ++ opt0.toList) ++ [s₁] ++ lpure := by simp [List.append_assoc]
            rw [h1] at hbe
            exact .trans hbe ((hbe_pre.append heq₁).append (.refl lpure))
          exact packETail B (Bpre' ++ [s₁'] ++ lpure)
            (Ppre ++ repWord q₁ [.e, .e, .e, .e] ++ [.o]) (2 + Ep) htot
            (fun s hs => by
              rcases List.mem_append.mp hs with h12 | hp
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact hodd_pre s h1
                · simp at h2; subst h2; rw [hlen₁']; exact hl₁
              · exact hpure_odd s hp)
            (by
              rw [parFlat_append, parFlat_append, hpf_pre, hpf₁, hpf_pure]
              dsimp [pw₁]
              have hr2 : [StarParity.e, .e] ++ List.replicate Ep .e = List.replicate (2 + Ep) .e := by
                rw [replicate_split]; rfl
              simp [List.append_assoc, ← hr2])
            ((hnc_pre.append (OddPrefix.fours q₁)).append OddPrefix.single)
            (by simp [countPar_append, countPar_repWord, countPar]; omega)
  | some s₂ =>
      have ⟨hl₂, hao₂, ha₂, hb₂⟩ := hrem2g s₂ (by simp)
      cases opt12 with
      | none =>
          let pw₂ : List StarParity := List.replicate (countO s₂) .o ++ List.replicate (countE s₂) .e
          obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
            (by simp [pw₂, countPar_append, countPar_replicate])
            (by simp [pw₂, countPar_append, countPar_replicate])
          have htot : BranchEquiv B (Bpre' ++ [s₂'] ++ lpure) := by
            have h1 : Bp ++ opt0.toList ++ (none : Option (List Nat)).toList ++
                (some s₂).toList ++ lpure =
                (Bp ++ opt0.toList) ++ [s₂] ++ lpure := by simp [List.append_assoc]
            rw [h1] at hbe
            exact .trans hbe ((hbe_pre.append heq₂).append (.refl lpure))
          exact packETail B (Bpre' ++ [s₂'] ++ lpure)
            (Ppre ++ List.replicate (countO s₂) .o) (countE s₂ + Ep) htot
            (fun s hs => by
              rcases List.mem_append.mp hs with h12 | hp
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact hodd_pre s h1
                · simp at h2; subst h2; rw [hlen₂']; exact hl₂
              · exact hpure_odd s hp)
            (by
              rw [parFlat_append, parFlat_append, hpf_pre, hpf₂, hpf_pure, replicate_split]
              dsimp [pw₂]; simp [List.append_assoc])
            (hnc_pre.append (OddPrefix.odds _))
            (by simp [countPar_append, countPar_replicate]; exact hev_pre)
      | some s₁ =>
          have ⟨hl₁, ha₁, hb₁⟩ := hrem12 s₁ (by simp)
          let q₁ := (countE s₁ - 2) / 4
          by_cases hb2_3 : 3 ≤ countE s₂
          · -- Subcase 3a: `3 ≤ b₂` (`s₁` as `e4^{q₁} oee`, `s₂` as `o^{a₂} ee e^{b₂-2}`)
            let pw₁ : List StarParity := repWord q₁ [.e, .e, .e, .e] ++ [.o, .e, .e]
            let pw₂ : List StarParity := List.replicate (2 * (countO s₂ / 2)) .o ++ [.e, .e] ++ List.replicate (countE s₂ - 2) .e
            obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
              (by simp [pw₁, countPar_append, countPar_repWord, countPar]; omega)
              (by simp [pw₁, countPar_append, countPar_repWord, countPar]; dsimp [q₁]; omega)
            obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
              (by simp [pw₂, countPar_append, countPar_replicate, countPar]; omega)
              (by simp [pw₂, countPar_append, countPar_replicate, countPar]; omega)
            have htot : BranchEquiv B (Bpre' ++ [s₁', s₂'] ++ lpure) := by
              have h1 : Bp ++ opt0.toList ++ (some s₁).toList ++ (some s₂).toList ++ lpure =
                  (Bp ++ opt0.toList) ++ ([s₁] ++ [s₂]) ++ lpure := by simp [List.append_assoc]
              rw [h1] at hbe
              exact .trans hbe ((hbe_pre.append (heq₁.append heq₂)).append (.refl lpure))
            exact packETail B (Bpre' ++ [s₁', s₂'] ++ lpure)
              (Ppre ++ repWord q₁ [.e, .e, .e, .e] ++ [.o] ++
                ([.e, .e] ++ List.replicate (2 * (countO s₂ / 2)) .o ++ [.e, .e]))
              ((countE s₂ - 2) + Ep) htot
              (fun s hs => by
                rcases List.mem_append.mp hs with h12 | hp
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact hodd_pre s h1
                  · simp at h2; rcases h2 with rfl | rfl <;> first | (rw [hlen₁']; exact hl₁) | (rw [hlen₂']; exact hl₂)
                · exact hpure_odd s hp)
              (by
                have hsplit12 : [s₁', s₂'] = [s₁'] ++ [s₂'] := rfl
                rw [parFlat_append, parFlat_append, hsplit12, parFlat_append,
                    hpf_pre, hpf₁, hpf₂, hpf_pure, replicate_split]
                dsimp [pw₁, pw₂]; simp [List.append_assoc])
              (((hnc_pre.append (OddPrefix.fours q₁)).append OddPrefix.single).append (OddPrefix.pairs _))
              (by simp [countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
          · -- `countE s₂ = 1`
            have hb2_1 : countE s₂ = 1 := by omega
            cases lpure with
            | cons sp₀ pures' =>
                -- Subcase 3b: `b₂ = 1` and `sp₀ :: pures'` borrows 1 `.e` from `sp₀`!
                have hsp0 := hlpure sp₀ List.mem_cons_self
                have hbp0_pos : 1 ≤ countPar .e (parFlat (sp₀ :: pures')) := by
                  rw [parFlat_cons, countPar_append]
                  have : countPar .e (sp₀.map parityOf) = countE sp₀ := rfl
                  have h1 : 1 ≤ countE sp₀ := by have := hsp0.2.2; omega
                  omega
                let pw₁ : List StarParity := repWord q₁ [.e, .e, .e, .e] ++ [.o, .e, .e]
                let pw₂ : List StarParity := List.replicate (2 * (countO s₂ / 2)) .o ++ [.e]
                obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
                  (by simp [pw₁, countPar_append, countPar_repWord, countPar]; omega)
                  (by simp [pw₁, countPar_append, countPar_repWord, countPar]; dsimp [q₁]; omega)
                obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
                  (by simp [pw₂, countPar_append, countPar_replicate, countPar]; omega)
                  (by simp [pw₂, countPar_append, countPar_replicate, countPar]; omega)
                have htot : BranchEquiv B (Bpre' ++ [s₁', s₂'] ++ (sp₀ :: pures')) := by
                  have h1 : Bp ++ opt0.toList ++ (some s₁).toList ++ (some s₂).toList ++ (sp₀ :: pures') =
                      (Bp ++ opt0.toList) ++ ([s₁] ++ [s₂]) ++ (sp₀ :: pures') := by simp [List.append_assoc]
                  rw [h1] at hbe
                  exact .trans hbe ((hbe_pre.append (heq₁.append heq₂)).append (.refl _))
                exact packETail B (Bpre' ++ [s₁', s₂'] ++ (sp₀ :: pures'))
                  (Ppre ++ repWord q₁ [.e, .e, .e, .e] ++ [.o] ++
                    ([.e, .e] ++ List.replicate (2 * (countO s₂ / 2)) .o ++ [.e, .e]))
                  (Ep - 1) htot
                  (fun s hs => by
                    rcases List.mem_append.mp hs with h12 | hp
                    · rcases List.mem_append.mp h12 with h1 | h2
                      · exact hodd_pre s h1
                      · simp at h2; rcases h2 with rfl | rfl <;> first | (rw [hlen₁']; exact hl₁) | (rw [hlen₂']; exact hl₂)
                    · exact hpure_odd s hp)
                  (by
                    have hsplit12 : [s₁', s₂'] = [s₁'] ++ [s₂'] := rfl
                    have hEp_split : List.replicate Ep StarParity.e = [.e] ++ List.replicate (Ep - 1) .e := by
                      have hadd : Ep = 1 + (Ep - 1) := by dsimp [Ep]; omega
                      conv => lhs; rw [hadd]
                      rw [replicate_split]; rfl
                    rw [parFlat_append, parFlat_append, hsplit12, parFlat_append,
                        hpf_pre, hpf₁, hpf₂, hpf_pure, hEp_split]
                    dsimp [pw₁, pw₂]; simp [List.append_assoc])
                  (((hnc_pre.append (OddPrefix.fours q₁)).append OddPrefix.single).append (OddPrefix.pairs _))
                  (by simp [countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)
            | nil =>
                -- Subcase 3c: `b₂ = 1` and `lpure = []` (`s₂` BEFORE `s₁`!)
                let pw₂ : List StarParity := List.replicate (countO s₂ - 2) .o ++ [.e, .o, .o]
                let pw₁ : List StarParity := [.o, .e, .e] ++ repWord q₁ [.e, .e, .e, .e]
                obtain ⟨s₂', heq₂, hlen₂', hpf₂⟩ := arrangeSingle s₂ pw₂
                  (by simp [pw₂, countPar_append, countPar_replicate, countPar]; omega)
                  (by simp [pw₂, countPar_append, countPar_replicate, countPar]; omega)
                obtain ⟨s₁', heq₁, hlen₁', hpf₁⟩ := arrangeSingle s₁ pw₁
                  (by simp [pw₁, countPar_repWord, countPar]; omega)
                  (by simp [pw₁, countPar_repWord, countPar]; dsimp [q₁]; omega)
                have hswap12 : BranchEquiv [s₁, s₂] [s₂', s₁'] :=
                  .trans (.perm (.swap s₂ s₁ [])) (heq₂.append heq₁)
                have htot : BranchEquiv B (Bpre' ++ [s₂', s₁']) := by
                  have h1 : Bp ++ opt0.toList ++ (some s₁).toList ++ (some s₂).toList ++ ([] : List (List Nat)) =
                      (Bp ++ opt0.toList) ++ [s₁, s₂] := by simp [List.append_assoc]
                  rw [h1] at hbe
                  exact .trans hbe (hbe_pre.append hswap12)
                have he_comm : [StarParity.e] ++ repWord q₁ [.e, .e, .e, .e] =
                    repWord q₁ [.e, .e, .e, .e] ++ [.e] := by
                  rw [repWord_e4_eq_replicate]
                  have h1 : [StarParity.e] ++ List.replicate (4 * q₁) .e = List.replicate (1 + 4 * q₁) .e := by
                    rw [replicate_split]; rfl
                  have h2 : List.replicate (4 * q₁) StarParity.e ++ [.e] = List.replicate (4 * q₁ + 1) .e := by
                    rw [replicate_split]; rfl
                  have hc : 1 + 4 * q₁ = 4 * q₁ + 1 := by omega
                  rw [h1, h2, hc]
                exact packETail B (Bpre' ++ [s₂', s₁'])
                  (Ppre ++ List.replicate (countO s₂ - 2) .o ++ [.e, .o, .o, .o, .e] ++
                    repWord q₁ [.e, .e, .e, .e]) 1 htot
                  (fun s hs => by
                    rcases List.mem_append.mp hs with h1 | h2
                    · exact hodd_pre s h1
                    · simp at h2; rcases h2 with rfl | rfl <;> first | (rw [hlen₂']; exact hl₂) | (rw [hlen₁']; exact hl₁))
                  (by
                    have hsplit21 : [s₂', s₁'] = [s₂'] ++ [s₁'] := rfl
                    rw [parFlat_append, hsplit21, parFlat_append, hpf_pre, hpf₂, hpf₁]
                    have he_comm' : StarParity.e :: repWord q₁ [.e, .e, .e, .e] =
                        repWord q₁ [.e, .e, .e, .e] ++ [.e] := he_comm
                    dsimp [pw₂, pw₁]
                    simp only [List.append_assoc, List.cons_append, List.nil_append]
                    rw [he_comm'])
                  (((hnc_pre.append (OddPrefix.odds _)).append OddPrefix.hook).append (OddPrefix.fours q₁))
                  (by simp [countPar_append, countPar_replicate, countPar_repWord, countPar]; omega)

theorem oddBranches_lemma21 (B : List (List Nat)) (hodd : ∀ s ∈ B, s.length % 2 = 1) :
    ∃ (B' : List (List Nat)) (P : List StarParity) (r : Nat),
      BranchEquiv B B' ∧
      (∀ s ∈ B', s.length % 2 = 1) ∧
      parFlat B' = P ++ List.replicate r .e ∧
      NiceChain P ∧ r < 4 ∧ (countPar .e P) % 2 = 0 := by
  obtain ⟨rows, word, rem, eq, odd, flat, blocks, small, even⟩ := oddBranches_lemma21_blocks B hodd
  exact ⟨rows, word, rem, eq, odd, flat, blocks.nice, small, even⟩

/-! ## 6. 330th Profile Even-`E` Odd-Branch Split (`oddBranches_split_330_even_E`) -/

private theorem sum_odd_mod2 : (B : List (List Nat)) →
    (∀ s ∈ B, s.length % 2 = 1) →
    (parFlat B).length % 2 = B.length % 2
  | [], _ => rfl
  | s :: bs, hodd => by
      have hs := hodd s List.mem_cons_self
      have ih := sum_odd_mod2 bs (fun t ht => hodd t (List.mem_cons_of_mem _ ht))
      rw [parFlat_cons, List.length_append, List.length_map, List.length_cons]
      omega

/-- **Unified 3-Way Absorption of `eeooo` + `B_post` when `M_odd` is odd and `E_odd` is even**:
    Splits `B` into `B_pre ++ B_post` where `parFlat B_pre` satisfies `NiceChain`, and
    `[.e, .e, .o, .o, .o] ++ parFlat B_post` is `Attainable`! -/
theorem oddBranches_split_330_even_E (B : List (List Nat))
    (hodd : ∀ s ∈ B, s.length % 2 = 1)
    (hM_odd : B.length % 2 = 1)
    (hE_even : (countPar .e (parFlat B)) % 2 = 0) :
    ∃ (B_pre B_post : List (List Nat)) (P_pre : List StarParity),
      BranchEquiv B (B_pre ++ B_post) ∧
      (∀ s ∈ B_pre, s.length % 2 = 1) ∧
      (∀ s ∈ B_post, s.length % 2 = 1) ∧
      parFlat B_pre = P_pre ∧
      NiceChain P_pre ∧
      Attainable ([.e, .e, .o, .o, .o] ++ parFlat B_post) := by
  obtain ⟨Bp, opt0, opt12, opt2g, lpure, hbe, hlen_Bp, hnb_p, hrem0, hrem12, hrem2g, hlpure⟩ :=
    reduceOddCore B hodd
  obtain ⟨B_pre, P_pre, hbe_pre, hodd_pre, hpf_pre, hnc_pre, hev_pre⟩ := hnb_p
  let R_raw := opt0.toList ++ opt12.toList ++ opt2g.toList ++ lpure
  have hbe_split : BranchEquiv B (B_pre ++ R_raw) := by
    have ha : Bp ++ opt0.toList ++ opt12.toList ++ opt2g.toList ++ lpure = Bp ++ R_raw := by
      dsimp [R_raw]; simp [List.append_assoc]
    rw [ha] at hbe
    exact .trans hbe (hbe_pre.append (.refl R_raw))
  -- Parity of `R_raw`: odd length, even `.e`-count, hence odd `.o`-count!
  have hlen_R : R_raw.length % 2 = 1 := by
    have h1 := hbe_split.length_eq
    have h2 := hbe_pre.length_eq
    rw [List.length_append] at h1; omega
  have hodd_R : ∀ s ∈ R_raw, s.length % 2 = 1 := by
    have hall := hbe_split.odd_lengths hodd
    exact fun s hs => hall s (List.mem_append_right _ hs)
  have hE_R : countPar .e (parFlat R_raw) % 2 = 0 := by
    have h1 := hbe_split.countPar_eq .e
    rw [parFlat_append, countPar_append, hpf_pre] at h1; omega
  have hO_R : countPar .o (parFlat R_raw) % 2 = 1 := by
    have htot := countPar_total (parFlat R_raw)
    have hfl := sum_odd_mod2 R_raw hodd_R
    omega
  -- `opt2g` and `lpure` have even `.o`-count (`0` mod 2), so `opt0.toList ++ opt12.toList` has odd `.o`-count!
  have hO_2g : countPar .o (parFlat opt2g.toList) % 2 = 0 := by
    cases opt2g with
    | none => rfl
    | some s2 =>
        have h2 := (hrem2g s2 (by simp)).2.1
        have : countPar .o (parFlat [s2]) = countO s2 := by simp [parFlat, countO]
        rw [Option.toList, this]; exact h2
  have hpure_o0 : ∀ s ∈ lpure, countO s = 0 := fun s hs => (hlpure s hs).2.1
  have hpure_odd : ∀ s ∈ lpure, s.length % 2 = 1 := fun s hs => (hlpure s hs).1
  let Ep := countPar .e (parFlat lpure)
  have hpf_pure : parFlat lpure = List.replicate Ep .e := parFlat_pure_list lpure hpure_o0
  have hO_pure : countPar .o (parFlat lpure) = 0 := by
    rw [hpf_pure, countPar_replicate]; rfl
  have hO_012 : countPar .o (parFlat (opt0.toList ++ opt12.toList)) % 2 = 1 := by
    have hr_eq : parFlat R_raw =
        parFlat (opt0.toList ++ opt12.toList) ++ parFlat opt2g.toList ++ parFlat lpure := by
      dsimp [R_raw]; simp [parFlat_append, List.append_assoc]
    rw [hr_eq, countPar_append, countPar_append, hO_pure] at hO_R; omega
  -- Hence EXACTLY ONE of `opt0, opt12` is `some s_star`!
  have hex_star : ∃ s_star : List Nat,
      opt0.toList ++ opt12.toList = [s_star] ∧
      s_star.length % 2 = 1 ∧ countO s_star % 2 = 1 ∧ countE s_star % 2 = 0 := by
    cases opt0 with
    | none =>
        cases opt12 with
        | none => simp [Option.toList, parFlat, countPar] at hO_012
        | some s12 =>
            have ⟨hl12_l, ha12, hb12⟩ := hrem12 s12 (by simp)
            exact ⟨s12, rfl, hl12_l, by omega, by omega⟩
    | some s0 =>
        have h0 := hrem0 s0 (by simp)
        cases opt12 with
        | none =>
            have hab := countO_add_countE s0
            have := h0.1; have := h0.2.1
            exact ⟨s0, rfl, h0.1, h0.2.1, by omega⟩
        | some s12 =>
            have h12 := hrem12 s12 (by simp)
            have : countPar .o (parFlat ([s0] ++ [s12])) = countO s0 + countO s12 := by
              rw [parFlat_append, countPar_append]; simp [parFlat, countO]
            have ho012 : countPar .o (parFlat ([s0] ++ [s12])) % 2 = 1 := by simpa using hO_012
            rw [this] at ho012
            have h0o := h0.2.1; have h12o := h12.2.1
            omega
  obtain ⟨s_star, heq_star, hl_star, ha_star_odd, hb_star_even⟩ := hex_star
  -- Arrange `s_star` as `o^{a_star} ++ e^{b_star}`
  let pw_star : List StarParity := List.replicate (countO s_star) .o ++ List.replicate (countE s_star) .e
  obtain ⟨s_star', heq_st, hlen_st, hpf_st⟩ := arrangeSingle s_star pw_star
    (by simp [pw_star, countPar_append, countPar_replicate])
    (by simp [pw_star, countPar_append, countPar_replicate])
  -- Handle `opt2g` uniformly (`lpure` BEFORE `opt2g`!) into `(B_tail2, M_e, k_o2)`
  have htail2 : ∃ (B_tail2 : List (List Nat)) (E_rest k_o2 : Nat),
      BranchEquiv (opt2g.toList ++ lpure) B_tail2 ∧
      (∀ s ∈ B_tail2, s.length % 2 = 1) ∧
      parFlat B_tail2 = List.replicate E_rest .e ++ List.replicate (2 * k_o2) .o ∧
      (k_o2 > 0 → 2 ≤ E_rest) := by
    cases opt2g with
    | none =>
        refine ⟨lpure, Ep, 0, .refl lpure, hpure_odd, ?_, fun h => by omega⟩
        simp [hpf_pure]
    | some s2 =>
        have ⟨hl2, hao2, ha2, hb2⟩ := hrem2g s2 (by simp)
        let pw2 : List StarParity := List.replicate (countE s2) .e ++ List.replicate (2 * (countO s2 / 2)) .o
        obtain ⟨s2', heq2, hlen2', hpf2⟩ := arrangeSingle s2 pw2
          (by simp [pw2, countPar_append, countPar_replicate]; omega)
          (by simp [pw2, countPar_append, countPar_replicate])
        have hcomm2 : BranchEquiv ([s2] ++ lpure) (lpure ++ [s2']) :=
          .trans (.perm (LPerm.appendComm [s2] lpure)) ((BranchEquiv.refl lpure).append heq2)
        -- Notice `E_R = b_star + countE s2 + Ep` is even, `b_star` is even, `countE s2` is odd -> `Ep ≥ 1`!
        have hEp_pos : 1 ≤ Ep := by
          have hER_eq : countPar .e (parFlat R_raw) = countE s_star + countE s2 + Ep := by
            have hR_eq : R_raw = [s_star] ++ [s2] ++ lpure := by
              dsimp [R_raw]; rw [heq_star]; rfl
            rw [hR_eq, parFlat_append, parFlat_append, countPar_append, countPar_append]
            have hc1 : countPar .e (parFlat [s_star]) = countE s_star := by simp [parFlat, countE]
            have hc2 : countPar .e (parFlat [s2]) = countE s2 := by simp [parFlat, countE]
            rw [hc1, hc2]
          omega
        refine ⟨lpure ++ [s2'], Ep + countE s2, countO s2 / 2, hcomm2,
          fun s hs => by
            rcases List.mem_append.mp hs with hp | h2
            · exact hpure_odd s hp
            · simp at h2; subst h2; rw [hlen2']; exact hl2,
          by
            rw [parFlat_append, hpf_pure, hpf2]
            dsimp [pw2]; rw [← List.append_assoc, ← replicate_split],
          fun _ => by omega⟩
  obtain ⟨B_tail2, E_rest, k_o2, hbe_t2, hodd_t2, hpf_t2, hk_imp⟩ := htail2
  let B_post := [s_star'] ++ B_tail2
  have hbe_R : BranchEquiv R_raw B_post := by
    have hr : R_raw = [s_star] ++ (opt2g.toList ++ lpure) := by
      dsimp [R_raw]; rw [heq_star]; simp
    rw [hr]; exact heq_st.append hbe_t2
  have hodd_post : ∀ s ∈ B_post, s.length % 2 = 1 := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · simp at h1; subst h1; rw [hlen_st]; exact hl_star
    · exact hodd_t2 s h2
  let M_tot := countE s_star + E_rest
  have hM_tot_even : M_tot % 2 = 0 := by
    have h1 := hbe_R.countPar_eq .e
    have h2 : countPar .e (parFlat B_post) = M_tot := by
      have hbp : parFlat B_post = parFlat [s_star'] ++ parFlat B_tail2 :=
        parFlat_append [s_star'] B_tail2
      rw [hbp, hpf_st, hpf_t2]
      dsimp [pw_star, M_tot]
      simp [countPar_append, countPar_replicate]
    omega
  let k_star := (3 + countO s_star) / 2
  have hk_star : 3 + countO s_star = 2 * k_star := by dsimp [k_star]; omega
  have hword : ([StarParity.e, .e, .o, .o, .o] ++ parFlat B_post) =
      ([.e, .e] ++ List.replicate (2 * k_star) .o ++ List.replicate M_tot .e ++ List.replicate (2 * k_o2) .o) := by
    have hbp : parFlat B_post = parFlat [s_star'] ++ parFlat B_tail2 :=
      parFlat_append [s_star'] B_tail2
    have ho_rep : List.replicate (2 * k_star) StarParity.o =
        .o :: .o :: .o :: List.replicate (countO s_star) .o := by
      have hadd : 2 * k_star = countO s_star + 1 + 1 + 1 := by omega
      rw [hadd, List.replicate_succ, List.replicate_succ, List.replicate_succ]
    rw [hbp, hpf_st, hpf_t2, ho_rep]
    dsimp [pw_star, M_tot]
    simp [List.append_assoc]
    rw [replicate_split, List.append_assoc]
  -- 3-way split on even `M_tot`: `0`, `2 + 4*q`, or `4 + 4*q`!
  have hatt_post : Attainable ([.e, .e, .o, .o, .o] ++ parFlat B_post) := by
    rw [hword]
    by_cases hM0 : M_tot = 0
    · have hk0 : k_o2 = 0 := by
        by_cases hpos : k_o2 > 0
        · have := hk_imp hpos; dsimp [M_tot] at hM0; omega
        · omega
      rw [hM0, hk0]; simp
      exact att_ee_o2k k_star
    · have hM2 : 2 ≤ M_tot := by omega
      let q := (M_tot - 2) / 4
      by_cases hmod : (M_tot - 2) % 4 = 0
      · have hMeq : List.replicate M_tot StarParity.e = [.e, .e] ++ repWord q [.e, .e, .e, .e] := by
          have hm : M_tot = 2 + 4 * q := by dsimp [q]; omega
          rw [hm, replicate_split, ← repWord_e4_eq_replicate]; rfl
        have hassoc : ([StarParity.e, .e] ++ List.replicate (2 * k_star) .o ++ List.replicate M_tot .e ++
            List.replicate (2 * k_o2) .o) =
            (([.e, .e] ++ List.replicate (2 * k_star) .o ++ [.e, .e]) ++
              repWord q [.e, .e, .e, .e] ++ List.replicate (2 * k_o2) .o) := by
          rw [hMeq]; simp [List.append_assoc]
        rw [hassoc]
        have hnc : NiceChain (([.e, .e] ++ List.replicate (2 * k_star) .o ++ [.e, .e]) ++
            repWord q [.e, .e, .e, .e] ++ List.replicate (2 * k_o2) .o) :=
          ((nice_ee_o2k_ee k_star).append (nice_e4.rep q)).append (nice_o.replicate_singleton _)
        exact hnc.2 (by simp)
      · have hmod2 : (M_tot - 2) % 4 = 2 := by omega
        have hMeq : List.replicate M_tot StarParity.e =
            [.e, .e] ++ repWord q [.e, .e, .e, .e] ++ [.e, .e] := by
          have hm : M_tot = 2 + (4 * q + 2) := by dsimp [q]; omega
          rw [hm, replicate_split, replicate_split, ← repWord_e4_eq_replicate]; rfl
        have hassoc : ([StarParity.e, .e] ++ List.replicate (2 * k_star) .o ++ List.replicate M_tot .e ++
            List.replicate (2 * k_o2) .o) =
            ((([.e, .e] ++ List.replicate (2 * k_star) .o ++ [.e, .e]) ++
              repWord q [.e, .e, .e, .e]) ++
              ([.e, .e] ++ List.replicate (2 * k_o2) .o)) := by
          rw [hMeq]; simp [List.append_assoc]
        rw [hassoc]
        exact ((nice_ee_o2k_ee k_star).append (nice_e4.rep q)).append_att (att_ee_o2k k_o2)
  exact ⟨B_pre, B_post, P_pre, .trans hbe_split ((BranchEquiv.refl B_pre).append hbe_R),
    hodd_pre, hodd_post, hpf_pre, hnc_pre.nice, hatt_post⟩

end GracefulDiam6
