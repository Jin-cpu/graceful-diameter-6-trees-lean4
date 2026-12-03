/-
  GracefulDiam6.Basic
  ===================
  Faithful, zero-external-dependency Lean 4 formalization of:
  1. Finite simple graphs (`SimpleGraph`), walks, cycles, connectedness, acyclicity,
     trees (`IsTree`), graph isomorphism (`GraphIso`), and exact graph diameter (`HasDiameter`).
  2. Bijective graceful labelings (`IsGraceful`), α-labelings (`IsAlphaLabeling`),
     0-centered graceful labelings (`HasZeroCenteredGraceful`), complement invariance,
     and isomorphism invariance.
  3. Parent-pointer graceful trees (`GracefulParentTree`) with proved `IsTree`,
     `IsGraceful`, complementation, and canonical star `K_{1,n}`.
  4. Canonical height-<=3 and diameter-6 tree representation (`BranchA`, `RootedH3Tree`,
     `Diam6Tree`), concrete vertex type `H3Vertex`, induced `SimpleGraph`, proved `IsTree`,
     proved exact diameter 6 (`Diam6Tree.hasDiameter6`), finite cardinality bijection
     `H3Vertex T ≃ Fin (T.numEdges + 1)`, and the sibling-injectivity bridge theorem
     `RootedH3Tree.zeroCentered_of_parentTree` turning any matching `GracefulParentTree`
     into a genuine 0-centered graceful labeling of `T.toGraph`.
-/

namespace GracefulDiam6

/-! ## 1. Arithmetic & Core List Helpers -/

/-- Absolute distance between two natural numbers. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist; split <;> split <;> omega

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  unfold natDist; simp

theorem natDist_eq_zero_iff (a b : Nat) : natDist a b = 0 ↔ a = b := by
  unfold natDist; split <;> omega

theorem natDist_pos_of_ne {a b : Nat} (h : a ≠ b) : 0 < natDist a b := by
  unfold natDist; split <;> omega

theorem natDist_le_of_le {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : natDist a b ≤ n := by
  unfold natDist; split <;> omega

theorem natDist_complement {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) :
    natDist (n - a) (n - b) = natDist a b := by
  unfold natDist; split <;> split <;> omega

theorem natDist_shift (a b s : Nat) : natDist (a + s) (b + s) = natDist a b := by
  unfold natDist; split <;> split <;> omega

theorem natDist_reflect {u v x y : Nat} (h : x + y = u + v) :
    natDist v y = natDist u x := by
  unfold natDist; split <;> split <;> omega

theorem natDist_of_lt {a b : Nat} (h : a < b) : natDist a b = b - a := by
  unfold natDist; split <;> omega

theorem natDist_mod2 (a b : Nat) : natDist a b % 2 = (a + b) % 2 := by
  unfold natDist; split <;> omega

/-- Pure-core definition of bijectivity. -/
def Bijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

theorem list_length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem list_nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, hnd, i, j, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := list_nodup_getElem_inj hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq
        omega

theorem list_nodup_map_of_inj {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, list_nodup_map_of_inj hinj hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    exact hnd.1 (hinj hfb ▸ hb)

/-! ## 2. Finite Cardinality & Pigeonhole Utilities -/

/-- An explicit bijection between two types. -/
structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

theorem Equiv.bijective {α β : Type} (e : Equiv α β) : Bijective e.toFun := by
  constructor
  · intro a₁ a₂ h
    have := congrArg e.invFun h
    simpa [e.left_inv] using this
  · intro b
    exact ⟨e.invFun b, e.right_inv b⟩

def Equiv.symm {α β : Type} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def Equiv.trans {α β γ : Type} (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by simp [e₂.left_inv, e₁.left_inv]
  right_inv c := by simp [e₁.right_inv, e₂.right_inv]

/-- Pigeonhole principle on `Fin m → Fin m`: every injective endomorphism is surjective. -/
theorem fin_surjective_of_injective :
    ∀ {m : Nat} (f : Fin m → Fin m), Function.Injective f → Function.Surjective f
  | 0, _, _, y => absurd y.isLt (Nat.not_lt_zero _)
  | m + 1, f, hinj, y => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    by_cases hy : f last = y
    · exact ⟨last, hy⟩
    · let swap : Fin (m + 1) → Fin (m + 1) := fun z =>
        if z = f last then last else if z = last then f last else z
      have hswap_inv : ∀ z, swap (swap z) = z := by
        intro z
        dsimp [swap]
        by_cases h1 : z = f last
        · subst h1; simp
        · by_cases h2 : z = last
          · subst h2; simp
          · simp [h1, h2]
      have hswap_inj : Function.Injective swap := fun a b h => by
        have := congrArg swap h; simpa [hswap_inv] using this
      let h : Fin (m + 1) → Fin (m + 1) := fun x => swap (f x)
      have hh_inj : Function.Injective h := fun a b hab => hinj (hswap_inj hab)
      have hh_last : h last = last := by dsimp [h, swap]; simp
      have hh_lt : ∀ x : Fin m, (h ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < m := by
        intro x
        have hne : h ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
          intro heq
          have := hh_inj (heq.trans hh_last.symm)
          have hval := congrArg Fin.val this
          dsimp [last] at hval
          omega
        have hlt := (h ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
        have hne_val : (h ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ m := fun hv =>
          hne (Fin.ext hv)
        omega
      let g : Fin m → Fin m := fun x => ⟨(h ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hh_lt x⟩
      have hg_inj : Function.Injective g := by
        intro x₁ x₂ hgx
        have hval : (g x₁).val = (g x₂).val := congrArg Fin.val hgx
        dsimp [g] at hval
        have hfin : (⟨x₁.val, Nat.lt_succ_of_lt x₁.isLt⟩ : Fin (m + 1)) =
                    ⟨x₂.val, Nat.lt_succ_of_lt x₂.isLt⟩ := hh_inj (Fin.ext hval)
        exact Fin.ext (by have := congrArg Fin.val hfin; simpa using this)
      have hsy_ne : swap y ≠ last := by
        intro heq
        have := congrArg swap heq
        rw [hswap_inv] at this
        have hlast : swap last = f last := by
          dsimp [swap]
          by_cases hfl : last = f last
          · rw [ite_eq_left hfl]; exact hfl
          · rw [ite_eq_right hfl, ite_eq_left rfl]
        rw [hlast] at this
        exact hy this.symm
      have hsy_lt : (swap y).val < m := by
        have hlt := (swap y).isLt
        have hne_val : (swap y).val ≠ m := fun hv => hsy_ne (Fin.ext hv)
        omega
      obtain ⟨x, hx⟩ := fin_surjective_of_injective g hg_inj ⟨(swap y).val, hsy_lt⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
      have hval : (g x).val = (swap y).val := congrArg Fin.val hx
      dsimp [g] at hval
      exact hswap_inj (Fin.ext hval)

/-- If `e : Equiv V (Fin m)` and `f : V → Fin m` is injective, then `f` is bijective. -/
theorem bijective_of_injective_equiv {V : Type} {m : Nat} (e : Equiv V (Fin m))
    {f : V → Fin m} (hinj : Function.Injective f) : Bijective f := by
  refine ⟨hinj, ?_⟩
  let g : Fin m → Fin m := fun x => f (e.invFun x)
  have hginj : Function.Injective g := by
    intro a b hab
    have := hinj hab
    have := congrArg e.toFun this
    simpa [e.right_inv] using this
  intro y
  obtain ⟨x, hx⟩ := fin_surjective_of_injective g hginj y
  exact ⟨e.invFun x, hx⟩

/-! ## 3. Simple Graphs, Walks, Trees, Isomorphisms, and Diameter -/

/-- A simple undirected graph on vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- Walks in a simple graph. -/
inductive Walk {V : Type} (G : SimpleGraph V) : V → V → Type where
  | nil {u : V} : Walk G u u
  | cons {u v w : V} : G.adj u v → Walk G v w → Walk G u w

namespace Walk

def length {V : Type} {G : SimpleGraph V} : ∀ {u v : V}, Walk G u v → Nat
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

def append {V : Type} {G : SimpleGraph V} :
    ∀ {u v w : V}, Walk G u v → Walk G v w → Walk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

theorem length_append {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : Walk G u v) (q : Walk G v w) : (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | cons _ p ih => simp [append, length, ih]; omega

def reverse {V : Type} {G : SimpleGraph V} : ∀ {u v : V}, Walk G u v → Walk G v u
  | _, _, .nil => .nil
  | _, _, .cons h p => p.reverse.append (.cons (G.symm h) .nil)

theorem length_reverse {V : Type} {G : SimpleGraph V} {u v : V} (p : Walk G u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ p ih => simp [reverse, length_append, length, ih]

/-- List of vertices visited by a walk (including both endpoints). -/
def support {V : Type} {G : SimpleGraph V} : ∀ {u v : V}, Walk G u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

theorem support_length {V : Type} {G : SimpleGraph V} {u v : V} (p : Walk G u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ p ih => simp [support, length, ih]

/-- Every walk obeys the Lipschitz bound for any 1-Lipschitz integer potential. -/
theorem lipschitz_bound {V : Type} {G : SimpleGraph V} (φ : V → Int)
    (hlip : ∀ x y, G.adj x y → φ x - φ y ≤ 1 ∧ φ y - φ x ≤ 1)
    {u v : V} (p : Walk G u v) :
    φ u - φ v ≤ (p.length : Int) ∧ φ v - φ u ≤ (p.length : Int) := by
  induction p with
  | nil => simp [length]
  | cons h p ih =>
    have hstep := hlip _ _ h
    simp only [length]
    omega

end Walk

/-- A graph is connected iff every pair of vertices is joined by a walk. -/
def IsConnected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, Nonempty (Walk G u v)

/-- A closed walk of length >= 3 whose interior vertices (`support.tail`) are pairwise distinct
    is a simple cycle. -/
def IsCycle {V : Type} (G : SimpleGraph V) {u : V} (w : Walk G u u) : Prop :=
  w.length ≥ 3 ∧ w.support.tail.Nodup

/-- A graph is acyclic iff it contains no simple cycle. -/
def IsAcyclic {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (u : V) (w : Walk G u u), ¬ IsCycle G w

/-- A simple graph is a tree iff it is connected and acyclic. -/
def IsTree {V : Type} (G : SimpleGraph V) : Prop :=
  IsConnected G ∧ IsAcyclic G

/-- Exact shortest-path distance `d` between `u` and `v`. -/
def DistEq {V : Type} (G : SimpleGraph V) (u v : V) (d : Nat) : Prop :=
  (∃ w : Walk G u v, w.length = d) ∧ (∀ w : Walk G u v, d ≤ w.length)

/-- Graph has exact diameter `d`: every pair has distance `≤ d` and some pair has exact distance `d`. -/
def HasDiameter {V : Type} (G : SimpleGraph V) (d : Nat) : Prop :=
  (∀ u v : V, ∃ w : Walk G u v, w.length ≤ d) ∧ (∃ u v : V, DistEq G u v d)

def HasDiameter6 {V : Type} (G : SimpleGraph V) : Prop :=
  HasDiameter G 6

/-- Graph isomorphism between `G₁` and `G₂`. -/
structure GraphIso {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) where
  equiv : Equiv V₁ V₂
  map_adj : ∀ u v, G₁.adj u v ↔ G₂.adj (equiv.toFun u) (equiv.toFun v)

def GraphIso.symm {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : GraphIso G₁ G₂) : GraphIso G₂ G₁ where
  equiv := iso.equiv.symm
  map_adj u v := by
    have h := iso.map_adj (iso.equiv.invFun u) (iso.equiv.invFun v)
    simp only [iso.equiv.right_inv] at h
    exact h.symm

/-! ## 4. Graceful Labelings and α-Labelings -/

/-- A bijective graceful labeling `f : V → Fin (n + 1)` of a graph `G` with `n` edges:
    `f` is a bijection to `{0, ..., n}`, and every difference `d ∈ {1, ..., n}` is realized
    by a unique undirected edge `{u, v}` (oriented with `f u < f v`). -/
def IsGraceful {V : Type} (n : Nat) (G : SimpleGraph V) (f : V → Fin (n + 1)) : Prop :=
  Bijective f ∧
  ∀ d : Nat, 1 ≤ d → d ≤ n →
    ∃ u v : V, G.adj u v ∧ (f u).val < (f v).val ∧ (f v).val - (f u).val = d ∧
      ∀ u' v' : V, G.adj u' v' → (f u').val < (f v').val →
        (f v').val - (f u').val = d → u' = u ∧ v' = v

/-- An α-labeling (Rosa 1967): a graceful labeling admitting a bipartite threshold `lam < n`. -/
def IsAlphaLabeling {V : Type} (n : Nat) (G : SimpleGraph V) (f : V → Fin (n + 1)) : Prop :=
  IsGraceful n G f ∧
  ∃ lam : Nat, lam < n ∧
    ∀ u v : V, G.adj u v →
      min (f u).val (f v).val ≤ lam ∧ lam < max (f u).val (f v).val

/-- Existence of a graceful labeling of `G` on `n` edges. -/
def HasGracefulLabeling {V : Type} (n : Nat) (G : SimpleGraph V) : Prop :=
  ∃ f : V → Fin (n + 1), IsGraceful n G f

/-- Existence of a 0-centered graceful labeling with `f c = 0`. -/
def HasZeroCenteredGraceful {V : Type} (n : Nat) (G : SimpleGraph V) (c : V) : Prop :=
  ∃ f : V → Fin (n + 1), IsGraceful n G f ∧ (f c).val = 0

/-- Complement labeling `v ↦ n - f(v)`. -/
def complementLabel {V : Type} (n : Nat) (f : V → Fin (n + 1)) (v : V) : Fin (n + 1) :=
  ⟨n - (f v).val, by omega⟩

theorem complementLabel_inv {V : Type} (n : Nat) (f : V → Fin (n + 1)) (v : V) :
    complementLabel n (complementLabel n f) v = f v := by
  apply Fin.ext
  dsimp [complementLabel]
  have := (f v).isLt
  omega

theorem isGraceful_complement {V : Type} {n : Nat} {G : SimpleGraph V} {f : V → Fin (n + 1)}
    (hf : IsGraceful n G f) : IsGraceful n G (complementLabel n f) := by
  rcases hf with ⟨⟨hinj, hsurj⟩, hdiff⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v h
    have hv : n - (f u).val = n - (f v).val := congrArg Fin.val h
    have hu := (f u).isLt; have hvv := (f v).isLt
    exact hinj (Fin.ext (by omega))
  · intro y
    obtain ⟨u, hu⟩ := hsurj ⟨n - y.val, by omega⟩
    refine ⟨u, Fin.ext ?_⟩
    dsimp [complementLabel]
    rw [hu]
    dsimp
    have := y.isLt
    omega
  · intro d hd1 hdn
    obtain ⟨u, v, hadj, hlt, heq, huniq⟩ := hdiff d hd1 hdn
    have hu := (f u).isLt; have hv := (f v).isLt
    refine ⟨v, u, G.symm hadj, ?_, ?_, ?_⟩
    · dsimp [complementLabel]; omega
    · dsimp [complementLabel]; omega
    · intro u' v' hadj' hlt' heq'
      dsimp [complementLabel] at hlt' heq'
      have hu' := (f u').isLt; have hv' := (f v').isLt
      have hpair := huniq v' u' (G.symm hadj') (by omega) (by omega)
      exact ⟨hpair.2, hpair.1⟩

theorem GraphIso.preserves_isGraceful {V₁ V₂ : Type} {n : Nat}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : GraphIso G₁ G₂)
    {f : V₂ → Fin (n + 1)} (hf : IsGraceful n G₂ f) :
    IsGraceful n G₁ (fun v => f (iso.equiv.toFun v)) := by
  rcases hf with ⟨⟨hinj, hsurj⟩, hdiff⟩
  have hebij := iso.equiv.bijective
  refine ⟨⟨fun a b h => hebij.1 (hinj h), fun y => ?_⟩, ?_⟩
  · obtain ⟨w, hw⟩ := hsurj y
    exact ⟨iso.equiv.invFun w, by simp [iso.equiv.right_inv, hw]⟩
  · intro d hd1 hdn
    obtain ⟨u₂, v₂, hadj₂, hlt, heq, huniq⟩ := hdiff d hd1 hdn
    refine ⟨iso.equiv.invFun u₂, iso.equiv.invFun v₂, ?_, ?_, ?_, ?_⟩
    · rw [iso.map_adj]; simpa [iso.equiv.right_inv] using hadj₂
    · simpa [iso.equiv.right_inv] using hlt
    · simpa [iso.equiv.right_inv] using heq
    · intro u' v' hadj' hlt' heq'
      have hadj₂' : G₂.adj (iso.equiv.toFun u') (iso.equiv.toFun v') := (iso.map_adj u' v').1 hadj'
      have ⟨hu, hv⟩ := huniq _ _ hadj₂' hlt' heq'
      constructor
      · have := congrArg iso.equiv.invFun hu; simpa [iso.equiv.left_inv] using this
      · have := congrArg iso.equiv.invFun hv; simpa [iso.equiv.left_inv] using this

theorem GraphIso.preserves_hasGraceful {V₁ V₂ : Type} {n : Nat}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : GraphIso G₁ G₂)
    (h : HasGracefulLabeling n G₂) : HasGracefulLabeling n G₁ :=
  let ⟨f, hf⟩ := h
  ⟨fun v => f (iso.equiv.toFun v), iso.preserves_isGraceful hf⟩

theorem GraphIso.preserves_zeroCentered {V₁ V₂ : Type} {n : Nat}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : GraphIso G₁ G₂)
    {c₁ : V₁} {c₂ : V₂} (hc : iso.equiv.toFun c₁ = c₂)
    (h : HasZeroCenteredGraceful n G₂ c₂) : HasZeroCenteredGraceful n G₁ c₁ :=
  let ⟨f, hf, hf0⟩ := h
  ⟨fun v => f (iso.equiv.toFun v), iso.preserves_isGraceful hf, by simp [hc, hf0]⟩

/-! ## 5. Parent-Pointer Trees and `GracefulParentTree` -/

/-- A rooted well-founded parent-pointer tree on vertex type `V`. -/
structure ParentTree (V : Type) where
  root : V
  par : V → V
  par_root : par root = root
  rank : V → Nat
  rank_lt : ∀ v, v ≠ root → rank (par v) < rank v

def ParentTree.toGraph {V : Type} (P : ParentTree V) : SimpleGraph V where
  adj u v := (u ≠ P.root ∧ P.par u = v) ∨ (v ≠ P.root ∧ P.par v = u)
  symm h := h.symm
  loopless v h := by
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩
    · have := P.rank_lt v hne; rw [heq] at this; exact Nat.lt_irrefl _ this
    · have := P.rank_lt v hne; rw [heq] at this; exact Nat.lt_irrefl _ this

/-- Existence of a walk from any vertex `v` up to `P.root` of length `≤ P.rank v`. -/
theorem ParentTree.exists_walkToRoot {V : Type} (P : ParentTree V) (v : V) :
    ∃ w : Walk P.toGraph v P.root, w.length ≤ P.rank v := by
  suffices ∀ (fuel : Nat) (x : V), P.rank x ≤ fuel →
      ∃ w : Walk P.toGraph x P.root, w.length ≤ fuel by
    exact this (P.rank v) v (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    by_cases hx : x = P.root
    · subst hx; exact ⟨Walk.nil, Nat.le_refl 0⟩
    · exact absurd (P.rank_lt x hx) (by omega)
  | succ k ih =>
    intro x h
    by_cases hx : x = P.root
    · subst hx; exact ⟨Walk.nil, Nat.zero_le _⟩
    · have hlt : P.rank (P.par x) ≤ k := by have := P.rank_lt x hx; omega
      obtain ⟨w, hw⟩ := ih (P.par x) hlt
      exact ⟨Walk.cons (Or.inl ⟨hx, rfl⟩) w, by simp [Walk.length]; omega⟩

theorem ParentTree.isConnected {V : Type} (P : ParentTree V) : IsConnected P.toGraph := by
  intro u v
  obtain ⟨wu, _⟩ := P.exists_walkToRoot u
  obtain ⟨wv, _⟩ := P.exists_walkToRoot v
  exact ⟨wu.append wv.reverse⟩

/-- Extract an index `i < l.length` maximizing `rank l[i]`. -/
private theorem list_exists_max_idx {V : Type} (rank : V → Nat) :
    ∀ (l : List V), l ≠ [] →
      ∃ (i : Nat) (hi : i < l.length), ∀ (j : Nat) (hj : j < l.length), rank (l[j]'hj) ≤ rank (l[i]'hi)
  | [], h => absurd rfl h
  | [x], _ => ⟨0, by simp, fun j hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; exact Nat.le_refl _⟩
  | x :: y :: rest, _ => by
    obtain ⟨i, hi, hmax⟩ := list_exists_max_idx rank (y :: rest) (by simp)
    by_cases hxy : rank ((y :: rest)[i]'hi) ≤ rank x
    · refine ⟨0, by simp, fun j hj => ?_⟩
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        have hj' : j' < (y :: rest).length := by simp at hj; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact Nat.le_trans (hmax j' hj') hxy
    · refine ⟨i + 1, by simp at hi ⊢; omega, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        omega
      | succ j' =>
        have hj' : j' < (y :: rest).length := by simp at hj; omega
        simp only [List.getElem_cons_succ]
        exact hmax j' hj'

/-- Every consecutive pair in `w.support` is adjacent in `G`. -/
private theorem walk_support_adj {V : Type} {G : SimpleGraph V} {u v : V} (w : Walk G u v) :
    ∀ (i : Nat) (h : i + 1 < w.support.length),
      G.adj (w.support[i]'(by omega)) (w.support[i + 1]'h) := by
  induction w with
  | nil => intro i h; simp [Walk.support] at h
  | cons hadj p ih =>
    intro i h
    cases i with
    | zero =>
      cases p with
      | nil => simpa [Walk.support] using hadj
      | cons _ _ => simpa [Walk.support] using hadj
    | succ i' =>
      have h' : i' + 1 < p.support.length := by simp [Walk.support] at h; omega
      simpa [Walk.support] using ih i' h'

private theorem walk_support_head {V : Type} {G : SimpleGraph V} {u v : V} (w : Walk G u v) :
    w.support[0]'(by rw [w.support_length]; omega) = u := by
  cases w <;> rfl

private theorem walk_support_last {V : Type} {G : SimpleGraph V} {u v : V} (w : Walk G u v) :
    w.support[w.length]'(by rw [w.support_length]; omega) = v := by
  induction w with
  | nil => rfl
  | cons _ p ih => simpa [Walk.support, Walk.length] using ih

theorem ParentTree.isAcyclic {V : Type} (P : ParentTree V) : IsAcyclic P.toGraph := by
  intro u w ⟨hlen, hnodup⟩
  let t := w.support.tail
  have hsup_len : w.support.length = w.length + 1 := w.support_length
  have ht_len : t.length = w.length := by
    dsimp [t]; rw [List.length_tail, hsup_len]; omega
  have ht_ne : t ≠ [] := by intro h; rw [h] at ht_len; simp at ht_len; omega
  have ht_get : ∀ (k : Nat) (hk : k < t.length),
      t[k]'hk = w.support[k + 1]'(by omega) := by
    intro k hk
    cases w with
    | nil => simp [Walk.length] at hlen
    | cons _ p => simp [t, Walk.support]
  obtain ⟨i, hi, hmax⟩ := list_exists_max_idx P.rank t ht_ne
  let m := w.length
  let iprev : Nat := if i = 0 then m - 1 else i - 1
  let inext : Nat := if i + 1 = m then 0 else i + 1
  have hiprev_lt : iprev < t.length := by dsimp [iprev, m]; split <;> omega
  have hinext_lt : inext < t.length := by dsimp [inext, m]; split <;> omega
  have hidx_ne : iprev ≠ inext := by dsimp [iprev, inext, m]; split <;> split <;> omega
  have hval_ne : t[iprev]'hiprev_lt ≠ t[inext]'hinext_lt := fun heq =>
    hidx_ne (list_nodup_getElem_inj hnodup hiprev_lt hinext_lt heq)
  have hadj_prev : P.toGraph.adj (t[i]'hi) (t[iprev]'hiprev_lt) := by
    rw [ht_get i hi, ht_get iprev hiprev_lt]
    by_cases h0 : i = 0
    · have hlast : w.support[m]'(by omega) = w.support[0]'(by omega) := by
        rw [walk_support_last w, walk_support_head w]
      have hip : iprev + 1 = m := by dsimp [iprev, m]; simp [h0]; omega
      have h0adj := walk_support_adj w 0 (by omega)
      have hi1 : i + 1 = 1 := by omega
      have hrew1 : w.support[i + 1]'(by omega) = w.support[1]'(by omega) := by congr 1
      have hrew2 : w.support[iprev + 1]'(by omega) = w.support[0]'(by omega) := by
        calc w.support[iprev + 1]'(by omega) = w.support[m]'(by omega) := by congr 1
          _ = w.support[0]'(by omega) := hlast
      rw [hrew1, hrew2]
      exact P.toGraph.symm h0adj
    · have hip : iprev + 1 = i := by dsimp [iprev]; simp [h0]; omega
      have hadj := walk_support_adj w i (by omega)
      have hrew : w.support[iprev + 1]'(by omega) = w.support[i]'(by omega) := by congr 1
      rw [hrew]
      exact P.toGraph.symm hadj
  have hadj_next : P.toGraph.adj (t[i]'hi) (t[inext]'hinext_lt) := by
    rw [ht_get i hi, ht_get inext hinext_lt]
    by_cases hm : i + 1 = m
    · have hin : inext = 0 := by dsimp [inext]; simp [hm]
      have hlast : w.support[i + 1]'(by omega) = w.support[0]'(by omega) := by
        calc w.support[i + 1]'(by omega) = w.support[m]'(by omega) := by congr 1
          _ = w.support[0]'(by omega) := by rw [walk_support_last w, walk_support_head w]
      have hrew2 : w.support[inext + 1]'(by omega) = w.support[1]'(by omega) := by congr 1; omega
      rw [hlast, hrew2]
      exact walk_support_adj w 0 (by omega)
    · have hin : inext + 1 = (i + 1) + 1 := by dsimp [inext]; simp [hm]
      have hadj := walk_support_adj w (i + 1) (by omega)
      have hrew : w.support[inext + 1]'(by omega) = w.support[(i + 1) + 1]'(by omega) := by congr 1
      rw [hrew]
      exact hadj
  have hle_prev := hmax iprev hiprev_lt
  have hle_next := hmax inext hinext_lt
  have hpar_prev : P.par (t[i]'hi) = t[iprev]'hiprev_lt := by
    rcases hadj_prev with ⟨_, heq⟩ | ⟨hne, heq⟩
    · exact heq
    · have := P.rank_lt _ hne; rw [heq] at this; omega
  have hpar_next : P.par (t[i]'hi) = t[inext]'hinext_lt := by
    rcases hadj_next with ⟨_, heq⟩ | ⟨hne, heq⟩
    · exact heq
    · have := P.rank_lt _ hne; rw [heq] at this; omega
  exact hval_ne (hpar_prev.symm.trans hpar_next)

theorem ParentTree.isTree {V : Type} (P : ParentTree V) : IsTree P.toGraph :=
  ⟨P.isConnected, P.isAcyclic⟩

/-- A gracefully labeled rooted tree on `Fin (n + 1)` with identity vertex labeling `f = id`.
    Every non-root vertex `v ≠ root` represents the unique undirected edge `{v, par v}`. -/
structure GracefulParentTree (n : Nat) extends ParentTree (Fin (n + 1)) where
  edge_diff_bij : ∀ d : Nat, 1 ≤ d → d ≤ n →
    ∃ v : Fin (n + 1), v ≠ root ∧ natDist v.val (par v).val = d ∧
      ∀ v' : Fin (n + 1), v' ≠ root → natDist v'.val (par v').val = d → v' = v

theorem GracefulParentTree.isTree {n : Nat} (G : GracefulParentTree n) :
    IsTree G.toParentTree.toGraph :=
  G.toParentTree.isTree

/-- Every `GracefulParentTree n` is genuinely gracefully labeled by `id : Fin (n + 1) → Fin (n + 1)`. -/
theorem GracefulParentTree.isGraceful_id {n : Nat} (G : GracefulParentTree n) :
    IsGraceful n G.toParentTree.toGraph id := by
  refine ⟨⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, ?_⟩
  intro d hd1 hdn
  obtain ⟨v, hv_ne, hv_dist, hv_uniq⟩ := G.edge_diff_bij d hd1 hdn
  have hne_par : v ≠ G.par v := by
    intro h
    have := G.rank_lt v hv_ne
    rw [← h] at this
    exact Nat.lt_irrefl _ this
  by_cases hlt : v.val < (G.par v).val
  · refine ⟨v, G.par v, Or.inl ⟨hv_ne, rfl⟩, hlt, ?_, ?_⟩
    · simp only [id]; rw [← natDist_of_lt hlt]; exact hv_dist
    · intro u' v' hadj' hlt' heq'
      simp only [id] at hlt' heq'
      rcases hadj' with ⟨hu'_ne, rfl⟩ | ⟨hv'_ne, rfl⟩
      · have hd' : natDist u'.val (G.par u').val = d := by rw [natDist_of_lt hlt']; exact heq'
        have hu_eq := hv_uniq u' hu'_ne hd'
        exact ⟨hu_eq, by rw [hu_eq]⟩
      · have hd' : natDist v'.val (G.par v').val = d := by
          rw [natDist_symm, natDist_of_lt hlt']; exact heq'
        have hv_eq := hv_uniq v' hv'_ne hd'
        subst hv_eq
        omega
  · have hgt : (G.par v).val < v.val := by
      have : v.val ≠ (G.par v).val := fun h => hne_par (Fin.ext h)
      omega
    refine ⟨G.par v, v, Or.inr ⟨hv_ne, rfl⟩, hgt, ?_, ?_⟩
    · simp only [id]; rw [← natDist_of_lt hgt, natDist_symm]; exact hv_dist
    · intro u' v' hadj' hlt' heq'
      simp only [id] at hlt' heq'
      rcases hadj' with ⟨hu'_ne, rfl⟩ | ⟨hv'_ne, rfl⟩
      · have hd' : natDist u'.val (G.par u').val = d := by rw [natDist_of_lt hlt']; exact heq'
        have hu_eq := hv_uniq u' hu'_ne hd'
        subst hu_eq
        omega
      · have hd' : natDist v'.val (G.par v').val = d := by
          rw [natDist_symm, natDist_of_lt hlt']; exact heq'
        have hv_eq := hv_uniq v' hv'_ne hd'
        exact ⟨by rw [hv_eq], hv_eq⟩

theorem GracefulParentTree.hasZeroCentered_of_root_zero {n : Nat} (G : GracefulParentTree n)
    (h0 : G.root.val = 0) : HasZeroCenteredGraceful n G.toParentTree.toGraph G.root :=
  ⟨id, G.isGraceful_id, h0⟩

theorem GracefulParentTree.hasZeroCentered_of_root_n {n : Nat} (G : GracefulParentTree n)
    (hn : G.root.val = n) : HasZeroCenteredGraceful n G.toParentTree.toGraph G.root :=
  ⟨complementLabel n id, isGraceful_complement G.isGraceful_id, by
    dsimp [complementLabel]; rw [hn]; omega⟩

/-- The canonical star `K_{1, n}` rooted at `0`, with leaves `1..n` attached to `0`. -/
def GracefulParentTree.star (n : Nat) : GracefulParentTree n where
  root := ⟨0, Nat.zero_lt_succ n⟩
  par _ := ⟨0, Nat.zero_lt_succ n⟩
  par_root := rfl
  rank v := if v.val = 0 then 0 else 1
  rank_lt v hne := by
    have hv : v.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [hv]
  edge_diff_bij d hd1 hdn := by
    refine ⟨⟨d, by omega⟩, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · unfold natDist; simp; omega
    · intro v' hv' hdist
      apply Fin.ext
      have hv0 : v'.val ≠ 0 := fun h => hv' (Fin.ext h)
      unfold natDist at hdist
      dsimp at hdist ⊢
      split at hdist <;> omega

/-! ## 6. Canonical Diameter-6 Tree Representation (`RootedH3Tree` and `Diam6Tree`) -/

/-- A height-3 branch `A_i = (a_i; p_i, S_i)` rooted at `a_i ∈ L_1`:
    `p` leaf children at `L_2` and nonempty list `stars` of positive `L_3`-leaf counts. -/
structure BranchA where
  p : Nat
  stars : List Nat
  stars_ne : stars ≠ []
  stars_pos : ∀ s ∈ stars, s ≥ 1

def BranchA.numL2 (b : BranchA) : Nat := b.p + b.stars.length

def BranchA.numL3 (b : BranchA) : Nat := b.stars.sum

def BranchA.numEdges (b : BranchA) : Nat := 1 + b.numL2 + b.numL3

/-- Canonical rooted height-<=3 tree `T = (c; A_1,...,A_m; B_1,...,B_k; l_1,...,l_r)`
    matching `proofs/main_proof.md` §1.1. -/
structure RootedH3Tree where
  branchesA : List BranchA
  starsB : List Nat
  starsB_pos : ∀ t ∈ starsB, t ≥ 1
  centerLeaves : Nat

def RootedH3Tree.numEdges (T : RootedH3Tree) : Nat :=
  T.centerLeaves +
  (T.starsB.map (fun t => 1 + t)).sum +
  (T.branchesA.map BranchA.numEdges).sum

/-- A diameter-6 tree is a `RootedH3Tree` with at least two height-3 branches (`m ≥ 2`). -/
structure Diam6Tree extends RootedH3Tree where
  m_ge_two : branchesA.length ≥ 2

/-- Concrete canonical vertex type for `T : RootedH3Tree`. -/
inductive H3Vertex (T : RootedH3Tree) : Type where
  | center : H3Vertex T
  | l1Leaf (idx : Fin T.centerLeaves) : H3Vertex T
  | bRoot (j : Fin T.starsB.length) : H3Vertex T
  | bLeaf (j : Fin T.starsB.length) (k : Fin (T.starsB[j])) : H3Vertex T
  | aRoot (i : Fin T.branchesA.length) : H3Vertex T
  | aL2Leaf (i : Fin T.branchesA.length) (k : Fin (T.branchesA[i]).p) : H3Vertex T
  | aL2Star (i : Fin T.branchesA.length) (j : Fin (T.branchesA[i]).stars.length) : H3Vertex T
  | aL3Leaf (i : Fin T.branchesA.length) (j : Fin (T.branchesA[i]).stars.length)
      (k : Fin ((T.branchesA[i]).stars[j])) : H3Vertex T
deriving DecidableEq

def H3Vertex.parent {T : RootedH3Tree} : H3Vertex T → H3Vertex T
  | .center => .center
  | .l1Leaf _ => .center
  | .bRoot _ => .center
  | .bLeaf j _ => .bRoot j
  | .aRoot _ => .center
  | .aL2Leaf i _ => .aRoot i
  | .aL2Star i _ => .aRoot i
  | .aL3Leaf i j _ => .aL2Star i j

def H3Vertex.depth {T : RootedH3Tree} : H3Vertex T → Nat
  | .center => 0
  | .l1Leaf _ => 1
  | .bRoot _ => 1
  | .bLeaf _ _ => 2
  | .aRoot _ => 1
  | .aL2Leaf _ _ => 2
  | .aL2Star _ _ => 2
  | .aL3Leaf _ _ _ => 3

def RootedH3Tree.toParentTree (T : RootedH3Tree) : ParentTree (H3Vertex T) where
  root := .center
  par := H3Vertex.parent
  par_root := rfl
  rank := H3Vertex.depth
  rank_lt v hne := by
    cases v with
    | center => exact absurd rfl hne
    | l1Leaf _ => simp [H3Vertex.parent, H3Vertex.depth]
    | bRoot _ => simp [H3Vertex.parent, H3Vertex.depth]
    | bLeaf _ _ => simp [H3Vertex.parent, H3Vertex.depth]
    | aRoot _ => simp [H3Vertex.parent, H3Vertex.depth]
    | aL2Leaf _ _ => simp [H3Vertex.parent, H3Vertex.depth]
    | aL2Star _ _ => simp [H3Vertex.parent, H3Vertex.depth]
    | aL3Leaf _ _ _ => simp [H3Vertex.parent, H3Vertex.depth]

/-- The canonical undirected simple graph of `T : RootedH3Tree`. -/
def RootedH3Tree.toGraph (T : RootedH3Tree) : SimpleGraph (H3Vertex T) :=
  T.toParentTree.toGraph

theorem RootedH3Tree.isTree (T : RootedH3Tree) : IsTree T.toGraph :=
  T.toParentTree.isTree

/-- Every `Diam6Tree` has exact graph diameter 6. -/
theorem Diam6Tree.hasDiameter6 (T : Diam6Tree) : HasDiameter6 T.toRootedH3Tree.toGraph := by
  have hm : T.toRootedH3Tree.branchesA.length ≥ 2 := T.m_ge_two
  unfold HasDiameter6 HasDiameter RootedH3Tree.toGraph
  constructor
  · intro u v
    obtain ⟨wu, hwu⟩ := T.toRootedH3Tree.toParentTree.exists_walkToRoot u
    obtain ⟨wv, hwv⟩ := T.toRootedH3Tree.toParentTree.exists_walkToRoot v
    refine ⟨wu.append wv.reverse, ?_⟩
    rw [Walk.length_append, Walk.length_reverse]
    have hdu : H3Vertex.depth u ≤ 3 := by cases u <;> simp [H3Vertex.depth]
    have hdv : H3Vertex.depth v ≤ 3 := by cases v <;> simp [H3Vertex.depth]
    have hu3 : wu.length ≤ 3 := Nat.le_trans hwu hdu
    have hv3 : wv.length ≤ 3 := Nat.le_trans hwv hdv
    exact Nat.add_le_add hu3 hv3
  · let i0 : Fin T.toRootedH3Tree.branchesA.length := ⟨0, by omega⟩
    let i1 : Fin T.toRootedH3Tree.branchesA.length := ⟨1, by omega⟩
    have hs0_pos : 0 < (T.toRootedH3Tree.branchesA[i0]).stars.length :=
      list_length_pos_of_ne_nil (T.toRootedH3Tree.branchesA[i0]).stars_ne
    have hs1_pos : 0 < (T.toRootedH3Tree.branchesA[i1]).stars.length :=
      list_length_pos_of_ne_nil (T.toRootedH3Tree.branchesA[i1]).stars_ne
    let j0 : Fin (T.toRootedH3Tree.branchesA[i0]).stars.length := ⟨0, hs0_pos⟩
    let j1 : Fin (T.toRootedH3Tree.branchesA[i1]).stars.length := ⟨0, hs1_pos⟩
    have hk0_pos : 0 < (T.toRootedH3Tree.branchesA[i0]).stars[j0] :=
      (T.toRootedH3Tree.branchesA[i0]).stars_pos _ (List.getElem_mem _)
    have hk1_pos : 0 < (T.toRootedH3Tree.branchesA[i1]).stars[j1] :=
      (T.toRootedH3Tree.branchesA[i1]).stars_pos _ (List.getElem_mem _)
    let u0 : H3Vertex T.toRootedH3Tree := .aL3Leaf i0 j0 ⟨0, hk0_pos⟩
    let u1 : H3Vertex T.toRootedH3Tree := .aL3Leaf i1 j1 ⟨0, hk1_pos⟩
    refine ⟨u0, u1, ?_, ?_⟩
    · let w0 : H3Vertex T.toRootedH3Tree := .aL2Star i0 j0
      let a0 : H3Vertex T.toRootedH3Tree := .aRoot i0
      let a1 : H3Vertex T.toRootedH3Tree := .aRoot i1
      let w1 : H3Vertex T.toRootedH3Tree := .aL2Star i1 j1
      have e1 : T.toRootedH3Tree.toParentTree.toGraph.adj u0 w0 :=
        Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, u0] at h; cases h), rfl⟩
      have e2 : T.toRootedH3Tree.toParentTree.toGraph.adj w0 a0 :=
        Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, w0] at h; cases h), rfl⟩
      have e3 : T.toRootedH3Tree.toParentTree.toGraph.adj a0 .center :=
        Or.inl ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, a0] at h; cases h), rfl⟩
      have e4 : T.toRootedH3Tree.toParentTree.toGraph.adj .center a1 :=
        Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, a1] at h; cases h), rfl⟩
      have e5 : T.toRootedH3Tree.toParentTree.toGraph.adj a1 w1 :=
        Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, w1] at h; cases h), rfl⟩
      have e6 : T.toRootedH3Tree.toParentTree.toGraph.adj w1 u1 :=
        Or.inr ⟨(by intro h; dsimp [RootedH3Tree.toParentTree, u1] at h; cases h), rfl⟩
      exact ⟨Walk.cons e1 (Walk.cons e2 (Walk.cons e3
        (Walk.cons e4 (Walk.cons e5 (Walk.cons e6 Walk.nil))))), rfl⟩
    · let φ : H3Vertex T.toRootedH3Tree → Int
        | .center => 0
        | .l1Leaf _ => 0
        | .bRoot _ => 0
        | .bLeaf _ _ => 0
        | .aRoot i => if i = i0 then 1 else if i = i1 then -1 else 0
        | .aL2Leaf i _ => if i = i0 then 2 else if i = i1 then -2 else 0
        | .aL2Star i _ => if i = i0 then 2 else if i = i1 then -2 else 0
        | .aL3Leaf i _ _ => if i = i0 then 3 else if i = i1 then -3 else 0
      have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hlip : ∀ x y, T.toRootedH3Tree.toParentTree.toGraph.adj x y → φ x - φ y ≤ 1 ∧ φ y - φ x ≤ 1 := by
        have hpar : ∀ x : H3Vertex T.toRootedH3Tree, x ≠ .center →
            φ x - φ x.parent ≤ 1 ∧ φ x.parent - φ x ≤ 1 := by
          intro x hx
          cases x with
          | center => exact absurd rfl hx
          | l1Leaf _ => simp [φ, H3Vertex.parent]
          | bRoot _ => simp [φ, H3Vertex.parent]
          | bLeaf _ _ => simp [φ, H3Vertex.parent]
          | aRoot i =>
            dsimp [φ, H3Vertex.parent]
            by_cases h0 : i = i0 <;> by_cases h1 : i = i1 <;> simp [h0, h1, hi01.symm]
          | aL2Leaf i _ =>
            dsimp [φ, H3Vertex.parent]
            by_cases h0 : i = i0 <;> by_cases h1 : i = i1 <;> simp [h0, h1, hi01.symm]
          | aL2Star i _ =>
            dsimp [φ, H3Vertex.parent]
            by_cases h0 : i = i0 <;> by_cases h1 : i = i1 <;> simp [h0, h1, hi01.symm]
          | aL3Leaf i _ _ =>
            dsimp [φ, H3Vertex.parent]
            by_cases h0 : i = i0 <;> by_cases h1 : i = i1 <;> simp [h0, h1, hi01.symm]
        intro x y hadj
        rcases hadj with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact hpar x hx
        · have := hpar y hy; exact ⟨this.2, this.1⟩
      intro w
      have hb := (Walk.lipschitz_bound φ hlip w).1
      have hφ0 : φ u0 = 3 := by simp [φ, u0]
      have hφ1 : φ u1 = -3 := by simp [φ, u1, hi01.symm]
      rw [hφ0, hφ1] at hb
      have h6 : (6 : Int) ≤ (w.length : Int) := by omega
      exact Int.ofNat_le.mp h6

/-! ## 7. Exact Enumeration of `H3Vertex T` (`Equiv (H3Vertex T) (Fin (T.numEdges + 1))`) -/

/-- Explicit list of all vertices of `T : RootedH3Tree`. -/
def RootedH3Tree.allVertices (T : RootedH3Tree) : List (H3Vertex T) :=
  [.center] ++
  (List.finRange T.centerLeaves).map H3Vertex.l1Leaf ++
  ((List.finRange T.starsB.length).map fun j =>
    .bRoot j :: (List.finRange (T.starsB[j])).map (H3Vertex.bLeaf j)).flatten ++
  ((List.finRange T.branchesA.length).map fun i =>
    .aRoot i ::
    (List.finRange (T.branchesA[i]).p).map (H3Vertex.aL2Leaf i) ++
    (List.finRange (T.branchesA[i]).stars.length).map (H3Vertex.aL2Star i) ++
    ((List.finRange (T.branchesA[i]).stars.length).map fun j =>
      (List.finRange ((T.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).flatten

private theorem sum_map_finRange {α : Type} (l : List α) (f : α → Nat) :
    ((List.finRange l.length).map (fun i => f l[i])).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
      Function.comp_def, List.sum_cons]
    congr 1

theorem RootedH3Tree.allVertices_length (T : RootedH3Tree) :
    T.allVertices.length = T.numEdges + 1 := by
  unfold allVertices numEdges
  simp only [List.length_append, List.length_map, List.length_finRange,
    List.length_flatten, List.map_map, Function.comp_def, List.length_cons, List.length_nil]
  have hB : ((List.finRange T.starsB.length).map (fun j => T.starsB[j] + 1)).sum =
      (T.starsB.map (fun t => 1 + t)).sum := by
    have := sum_map_finRange T.starsB (fun t => 1 + t)
    rw [← this]
    congr 1
    apply List.map_congr_left
    intro j _
    omega
  have hA : ((List.finRange T.branchesA.length).map (fun (i : Fin T.branchesA.length) =>
      (T.branchesA[i]).p + 1 + (T.branchesA[i]).stars.length +
      ((List.finRange (T.branchesA[i]).stars.length).map
        (fun (j : Fin (T.branchesA[i]).stars.length) => (T.branchesA[i]).stars[j])).sum)).sum =
      (T.branchesA.map BranchA.numEdges).sum := by
    have := sum_map_finRange T.branchesA BranchA.numEdges
    rw [← this]
    congr 1
    apply List.map_congr_left
    intro i _
    have hstars := sum_map_finRange (T.branchesA[i]).stars id
    simp only [List.map_id, id_eq, Fin.getElem_fin] at hstars
    dsimp [BranchA.numEdges, BranchA.numL2, BranchA.numL3]
    rw [hstars]
    omega
  rw [hB, hA]
  omega

theorem RootedH3Tree.mem_allVertices (T : RootedH3Tree) (v : H3Vertex T) :
    v ∈ T.allVertices := by
  unfold allVertices
  cases v with
  | center => simp
  | l1Leaf idx =>
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    left; left; right; exact ⟨idx, rfl⟩
  | bRoot j =>
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    left; right; exact ⟨_, ⟨j, rfl⟩, List.mem_cons_self⟩
  | bLeaf j k =>
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    left; right
    refine ⟨_, ⟨j, rfl⟩, List.mem_cons_of_mem _ ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨k, rfl⟩
  | aRoot i =>
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    right
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    simp
  | aL2Leaf i k =>
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    right
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    left; left; right; exact ⟨k, rfl⟩
  | aL2Star i j =>
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    right
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    left; right; exact ⟨j, rfl⟩
  | aL3Leaf i j k =>
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    right
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    right
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨k, rfl⟩

/-- `Nodup` of `flatten (l.map f)` when each `f x` is `Nodup` and distinct `x ≠ y` have disjoint images. -/
private theorem nodup_flatten_map {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (l.map f).flatten.Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.flatten_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)), ?_⟩
    intro z hza w hwr hzw
    subst hzw
    rw [List.mem_flatten] at hwr
    obtain ⟨ys, hys, hzys⟩ := hwr
    rw [List.mem_map] at hys
    obtain ⟨b, hb, rfl⟩ := hys
    have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hab z hza hzys

private def H3Vertex.isABranch {T : RootedH3Tree} : H3Vertex T → Bool
  | .aRoot _ => true
  | .aL2Leaf _ _ => true
  | .aL2Star _ _ => true
  | .aL3Leaf _ _ _ => true
  | _ => false

private def H3Vertex.aBranchIdx {T : RootedH3Tree} : H3Vertex T → Option (Fin T.branchesA.length)
  | .aRoot i => some i
  | .aL2Leaf i _ => some i
  | .aL2Star i _ => some i
  | .aL3Leaf i _ _ => some i
  | _ => none

theorem RootedH3Tree.allVertices_nodup (T : RootedH3Tree) : T.allVertices.Nodup := by
  unfold allVertices
  have h1 : ([H3Vertex.center] ++ (List.finRange T.centerLeaves).map H3Vertex.l1Leaf).Nodup := by
    rw [List.nodup_append]
    refine ⟨by simp, list_nodup_map_of_inj (fun _ _ h => by cases h; rfl) (List.nodup_finRange _), ?_⟩
    intro a ha b hb hab
    simp at ha hb
    rcases hb with ⟨_, rfl⟩
    cases ha; cases hab
  have hB : (((List.finRange T.starsB.length).map fun j =>
      .bRoot j :: (List.finRange (T.starsB[j])).map (H3Vertex.bLeaf j)).flatten).Nodup := by
    apply nodup_flatten_map (List.nodup_finRange _)
    · intro j _
      rw [List.nodup_cons]
      refine ⟨?_, list_nodup_map_of_inj (fun _ _ h => by cases h; rfl) (List.nodup_finRange _)⟩
      simp
    · intro j₁ _ j₂ _ hne z hz1 hz2
      simp at hz1 hz2
      rcases hz1 with rfl | ⟨_, rfl⟩ <;> rcases hz2 with h | ⟨_, h⟩
      · cases h; exact hne rfl
      · cases h
      · cases h
      · cases h; exact hne rfl
  have hA : (((List.finRange T.branchesA.length).map fun i =>
      .aRoot i ::
      (List.finRange (T.branchesA[i]).p).map (H3Vertex.aL2Leaf i) ++
      (List.finRange (T.branchesA[i]).stars.length).map (H3Vertex.aL2Star i) ++
      ((List.finRange (T.branchesA[i]).stars.length).map fun j =>
        (List.finRange ((T.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).flatten).Nodup := by
    apply nodup_flatten_map (List.nodup_finRange _)
    · intro i _
      have ha1 : (H3Vertex.aRoot i :: (List.finRange (T.branchesA[i]).p).map (H3Vertex.aL2Leaf i)).Nodup := by
        rw [List.nodup_cons]
        exact ⟨by simp, list_nodup_map_of_inj (fun _ _ h => by cases h; rfl) (List.nodup_finRange _)⟩
      have ha2 : ((List.finRange (T.branchesA[i]).stars.length).map (H3Vertex.aL2Star i)).Nodup :=
        list_nodup_map_of_inj (fun _ _ h => by cases h; rfl) (List.nodup_finRange _)
      have ha3 : (((List.finRange (T.branchesA[i]).stars.length).map fun j =>
          (List.finRange ((T.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten).Nodup := by
        apply nodup_flatten_map (List.nodup_finRange _)
        · intro j _
          exact list_nodup_map_of_inj (fun _ _ h => by cases h; rfl) (List.nodup_finRange _)
        · intro j₁ _ j₂ _ hne z hz1 hz2
          simp at hz1 hz2
          rcases hz1 with ⟨_, rfl⟩; rcases hz2 with ⟨_, h⟩
          cases h; exact hne rfl
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨ha1, ha2, ?_⟩, ha3, ?_⟩
      · intro a ha b hb hab
        simp at ha hb
        rcases hb with ⟨_, rfl⟩
        rcases ha with rfl | ⟨_, rfl⟩ <;> cases hab
      · intro a ha b hb hab
        simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ha
        simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hb
        rcases hb with ⟨_, ⟨_, rfl⟩, hb'⟩
        simp at hb'
        rcases hb' with ⟨_, rfl⟩
        rcases ha with (rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> cases hab
    · intro i₁ _ i₂ _ hne z hz1 hz2
      have hidx : ∀ (i : Fin T.branchesA.length) (v : H3Vertex T),
          v ∈ (.aRoot i :: (List.finRange (T.branchesA[i]).p).map (H3Vertex.aL2Leaf i) ++
               (List.finRange (T.branchesA[i]).stars.length).map (H3Vertex.aL2Star i) ++
               ((List.finRange (T.branchesA[i]).stars.length).map fun j =>
                 (List.finRange ((T.branchesA[i]).stars[j])).map (H3Vertex.aL3Leaf i j)).flatten) →
          v.aBranchIdx = some i := by
        intro i v hv
        simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map,
          List.mem_finRange, true_and] at hv
        rcases hv with ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, ⟨_, rfl⟩, hv'⟩
        · rfl
        · rfl
        · rfl
        · simp at hv'; rcases hv' with ⟨_, rfl⟩; rfl
      have e1 := hidx i₁ z hz1
      have e2 := hidx i₂ z hz2
      have : some i₁ = some i₂ := e1.symm.trans e2
      exact hne (Option.some.inj this)
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, hB, ?_⟩, hA, ?_⟩
  · intro a ha b hb hab
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at ha
    simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hb
    rcases hb with ⟨_, ⟨j, rfl⟩, hb'⟩
    simp at hb'
    rcases hb' with rfl | ⟨_, rfl⟩ <;> rcases ha with rfl | ⟨_, rfl⟩ <;> cases hab
  · intro a ha b hb hab
    have ha_f : a.isABranch = false := by
      simp only [List.mem_append, List.mem_singleton, List.mem_flatten, List.mem_map,
        List.mem_finRange, true_and] at ha
      rcases ha with (rfl | ⟨_, rfl⟩) | ⟨_, ⟨_, rfl⟩, ha'⟩
      · rfl
      · rfl
      · simp at ha'; rcases ha' with rfl | ⟨_, rfl⟩ <;> rfl
    have hb_t : b.isABranch = true := by
      simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hb
      rcases hb with ⟨_, ⟨_, rfl⟩, hb'⟩
      simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map,
        List.mem_finRange, true_and] at hb'
      rcases hb' with ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, ⟨_, rfl⟩, hb''⟩
      · rfl
      · rfl
      · rfl
      · simp at hb''; rcases hb'' with ⟨_, rfl⟩; rfl
    rw [hab] at ha_f
    rw [ha_f] at hb_t
    cases hb_t

/-- Canonical bijection `Equiv (H3Vertex T) (Fin (T.numEdges + 1))`. -/
noncomputable def RootedH3Tree.vertexEquiv (T : RootedH3Tree) :
    Equiv (H3Vertex T) (Fin (T.numEdges + 1)) :=
  let L := T.allVertices
  let hlen : L.length = T.numEdges + 1 := T.allVertices_length
  let hnodup : L.Nodup := T.allVertices_nodup
  let inv : Fin (T.numEdges + 1) → H3Vertex T := fun i => L[i.val]'(by omega)
  have hinv_inj : Function.Injective inv := by
    intro i j hij
    exact Fin.ext (list_nodup_getElem_inj hnodup (by omega) (by omega) hij)
  have hinv_surj : Function.Surjective inv := by
    intro v
    have hmem : v ∈ L := T.mem_allVertices v
    obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, by omega⟩, heq⟩
  { toFun := fun v => Classical.choose (hinv_surj v)
    invFun := inv
    left_inv := fun v => Classical.choose_spec (hinv_surj v)
    right_inv := fun i => hinv_inj (Classical.choose_spec (hinv_surj (inv i))) }

/-! ## 8. The Sibling-Injectivity Bridge Theorem (`GracefulParentTree` → `RootedH3Tree`) -/

/-- **Sibling-Injectivity Lemma**: To prove a parent-preserving map `φ : H3Vertex T → Fin (n + 1)`
    into a `GracefulParentTree n` is globally injective, it suffices to check:
    (1) `φ .center = G.root` and `∀ v ≠ .center, φ v ≠ G.root`,
    (2) `∀ v ≠ .center, G.par (φ v) = φ (v.parent)`,
    (3) sibling injectivity: distinct children of the same parent in `T` have distinct images. -/
theorem H3Vertex.injective_of_sibling_injective {T : RootedH3Tree} {n : Nat}
    (G : GracefulParentTree n) (φ : H3Vertex T → Fin (n + 1))
    (hroot : φ .center = G.root)
    (hneroot : ∀ v : H3Vertex T, v ≠ .center → φ v ≠ G.root)
    (hpar : ∀ v : H3Vertex T, v ≠ .center → G.par (φ v) = φ v.parent)
    (hsib : ∀ u v : H3Vertex T, u ≠ .center → v ≠ .center →
      u.parent = v.parent → φ u = φ v → u = v) :
    Function.Injective φ := by
  suffices ∀ (k : Nat) (u v : H3Vertex T), u.depth + v.depth ≤ k → φ u = φ v → u = v by
    intro u v h; exact this (u.depth + v.depth) u v (Nat.le_refl _) h
  intro k
  induction k with
  | zero =>
    intro u v hd _
    cases u <;> cases v <;> simp [H3Vertex.depth] at hd ⊢
  | succ k ih =>
    intro u v hd hφ
    by_cases hu : u = .center
    · by_cases hv : v = .center
      · exact hu.trans hv.symm
      · exfalso; rw [hu, hroot] at hφ; exact hneroot v hv hφ.symm
    · by_cases hv : v = .center
      · exfalso; rw [hv, hroot] at hφ; exact hneroot u hu hφ
      · have hp_eq : φ u.parent = φ v.parent := by
          rw [← hpar u hu, ← hpar v hv, hφ]
        have hdu : u.parent.depth < u.depth := T.toParentTree.rank_lt u hu
        have hdv : v.parent.depth < v.depth := T.toParentTree.rank_lt v hv
        have hparent_eq : u.parent = v.parent := ih u.parent v.parent (by omega) hp_eq
        exact hsib u v hu hv hparent_eq hφ

/-- **Master Bridge Theorem**: Any `GracefulParentTree T.numEdges` equipped with a root-preserving,
    parent-preserving, sibling-injective map `φ : H3Vertex T → Fin (T.numEdges + 1)` gives a
    graph isomorphism `T.toGraph ≃ G.toGraph`. -/
theorem RootedH3Tree.iso_of_parentTree (T : RootedH3Tree)
    (G : GracefulParentTree T.numEdges) (φ : H3Vertex T → Fin (T.numEdges + 1))
    (hroot : φ .center = G.root)
    (hneroot : ∀ v : H3Vertex T, v ≠ .center → φ v ≠ G.root)
    (hpar : ∀ v : H3Vertex T, v ≠ .center → G.par (φ v) = φ v.parent)
    (hsib : ∀ u v : H3Vertex T, u ≠ .center → v ≠ .center →
      u.parent = v.parent → φ u = φ v → u = v) :
    Nonempty { iso : GraphIso T.toGraph G.toParentTree.toGraph // iso.equiv.toFun .center = G.root } := by
  have hinj : Function.Injective φ :=
    H3Vertex.injective_of_sibling_injective G φ hroot hneroot hpar hsib
  have hbij : Bijective φ := bijective_of_injective_equiv T.vertexEquiv hinj
  let eqv : Equiv (H3Vertex T) (Fin (T.numEdges + 1)) :=
    { toFun := φ
      invFun := fun y => Classical.choose (hbij.2 y)
      left_inv := fun x => hbij.1 (Classical.choose_spec (hbij.2 (φ x)))
      right_inv := fun y => Classical.choose_spec (hbij.2 y) }
  refine ⟨⟨{ equiv := eqv, map_adj := ?_ }, hroot⟩⟩
  intro u v
  constructor
  · intro hadj
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inl ⟨hneroot u hu, hpar u hu⟩
    · exact Or.inr ⟨hneroot v hv, hpar v hv⟩
  · intro hadj
    dsimp [eqv] at hadj
    rcases hadj with ⟨hu, hpeq⟩ | ⟨hv, hpeq⟩
    · have hu' : u ≠ .center := fun h => hu (by rw [h, hroot])
      have hpeq' : φ u.parent = φ v := (hpar u hu').symm.trans hpeq
      exact Or.inl ⟨hu', hinj hpeq'⟩
    · have hv' : v ≠ .center := fun h => hv (by rw [h, hroot])
      have hpeq' : φ v.parent = φ u := (hpar v hv').symm.trans hpeq
      exact Or.inr ⟨hv', hinj hpeq'⟩

theorem RootedH3Tree.zeroCentered_of_parentTree (T : RootedH3Tree)
    (G : GracefulParentTree T.numEdges) (φ : H3Vertex T → Fin (T.numEdges + 1))
    (hroot_val : G.root.val = 0 ∨ G.root.val = T.numEdges)
    (hroot : φ .center = G.root)
    (hneroot : ∀ v : H3Vertex T, v ≠ .center → φ v ≠ G.root)
    (hpar : ∀ v : H3Vertex T, v ≠ .center → G.par (φ v) = φ v.parent)
    (hsib : ∀ u v : H3Vertex T, u ≠ .center → v ≠ .center →
      u.parent = v.parent → φ u = φ v → u = v) :
    HasZeroCenteredGraceful T.numEdges T.toGraph .center := by
  obtain ⟨⟨iso, hc⟩⟩ := T.iso_of_parentTree G φ hroot hneroot hpar hsib
  rcases hroot_val with h0 | hn
  · exact iso.preserves_zeroCentered hc (G.hasZeroCentered_of_root_zero h0)
  · exact iso.preserves_zeroCentered hc (G.hasZeroCentered_of_root_n hn)

end GracefulDiam6
