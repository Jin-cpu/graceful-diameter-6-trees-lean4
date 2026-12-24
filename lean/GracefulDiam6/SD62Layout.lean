import GracefulDiam6.Superdock62TwoLane

/-! A partial labeling may already fix edges at any of the three levels.
Each unassigned leaf carries exactly one request for its parent's label. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover

structure Block where
  size : Nat
  edge : Nat → Nat → Prop
  due : List Nat

def blank : Block := ⟨0,fun _ _ => False,[]⟩
def join (p q : Block) : Block :=
  ⟨p.size + q.size,fun a b => p.edge a b ∨ q.edge a b,p.due ++ q.due⟩
def attach (a b : Nat) (p : Block) : Block :=
  ⟨p.size+1,fun x y => (x = a ∧ y = b) ∨ p.edge x y,p.due⟩
def owed (a k : Nat) : Block := ⟨0,fun _ _ => False,replicate k a⟩

variable {T : RootedH3Tree} {x v : V T} {a b c : Nat} {us vs : List (V T)}
variable {p q : Block}

def Agrees (f : V T → Nat) (s : List (V T × Nat)) : Prop :=
  ∀ z ∈ s, f z.1 = z.2

/-- A witness uses actual vertices. The pool is consumed without identifying
equal rows or equal leaf counts. Both labels and costs are stable under any
relabeling outside the fixed vertices and the parent. -/
def Built (x : V T) (a : Nat) (pool : List (V T)) (p : Block) : Prop :=
  ∃ fixed : List (V T × Nat), ∃ left : List (V T),
    (fixed.map Prod.fst ++ left).Perm pool ∧ fixed.length = p.size ∧
    (∀ u ∈ left, u.parent ∈ x :: fixed.map Prod.fst) ∧
    ∀ f, f x = a → Agrees f fixed →
      (∀ i j, p.edge i j → At f i j) ∧ left.map (fun u => f u.parent) = p.due

theorem Built.nil (x : V T) (a : Nat) : Built x a [] blank := by
  refine ⟨[],[],.nil,rfl,by simp,?_⟩
  exact fun _ _ _ => ⟨fun _ _ h => False.elim h,rfl⟩

theorem Built.perm (h : Built x a us p) (m : us.Perm vs) : Built x a vs p := by
  obtain ⟨s,t,u,g⟩ := h
  exact ⟨s,t,u.trans m,g⟩

theorem Built.append (h : Built x a us p) (g : Built x a vs q) :
    Built x a (us ++ vs) (join p q) := by
  obtain ⟨s,t,m,l,e,w⟩ := h
  obtain ⟨u,r,n,k,j,v⟩ := g
  refine ⟨s++u,t++r,?_,?_,?_,?_⟩
  · rw [map_append,append_assoc]
    apply Perm.trans _ (m.append n)
    rw [append_assoc]
    exact (perm_append_comm_assoc _ _ _).append_left _
  · simp only [length_append,l,k,join]
  · intro i b
    rw [map_append,mem_cons,mem_append]
    rcases mem_append.mp b with c|c
    · exact (mem_cons.mp (e i c)).imp_right Or.inl
    · exact (mem_cons.mp (j i c)).imp_right Or.inr
  · intro f ha hs
    obtain ⟨f₁,f₂⟩ := w f ha (fun z nz => hs z (mem_append_left _ nz))
    obtain ⟨g₁,g₂⟩ := v f ha (fun z nz => hs z (mem_append_right _ nz))
    exact ⟨fun i b t => Or.elim t (f₁ i b) (g₁ i b),by rw [map_append,f₂,g₂]; rfl⟩

theorem Built.attach (parent : v.parent = x) (h : Built v b us p) (a : Nat) :
    Built x a (v :: us) (Flex.attach a b p) := by
  obtain ⟨s,t,m,l,e,w⟩ := h
  refine ⟨(v,b)::s,t,.cons _ m,congrArg Nat.succ l,?_,?_⟩
  · exact fun i g => mem_cons_of_mem _ (e i g)
  · intro f ha hs
    have hb : f v = b := hs (v,b) mem_cons_self
    obtain ⟨h₁,h₂⟩ := w f hb (fun z m => hs z (mem_cons_of_mem _ m))
    refine ⟨?_, h₂⟩
    rintro i j (⟨rfl,rfl⟩|o)
    · exact ⟨v,hb,by rw [parent,ha]⟩
    · exact h₁ i j o

theorem Built.owed (parent : ∀ u ∈ us, u.parent = x) (a : Nat) :
    Built x a us (Flex.owed a us.length) := by
  refine ⟨[],us,.refl _,rfl,?_,?_⟩
  · exact fun u m => mem_cons.mpr (.inl (parent u m))
  · intro f ha _
    exact ⟨fun _ _ h => False.elim h,
      map_eq_replicate_iff.mpr (fun v m => by rw [parent v m,ha])⟩

private theorem lookup {s : List (V T × Nat)} (nd : (s.map Prod.fst).Nodup) :
    ∃ f : V T → Nat, Agrees f s ∧ ∀ v ∉ s.map Prod.fst, f v = 0 := by
  induction s with
  | nil => exact ⟨fun _ => 0,by simp [Agrees],by simp⟩
  | cons z s ih =>
    rw [map_cons,nodup_cons] at nd
    obtain ⟨f,ok,no⟩ := ih nd.2
    refine ⟨fun u => if u = z.1 then z.2 else f u,?_,?_⟩
    · intro y hy
      rcases mem_cons.mp hy with rfl|m
      · simp
      · have ne : y.1 ≠ z.1 := fun e => nd.1 (e ▸ mem_map_of_mem (f := Prod.fst) m)
        simp only [ite_eq_right ne,ok y m]
    · intro v h
      simp only [map_cons,mem_cons,not_or] at h
      simp only [ite_eq_right h.1,no v h.2]

/-- Both end intervals can be covered in any order. The open middle is
filled using only the retained charges of the free leaves. -/
theorem Built.close (h : Built (.center : V T) 0 T.nonRootVertices p)
    {x y c : Nat} (size : p.size+1 = x+y+2*c)
    (walk : Reach T.numEdges x y p.due)
    (labels : ∀ j, 0 < j → j ≤ T.numEdges →
      j < c+x ∨ T.numEdges < j+y+c → ∃ i, p.edge i j)
    (weights : ∀ d, 0 < d → d ≤ T.numEdges →
      d < c ∨ T.numEdges < d+x+y+c → ∃ i j, p.edge i j ∧ natDist j i = d) : Zero T := by
  obtain ⟨s,t,m,l,e,w⟩ := h
  have len := m.length_eq
  rw [length_append,length_map,l,T.nonRootVertices_length] at len
  have nd := nodup_append.mp (m.symm.nodup T.nonRootVertices_nodup)
  have out : (.center : V T) ∉ s.map Prod.fst ++ t :=
    fun a => (T.mem_nonRootVertices_iff _).mp (m.mem_iff.mp a) rfl
  simp only [mem_append,not_or] at out
  obtain ⟨f,ok,no⟩ := lookup nd.1
  have hc := no _ out.1
  have external (u) (z : u ∈ t) : u.parent ∉ t := by
    rcases mem_cons.mp (e u z) with eq|inside
    · rw [eq]; exact out.2
    · exact fun g => nd.2.2 _ inside _ g rfl
  rw [← (w f hc ok).2] at walk
  obtain ⟨g,same,fill⟩ := Reach.fill nd.2.1 external walk
    (a := c+x) (c := c) rfl (by omega)
  have center : g .center = 0 := (same _ out.2).trans hc
  have atEdge := (w g center (fun z h =>
    (same _ (fun b => nd.2.2 _ (mem_map_of_mem (f := Prod.fst) h) _ b rfl)).trans (ok z h))).1
  apply close_grid center _ _ fill
  · intro j b r
    by_cases zero : j = 0
    · exact ⟨.center,center.trans zero.symm⟩
    obtain ⟨i,s⟩ := labels j (by omega) b (by omega)
    exact (at_hits (atEdge i j s)).1
  · intro d b r
    by_cases zero : d = 0
    · exact ⟨.center,by simp [weight,H3Vertex.parent,zero,natDist]⟩
    obtain ⟨i,j,s,rfl⟩ := weights d (by omega) b (by omega)
    exact (at_hits (atEdge i j s)).2

end GracefulDiam6.SD62.Flex

