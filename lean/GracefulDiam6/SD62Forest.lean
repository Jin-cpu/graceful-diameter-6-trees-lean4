import GracefulDiam6.SD62Layout

/-! Reorder actual branches and slots by multiplicity and attach partial
labelings. Empty rows, zero slots, and fixed third-level leaves are distinct. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover

variable {T : RootedH3Tree} {a b c k m n : Nat} {p q : Block}
variable {xs ys : List Nat} {rs ss : Rows} {x : V T} {vs : List (V T)}

theorem Built.weaken (h : Built x a vs p) (l : p.size = q.size)
    (edges : ∀ i j, q.edge i j → p.edge i j) (d : p.due = q.due) : Built x a vs q := by
  obtain ⟨s,t,u,w,e,f⟩ := h
  refine ⟨s,t,u,w.trans l,e,?_⟩
  intro g a b
  obtain ⟨h₁,h₂⟩ := f g a b
  exact ⟨fun i j hj => h₁ i j (edges i j hj),h₂.trans d⟩

def Slots (a : Nat) (xs : List Nat) (p : Block) : Prop :=
  ∀ ⦃T : RootedH3Tree⦄ (x : V T) (vs : List (V T)),
    (∀ v ∈ vs, v.parent = x) → vs.map quota = xs →
    Built x a (vs ++ vs.flatMap third) p

theorem Slots.weaken (h : Slots a xs p) (l : p.size = q.size)
    (edges : ∀ i j, q.edge i j → p.edge i j) (d : p.due = q.due) : Slots a xs q :=
  fun ⦃_⦄ x us pa m => (h x us pa m).weaken l edges d

theorem Slots.perm (h : Slots a xs p) (m : xs.Perm ys) : Slots a ys p := by
  intro T x us pa e
  rw [← e] at m
  obtain ⟨vs,l,t⟩ := route m
  exact (h x vs (fun v hv => pa v (l.mem_iff.mp hv)) t).perm (l.append (l.flatMap_right third))

theorem Slots.nil (a : Nat) : Slots a [] blank := by
  intro T x us _ h
  rw [map_eq_nil_iff.mp h]
  exact Built.nil _ _

theorem Slots.join (h : Slots a xs p) (g : Slots a ys q) :
    Slots a (xs ++ ys) (Flex.join p q) := by
  intro T x us pa m
  obtain ⟨v,w,rfl,r,s⟩ := map_eq_append_iff.mp m
  have u := h x v (fun t ht => pa t (mem_append_left _ ht)) r
  have t := g x w (fun t ht => pa t (mem_append_right _ ht)) s
  apply (u.append t).perm
  rw [flatMap_append,append_assoc,append_assoc]
  exact (perm_append_comm_assoc _ _ _).append_left _

private theorem third_parent (x y : V T) (h : y ∈ third x) : y.parent = x := by
  cases x <;> simp [third] at h
  obtain ⟨_,_,rfl⟩ := h
  rfl

def star (a b k : Nat) : Block := attach a b (owed b k)
def pin (a b c k : Nat) : Block := attach a b (attach b c (owed b k))

theorem Slots.star (a b k : Nat) : Slots a [k] (Flex.star a b k) := by
  intro T x us pa m
  have l := congrArg length m
  simp only [length_map,length_cons,length_nil] at l
  obtain ⟨v,t,rfl⟩ := exists_cons_of_length_pos (show 0 < us.length by omega)
  simp only [map_cons,cons.injEq,map_eq_nil_iff] at m
  rw [m.2] at pa ⊢
  simp only [flatMap_cons,flatMap_nil,append_nil,singleton_append]
  rw [← m.1]
  exact (Built.owed (third_parent v) b).attach (pa v mem_cons_self) a

theorem Slots.pin (a b c k : Nat) : Slots a [k+1] (Flex.pin a b c k) := by
  intro T x us pa m
  cases us with
  | nil => contradiction
  | cons v t =>
    simp only [map_cons,cons.injEq,map_eq_nil_iff] at m
    rw [m.2] at pa ⊢
    simp only [flatMap_cons,flatMap_nil,append_nil,singleton_append]
    have len : (third v).length = k+1 := m.1
    obtain ⟨u,y,g⟩ := exists_cons_of_length_pos (show 0 < (third v).length by omega)
    have pr := third_parent v
    rw [g] at len pr ⊢
    simp only [length_cons,Nat.add_right_cancel_iff] at len
    have h := (Built.owed (us := y) (fun z nz => pr z (mem_cons_of_mem _ nz)) b)
    rw [len] at h
    -- The preassigned leaf and the remaining leaves share a parent.
    have fix := (Built.nil u c).attach (pr u mem_cons_self) b
    have both := (fix.append h).weaken (q := Flex.attach b c (owed b k))
      rfl (fun i j e => by
        rcases e with z|z
        · exact .inl (.inl z)
        · exact False.elim z) rfl
    exact both.attach (pa v mem_cons_self) a

/-- Leave k actual second-level leaves for the payment walk. -/
theorem Slots.zeros (a k : Nat) : Slots a (replicate k 0) (owed a k) := by
  intro T x us pa m
  have l := congrArg length m
  simp only [length_map,length_replicate] at l
  have no : us.flatMap third = [] := by
    apply eq_nil_iff_forall_not_mem.mpr
    intro v h
    obtain ⟨u,hu,hv⟩ := mem_flatMap.mp h
    have zero : (third u).length = 0 := (mem_replicate.mp
      (m ▸ mem_map_of_mem (f := quota) hu)).2
    rw [eq_nil_of_length_eq_zero zero] at hv
    exact not_mem_nil hv
  rw [no,append_nil,← l]
  exact Built.owed pa a

def Forest (rs : Rows) (p : Block) : Prop :=
  ∀ ⦃T : RootedH3Tree⦄ (us : List (V T)), (∀ v ∈ us, v.parent = .center) →
    us.map values = rs → Built (.center : V T) 0 (us.flatMap row) p

theorem Forest.nil : Forest [] blank := by
  intro T us _ h
  rw [map_eq_nil_iff.mp h]
  exact Built.nil _ _

theorem Forest.perm (h : Forest rs p) (m : rs.Perm ss) : Forest ss p := by
  intro T us pa e
  rw [← e] at m
  obtain ⟨vs,l,t⟩ := route m
  exact (h vs (fun v hv => pa v (l.mem_iff.mp hv)) t).perm (l.flatMap_right row)

theorem Forest.cons (h : Slots a xs p) (g : Forest rs q) :
    Forest (xs :: rs) (join (attach 0 a p) q) := by
  intro T us pa m
  cases us with
  | nil => contradiction
  | cons u v =>
    simp only [map_cons,cons.injEq] at m
    have sub := h u (children u) (children_parent u) m.1
    have parent := sub.attach (pa u mem_cons_self) 0
    have group : (u :: (children u ++ (children u).flatMap third)).Perm (row u) := by
      simpa only [flatMap_cons,flatMap_nil,append_nil,nil_append,cons_append] using
        children_group [u]
    rw [flatMap_cons]
    exact (parent.perm group).append (g v (fun z t => pa z (mem_cons_of_mem _ t)) m.2)

theorem Forest.build (h : Forest (profile T) p) : Built (.center : V T) 0 T.nonRootVertices p := by
  have pa (u) (m : u ∈ allRoots T) : u.parent = .center := by
    rcases mem_append.mp m with z|z
    · obtain ⟨_,_,rfl⟩ := mem_map.mp z
      rfl
    exact roots_parent u z
  have s := h (allRoots T) pa (profile_eq T)
  have leaves : ((finRange T.centerLeaves).map (@H3Vertex.l1Leaf T)).flatMap row =
      (finRange T.centerLeaves).map H3Vertex.l1Leaf := by
    generalize finRange T.centerLeaves = indices
    induction indices <;> simp_all [row, active, terminal]
  have all : (allRoots T).flatMap row = T.nonRootVertices := by
    rw [allRoots,flatMap_append,leaves]
    simp only [roots,flatMap_append,flatMap_map,row,terminal,active,third,
      RootedH3Tree.nonRootVertices,RootedH3Tree.allVertices,flatMap_nil,append_nil,
      cons_append,nil_append,append_assoc]
    rfl
  rwa [all] at s

end GracefulDiam6.SD62.Flex

