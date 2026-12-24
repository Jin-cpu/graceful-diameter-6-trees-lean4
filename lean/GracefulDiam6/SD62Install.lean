import GracefulDiam6.SD62Strip
import GracefulDiam6.SD62Transfer

/-! Install a partial set of leaf charges on actual vertices, in any
order, before the rest of the grid walk. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover Slide

variable {T : RootedH3Tree} {p : Block} {vs : List (V T)} {x : V T}
variable {a b : Nat} {ps qs us ws : List Nat}

/-- Reorder vertices independently of the labeling that witnesses the
specified sequence of parent labels. -/
private theorem changeOrder {α : Type} (t : List α) (m : ps.Perm qs) :
    ∃ u : List α, u.Perm t ∧ ∀ f : α → Nat, t.map f = ps → u.map f = qs := by
  induction m generalizing t with
  | nil => exact ⟨t,.refl _,fun _ h => h⟩
  | cons _ _ ih =>
    cases t with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons a t =>
      obtain ⟨u,p,g⟩ := ih t
      refine ⟨a::u,p.cons _,?_⟩
      intro f h
      simp only [map_cons,cons.injEq] at h ⊢
      exact ⟨h.1,g f h.2⟩
  | swap =>
    match t with
    | a::b::t =>
      refine ⟨b::a::t,.swap ..,?_⟩
      intro f h
      simp only [map_cons,cons.injEq] at h ⊢
      exact ⟨h.2.1,h.1,h.2.2⟩
    | [] => exact ⟨[],.nil,by simp⟩
    | [a] => exact ⟨[a],.refl _,by simp⟩
  | trans _ _ ih ig =>
    obtain ⟨u,p,g⟩ := ih t
    obtain ⟨v,q,h⟩ := ig u
    exact ⟨v,q.trans p,fun f e => h f (g f e)⟩

theorem Built.shuffle (h : Built x a vs p) (perm : p.due.Perm ps) :
    Built x a vs {p with due := ps} := by
  obtain ⟨s,t,m,len,g,w⟩ := h
  obtain ⟨u,r,q⟩ := changeOrder t perm
  refine ⟨s,u,(r.append_left _).trans m,len,fun v b => g v (r.subset b),?_⟩
  exact fun f eq ok => ⟨(w f eq ok).1,q _ (w f eq ok).2⟩

/-- The list records each new parent and child label. -/
def install (p : Block) (es : List Edge) (ps : List Nat) : Block :=
  ⟨p.size+es.length,fun i j => p.edge i j ∨ (i,j) ∈ es,ps⟩

private theorem attachPaid {s : List (V T × Nat)}
    {u : List (V T)} {es : List Edge} {f : V T → Nat}
    (agree : Agrees f (s ++ u.zip (es.map Prod.snd)))
    (matchParents : u.map (fun z => f z.parent) = es.map Prod.fst) :
    ∀ i j, (i,j) ∈ es → At f i j := by
  induction es generalizing s u with
  | nil => simp
  | cons e es ih =>
    cases u with
    | nil => simp at matchParents
    | cons z u =>
      simp only [map_cons,cons.injEq] at matchParents
      rw [map_cons,zip_cons_cons] at agree
      intro i j m
      rcases mem_cons.mp m with rfl|w
      · exact ⟨z,agree (z,j) (mem_append_right _ mem_cons_self),matchParents.1⟩
      · exact ih (s := s ++ [(z,e.2)]) (by simpa only [append_assoc,singleton_append] using agree)
          matchParents.2 i j w

theorem Built.install (h : Built (.center : V T) 0 T.nonRootVertices p)
    {es : List Edge} (room : p.size + es.length ≤ T.numEdges)
    (order : p.due.Perm (es.map Prod.fst ++ ps)) :
    Built (.center : V T) 0 T.nonRootVertices (Flex.install p es ps) := by
  obtain ⟨s,t,m,len,g,w⟩ := h.shuffle order
  change s.length = p.size at len
  have l : es.length ≤ t.length := by
    have eq := m.length_eq
    rw [length_append,length_map,len,T.nonRootVertices_length] at eq
    omega
  let u := t.take es.length
  let v := t.drop es.length
  have cat : u ++ v = t := take_append_drop _ _
  have lu : u.length = es.length := by rw [show u = t.take es.length from rfl,length_take]; omega
  let labels := u.zip (es.map Prod.snd)
  have keys : labels.map Prod.fst = u := map_fst_zip (by simp [lu])
  rw [← cat] at m g w
  refine ⟨s++labels,v,?_,?_,?_,?_⟩
  · rwa [map_append,keys,append_assoc]
  · have eq := congrArg length keys
    rw [length_map,lu] at eq
    simp only [Flex.install,length_append,len,eq]
  · intro i hi
    rcases mem_cons.mp (g i (mem_append_right _ hi)) with e|e
    · exact mem_cons.mpr (.inl e)
    · rw [map_append]
      exact mem_cons_of_mem _ (mem_append_left _ e)
  · intro f hf ok
    obtain ⟨atEdge,owed⟩ := w f hf (fun z e => ok z (mem_append_left _ e))
    change ((u++v).map _) = es.map Prod.fst ++ ps at owed
    rw [map_append] at owed
    have split := append_inj owed (by rw [length_map,length_map,lu])
    exact ⟨fun i j e => Or.elim e (atEdge i j) (attachPaid ok split.1 i j),split.2⟩

end GracefulDiam6.SD62.Flex
