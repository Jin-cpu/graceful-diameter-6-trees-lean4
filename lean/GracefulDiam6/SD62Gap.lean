import GracefulDiam6.SD62Install

/-! An open interval on an actual partial labeling. Any simultaneous
transfer covering two bands on both sides keeps the coordinates x and y.
The remaining requests may still be closed by an ordinary grid walk. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover Slide

variable {T : RootedH3Tree} {p : Block} {x y c d m : Nat}
variable {ps qs rs : List Nat}

def Gap (T : RootedH3Tree) (x y c : Nat) (ps : List Nat) : Prop :=
  ∃ p : Block, Built (.center : V T) 0 T.nonRootVertices p ∧ p.due.Perm ps ∧
    p.size+1 = x+y+2*c ∧
    (∀ j, 0 < j → j ≤ T.numEdges →
      j < c+x ∨ T.numEdges < j+y+c → Marked p j) ∧
    (∀ d, 0 < d → d ≤ T.numEdges →
      d < c ∨ T.numEdges < d+x+y+c → Weighed p d)

theorem Gap.close (h : Gap T x y c ps) (walk : Reach T.numEdges x y ps) : Zero T := by
  obtain ⟨_,g,perm,size,labels,weights⟩ := h
  exact g.close size (walk.reorder perm.symm) labels weights

theorem Gap.reorder (h : Gap T x y c ps) (perm : ps.Perm qs) : Gap T x y c qs := by
  obtain ⟨p,g,r,w⟩ := h
  exact ⟨p,g,r.trans perm,w⟩

theorem Gap.deposit (h : Gap T x y c (qs ++ ps))
    (room : x+y+2*c+2*m ≤ T.numEdges+1)
    (pay : Deposit qs (bands (c+x) (T.numEdges-y-c) m)
      (bands c (T.numEdges-x-y-c) m)) : Gap T x y (c+m) ps := by
  obtain ⟨p,g,perm,size,labels,weights⟩ := h
  obtain ⟨es,f,v,w⟩ := pay
  have l := v.length_eq
  simp only [length_map,bands,length_append,length_range] at l
  have z := g.install (es := es) (ps := ps) (by omega) (perm.trans (f.symm.append_right _))
  refine ⟨_,z,.refl _,by simp only [install]; omega,?_,?_⟩
  · intro j pos le outside
    by_cases old : j < c+x ∨ T.numEdges < j+y+c
    · obtain ⟨i,e⟩ := labels j pos le old
      exact ⟨i,.inl e⟩
    have u : j ∈ bands (c+x) (T.numEdges-y-c) m := by
      unfold bands
      rcases outside with l|r
      · exact mem_append_left _ (mem_map.mpr ⟨j-(c+x),mem_range.mpr (by omega),by omega⟩)
      · exact mem_append_right _ (mem_map.mpr
          ⟨T.numEdges-y-c-j,mem_range.mpr (by omega),by omega⟩)
    obtain ⟨⟨i,b⟩,e,rfl⟩ := mem_map.mp (v.symm.subset u)
    exact ⟨i,.inr e⟩
  · intro j pos le outside
    by_cases old : j < c ∨ T.numEdges < j+x+y+c
    · obtain ⟨i,b,e,q⟩ := weights j pos le old
      exact ⟨i,b,.inl e,q⟩
    have u : j ∈ bands c (T.numEdges-x-y-c) m := by
      unfold bands
      rcases outside with l|r
      · exact mem_append_left _ (mem_map.mpr ⟨j-c,mem_range.mpr (by omega),by omega⟩)
      · exact mem_append_right _ (mem_map.mpr
          ⟨T.numEdges-x-y-c-j,mem_range.mpr (by omega),by omega⟩)
    obtain ⟨⟨i,b⟩,e,q⟩ := mem_map.mp (w.symm.subset u)
    exact ⟨i,b,.inr e,q⟩

theorem Gap.share (h : Gap T x y c (qs ++ qs ++ replicate (2*d) x ++ ps))
    (room : x+y+2*c+2*(qs.length+d) ≤ T.numEdges+1) (pos : 0 < c)
    (bound : ∀ q ∈ qs, T.numEdges-y ≤ q+d ∧ q ≤ T.numEdges-y+d) :
    Gap T x y (c+(qs.length+d)) ps := by
  apply h.deposit room
  have pay := transfer (b := x) (l := c+x) (r := T.numEdges-y-c) bound
    (by omega) (by omega)
  apply pay.perm (.refl _) (.refl _)
  unfold atHost bands
  rw [map_append,map_map,map_map]
  apply Perm.append <;> apply Perm.of_eq <;> apply map_congr_left <;>
    intro i hi <;> rw [mem_range] at hi <;> simp only [Function.comp_apply,natDist] <;>
    split <;> omega

theorem Gap.mirror (h : Gap T x y c (qs ++ qs ++ replicate (2*d) (T.numEdges-y) ++ ps))
    (room : x+y+2*c+2*(qs.length+d) ≤ T.numEdges+1) (pos : 0 < c)
    (bound : ∀ q ∈ qs, x ≤ q+d ∧ q ≤ x+d) :
    Gap T x y (c+(qs.length+d)) ps := by
  apply h.deposit room
  have pay := transfer (b := T.numEdges-y) (l := c+x) (r := T.numEdges-y-c) bound
    (by omega) (by omega)
  apply pay.perm (.refl _) (.refl _)
  unfold atHost bands
  rw [map_append,map_map,map_map]
  apply Perm.trans _ perm_append_comm
  apply Perm.append <;> apply Perm.of_eq <;> apply map_congr_left <;>
    intro i hi <;> rw [mem_range] at hi <;> simp only [Function.comp_apply,natDist] <;>
    split <;> omega

end GracefulDiam6.SD62.Flex
