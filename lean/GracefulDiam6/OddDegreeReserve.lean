import GracefulDiam6.OddDegreeEnds

/-! Preserve one row containing an even star if there is one. The only
obstruction to peeling four from the unreserved rows is XXYYZ. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
open Color

variable {rs ss es os : Rows} {x y : List Nat} {i j : Bool}

theorem reserve_one (len : 0 < rs.length) :
    ∃ x t, (x::t).Perm rs ∧ (e x = 0 → Dry rs) := by
  by_cases h : Dry rs
  · obtain ⟨a,b,rfl⟩ := exists_cons_of_length_pos len
    exact ⟨a,b,.refl _,fun _ => h⟩
  have wet : ∃ x ∈ rs, e x ≠ 0 := by
    apply Classical.byContradiction
    intro g
    exact h (fun a m => Classical.byContradiction (fun f => g ⟨a,m,f⟩))
  obtain ⟨a,m,n⟩ := wet
  exact ⟨a,rs.erase a,(perm_cons_erase m).symm,fun z => (n z).elim⟩

theorem color_dry (g : EvenRow x) (z : e x = 0) : color x = X := by
  have s := counts x
  have a := g.2.2
  simp [color,z,show o x%2 ≠ 1 by omega]

def KeptFour (rs : Rows) :=
  ∃ s t, s.length = 4 ∧ (s ++ t).Perm rs ∧ Peel s ∧ (Dry t → Dry rs)

theorem KeptFour.perm (h : KeptFour rs) (p : rs.Perm ss) : KeptFour ss := by
  obtain ⟨s,t,l,q,g,d⟩ := h
  exact ⟨s,t,l,q.trans p,g,fun ht => (d ht).perm p.symm⟩

theorem kept_exception {u a x b y z : List Nat} (g : ∀ r ∈ [u,a,x,b,y,z], EvenRow r)
    (ca : color a = X) (cx : color x = X) (cb : color b = Y) (cy : color y = Y)
    (cz : color z = Z) (wet : e u ≠ 0) : KeptFour [u,a,x,b,y,z] := by
  simp at g
  obtain ⟨pu,pa,px,pb,py,pz⟩ := g
  cases hu : color u with
  | X => exact (wet (x_info pu hu).2.2).elim
  | Y =>
    refine ⟨[u,a,b,y],[x,z],rfl,?_,?_,?_⟩
    · apply perm_iff_count.mpr
      intro t
      simp only [cons_append,nil_append,count_cons,count_nil]
      omega
    · exact peel_triangle (y_duo pu hu) (x_duo pa ca) (y_duo pb cb) (y_duo py cy)
    · intro h
      have f := color_dry pz (h z (by simp))
      rw [cz] at f
      contradiction
  | Z =>
    refine ⟨[u,a,z,x],[b,y],rfl,?_,?_,?_⟩
    · apply perm_iff_count.mpr
      intro t
      simp only [cons_append,nil_append,count_cons,count_nil]
      omega
    · exact peel_triangle (z_duo pu hu) (x_duo pa ca) (z_duo pz cz).swap (x_duo px cx)
    · intro h
      have f := color_dry pb (h b (by simp))
      rw [cb] at f
      contradiction

theorem keep_four (g : ∀ r ∈ rs, EvenRow r) (len : 6 ≤ rs.length) : KeptFour rs := by
  obtain ⟨u,t,p,protect⟩ := reserve_one (by omega : 0 < rs.length)
  have l := p.length_eq
  rw [length_cons] at l
  have good : ∀ r ∈ u::t, EvenRow r := fun a m => g _ (p.mem_iff.mp m)
  simp only [forall_mem_cons] at good
  rcases peel_or_exception (by omega) good.2 with ⟨s,v,h,q,f⟩|exception
  · exact ⟨s,u::v,h,perm_middle.trans ((Perm.cons _ q).trans p),f,
      fun d => protect (d u mem_cons_self)⟩
  have wet : e u ≠ 0 := by
    intro z
    have dry := (protect z).perm p
    have m : Y ∈ t.map color := exception.mem_iff.mp (by decide)
    obtain ⟨r,m,c⟩ := mem_map.mp m
    have a := color_dry (good.2 r m) (dry r (mem_cons_of_mem _ m))
    rw [c] at a
    contradiction
  obtain ⟨v,q,h⟩ := Ranks.route exception
  obtain ⟨a,a₀,rfl,ca,h₁⟩ := map_eq_cons_iff.mp h
  obtain ⟨x,x₀,rfl,cx,h₂⟩ := map_eq_cons_iff.mp h₁
  obtain ⟨b,b₀,rfl,cb,h₃⟩ := map_eq_cons_iff.mp h₂
  obtain ⟨y,y₀,rfl,cy,h₄⟩ := map_eq_cons_iff.mp h₃
  obtain ⟨z,z₀,rfl,cz,h₅⟩ := map_eq_cons_iff.mp h₄
  have f := map_eq_nil_iff.mp h₅
  subst z₀
  have m := (Perm.cons u q).trans p
  exact (kept_exception (fun r h => g _ (m.mem_iff.mp h)) ca cx cb cy cz wet).perm m

theorem keep_pair (len : 5 ≤ rs.length) :
    ∃ a b t, (a::b::t).Perm rs ∧ pivot a = pivot b ∧ (Dry t → Dry rs) := by
  obtain ⟨u,r,p,protect⟩ := reserve_one (by omega : 0 < rs.length)
  have l := p.length_eq
  obtain ⟨x,s,rfl⟩ := exists_cons_of_length_pos
    (show 0 < r.length by simp only [length_cons] at l; omega)
  obtain ⟨y,t,rfl⟩ := exists_cons_of_length_pos
    (show 0 < s.length by simp only [length_cons] at l; omega)
  obtain ⟨z,v,rfl⟩ := exists_cons_of_length_pos
    (show 0 < t.length by simp only [length_cons] at l; omega)
  obtain ⟨a,b,w,m,g⟩ := three_pivots x y z v
  exact ⟨a,b,u::w,(perm_middle (l₁ := [a,b])).trans ((Perm.cons _ m).trans p),g,
    fun d => protect (d u mem_cons_self)⟩

end GracefulDiam6.SD62.TwoLane.OddDegree

