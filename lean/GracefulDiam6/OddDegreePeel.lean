import GracefulDiam6.OddDegreeSix

/-! Picking four rows by their three color counts. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
open Color

inductive Pattern : List Color → Prop where
  | p0 : Pattern [X,X,X,X]
  | p1 : Pattern [X,Y,X,X]
  | p2 : Pattern [Y,X,Y,Y]
  | p3 : Pattern [Y,Y,Y,Y]
  | p4 : Pattern [Z,X,Z,X]
  | p5 : Pattern [Z,Y,Z,X]
  | p6 : Pattern [Z,Y,Z,Y]
  | p7 : Pattern [Z,Z,Z,Z]

variable {cs : List Color} {rs : Rows}

theorem pattern_peel (h : Pattern (rs.map color)) (g : ∀ x ∈ rs, EvenRow x)
    (len : rs.length = 4) : Peel rs := by
  match rs with
  | [a,b,c,d] =>
    simp at g
    obtain ⟨ha,hb,hc,hd⟩ := g
    simp only [map_cons,map_nil] at h
    generalize ca : color a = x at h
    generalize cb : color b = y at h
    generalize cc : color c = z at h
    generalize cd : color d = t at h
    cases h
    · exact peel_triangle (x_duo ha ca) (x_duo hb cb) (x_duo hc cc) (x_duo hd cd)
    · exact peel_triangle (x_duo ha ca) (y_duo hb cb) (x_duo hc cc) (x_duo hd cd)
    · exact peel_triangle (y_duo ha ca) (x_duo hb cb) (y_duo hc cc) (y_duo hd cd)
    · exact peel_triangle (y_duo ha ca) (y_duo hb cb) (y_duo hc cc) (y_duo hd cd)
    · exact peel_triangle (z_duo ha ca) (x_duo hb cb) (z_duo hc cc).swap (x_duo hd cd)
    · exact peel_triangle (z_duo ha ca) (y_duo hb cb) (z_duo hc cc).swap (x_duo hd cd)
    · exact peel_triangle (z_duo ha ca).swap (y_duo hb cb) (z_duo hc cc) (y_duo hd cd)
    · exact peel_cycle (z_duo ha ca) (z_duo hb cb) (z_duo hc cc) (z_duo hd cd)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

theorem color_total (cs : List Color) : cs.count X + cs.count Y + cs.count Z = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp <;> omega

def Pick (cs : List Color) : Prop :=
  ∃ w t, Pattern w ∧ w.length = 4 ∧ (w ++ t).Perm cs

theorem choose_pattern {w : List Color} (p : Pattern w) (l : w.length = 4)
    (hx : w.count X ≤ cs.count X) (hy : w.count Y ≤ cs.count Y)
    (hz : w.count Z ≤ cs.count Z) : Pick cs := by
  refine ⟨w,replicate (cs.count X - w.count X) X ++ replicate (cs.count Y - w.count Y) Y ++
    replicate (cs.count Z - w.count Z) Z,p,l,?_⟩
  apply perm_iff_count.mpr
  intro c
  cases c <;> simp [count_replicate] <;> omega

theorem pick_five (len : 5 ≤ cs.length) : Pick cs ∨ [X,X,Y,Y,Z].Perm cs := by
  have total := color_total cs
  have h : (4 ≤ cs.count X) ∨
      (3 ≤ cs.count X ∧ 1 ≤ cs.count Y) ∨
      (1 ≤ cs.count X ∧ 3 ≤ cs.count Y) ∨
      (4 ≤ cs.count Y) ∨
      (2 ≤ cs.count X ∧ 2 ≤ cs.count Z) ∨
      (1 ≤ cs.count X ∧ 1 ≤ cs.count Y ∧ 2 ≤ cs.count Z) ∨
      (2 ≤ cs.count Y ∧ 2 ≤ cs.count Z) ∨
      (4 ≤ cs.count Z) ∨
      (cs.count X = 2 ∧ cs.count Y = 2 ∧ cs.count Z = 1) := by omega
  rcases h with h|h|h|h|h|h|h|h|h
  · exact .inl (choose_pattern .p0 (by decide)
      (by change 4 ≤ cs.count X; omega) (by change 0 ≤ cs.count Y; omega) (by change 0 ≤ cs.count Z; omega))
  · exact .inl (choose_pattern .p1 (by decide)
      (by change 3 ≤ cs.count X; omega) (by change 1 ≤ cs.count Y; omega) (by change 0 ≤ cs.count Z; omega))
  · exact .inl (choose_pattern .p2 (by decide)
      (by change 1 ≤ cs.count X; omega) (by change 3 ≤ cs.count Y; omega) (by change 0 ≤ cs.count Z; omega))
  · exact .inl (choose_pattern .p3 (by decide)
      (by change 0 ≤ cs.count X; omega) (by change 4 ≤ cs.count Y; omega) (by change 0 ≤ cs.count Z; omega))
  · exact .inl (choose_pattern .p4 (by decide)
      (by change 2 ≤ cs.count X; omega) (by change 0 ≤ cs.count Y; omega) (by change 2 ≤ cs.count Z; omega))
  · exact .inl (choose_pattern .p5 (by decide)
      (by change 1 ≤ cs.count X; omega) (by change 1 ≤ cs.count Y; omega) (by change 2 ≤ cs.count Z; omega))
  · exact .inl (choose_pattern .p6 (by decide)
      (by change 0 ≤ cs.count X; omega) (by change 2 ≤ cs.count Y; omega) (by change 2 ≤ cs.count Z; omega))
  · exact .inl (choose_pattern .p7 (by decide)
      (by change 0 ≤ cs.count X; omega) (by change 0 ≤ cs.count Y; omega) (by change 4 ≤ cs.count Z; omega))
  · right
    apply perm_iff_count.mpr
    intro c
    cases c <;> simp <;> omega

def ReducibleFour (rs : Rows) : Prop :=
  ∃ s t, s.length = 4 ∧ (s ++ t).Perm rs ∧ Peel s

theorem peel_or_exception (len : 5 ≤ rs.length) (g : ∀ x ∈ rs, EvenRow x) :
    ReducibleFour rs ∨ [X,X,Y,Y,Z].Perm (rs.map color) := by
  rcases pick_five (cs := rs.map color) (by simpa using len) with ⟨w,t,p,l,q⟩|f
  · obtain ⟨a,pa,ha⟩ := Ranks.route q
    obtain ⟨s,v,rfl,hs,_⟩ := map_eq_append_iff.mp ha
    rw [← hs,length_map] at l
    rw [← hs] at p
    exact .inl ⟨s,v,l,pa,pattern_peel p (fun x m => g x (pa.mem_iff.mp (mem_append_left _ m))) l⟩
  · exact .inr f

theorem peel_ge_six (len : 6 ≤ rs.length) (g : ∀ x ∈ rs, EvenRow x) : ReducibleFour rs := by
  rcases peel_or_exception (by omega) g with h|h
  · exact h
  · have q := h.length_eq
    simp at q
    omega

theorem reserved {u : List Nat} (hu : EvenRow u) (w : Wide u)
    (g : ∀ x ∈ rs, EvenRow x) (len : rs.length%4 = 1) : Ready (u::rs) := by
  suffices ∀ n, rs.length = 4*n+1 → Ready (u::rs) from this (rs.length/4) (by omega)
  intro n
  clear len
  induction n generalizing rs with
  | zero =>
    intro l
    obtain ⟨x,rfl⟩ := length_eq_one_iff.mp (show rs.length = 1 by omega)
    exact (safe_wide hu (g x (by simp)) w).ready
  | succ n ih =>
    intro l
    rcases peel_or_exception (by omega) g with ⟨s,t,ls,p,f⟩|q
    · have m := p.length_eq
      rw [length_append] at m
      have rest := ih (fun x h => g x (p.mem_iff.mp (mem_append_right _ h))) (by omega)
      exact (Ready.step f ls rest).reorder (perm_middle.trans (.cons _ p))
    · obtain ⟨a,m,h⟩ := Ranks.route q
      obtain ⟨a₁,b₁,rfl,c₁,h₁⟩ := map_eq_cons_iff.mp h
      obtain ⟨a₂,b₂,rfl,c₂,h₂⟩ := map_eq_cons_iff.mp h₁
      obtain ⟨a₃,b₃,rfl,c₃,h₃⟩ := map_eq_cons_iff.mp h₂
      obtain ⟨a₄,b₄,rfl,c₄,h₄⟩ := map_eq_cons_iff.mp h₃
      obtain ⟨a₅,b₅,rfl,c₅,h₅⟩ := map_eq_cons_iff.mp h₄
      have f := map_eq_nil_iff.mp h₅
      subst b₅
      apply Ready.reorder _ (.cons u m)
      apply six_exception _ c₁ c₂ c₃ c₄ c₅ (.inl w)
      exact forall_mem_cons.mpr ⟨hu,fun x hx => g x (m.mem_iff.mp hx)⟩

/-- Main extension for complete trees. Counts refer to the deep branches
after setting aside all center leaves. -/
theorem wide_4t2 (D : Diam6Tree) (hb : D.starsB = []) (hp : ∀ b ∈ D.branchesA, b.p = 0)
    (hd : D.branchesA.length%2 = 1) (he : (evenPart D).length%4 = 2)
    (hw : ∃ x ∈ evenPart D, Wide x) : Result D := by
  obtain ⟨x,hx,w⟩ := hw
  have p := perm_cons_erase hx
  have l := p.length_eq
  rw [length_cons] at l
  have h := reserved (evenPart_good D x hx) w
    (rs := (evenPart D).erase x) (fun y hy => evenPart_good D y (mem_of_mem_erase hy)) (by omega)
  exact of_ready D hb hp hd (by omega) (h.reorder p.symm)

end GracefulDiam6.SD62.TwoLane.OddDegree

