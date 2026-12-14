import GracefulDiam6.IntervalCover

/-! Insert equal-width, reflected rows below the center of a tree with two
    shallow stars. Each row can carry a different local graph. The local
    differences are shifted by multiples of the common width. -/

namespace GracefulDiam6.AlphaRows
open IntervalCover

structure Frame where
  d : Nat
  w : Nat
  r : Nat
  a : Nat
  b : Nat
  root_lt : a < w

namespace Frame

def low (z : Frame) := z.r+2
def gap (z : Frame) := z.d*z.w
def c (z : Frame) := z.low + z.gap + z.a
def pos (z : Frame) (i x : Nat) := z.low + i*z.w + x

variable {T : RootedH3Tree}

def Link (f : H3Vertex T → Nat) (x y : Nat) := At f x y ∨ At f y x

structure Aligned (z : Frame) (f : H3Vertex T → Nat) : Prop where
  center : f .center = z.c
  bottom : ∀ x, x < z.low → At f z.c x
  short : ∀ x, x < z.a → At f (z.r+1) (z.low+z.gap+x)
  top : ∀ x, x < z.b → At f 0 (z.c+1+x)
  full : ∀ i x, i < z.d → x < z.w → Hit f (z.pos i x)
  root : ∀ i, i < z.d → At f z.c (z.pos i z.a)
  cross : ∀ i j, i+j+1 = z.d → ∀ t, 0 < t → t < z.w →
    ∃ x, x+t < z.w ∧ Link f (z.pos i x) (z.pos j (x+t))

theorem link_weight {f : H3Vertex T → Nat} {x y u : Nat}
    (h : Link f x y) (e : x+u = y) : Hit (weight f) u := by
  have hw : natDist x y = u := by unfold natDist; split <;> omega
  rcases h with h|h
  · have g := (at_hits h).2
    rwa [natDist_symm,hw] at g
  · have g := (at_hits h).2
    rwa [hw] at g

private theorem division (m w : Nat) (hw : 0 < w) :
    ∃ q r, m = q*w+r ∧ r < w :=
  ⟨m/w,m%w,by rw [Nat.mul_comm]; exact (Nat.div_add_mod m w).symm,
    Nat.mod_lt _ hw⟩

variable {z : Frame} {f : H3Vertex T → Nat}

theorem row_weights (h : z.Aligned f) (m : Nat) (hm : 0 < m) (hu : m ≤ z.gap) :
    Hit (weight f) m := by
  have ha := z.root_lt
  obtain ⟨q,r,e,hr⟩ := division m z.w (by omega)
  unfold gap at hu
  have hq : q ≤ z.d := by
    apply Classical.byContradiction
    intro he
    have hn := Nat.mul_le_mul_right z.w (show z.d+1 ≤ q by omega)
    rw [Nat.add_mul, Nat.one_mul] at hn
    omega
  by_cases h0 : r = 0
  · have hp : 0 < q := by
      apply Classical.byContradiction
      intro hh
      have hq0 : q=0 := by omega
      rw [hq0,Nat.zero_mul] at e
      omega
    have g := h.root (z.d-q) (by omega)
    apply link_weight (Or.inr g)
    unfold pos c gap
    rw [Nat.sub_mul]
    omega
  have hlt : q < z.d := by
    apply Classical.byContradiction
    intro he
    have hqd : q=z.d := by omega
    rw [hqd] at e
    omega
  -- A positive residue r or the reflected residue w-r.
  by_cases even : (z.d-1-q)%2=0
  · let i := (z.d-1-q)/2
    have hi : i+(i+q)+1=z.d := by unfold i; omega
    obtain ⟨x,_,edge⟩ := h.cross i (i+q) hi r (by omega) hr
    apply link_weight edge
    unfold pos
    rw [Nat.add_mul]
    omega
  · let i := (z.d-1-q)/2
    have hi : i+q+1+i+1=z.d := by unfold i; omega
    obtain ⟨x,_,edge⟩ := h.cross (i+q+1) i hi (z.w-r) (by omega) (by omega)
    have back : Link f (z.pos i (x+(z.w-r))) (z.pos (i+q+1) x) :=
      Or.symm edge
    apply link_weight back
    unfold pos
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

theorem graceful_of_rows (h : z.Aligned f) (size : T.numEdges=z.c+z.b) :
    HasGracefulLabeling T.numEdges T.toGraph := by
  have hc : z.c = z.low+z.gap+z.a := rfl
  have ha := z.root_lt
  apply graceful (f:=f)
  · intro x hx
    by_cases bot : x < z.low
    · exact (at_hits (h.bottom x bot)).1
    by_cases mid : x < z.low+z.gap
    · obtain ⟨q,r,e,hr⟩ := division (x-z.low) z.w (by omega)
      have hq : q < z.d := by
        apply Classical.byContradiction
        intro he
        have hg := Nat.mul_le_mul_right z.w (show z.d ≤ q by omega)
        unfold gap at mid
        omega
      have eq : x=z.pos q r := by unfold pos; omega
      rw [eq]
      exact h.full _ _ hq hr
    by_cases lo : x < z.c
    · have u := (at_hits (h.short (x-(z.low+z.gap)) (by omega))).1
      rwa [Nat.add_sub_of_le (by omega)] at u
    by_cases eq : x=z.c
    · exact ⟨.center,h.center.trans eq.symm⟩
    have u := (at_hits (h.top (x-(z.c+1)) (by omega))).1
    rwa [Nat.add_sub_of_le (by omega)] at u
  · intro m hm
    by_cases zero : m=0
    · exact ⟨.center,(natDist_self _).trans zero.symm⟩
    by_cases mid : m ≤ z.gap
    · exact row_weights h m (by omega) mid
    by_cases small : m ≤ z.gap+z.a
    · have q := h.short (m-z.gap-1) (by omega)
      apply link_weight (Or.inl q)
      unfold low
      omega
    by_cases low : m ≤ z.c
    · have q := h.bottom (z.c-m) (by omega)
      apply link_weight (Or.inr q)
      omega
    have q := h.top (m-(z.c+1)) (by omega)
    apply link_weight (Or.inl q)
    omega

end Frame
end GracefulDiam6.AlphaRows
