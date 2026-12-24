import GracefulDiam6.OddDegreeSwitchTable

/-! When the five remaining colors are XXYYZ and the reserved row is Z,
use one switch and leave an XY pair. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
open Color

variable {a b c d x y z u : List Nat}

theorem x_model (h : EvenRow x) (cx : color x = X) : Has x (2,0) := by
  obtain ⟨p,g,e0⟩ := x_info h cx
  exact ⟨h.1,g,by omega,by omega,by omega⟩

theorem y_models (h : EvenRow y) (cy : color y = Y) : Has y (0,2) ∨ Has y (0,4) := by
  obtain ⟨p,g⟩ := y_info h cy
  have len := counts y
  have par := h.2.2
  by_cases rem : e y%4 = 2
  · exact .inl ⟨h.1,by omega,g,by omega,by omega⟩
  · exact .inr ⟨h.1,by omega,by omega,by omega,by omega⟩

theorem z_models (h : EvenRow z) (cz : color z = Z) : Has z (1,1) ∨ Has z (1,3) := by
  have p := z_info cz
  have len := counts z
  have par := h.2.2
  by_cases rem : e z%4 = 1
  · exact .inl ⟨h.1,by omega,by omega,by omega,by omega⟩
  · exact .inr ⟨h.1,by omega,by omega,by omega,by omega⟩

theorem switch_xyzz (ha : EvenRow a) (hb : EvenRow b) (hc : EvenRow c) (hd : EvenRow d)
    (ca : color a = X) (cb : color b = Y) (cc : color c = Z) (cd : color d = Z) :
    Switch [a,b,c,d] := by
  have f := x_model ha ca
  rcases y_models hb cb with g|g <;> rcases z_models hc cc with h|h <;>
    rcases z_models hd cd with p|p
  · exact Table.switch20021111 f g h p
  · exact Table.switch20021113 f g h p
  · exact (Table.switch20021113 f g p h).reorder (.cons _ (.cons _ (.swap ..)))
  · exact Table.switch20021313 f g h p
  · exact Table.switch20041111 f g h p
  · exact Table.switch20041113 f g h p
  · exact (Table.switch20041113 f g p h).reorder (.cons _ (.cons _ (.swap ..)))
  · exact Table.switch20041313 f g h p

theorem even_preimage {xs : List Nat} (h : ∀ v ∈ xs, Even v) (len : xs.length%2 = 0)
    (j : Bool) : ∃ i, Carry i j xs := by
  match xs with
  | [] => exact ⟨j,fun _ f => f⟩
  | [_] => simp at len
  | a::b::t =>
    simp only [forall_mem_cons] at h
    obtain ⟨i,g⟩ := even_preimage h.2.2 (by simp only [length_cons] at len; omega) j
    have m := Carry.ee h.1 h.2.1 (!i)
    rw [Bool.not_not] at m
    exact ⟨!i,m.append g⟩
termination_by structural xs

/-- The odd row can also be paid backwards from a prescribed exit. -/
theorem tip_preimage (h : OddRow x) (j : Bool) :
    ∃ i p body, (body ++ [p]).Perm x ∧ body.length%2 = 0 ∧
      Atom (pivot x) [p] ∧ Carry i j body := by
  obtain ⟨pos,odd⟩ := h
  have sum := counts x
  unfold pivot
  split
  · obtain ⟨r,s,t,hr,hs,ht,ls,lt,q⟩ := reserve pos (a := 1) (b := 0) (by omega) (by omega)
    obtain ⟨p,_,hp,m,rfl⟩ := Expand.one (w := []) hr
    cases m
    obtain ⟨i,g⟩ := even_preimage ht (by omega) j
    exact ⟨i,p,s++t,perm_append_comm.trans q,by rw [length_append]; omega,.one hp,
      ((neutral_odd hs (by omega)).2 i).carry.append g⟩
  · obtain ⟨r,s,t,hr,hs,ht,ls,lt,q⟩ := reserve pos (a := 0) (b := 1) (by omega) (by omega)
    obtain ⟨p,_,hp,m,rfl⟩ := Expand.two (w := []) hr
    cases m
    obtain ⟨i,g⟩ := even_preimage ht (by omega) j
    exact ⟨i,p,s++t,perm_append_comm.trans q,by rw [length_append]; omega,.two hp,
      ((neutral_odd hs (by omega)).2 i).carry.append g⟩

/-- The pair only needs one good entrance for the given pivot. -/
def Flexible (x y : List Nat) : Prop :=
  ∀ p, p = 1 ∨ p = 2 → ∃ a b j, Has x a ∧ Has y b ∧ EitherOrder a b j p

theorem Flexible.after_switch {rs : Rows} (h : Flexible x y)
    (s : Switch rs) (len : rs.length = 4) : Ready (rs ++ [x,y]) := by
  intro l hl k i
  obtain ⟨a,b,j,hx,hy,g⟩ := h _ (pivot_cases l)
  obtain ⟨t,v,body,f,even,hv,m⟩ := tip_preimage hl j
  exact ((s i t).use len (g.finish hx hy f hv even m (k+2))).reorder perm_middle

theorem flex_xy (hx : EvenRow x) (hy : EvenRow y) (cx : color x = X) (cy : color y = Y) :
    Flexible x y := by
  have f := x_model hx cx
  intro p hp
  rcases y_models hy cy with g|g <;> rcases hp with rfl|rfl
  · exact ⟨_,_,_,f,g,Table.at20_02_2⟩
  · exact ⟨_,_,_,f,g,Table.at20_02_3⟩
  · exact ⟨_,_,_,f,g,Table.at20_04_0⟩
  · exact ⟨_,_,_,f,g,Table.at20_04_1⟩

theorem flex_xz (hx : EvenRow x) (hz : EvenRow z) (cx : color x = X) (cz : color z = Z) :
    Flexible x z := by
  have f := x_model hx cx
  intro p hp
  rcases z_models hz cz with g|g
  · rcases hp with rfl|rfl
    · exact ⟨_,_,_,f,g,Table.at20_11_0⟩
    · exact ⟨_,_,_,f,g,Table.at20_11_1⟩
  · rcases hp with rfl|rfl
    · exact ⟨_,_,false,f,g,Table.both13_20.symm.1⟩
    · exact ⟨_,_,false,f,g,Table.both13_20.symm.2.1⟩

theorem safe_yz (hy : EvenRow y) (hz : EvenRow z) (cy : color y = Y) (cz : color z = Z) :
    Safe y z := safe_cross hy hz (y_info hy cy).1 (y_info hy cy).2 (z_info cz)

theorem six_exception (g : ∀ l ∈ [u,a,x,b,y,z], EvenRow l)
    (ca : color a = X) (cx : color x = X) (cb : color b = Y) (cy : color y = Y)
    (cz : color z = Z) (hu : Wide u ∨ color u = Z) : Ready [u,a,x,b,y,z] := by
  simp at g
  obtain ⟨pu,pa,px,pb,py,pz⟩ := g
  by_cases h : color u = Z
  · have sw := switch_xyzz pa pb pu pz ca cb h cz
    have ready := (flex_xy px py cx cy).after_switch sw (by simp)
    apply ready.reorder
    apply perm_iff_count.mpr
    intro t
    simp only [cons_append,nil_append,count_cons,count_nil]
    omega
  · obtain ⟨len,op,ep⟩ := hu.resolve_right h
    have oe : o u%2 = 0 := by
      by_cases m : o u%2 = 1
      · exact (h (by simp [color,m])).elim
      · omega
    have peel := peel_triangle (duo_oo pu oe (by omega)) (y_duo pb cb) (x_duo pa ca) (x_duo px cx)
    apply (Ready.step peel (by simp) (safe_yz py pz cy cz).ready).reorder
    apply perm_iff_count.mpr
    intro t
    simp only [cons_append,nil_append,count_cons,count_nil]
    omega

end GracefulDiam6.SD62.TwoLane.OddDegree

