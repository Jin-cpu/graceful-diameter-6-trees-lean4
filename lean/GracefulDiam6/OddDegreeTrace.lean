import GracefulDiam6.OddDegreeTiles
import GracefulDiam6.OddDegreeCover
import GracefulDiam6.OddDegreeRows

/-! A balanced paired prefix supports either reading order. A prefix with
only odd stars leaves the payment state unchanged. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
open Tiles Ranks

variable {i j b : Bool} {xs ys zs a c d f w : List Nat}
variable {x y k n : Nat} {rs ss : Rows}

theorem Works.oo (h : Odd x) (g : Odd y) (t : Works i xs) :
    Works i (x::y::xs) := by
  cases i
  · exact pay_a h (pay_a g t)
  · exact pay_d h g t

theorem Works.ee (h : Even x) (g : Even y) (t : Works (!i) xs) :
    Works i (x::y::xs) := by
  cases i
  · exact pay_c h g t
  · exact pay_f h g t

theorem Pairs.works (p : Pairs i j xs) (t : Works j ys) : Works i (xs ++ ys) := by
  induction p with
  | nil => exact t
  | oo h g _ ih => exact Works.oo h g (ih t)
  | ee h g _ ih => exact Works.ee h g (ih t)

theorem PaidFor.pad (h : PaidFor i w) : PaidFor i (0::w) := by
  intro s g
  cases g with
  | cons a e => cases a with | pad p => exact (p.2 i).works (h _ e)

def Read (b : Bool) (lo hi w : List Nat) :=
  if b then Deal lo hi w else Deal hi lo w

theorem Pairs.read (p : Pairs i j w) (order : Deal a c w)
    (tail : Read b d f xs) (h : Works j xs) :
    ∃ z, Read b (c ++ d) (a ++ f) z ∧ Works i z := by
  induction p generalizing a c with
  | nil => cases order; exact ⟨xs,tail,h⟩
  | @oo i j x y t hx hy _ ih =>
    cases order with
    | cons o =>
      cases o with
      | cons u =>
        obtain ⟨z,m,pay⟩ := ih u h
        cases b
        · exact ⟨x::y::z,Deal.cons (.cons m),Works.oo hx hy pay⟩
        · exact ⟨y::x::z,Deal.cons (.cons m),Works.oo hy hx pay⟩
  | @ee i j x y t hx hy _ ih =>
    cases order with
    | cons o =>
      cases o with
      | cons u =>
        obtain ⟨z,m,pay⟩ := ih u h
        cases b
        · exact ⟨x::y::z,Deal.cons (.cons m),Works.ee hx hy pay⟩
        · exact ⟨y::x::z,Deal.cons (.cons m),Works.ee hy hx pay⟩

theorem Read.discharge (order : Read b xs ys w) (p : Works false w) :
    Discharge b xs ys := by
  intro total half
  have h := p total b (half+1) half
  cases b
  · exact Reach.reorder h (((show Deal ys xs w from order).split total false _ _).trans perm_append_comm)
  · exact Reach.reorder h ((show Deal xs ys w from order).split total true _ _)

def Solved (k : Nat) (i : Bool) (rows : Rows) : Prop :=
  ∃ rs n b, ∃ lo hi : Stock, ∃ w, rs.Perm rows ∧ rows.length = 2*n+1 ∧
    Cover k k (corner (k+n) b) (corner (k+n) (!b)) ⟨lo.map Prod.fst,hi.map Prod.fst⟩ ∧
    (lo ++ hi).Perm (inventory (2*k) rs) ∧
    Read b (lo.map Prod.snd) (hi.map Prod.snd) w ∧ Works i w

theorem Solved.reorder (h : Solved k i rs) (p : rs.Perm ss) : Solved k i ss := by
  obtain ⟨us,m,v,lo,hi,t,q,l,g⟩ := h
  exact ⟨us,m,v,lo,hi,t,q.trans p,p.length_eq.symm.trans l,g⟩

theorem Solved.prepend (tail : Solved (k+n) j ss) (len : rs.length = 2*n)
    (p : Piece k k (k+n) (k+n) w (inventory (2*k) rs)) (pairs : Pairs i j w) :
    Solved k i (rs ++ ss) := by
  obtain ⟨us,m,v,lo,hi,t,q,l,path,s,order,pay⟩ := tail
  obtain ⟨a,c,h,r,g⟩ := p
  obtain ⟨z,rd,ok⟩ := pairs.read r order pay
  refine ⟨rs ++ us,n+m,v,a ++ lo,c ++ hi,z,q.append_left _,by rw [length_append]; omega,?_,?_,?_,ok⟩
  · simp only [map_append,← Nat.add_assoc]
    exact h.cover.join path
  · rw [inventory_append,len,show 2*k+2*n = 2*(k+n) by omega]
    apply Perm.trans _ (g.append s)
    exact perm_iff_count.mpr fun z => by simp only [count_append]; omega
  · simpa only [map_append] using rd

theorem Solved.zero {T : RootedH3Tree} (h : Solved 0 false (profile T)) : Zero T := by
  obtain ⟨rs,m,b,lo,hi,t,q,l,path,s,order,pay⟩ := h
  have len := q.length_eq.trans l
  apply realizeCover (vertical := b) (out := ⟨lo.map Prod.fst,hi.map Prod.fst⟩) q (by omega)
  · simpa only [show rs.length/2 = m by omega,Nat.zero_add] using path
  · exact ⟨lo,hi,rfl,rfl,s,order.discharge pay⟩

def Dry (rs : Rows) := ∀ r ∈ rs, e r = 0

theorem Dry.stock (h : Dry rs) (k : Nat) : ∀ z ∈ inventory k rs, Odd z.2 := by
  induction rs generalizing k with
  | nil => simp [inventory]
  | cons r rs ih =>
    simp only [Dry,forall_mem_cons] at h
    rw [inventory]
    intro z hz
    rcases mem_append.mp hz with hz|hz
    · obtain ⟨a,m,rfl⟩ := mem_map.mp hz
      apply all_odd r
      have hm := (partition r).mem_iff.mpr m
      rw [show evens r = [] from length_eq_zero_iff.mp h.1,append_nil] at hm
      exact hm
    · exact ih h.2 (k+1) z hz

theorem Piece.dry (path : Piece k k x y w (inventory (2*k) rs)) (h : Dry rs)
    (p : Pairs i j w) : i = j := by
  obtain ⟨lo,hi,_,order,stock⟩ := path
  have both : ∀ a ∈ hi.map Prod.snd ++ lo.map Prod.snd, Odd a := by
    rw [← map_append]
    intro a m
    obtain ⟨r,u,rfl⟩ := mem_map.mp m
    exact h.stock _ _ (stock.mem_iff.mp (perm_append_comm.mem_iff.mp u))
  suffices all : ∀ a ∈ w, Odd a by
    clear order
    induction p with
    | nil => rfl
    | oo _ _ _ ih => exact ih (fun a h => all _ (by simp [h]))
    | ee hx _ _ _ =>
      have odd := all _ (by simp only [mem_cons]; exact .inl rfl)
      unfold Odd at odd
      unfold Even at hx
      omega
  suffices aux : ∀ u v s, Deal u v s → (∀ a ∈ u ++ v, Odd a) → ∀ a ∈ s, Odd a from aux _ _ _ order both
  intro u v s r
  induction r with
  | nil => simp
  | cons _ ih =>
    simp only [cons_append,forall_mem_cons]
    exact fun g => ⟨g.1, ih (fun a ha => g.2 _ (perm_append_comm.mem_iff.mp ha))⟩

end GracefulDiam6.SD62.TwoLane.OddDegree

