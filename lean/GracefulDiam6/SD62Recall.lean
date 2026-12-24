import GracefulDiam6.SD62Keep
import GracefulDiam6.SDOneEntry

/-! If a selected prefix changes the phase from normal to displaced, it
contains a pair whose removal restores normal phase. The remaining rows
need not retain their previous pairing. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree.Recall
open List Prefix Flex
variable {a b x y z : List Nat} {rs os ps ss ts : Rows} {i : Bool} {j k n m : Nat}
variable {q : Kind} {qs cs ds : List Kind}

def Pack (ps : Rows) :=
  (∀ r ∈ ps, OddRow r) ∧ ps.length%2 = 0 ∧ toll ps%2 = 0

def Flip (u v : List Nat) :=
  (FitsKind u (0,1,3) ∧ FitsKind v (0,1,3)) ∨
  (FitsKind u (0,3,3) ∧ FitsKind v (0,3,3)) ∨
  (FitsKind u (1,0,3) ∧ FitsKind v (1,2,3))

theorem returnPair (p : Pack ps) (charge : toll ps%4 = 2) :
    ∃ u v ts, (u::v::ts).Perm ps ∧ (e u + e v)%4 = 2 := by
  suffices ∀ k, ps.length = 2*k → ∃ u v ts, (u::v::ts).Perm ps ∧ (e u + e v)%4 = 2 from
    this (ps.length/2) (by have := p.2.1; omega)
  intro k
  induction k generalizing ps with
  | zero =>
    intro h
    rw [eq_nil_of_length_eq_zero h] at charge
    contradiction
  | succ k ih =>
    intro len
    obtain ⟨a,s,rfl⟩ := exists_cons_of_length_pos (show 0 < ps.length by omega)
    obtain ⟨b,v,rfl⟩ := exists_cons_of_length_pos
      (show 0 < s.length by simp only [length_cons] at len; omega)
    have pair : ∃ x y t, (x::y::t).Perm (a::b::v) ∧ (e x+e y)%2=0 := by
      cases v with
      | nil =>
        simp only [Prefix.cons,Prefix.nil] at charge
        exact ⟨a,b,[],.refl _,by omega⟩
      | cons c w =>
        obtain ⟨x,y,t,h,g⟩ := three_pivots a b c w
        have m : ∀ z ∈ x::y::t, OddRow z := fun z hz => p.1 z (h.mem_iff.mp hz)
        exact ⟨x,y,t,h,(same (m _ mem_cons_self) (m _ (by simp))).mp g⟩
    obtain ⟨x,y,t,h,g⟩ := pair
    by_cases use : (e x+e y)%4=2
    · exact ⟨x,y,t,h,use⟩
    have ll := h.length_eq.trans len
    simp only [length_cons] at ll
    have eq := Prefix.perm h
    rw [Prefix.cons,Prefix.cons] at eq
    have left : Pack t := ⟨fun z m => p.1 z (h.mem_iff.mp (by simp [m])),by omega,by omega⟩
    obtain ⟨u,v,w,r,b⟩ := ih left (by omega) (by omega)
    refine ⟨u,v,x::y::w,?_,b⟩
    exact (perm_append_comm_assoc [u,v] [x,y] w).trans ((Perm.cons x (.cons y r)).trans h)

theorem flipPair (p : Pack ps) (charge : toll ps%4 = 2) :
    ∃ u v ts, (u::v::ts).Perm ps ∧ Flip u v ∧ Pack ts ∧ toll ts%4 = 0 := by
  obtain ⟨u,v,t,h,g⟩ := returnPair p charge
  have good : ∀ z ∈ u::v::t, OddRow z := fun z hz => p.1 z (h.mem_iff.mp hz)
  simp only [forall_mem_cons] at good
  have ll := h.length_eq
  simp only [length_cons] at ll
  have eq := Prefix.perm h
  rw [Prefix.cons,Prefix.cons] at eq
  have rest : Pack t := ⟨good.2.2,by have := p.2.1; omega,by omega⟩
  obtain ⟨⟨hu,lu⟩,⟨hv,lv⟩,_⟩ := good
  have cu := counts u
  have cv := counts v
  by_cases w : e u%4 = 2
  · refine ⟨v,u,t,(Perm.swap ..).trans h,.inr (.inr ?_),rest,by omega⟩
    simp only [FitsKind,Fits,hu,hv,true_and]
    omega
  · refine ⟨u,v,t,h,?_,rest,by omega⟩
    unfold Flip
    by_cases r : e u%4 = 1
    · left
      simp only [FitsKind,Fits,hu,hv,true_and]
      omega
    by_cases r' : e u%4 = 3
    · right; left
      simp only [FitsKind,Fits,hu,hv,true_and]
      omega
    · right; right
      simp only [FitsKind,Fits,hu,hv,true_and]
      omega

def Three (rs : Rows) := Free ([]::[]::[]::rs)

theorem Three.perm (h : Three rs) (p : rs.Perm ss) : Three ss :=
  Free.perm h (.cons _ (.cons _ (.cons _ p)))

/-- The number of empty ranks is chosen at the end. -/
def Run (i : Bool) (qs : List Kind) := ∃ j, j ≤ 3 ∧
  Handles i (replicate j One.blank ++ qs)

theorem Run.perm (w : Run i qs) (h : qs.Perm cs) : Run i cs := by
  obtain ⟨j,b,g⟩ := w
  exact ⟨j,b,g.perm (h.append_left _)⟩

theorem Run.apply (w : Run i qs) (h : Realizes qs rs) (p : Pack ps)
    (cost : toll ps%4 = bit i) : Three (rs ++ ps) := by
  obtain ⟨j,b,g⟩ := w
  have nils : Realizes (replicate j One.blank) (replicate j []) := by
    clear b g
    induction j with
    | zero => exact .nil
    | succ j ih => rw [replicate_succ,replicate_succ]; exact .cons One.empty_fits ih
  obtain ⟨i',m,up⟩ := Prefix.lift p.1 (n := ps.length/2)
    (by have := p.2.1; omega) p.2.2 0 false
  have eq : i' = i := by
    simp only [bit,Bool.false_eq_true,ite_false,Nat.zero_add] at m cost
    cases i <;> cases i' <;> simp_all only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  subst i'
  have core : Free (replicate j [] ++ (rs ++ ps)) := by
    intro T order
    rw [← append_assoc] at order
    exact ((up _ (g _ (nils.append h) _)).reorder (perm_append_comm.trans order)).zero
  have all := core.many (3-j)
  rw [← append_assoc,replicate_append_replicate,Nat.sub_add_cancel b] at all
  exact all

theorem both (left : Run false qs) (right : Run true qs)
    (h : Realizes qs rs) (p : Pack ps) : Three (rs ++ ps) := by
  by_cases c : toll ps%4 = 0
  · exact left.apply h p c
  · exact right.apply h p (show toll ps%4 = 2 by have := p.2.2; omega)

def Finish (qs : List Kind) : Prop :=
  ∀ ⦃rs ps : Rows⦄, Realizes qs rs → Pack ps →
    Guard (rs.filter (fun x => x.length%2 == 1)) ps → Three (rs ++ ps)

theorem Finish.perm (w : Finish qs) (h : qs.Perm cs) : Finish cs := by
  intro rs ps g p d
  obtain ⟨ss,r,s⟩ := g.perm h
  exact (w s p (d.perm (r.filter _))).perm (r.append_right _)

theorem Finish.direct (left : Run false qs) (right : Run true qs) : Finish qs :=
  fun ⦃_ _⦄ h p _ => both left right h p

theorem Finish.recall (base : Run false qs)
    (one : Run false (qs ++ [(0,1,3),(0,1,3)]))
    (three : Run false (qs ++ [(0,3,3),(0,3,3)]))
    (two : Run false (qs ++ [(1,0,3),(1,2,3)])) : Finish qs := by
  intro rs ps h p d
  by_cases z : toll ps%4 = 0
  · exact base.apply h p z
  obtain ⟨u,v,t,m,g,w,q⟩ := flipPair p (by have := p.2.2; omega)
  have ready : Three ((rs ++ [u,v]) ++ t) := by
    rcases g with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact one.apply (h.append (.cons a (.cons b .nil))) w q
    · exact three.apply (h.append (.cons a (.cons b .nil))) w q
    · exact two.apply (h.append (.cons a (.cons b .nil))) w q
  rw [append_assoc] at ready
  exact ready.perm (m.append_left rs)

end GracefulDiam6.SD62.TwoLane.OddDegree.Recall
