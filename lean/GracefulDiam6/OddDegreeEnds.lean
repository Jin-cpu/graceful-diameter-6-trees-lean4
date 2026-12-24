import GracefulDiam6.OddDegreeComplete
import GracefulDiam6.OddDegreePeel

/-! From the finite tables to arbitrary positive rows at the last five or
seven ranks. A shifted five-row ending requires at least one even star.
A shifted seven-row ending requires one in an even-length row. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree
open List
open Cases

def Narrow (r : List Nat) := EvenRow r ∧ ¬ Wide r

def Allowed (i : Bool) (es os : Rows) : Prop :=
  i = true → Dry es → 3 ≤ os.length ∧ ¬ Dry os

variable {r : List Nat} {i : Bool} {es os rs ss : Rows} {k ne no : Nat}
variable {eqs oqs : List Kind}

theorem Dry.perm (h : Dry rs) (p : ss.Perm rs) : Dry ss :=
  fun a m => h a (p.mem_iff.mp m)

theorem Allowed.perm {a b : Rows} (h : Allowed i es os) (p : a.Perm es) (q : b.Perm os) :
    Allowed i a b := by
  intro e s
  obtain ⟨l,t⟩ := h e (s.perm p.symm)
  exact ⟨by rw [q.length_eq]; exact l,fun g => t (g.perm q.symm)⟩

theorem narrow_kind (h : Narrow r) : ∃ q ∈ evenAlphabet, FitsKind r q := by
  obtain ⟨⟨p,l,c⟩,z⟩ := h
  have g := counts r
  unfold Wide at z
  by_cases zero : e r = 0
  · refine ⟨(2,0,1),by decide,?_⟩
    simp only [FitsKind,Fits,p,true_and]
    omega
  by_cases all : o r = 0
  · by_cases low : e r % 4 = 2
    · refine ⟨(0,2,2),by decide,?_⟩
      simp only [FitsKind,Fits,p,true_and]
      omega
    · refine ⟨(0,4,2),by decide,?_⟩
      simp only [FitsKind,Fits,p,true_and]
      omega
  · refine ⟨(1,1,0),by decide,?_⟩
    simp only [FitsKind,Fits,p,true_and]
    omega

theorem odd_kind (h : OddRow r) : ∃ q ∈ oddAlphabet, FitsKind r q := by
  obtain ⟨p,c⟩ := h
  have g := counts r
  by_cases zero : e r%4 = 0
  · refine ⟨(1,0,3),by decide,?_⟩
    simp only [FitsKind,Fits,p,true_and]
    omega
  by_cases one : e r%4 = 1
  · refine ⟨(0,1,3),by decide,?_⟩
    simp only [FitsKind,Fits,p,true_and]
    omega
  by_cases two : e r%4 = 2
  · refine ⟨(1,2,3),by decide,?_⟩
    simp only [FitsKind,Fits,p,true_and]
    omega
  · refine ⟨(0,3,3),by decide,?_⟩
    simp only [FitsKind,Fits,p,true_and]
    omega

theorem classify {P : List Nat → Prop} {alphabet : List Kind}
    (f : ∀ {r}, P r → ∃ q ∈ alphabet, FitsKind r q) (good : ∀ r ∈ rs, P r) :
    ∃ qs, Realizes qs rs ∧ ∀ q ∈ qs, q ∈ alphabet := by
  induction rs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons a rs ih =>
    simp only [forall_mem_cons] at good
    obtain ⟨q,m,h⟩ := f good.1
    obtain ⟨qs,g,e⟩ := ih good.2
    exact ⟨_,.cons h g,by simp only [forall_mem_cons]; exact ⟨m,e⟩⟩

theorem dry_X {qs : List Kind} (g : Realizes qs rs) (same : ∀ q ∈ qs, q = xCode) : Dry rs := by
  induction g with
  | nil => simp [Dry]
  | cons a _ ih =>
    simp only [forall_mem_cons] at same
    rw [same.1] at a
    simp only [Dry,forall_mem_cons]
    exact ⟨a.2.2 (by decide),ih same.2⟩

theorem raise_A (g : FitsKind r aCode) (h : e r ≠ 0) : FitsKind r extra := by
  simp only [FitsKind,Fits] at g ⊢
  exact ⟨⟨g.1.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem lift_odd (g : Realizes [aCode,aCode,aCode] os) (h : ¬ Dry os) :
    ∃ ss, ss.Perm os ∧ Realizes [aCode,aCode,extra] ss := by
  cases g with
  | @cons _ a _ _ ha s =>
    cases s with
    | @cons _ b _ _ hb t =>
      cases t with
      | @cons _ c _ _ hc v =>
        cases v
        simp only [Dry,forall_mem_cons,not_and] at h
        by_cases za : e a = 0
        · by_cases zb : e b = 0
          · refine ⟨[a,b,c],.refl _,.cons ha (.cons hb (.cons (raise_A hc ?_) .nil))⟩
            intro zc
            exact h za zb zc (by simp)
          · exact ⟨[a,c,b],.cons _ (.swap ..),.cons ha (.cons hc (.cons (raise_A hb zb) .nil))⟩
        · exact ⟨[b,c,a],perm_middle (l₁ := [b,c]),.cons hb (.cons hc (.cons (raise_A ha za) .nil))⟩

theorem Entry.use (t : Entry i eqs oqs) (a : Realizes eqs es) (b : Realizes oqs os)
    (h : Allowed i es os) (len : es.length = 2 ∨ os.length = 1) (k : Nat) :
    Solved k i (es ++ os) := by
  cases t with
  | ordinary f => exact f _ (a.append b) k
  | five j p q f =>
    rw [p] at a
    rw [q] at b
    have d := dry_X a (by simp)
    obtain ⟨s,m,g⟩ := lift_odd b (h j d).2
    exact (f _ (a.append g) k).reorder (m.append_left es)
  | seven j p =>
    rw [p] at a
    have d := dry_X a (by simp)
    have e := (h j d).1
    have l := a.length
    simp at l
    omega

theorem Complete.use (g : Complete i ne no) (a : ∀ x ∈ es, Narrow x) (b : ∀ x ∈ os, OddRow x)
    (l : es.length = ne) (m : os.length = no) (h : Allowed i es os)
    (len : ne = 2 ∨ no = 1) (k : Nat) : Solved k i (es ++ os) := by
  obtain ⟨a',ga,ha⟩ := classify narrow_kind a
  obtain ⟨b',gb,hb⟩ := classify odd_kind b
  obtain ⟨x,px,fx⟩ := g a' (ga.length.symm.trans l) ha
  obtain ⟨y,py,fy⟩ := fx b' (gb.length.symm.trans m) hb
  obtain ⟨u,pu,hu⟩ := ga.perm px
  obtain ⟨v,pv,hv⟩ := gb.perm py
  have lu := pu.length_eq
  have lv := pv.length_eq
  exact (fy.use hu hv (h.perm pu pv) (by omega) k).reorder (pu.append pv)

theorem finish_five (a : ∀ x ∈ es, Narrow x) (b : ∀ x ∈ os, OddRow x)
    (l : es.length = 2) (m : os.length = 3) (h : Allowed i es os) (k : Nat) :
    Solved k i (es ++ os) := by
  have g : Complete i 2 3 := by cases i; exact full_2_0; exact full_2_1
  exact g.use a b l m h (.inl rfl) k

theorem finish_seven (a : ∀ x ∈ es, Narrow x) (b : ∀ x ∈ os, OddRow x)
    (l : es.length = 6) (m : os.length = 1) (h : Allowed i es os) (k : Nat) :
    Solved k i (es ++ os) := by
  have g : Complete i 6 1 := by cases i; exact full_6_0; exact full_6_1
  exact g.use a b l m h (.inr rfl) k

end GracefulDiam6.SD62.TwoLane.OddDegree

