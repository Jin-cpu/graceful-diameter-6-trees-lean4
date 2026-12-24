import GracefulDiam6.SD62Prefix
import GracefulDiam6.SD62Fan

/-! Two reservations suffice. If an odd star occurs, keep one such row
and, when possible, a row other than a single odd star. Otherwise keep
up to two long rows. The last odd row is selected by the pivot parity. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree.Recall
open List Prefix Flex
variable {a b x y z : List Nat} {rs os ps ss ts : Rows} {i : Bool} {j k n m : Nat}
variable {q : Kind} {qs cs ds : List Kind}

def Light (x : List Nat) := x.length = 1 ∧ e x = 0
def Plain (x : List Nat) := x.length = 1 ∧ o x = 0
def long (rs : Rows) := (rs.filter (fun x => x.length != 1)).length
def Guard (os ps : Rows) :=
  ((∀ x ∈ os, Light x) → ∀ x ∈ ps, Light x) ∧
  ((∀ x ∈ os, o x = 0) → long os ≤ 1 → ∀ x ∈ ps, Plain x)

theorem Guard.perm (h : Guard os ps) (p : ss.Perm os) : Guard ss ps := by
  have l : long ss = long os := (p.filter _).length_eq
  exact ⟨fun g => h.1 (fun x m => g x (p.mem_iff.mpr m)),
    fun g z => h.2 (fun x m => g x (p.mem_iff.mpr m)) (l ▸ z)⟩

theorem choose (P : List Nat → Prop) (h : 0 < rs.length) :
    ∃ x t, (x::t).Perm rs ∧ (P x → ∀ y ∈ rs, P y) := by
  by_cases yes : ∀ y ∈ rs, P y
  · obtain ⟨x,s,rfl⟩ := exists_cons_of_length_pos h
    exact ⟨x,s,.refl _,fun _ => yes⟩
  have no : ∃ y ∈ rs, ¬ P y := by
    apply Classical.byContradiction
    exact fun a => yes (fun y m => Classical.byContradiction (fun n => a ⟨y,m,n⟩))
  obtain ⟨y,m,n⟩ := no
  exact ⟨y,rs.erase y,(perm_cons_erase m).symm,fun g => (n g).elim⟩

theorem last (h : ∀ x ∈ rs, OddRow x) (len : rs.length = 2*n+1) :
    ∃ z t, (z::t).Perm rs ∧ toll t%2 = 0 := by
  induction n generalizing rs with
  | zero =>
    obtain ⟨z,rfl⟩ := length_eq_one_iff.mp (show rs.length = 1 by omega)
    exact ⟨z,[],.refl _,rfl⟩
  | succ n ih =>
    obtain ⟨a,s,rfl⟩ := exists_cons_of_length_pos (show 0 < rs.length by omega)
    obtain ⟨b,v,rfl⟩ := exists_cons_of_length_pos
      (show 0 < s.length by simp only [length_cons] at len; omega)
    obtain ⟨c,w,rfl⟩ := exists_cons_of_length_pos
      (show 0 < v.length by simp only [length_cons] at len; omega)
    obtain ⟨x,y,t,p,f⟩ := three_pivots a b c w
    have g : ∀ r ∈ x::y::t, OddRow r := fun r m => h _ (p.mem_iff.mp m)
    simp only [forall_mem_cons] at g
    have card := p.length_eq.trans len
    simp only [length_cons] at card
    obtain ⟨z,u,q,m⟩ := ih g.2.2 (by omega)
    have charge := (same g.1 g.2.1).mp f
    exact ⟨z,x::y::u,((perm_middle (l₁ := [x,y])).symm.trans
      (.cons _ (.cons _ q))).trans p,by rw [Prefix.cons,Prefix.cons]; omega⟩

theorem keep (h : ∀ x ∈ rs, OddRow x) (len : rs.length = 2*n+3) :
    ∃ os ps, (os ++ ps).Perm rs ∧ os.length = 3 ∧ toll ps%2 = 0 ∧ Guard os ps := by
  by_cases pure : ∀ x ∈ rs, o x = 0
  · obtain ⟨x,s,p,px⟩ := choose Plain (by omega : 0 < rs.length)
    have ls := p.length_eq.trans len
    rw [length_cons] at ls
    obtain ⟨y,v,q,py⟩ := choose Plain (by omega : 0 < s.length)
    have lv := q.length_eq
    rw [length_cons] at lv
    have r := (Perm.cons x q).trans p
    obtain ⟨z,t,w,m⟩ := last (rs := v) (n := n) (fun a b =>
      h _ (r.mem_iff.mp (by simp [b]))) (by omega)
    have u := (Perm.cons x (Perm.cons y w)).trans r
    have ox := pure x (u.mem_iff.mp mem_cons_self)
    have oy := pure y (u.mem_iff.mp (by simp))
    refine ⟨[x,y,z],t,u,rfl,m,?_,?_⟩
    · intro g
      obtain ⟨a,b⟩ := g x mem_cons_self
      have := counts x
      omega
    · intro _ size a b
      by_cases one : x.length = 1
      · exact px ⟨one,ox⟩ _ (u.mem_iff.mp (by simp [b]))
      by_cases two : y.length = 1
      · exact py ⟨two,oy⟩ _ (q.mem_iff.mp (mem_cons_of_mem _ (w.mem_iff.mp (mem_cons_of_mem _ b))))
      simp [long,one,two] at size
  · obtain ⟨x,s,p,px⟩ := choose (fun x => o x = 0) (by omega : 0 < rs.length)
    have ls := p.length_eq.trans len
    rw [length_cons] at ls
    obtain ⟨y,v,q,py⟩ := choose Light (by omega : 0 < s.length)
    have lv := q.length_eq
    rw [length_cons] at lv
    have r := (Perm.cons x q).trans p
    obtain ⟨z,t,w,m⟩ := last (rs := v) (n := n) (fun a b =>
      h _ (r.mem_iff.mp (by simp [b]))) (by omega)
    have u := (Perm.cons x (Perm.cons y w)).trans r
    refine ⟨[x,y,z],t,u,rfl,m,?_,?_⟩
    · exact fun g a b => py (g y (by simp)) a
        (q.mem_iff.mp (mem_cons_of_mem _ (w.mem_iff.mp (mem_cons_of_mem _ b))))
    · exact fun g => (pure (px (g x mem_cons_self))).elim

end GracefulDiam6.SD62.TwoLane.OddDegree.Recall
