import GracefulDiam6.Superdock62Phase

/-! Two terminal patterns with the same entrance and exit requirements.
    The first, second and last entries are odd, positive even and odd.
    The middle two are either both odd or a zero and a positive even. -/
namespace GracefulDiam6.SD62.Ranks
open List
namespace Five

private theorem oddD {n x y a : Nat} {ps : List Nat} (h : Reach n x y ps)
    (odd : a % 2 = 1) : Reach n x (y+1) (replicate a x ++ ps) := by
  have hh := h.d.low (a/2)
  rw [show a = 2*(a/2)+1 by omega,
    ← replicate_append_replicate (a := x) (n := 2*(a/2)) (m := 1), append_assoc]
  exact hh

private theorem oddL {n x y a : Nat} {ps : List Nat} (h : Reach n x y ps)
    (odd : a % 2 = 1) : Reach n (x+1) y (replicate a (n-y) ++ ps) := by
  have hh := h.l.high (a/2)
  rw [show a = 2*(a/2)+1 by omega,
    ← replicate_append_replicate (a := n-y) (n := 2*(a/2)) (m := 1), append_assoc]
  exact hh

private theorem across {x b : Nat} {as mid tail : List Nat} (hb : 0 < b ∧ b % 2 = 0) :
    (replicate (b-1) x ++ (as ++ (mid ++ x :: tail))).Perm
      (as ++ (replicate b x ++ (mid ++ tail))) := by
  apply (perm_append_comm_assoc _ _ _).trans
  apply Perm.append_left
  apply ((perm_middle (a := x) (l₁ := mid) (l₂ := tail)).append_left _).trans
  rw [show replicate b x = replicate (b-1) x ++ [x] from
    by rw [show [x] = replicate 1 x by rfl,replicate_append_replicate,
      Nat.sub_add_cancel hb.1],append_assoc]
  exact .refl _

def Center (c d : Nat) : Prop :=
  (c % 2 = 1 ∧ d % 2 = 1) ∨ (c = 0 ∧ 0 < d ∧ d % 2 = 0)

private theorem low (n x y a b c d e : Nat) (i : Bool)
    (ha : a % 2 = 1) (hb : 0 < b ∧ b % 2 = 0) (h : Center c d) (he : e % 2 = 1)
    (hx : 0 < x) :
    Reach n (if i then x-1 else x) (if i then y+1 else y)
      (replicate a x ++ (replicate b (n-(y+1)) ++ (replicate c (x+1) ++
       (replicate d (n-(y+2)) ++ (replicate e (x+2) ++ []))))) := by
  cases i
  · simp only [Bool.false_eq_true,ite_false]
    rw [show b = 2*(b/2-1)+2 by omega]
    apply Reach.oddU _ ha
    rcases h with ⟨hc,hd⟩|⟨rfl,hd⟩
    · have endp := (Reach.stop (n := n) (x := x+1) (y := y+2+1)).oddU hc
      have step := ((oddL endp hd).oddU he).firstTwoHigh (b/2-1) 0
      simp only [Nat.mul_zero,replicate_zero,nil_append] at step
      apply step.reorder
      apply Perm.append_left
      apply (Perm.append_left _ (perm_append_comm_assoc _ _ _)).trans
      apply (perm_append_comm_assoc _ _ _).trans
      exact (perm_append_comm_assoc _ _ _).append_left _
    · rw [replicate_zero,nil_append,show d = 2*(d/2-1)+2 by omega]
      have step := (((Reach.stop (n := n) (x := x+2+2) (y := y+2)).firstTwoHigh
        (d/2-1) 0).oddU he).firstTwoHigh (b/2-1) 0
      simp only [Nat.mul_zero,replicate_zero,nil_append] at step
      exact step.reorder ((perm_append_comm_assoc _ _ _).append_left _)
  · cases x with
    | zero => omega
    | succ t =>
      simp only [ite_true,Nat.add_sub_cancel]
      have ob : (b-1)%2 = 1 := by omega
      rcases h with ⟨hc,hd⟩|⟨rfl,hd⟩
      · have endp := (Reach.stop (n := n) (x := t+1+2) (y := y+1+1)).oddU he
        have step := (((oddD endp.r hc).oddR hd).oddU ha).oddR ob
        apply step.reorder
        apply (Perm.append_left _ (Perm.append_left _ (perm_append_comm_assoc _ _ _))).trans
        simpa only [append_assoc] using across (x := n-(y+1)) (as := replicate a (t+1))
          (mid := replicate c (t+1+1) ++ replicate d (n-(y+2)))
          (tail := replicate e (t+1+2) ++ []) hb
      · rw [replicate_zero,nil_append,show d = 2*(d/2-1)+2 by omega]
        have step := (((oddD (Reach.stop (n := n) (x := t+1+2+1) (y := y+1)).r he).firstTwoHigh
          (d/2-1) 0).oddU ha).oddR ob
        simp only [Nat.mul_zero,replicate_zero,nil_append] at step
        apply step.reorder
        simpa only [append_assoc] using across (x := n-(y+1)) (as := replicate a (t+1))
          (mid := replicate (2*(d/2-1)+2) (n-(y+2)) ++ replicate e (t+1+2)) (tail := []) hb

private theorem high (n x y a b c d e : Nat) (i : Bool)
    (ha : a % 2 = 1) (hb : 0 < b ∧ b % 2 = 0) (h : Center c d) (he : e % 2 = 1)
    (hx : 0 < x) :
    Reach n (if i then y+1 else y) (if i then x-1 else x)
      (replicate a (n-x) ++ (replicate b (y+1) ++ (replicate c (n-(x+1)) ++
       (replicate d (y+2) ++ (replicate e (n-(x+2)) ++ []))))) := by
  cases i
  · simp only [Bool.false_eq_true,ite_false]
    rw [show b = 2*(b/2-1)+2 by omega]
    apply Reach.oddR _ ha
    rcases h with ⟨hc,hd⟩|⟨rfl,hd⟩
    · have endp := (Reach.stop (n := n) (y := x+1) (x := y+2+1)).oddR hc
      have step := ((oddD endp hd).oddR he).firstTwo (b/2-1) 0
      simp only [Nat.mul_zero,replicate_zero,nil_append] at step
      apply step.reorder
      apply Perm.append_left
      apply (Perm.append_left _ (perm_append_comm_assoc _ _ _)).trans
      apply (perm_append_comm_assoc _ _ _).trans
      exact (perm_append_comm_assoc _ _ _).append_left _
    · rw [replicate_zero,nil_append,show d = 2*(d/2-1)+2 by omega]
      have step := (((Reach.stop (n := n) (y := x+2+2) (x := y+2)).firstTwo
        (d/2-1) 0).oddR he).firstTwo (b/2-1) 0
      simp only [Nat.mul_zero,replicate_zero,nil_append] at step
      exact step.reorder ((perm_append_comm_assoc _ _ _).append_left _)
  · cases x with
    | zero => omega
    | succ t =>
      simp only [ite_true,Nat.add_sub_cancel]
      have ob : (b-1)%2 = 1 := by omega
      rcases h with ⟨hc,hd⟩|⟨rfl,hd⟩
      · have endp := (Reach.stop (n := n) (y := t+1+2) (x := y+1+1)).oddR he
        have step := (((oddL endp.u hc).oddU hd).oddR ha).oddU ob
        apply step.reorder
        apply (Perm.append_left _ (Perm.append_left _ (perm_append_comm_assoc _ _ _))).trans
        simpa only [append_assoc] using across (x := y+1) (as := replicate a (n-(t+1)))
          (mid := replicate c (n-(t+1+1)) ++ replicate d (y+2))
          (tail := replicate e (n-(t+1+2)) ++ []) hb
      · rw [replicate_zero,nil_append,show d = 2*(d/2-1)+2 by omega]
        have step := (((oddL (Reach.stop (n := n) (y := t+1+2+1) (x := y+1)).u he).firstTwo
          (d/2-1) 0).oddR ha).oddU ob
        simp only [Nat.mul_zero,replicate_zero,nil_append] at step
        apply step.reorder
        simpa only [append_assoc] using across (x := y+1) (as := replicate a (n-(t+1)))
          (mid := replicate (2*(d/2-1)+2) (y+2) ++ replicate e (n-(t+1+2))) (tail := []) hb

/-- Normal entrance URRULU or URRURR, displaced entrance RURDRU or RURRDR.
    At even ranks interchange the two coordinates. -/
theorem terminal (n k a b c d e : Nat) (i : Bool)
    (ha : a % 2 = 1) (hb : 0 < b ∧ b % 2 = 0) (h : Center c d) (he : e % 2 = 1)
    (hk : 0 < k) : Phase n k i [a,b,c,d,e] := by
  have law : (∃ t, k = 2*t+1) ∨ (∃ t, k = 2*t+2) := by
    by_cases p : k%2 = 0
    · exact .inr ⟨k/2-1,by omega⟩
    · exact .inl ⟨k/2,by omega⟩
  rcases law with ⟨t,rfl⟩|⟨t,rfl⟩
  · have g := low n (t+1) t a b c d e i ha hb h he (by omega)
    cases i <;> simp only [Phase,Chain,charges,ite_true,Bool.false_eq_true,ite_false,
      show ¬(2*t+1)%2 = 0 by omega,show (2*t+1+1)/2 = t+1 by omega,
      show (2*t+1)/2 = t by omega,Nat.add_sub_cancel] at g ⊢ <;>
      simpa only [label,show ¬(2*t+1)%2 = 0 by omega,
        show (2*t+1+1)%2 = 0 by omega,show ¬(2*t+1+1+1)%2 = 0 by omega,
        show (2*t+1+1+1+1)%2 = 0 by omega,show ¬(2*t+1+1+1+1+1)%2 = 0 by omega,
        ite_false,ite_true,show (2*t+1)/2 = t by omega, show (2*t+1+1)/2 = t+1 by omega,
        show (2*t+1+1+1)/2 = t+1 by omega,show (2*t+1+1+1+1)/2 = t+2 by omega,
        show (2*t+1+1+1+1+1)/2 = t+2 by omega,Nat.add_comm 1] using g
  · have g := high n (t+1) (t+1) a b c d e i ha hb h he (by omega)
    cases i <;> simp only [Phase,Chain,charges,ite_true,Bool.false_eq_true,ite_false,
      show (2*t+2)%2 = 0 by omega,show (2*t+2+1)/2 = t+1 by omega,
      show (2*t+2)/2 = t+1 by omega,Nat.add_sub_cancel] at g ⊢ <;>
      simpa only [label,show (2*t+2)%2 = 0 by omega,
        show ¬(2*t+2+1)%2 = 0 by omega,show (2*t+2+1+1)%2 = 0 by omega,
        show ¬(2*t+2+1+1+1)%2 = 0 by omega,show (2*t+2+1+1+1+1)%2 = 0 by omega,
        ite_false,ite_true,show (2*t+2)/2 = t+1 by omega, show (2*t+2+1)/2 = t+1 by omega,
        show (2*t+2+1+1)/2 = t+2 by omega,show (2*t+2+1+1+1)/2 = t+2 by omega,
        show (2*t+2+1+1+1+1)/2 = t+3 by omega,Nat.add_comm 1] using g

end Five
end GracefulDiam6.SD62.Ranks
