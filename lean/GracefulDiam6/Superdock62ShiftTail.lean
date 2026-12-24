import GracefulDiam6.Superdock62Phase

/-! One positive even charge in the displaced state. An odd host
    opens the neighbouring line. The remaining hosts use two or three
    empty positions to match the translated staircase. -/
namespace GracefulDiam6.SD62.Ranks
namespace ShiftTail
open List

private def Translated (ws : List Nat) : Prop :=
  ∀ n i, Reach n i (i+2) (charges n (2*i+1) ws) ∧
    Reach n (i+3) i (charges n (2*i+2) ws)

private theorem blank {ws : List Nat} (h : ∀ w ∈ ws, w = 0) (n k : Nat) :
    charges n k ws = [] := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    rw [charges,h w (by simp),replicate_zero,nil_append,ih (fun x hx => h x (by simp [hx]))]

private theorem seed (a : Nat) (ha : a % 2 = 1) {tail : List Nat}
    (h : ∀ v ∈ tail, v = 0) : Translated (0 :: 0 :: 0 :: a :: tail) := by
  intro n i
  constructor
  · simp only [charges,replicate_zero,nil_append,blank h]
    rw [show label n (2*i+1+1+1+1) = n-(i+2) by unfold label; split <;> omega]
    exact Reach.stop.oddR ha
  · simp only [charges,replicate_zero,nil_append,blank h]
    rw [show label n (2*i+2+1+1+1) = i+3 by unfold label; split <;> omega]
    exact Reach.stop.oddU ha

private theorem step (a b c : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) {tail : List Nat}
    (h : Translated (c :: 0 :: tail)) :
    Translated (a :: 0 :: c :: b :: tail) := by
  intro n i
  obtain ⟨lo,hi⟩ := h n (i+1)
  constructor
  · rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega,charges,charges,replicate_zero,nil_append] at lo
    have move := (lo.oddU ha).oddR hb
    rw [charges,charges,charges,charges,replicate_zero,nil_append,
      show label n (2*i+1) = i+1 by unfold label; split <;> omega,
      show label n (2*i+1+1+1+1) = n-(i+2) by unfold label; split <;> omega]
    apply move.reorder
    refine (perm_append_comm_assoc _ _ _).trans ?_
    exact (perm_append_comm_assoc _ _ _).append_left _
  · rw [show 2*(i+1)+2 = 2*i+2+1+1 by omega,charges,charges,replicate_zero,nil_append] at hi
    have move := (hi.oddR ha).oddU hb
    rw [charges,charges,charges,charges,replicate_zero,nil_append,
      show label n (2*i+2) = n-(i+1) by unfold label; split <;> omega,
      show label n (2*i+2+1+1+1) = i+3 by unfold label; split <;> omega]
    apply move.reorder
    refine (perm_append_comm_assoc _ _ _).trans ?_
    exact (perm_append_comm_assoc _ _ _).append_left _

private theorem openEven (v a b d : Nat) (hv : 0 < v ∧ v % 2 = 0) (ha : a % 2 = 1)
    (hd : d % 2 = 0) {ws : List Nat} (ready : Translated (b :: 0 :: ws)) (n k : Nat) (hk : 0 < k) :
    Phase n k true (v :: a :: b :: d :: ws) := by
  rw [show v = 2*(v/2-1)+2 by omega]
  rcases (show (∃ t, k = 2*t+1) ∨ (∃ t, k = 2*t+2) by
    by_cases h : k%2 = 0
    · exact .inr ⟨k/2-1,by omega⟩
    · exact .inl ⟨k/2,by omega⟩) with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have act := (ready n (t+1)).1
    rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega] at act
    have pay := (act.firstTwo (v/2-1) (d/2)).oddR ha (y := t+1)
    rw [show 2*(d/2) = d by omega] at pay
    simp only [charges,replicate_zero,nil_append] at pay
    unfold Phase
    simp only [ite_true,show ¬ (2*t+1)%2 = 0 by omega,ite_false,
      show (2*t+1)/2 = t by omega,charges]
    rw [show label n (2*t+1) = t+1 by unfold label; split <;> omega,
      show label n (2*t+1+1) = n-(t+1) by unfold label; split <;> omega,
      show label n (2*t+1+1+1+1) = n-(t+1+1) by unfold label; split <;> omega]
    apply pay.reorder
    refine (perm_append_comm_assoc _ _ _).trans ?_
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact perm_append_comm_assoc _ _ _
  · have act := (ready n (t+1)).2
    rw [show 2*(t+1)+2 = 2*t+2+1+1 by omega] at act
    have pay := (act.firstTwoHigh (v/2-1) (d/2)).oddU ha (x := t+2)
    rw [show 2*(d/2) = d by omega] at pay
    simp only [charges,replicate_zero,nil_append] at pay
    unfold Phase
    simp only [ite_true,show (2*t+2)%2 = 0 by omega,show (2*t+2)/2 = t+1 by omega,
      Nat.add_sub_cancel,charges]
    rw [show label n (2*t+2) = n-(t+1) by unfold label; split <;> omega,
      show label n (2*t+2+1) = t+2 by unfold label; split <;> omega,
      show label n (2*t+2+1+1+1) = t+2+1 by unfold label; split <;> omega]
    apply pay.reorder
    refine (perm_append_comm_assoc _ _ _).trans ?_
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact perm_append_comm_assoc _ _ _

variable {α : Type} (f : α → Nat)

private theorem arrange (xs zs : List α)
    (odd : ∀ x ∈ xs, f x % 2 = 1) (empty : ∀ z ∈ zs, f z = 0)
    (enough : 2 + xs.length % 2 ≤ zs.length) :
    ∃ a z ts, (a :: z :: ts).Perm (xs ++ zs) ∧ f z = 0 ∧
      Translated (f a :: 0 :: ts.map f) := by
  match xs with
  | [] =>
    match zs with
    | [] | [_] => simp at enough
    | a :: b :: zs =>
      refine ⟨a,b,zs,.refl _,empty b (by simp),?_⟩
      have h : ∀ v ∈ f a :: 0 :: zs.map f, v = 0 := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | h
        · exact empty a (by simp)
        rcases List.mem_cons.mp h with rfl | h
        · rfl
        obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
        exact empty u (by simp [m])
      intro n i
      rw [blank h,blank h]
      exact ⟨Reach.stop,Reach.stop⟩
  | [a] =>
    match zs with
    | [] | [_] | [_,_] => simp at enough
    | z :: w :: u :: zs =>
      refine ⟨z,w,u :: a :: zs,?_,empty w (by simp),?_⟩
      · exact (List.perm_middle (l₁ := [z,w,u]) (l₂ := zs))
      rw [empty z (by simp),map_cons,empty u (by simp),map_cons]
      apply seed _ (odd a (by simp))
      intro v hv
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
      exact empty t (by simp [ht])
  | a :: b :: xs =>
    obtain ⟨c,z,ts,p,hz,move⟩ := arrange xs zs
      (fun u hu => odd u (by simp [hu])) empty (by simp only [length_cons] at enough; omega)
    refine ⟨a,z,c :: b :: ts,?_,hz,?_⟩
    · apply Perm.cons
      apply (List.perm_middle (l₁ := [z,c]) (l₂ := ts)).trans
      exact ((Perm.swap _ _ _).trans p).cons b
    rw [map_cons,map_cons]
    exact step _ _ _ (odd a (by simp)) (odd b (by simp)) move

/-- Start in the displaced corner. Only two zeros are needed for an odd
    number of odd hosts. Three suffice for an even positive number. -/
theorem displaced (xs zs : List α) (odd : ∀ x ∈ xs, f x % 2 = 1)
    (empty : ∀ z ∈ zs, f z = 0) (pos : 0 < xs.length)
    (enough : 3 ≤ zs.length + xs.length % 2) (v : Nat) (hv : 0 < v ∧ v % 2 = 0) :
    ∃ us : List α, us.Perm (xs ++ zs) ∧
      ∀ n k, 0 < k → Phase n k true (v :: us.map f) := by
  cases xs with
  | nil => simp at pos
  | cons x xs =>
    obtain ⟨a,z,ts,p,hz,move⟩ := arrange f xs zs
      (fun u hu => odd u (by simp [hu])) empty (by rw [length_cons] at enough; omega)
    refine ⟨_,p.cons x,?_⟩
    simp only [map_cons,hz]
    exact openEven _ _ _ 0 hv (odd x (by simp)) rfl move

theorem skip (n k a : Nat) (ha : a % 2 = 1) : Phase n k true [0,a] := by
  unfold Phase
  rw [charges,charges,charges,List.replicate_zero,List.nil_append]
  simp only [ite_true]
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h,ite_eq_left h,show label n (k+1) = k/2+1 by unfold label; split <;> omega]
    exact Reach.oddU Reach.stop ha
  · rw [ite_eq_right h,ite_eq_right h,show label n (k+1) = n-(k/2+1) by unfold label; split <;> omega]
    exact Reach.oddR Reach.stop ha

/-- A second even quota can be spent at the endpoint of the path. -/
private theorem endPair (c b : Nat) (hc : c % 2 = 0) (hb : b % 2 = 1) :
    Translated [c,0,0,b] := by
  intro n i
  have e : 2*(c/2) = c := by omega
  constructor
  · simp only [charges, replicate_zero, nil_append]
    rw [show label n (2*i+1) = i+1 by unfold label; split <;> omega,
        show label n (2*i+1+1+1+1) = n-(i+2) by unfold label; split <;> omega]
    have t : Reach n (i+1) (i+2) (replicate c (i+1) ++ []) := by
      simpa only [e] using (Reach.stop (n := n) (x := i+1) (y := i+2)).low (c/2)
    exact (t.oddR hb).reorder (perm_append_comm_assoc _ _ _)
  · simp only [charges, replicate_zero, nil_append]
    rw [show label n (2*i+2) = n-(i+1) by unfold label; split <;> omega,
        show label n (2*i+2+1+1+1) = i+3 by unfold label; split <;> omega]
    have t : Reach n (i+3) (i+1) (replicate c (n-(i+1)) ++ []) := by
      simpa only [e] using (Reach.stop (n := n) (x := i+3) (y := i+1)).high (c/2)
    exact (t.oddU hb).reorder (perm_append_comm_assoc _ _ _)

private theorem extend (ms tail : List Nat) (even : ms.length % 2 = 0)
    (odd : ∀ v ∈ ms, v % 2 = 1)
    (base : ∀ d, d % 2 = 1 → Translated (d :: 0 :: tail))
    (a : Nat) (ha : a % 2 = 1) : Translated (a :: 0 :: (ms ++ tail)) := by
  match ms with
  | [] => exact base a ha
  | [_] => simp at even
  | c :: b :: xs =>
    exact step a b c ha (odd b (by simp))
      (extend xs tail (by simp only [length_cons] at even; omega)
        (fun v m => odd v (by simp [m])) base c (odd c (by simp)))

/-- Three even positions, of which only the last must be empty.
    This also covers the boundary with only two odd hosts. -/
theorem short (v a d c b : Nat)
    (hv : 0 < v ∧ v % 2 = 0) (ha : a % 2 = 1)
    (hd : d % 2 = 0) (hc : c % 2 = 0) (hb : b % 2 = 1)
    (n k : Nat) (hk : 0 < k) : Phase n k true [v,a,c,d,0,b] :=
  openEven v a c d hv ha hd (endPair c b hc hb) n k hk

theorem three (v a f d c t b : Nat) (ms : List Nat)
    (hv : 0 < v ∧ v % 2 = 0) (ha : a % 2 = 1) (hf : f % 2 = 1)
    (hd : d % 2 = 0) (hc : c % 2 = 0) (ht : t % 2 = 1) (hb : b % 2 = 1)
    (even : ms.length % 2 = 0) (odd : ∀ w ∈ ms, w % 2 = 1)
    (n k : Nat) (hk : 0 < k) : Phase n k true (v :: a :: f :: d :: (ms ++ [c,t,0,b])) :=
  openEven v a f d hv ha hd (extend ms _ even odd
    (fun i hi => step i t c hi ht (endPair c b hc hb)) f hf) n k hk

theorem split (v a f d b : Nat) (ms : List Nat)
    (hv : 0 < v ∧ v % 2 = 0) (ha : a % 2 = 1) (hf : f % 2 = 1)
    (hd : d % 2 = 0) (hb : b % 2 = 1)
    (even : ms.length % 2 = 0) (odd : ∀ w ∈ ms, w % 2 = 1)
    (n k : Nat) (hk : 0 < k) : Phase n k true (v :: a :: f :: d :: (ms ++ [0,b])) :=
  openEven v a f d hv ha hd (extend ms _ even odd
    (fun i hi => step i b 0 hi hb (fun _ _ => ⟨.stop,.stop⟩)) f hf) n k hk

end ShiftTail
end GracefulDiam6.SD62.Ranks
