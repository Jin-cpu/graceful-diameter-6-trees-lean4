import GracefulDiam6.SD62Slide

/-! Simultaneous redistribution from one parent. A pair of child labels
with sum q + b changes parent from b to q by exchanging two edge weights.
The certificate keeps multiplicities of parents, labels and weights. -/

namespace GracefulDiam6.SD62.Slide
open List

abbrev Edge := Nat × Nat
def cost (e : Edge) := natDist e.2 e.1
def Deposit (qs vs ws : List Nat) : Prop :=
  ∃ es : List Edge, (es.map Prod.fst).Perm qs ∧ (es.map Prod.snd).Perm vs ∧
    (es.map cost).Perm ws

def atHost (b : Nat) (vs : List Nat) := vs.map (fun v => natDist v b)

variable {b p a c : Nat} {qs vs ws rs ts us : List Nat}

theorem Deposit.perm (h : Deposit qs vs ws) (i : qs.Perm rs) (j : vs.Perm ts)
    (k : ws.Perm us) : Deposit rs ts us := by
  obtain ⟨es,g,x,y⟩ := h
  exact ⟨es,g.trans i,x.trans j,y.trans k⟩

theorem Deposit.join (h : Deposit qs vs ws) (g : Deposit rs ts us) :
    Deposit (qs ++ rs) (vs ++ ts) (ws ++ us) := by
  obtain ⟨es,o,x,y⟩ := h
  obtain ⟨fs,f,u,v⟩ := g
  exact ⟨es++fs,by rw [map_append]; exact o.append f,
    by rw [map_append]; exact x.append u,by rw [map_append]; exact y.append v⟩

theorem Deposit.keep (b : Nat) (vs : List Nat) :
    Deposit (replicate vs.length b) vs (atHost b vs) := by
  refine ⟨vs.map (fun v => (b,v)),?_,?_,?_⟩ <;> simp [cost,atHost,Function.comp_def,map_const']

theorem exchange {q : Nat} (sum : a+c = q+b) : natDist a q = natDist c b := by
  unfold natDist
  split <;> split <;> omega

theorem pairs {cs : List Choice} {f g : Nat → Nat}
    (h : ∀ s ∈ cs, f s.x + g s.y = s.q+b) :
    Deposit (cs.map Choice.q ++ cs.map Choice.q)
      ((cs.map Choice.x).map f ++ (cs.map Choice.y).map g)
      (atHost b ((cs.map Choice.x).map f ++ (cs.map Choice.y).map g)) := by
  let left := fun s : Choice => (s.q,f s.x)
  let right := fun s : Choice => (s.q,g s.y)
  refine ⟨cs.map left ++ cs.map right,?_,?_,?_⟩
  · simp [left,right,Function.comp_def]
  · simp [left,right,Function.comp_def]
  · unfold atHost
    rw [map_append,map_append]
    apply Perm.trans _ perm_append_comm
    apply Perm.append
    · simp only [map_map]
      apply Perm.of_eq
      apply map_congr_left
      exact fun s m => exchange (h s m)
    · simp only [map_map]
      apply Perm.of_eq
      apply map_congr_left
      intro s m
      exact exchange ((Nat.add_comm _ _).trans (h s m))

theorem Match.deposit {xs ys : List Nat} {f g : Nat → Nat}
    (matchers : Match p qs xs ys)
    (sum : ∀ q ∈ qs, ∀ x ∈ xs, ∀ y ∈ ys, p+x = q+y → f x + g y = q+b) :
    Deposit (qs ++ qs ++ replicate (xs.length+ys.length-2*qs.length) b)
      (xs.map f ++ ys.map g) (atHost b (xs.map f ++ ys.map g)) := by
  obtain ⟨cs,l,r,hq,hx,hy,w⟩ := matchers
  have core : ∀ s ∈ cs, f s.x + g s.y = s.q+b := by
    intro s m
    exact sum _ (hq.subset (mem_map_of_mem m))
      _ (hx.subset (mem_append_left _ (mem_map_of_mem m)))
      _ (hy.subset (mem_append_left _ (mem_map_of_mem m))) (w s m)
  have pay := (pairs core).join (Deposit.keep b (l.map f ++ r.map g))
  have len := hq.length_eq
  have lx := hx.length_eq
  have ly := hy.length_eq
  simp only [length_append,length_map] at len lx ly pay
  have z : l.length + r.length = xs.length + ys.length - 2*qs.length := by omega
  rw [z] at pay
  have sh : ((cs.map Choice.x).map f ++ (cs.map Choice.y).map g ++
      (l.map f ++ r.map g)).Perm (xs.map f ++ ys.map g) := by
    have j := (hx.map f).append (hy.map g)
    simp only [map_append,append_assoc] at j ⊢
    exact ((perm_append_comm_assoc _ _ _).append_left _).trans j
  apply pay.perm ((hq.append hq).append_right _) sh
  simpa only [atHost,map_append] using sh.map (fun v => natDist v b)

def bands (l r m : Nat) :=
  (range m).map (fun i => l+i) ++ (range m).map (fun i => r-i)

/-- The reserve costs two leaves per unit of maximum displacement.
The endpoints of the two lists have the same sum as the two hosts. -/
theorem transfer {l r d : Nat} (bound : ∀ q ∈ qs, p ≤ q+d ∧ q ≤ p+d)
    (ends : l+r = p+b) (space : l + 2*(qs.length+d) ≤ r+1) :
    Deposit (qs ++ qs ++ replicate (2*d) b)
      (bands l r (qs.length+d)) (atHost b (bands l r (qs.length+d))) := by
  have z := (shared bound).deposit (f := fun i => l+i) (g := fun i => r-i)
    (b := b) (fun q _ x _ y m eq => by have := mem_range.mp m; omega)
  simp only [length_range] at z
  rw [show qs.length+d+(qs.length+d)-2*qs.length = 2*d by omega] at z
  exact z

end GracefulDiam6.SD62.Slide
