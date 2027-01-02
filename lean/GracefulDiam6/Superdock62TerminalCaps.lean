import GracefulDiam6.Superdock62Grid

/-! Bijection certificates for the 13 terminal cap families and bridges to `SD62.Filled`. -/
namespace GracefulDiam6.SD62
open List

/-! A coverage certificate suffices when the target has no repetitions and
the lengths agree. This also handles the empty bands at endpoints. -/
private theorem cover {α : Type} {xs ys : List α} (len : xs.length = ys.length)
    (nd : ys.Nodup) (hit : ∀ z ∈ ys, z ∈ xs) : xs.Perm ys := by
  classical
  induction ys generalizing xs with
  | nil => simp at len; simp [len]
  | cons a ys ih =>
    have ha := hit a (mem_cons_self ..)
    obtain ⟨hn, hd⟩ := nodup_cons.mp nd
    apply Perm.symm
    refine cons_perm_iff_perm_erase.mpr ⟨ha, (ih ?_ hd ?_).symm⟩
    · rw [length_erase_of_mem ha, len, length_cons]; omega
    · intro z hz
      exact (mem_erase_of_ne (by rintro rfl; contradiction)).mpr (hit z (mem_cons_of_mem _ hz))

private theorem up1 {n x : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i = f 0 + i) :
    x ∈ (range n).map f ↔ f 0 ≤ x ∧ x < f 0 + n := by
  simp only [mem_map, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; specialize h i hi; omega
  · intro hx; exact ⟨x - f 0, by omega, by rw [h _ (by omega)]; omega⟩

private theorem up2 {n x : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i = f 0 + 2*i) :
    x ∈ (range n).map f ↔ f 0 ≤ x ∧ x < f 0 + 2*n ∧ x % 2 = f 0 % 2 := by
  simp only [mem_map, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; specialize h i hi; omega
  · intro hx; exact ⟨(x - f 0)/2, by omega, by rw [h _ (by omega)]; omega⟩

private theorem up4 {n x : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i = f 0 + 4*i) :
    x ∈ (range n).map f ↔ f 0 ≤ x ∧ x < f 0 + 4*n ∧ x % 4 = f 0 % 4 := by
  simp only [mem_map, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; specialize h i hi; omega
  · intro hx; exact ⟨(x - f 0)/4, by omega, by rw [h _ (by omega)]; omega⟩

private theorem ndMap {α : Type} {n : Nat} {f : Nat → α}
    (h : ∀ i j, f i = f j → i = j) : ((range n).map f).Nodup := by
  rw [Nodup, pairwise_map]
  exact Pairwise.imp (fun hn he => hn (h _ _ he)) (nodup_range (n := n))

private theorem eraseMem {s n i x : Nat} :
    x ∈ (range' s n).erase i ↔ x ≠ i ∧ s ≤ x ∧ x < s + n := by
  rw [(nodup_range' 1).mem_erase_iff, mem_range'_1]

private theorem eraseZero {n i x : Nat} :
    x ∈ (range n).erase i ↔ x ≠ i ∧ x < n := by
  rw [nodup_range.mem_erase_iff, mem_range]

private theorem liftHit {α β γ : Type} {ps : List α} {f : α → β} {ys : List β}
    (h : (ps.map f).Perm ys) (y : β) (hy : y ∈ ys) {g : α → γ} {x : γ}
    (e : ∀ p ∈ ps, f p = y → g p = x) : x ∈ ps.map g := by
  obtain ⟨p,hp,he⟩ := mem_map.mp (h.symm.subset hy)
  exact mem_map.mpr ⟨p,hp,e p hp he⟩

private theorem proj {α β : Type} {ps : List α} {f : α → β} {ys : List β}
    (h : (ps.map f).Perm ys) {p : α} (hp : p ∈ ps) : f p ∈ ys :=
  h.subset (mem_map.mpr ⟨p,hp,rfl⟩)

set_option maxHeartbeats 2000000

local macro "bands" : tactic => `(tactic|
  simp (disch := (intro i hi; omega)) only
    [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
     List.mem_append, List.mem_cons, List.not_mem_nil, up1, up2, up4, eraseMem, eraseZero,
     List.mem_range'_1, List.mem_range, or_false])

local macro "uniqueBands" : tactic => `(tactic|
  (simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, or_false, not_false_eq_true,
     List.not_mem_nil, List.mem_map, List.mem_range, List.mem_range'_1]
   repeat' first | apply And.intro
                 | apply ndMap; intros; omega
                 | exact List.nodup_range' 1
                 | exact List.nodup_nil
                 | exact True.intro
                 | intros; omega))

def solveEqBlock (n : Nat) : List (Nat × Nat) :=
  [(1,2), if n % 2 = 1 then (n-1,n) else (n,n-1)] ++
  (range ((n-2)/2)).map (fun i => (2+2*i,4+2*i)) ++
  (range ((n-1)/2)).map (fun i => (3+2*i,1+2*i))

theorem solveEqBlock_bijective (n : Nat) (hn : 3 ≤ n) :
    let ps := solveEqBlock n
    (ps.map Prod.fst).Perm (range' 1 n) ∧
    (ps.map Prod.snd).Perm (range' 1 n) ∧
    (ps.map fun (t,k) => t+k).Perm
      ([3, 2*n-1] ++ (range (n-2)).map fun j => 4+2*j) := by
  dsimp only [solveEqBlock]
  split <;> refine ⟨cover ?_ (nodup_range' 1) ?_, cover ?_ (nodup_range' 1) ?_, cover ?_ ?_ ?_⟩
  all_goals first
    | simp only [length_append, length_map, length_range, length_range', length_cons, length_nil]; omega
    | intro z; bands; omega
    | uniqueBands

/-! The five PQ branches. The second component of the measure decreases on
reflection; peeling decreases the first component. -/
def solvePQBlock (m p : Nat) : List (Nat × Nat) :=
  if p = 0 then (range m).map fun x => (x,x+1)
  else if m-p = 0 then (range m).map fun i => (i+1,i+1)
  else if m-p < p then (solvePQBlock m (m-p)).map fun (x,y) => (m-x,m+1-y)
  else if p = m-p then
    (range p).map (fun x => (x,x+2)) ++
    (range (m-p-1)).map (fun i => (p+1+i,p+2+i)) ++ [(m,1)]
  else
    (range p).map (fun i => (m-p+1+i,m-p+i)) ++
    (m-p-1-p,m) :: solvePQBlock (m-p-1) p
termination_by (m,p)
decreasing_by all_goals simp_wf; omega

local macro "lens" : tactic => `(tactic|
  (simp only [List.length_append, List.length_map, List.length_range, List.length_range',
    List.length_cons, List.length_nil] <;> omega))

private theorem pqND (m p : Nat) :
    (((range p).map fun j => 2*j+2) ++
    ((range (m-p)).map fun j => 2*p+1+2*j)).Nodup := by uniqueBands

theorem solvePQBlock_bijective (m p : Nat) (hp : p ≤ m) :
    let ps := solvePQBlock m p
    (ps.map Prod.fst).Perm ((range (m+1)).erase (m-p)) ∧
    (ps.map Prod.snd).Perm (range' 1 m) ∧
    (ps.map fun (x,y) => x+y).Perm
      ((range p |>.map fun j => 2*j+2) ++ (range (m-p) |>.map fun j => 2*p+1+2*j)) := by
  dsimp only
  rw [solvePQBlock]
  have el : ((range (m+1)).erase (m-p)).length = m := by
    rw [length_erase_of_mem (by simp; omega), length_range]; omega
  refine ⟨cover ?_ (nodup_range.erase _) ?_, cover ?_ (nodup_range' 1) ?_, cover ?_ (pqND m p) ?_⟩
  all_goals
    split
    · first | rw [el]; lens | lens | intro z; bands; omega
    split
    · first | rw [el]; lens | lens | intro z; bands; omega
    split
    · obtain ⟨hx,hy,hs⟩ := solvePQBlock_bijective m (m-p) (by omega)
      have hl := hy.length_eq
      simp only [length_map, length_range'] at hl
      first
      | rw [el]; lens
      | lens
      | intro z hz; rw [map_map]
        first
        | rw [eraseZero] at hz
          refine liftHit hx (m-z) ?_ ?_
          · bands; omega
          · rintro ⟨a,b⟩ _ he; dsimp at he ⊢; omega
        | rw [mem_range'_1] at hz
          refine liftHit hy (m+1-z) ?_ ?_
          · bands; omega
          · rintro ⟨a,b⟩ _ he; dsimp at he ⊢; omega
        | refine liftHit hs (2*m+1-z) ?_ ?_
          · revert hz; bands; omega
          · rintro ⟨a,b⟩ ha he
            have u := proj hx ha
            have v := proj hy ha
            rw [eraseZero] at u
            rw [mem_range'_1] at v
            dsimp at he u v ⊢; revert hz; bands; omega
    split
    · first | rw [el]; lens | lens | intro z; bands; omega
    obtain ⟨hx,hy,hs⟩ := solvePQBlock_bijective (m-p-1) p (by omega)
    have hl := hy.length_eq
    simp only [length_map, length_range'] at hl
    first
    | rw [el]; lens
    | lens
    | intro z; simp only [map_append, map_cons, mem_append, mem_cons, hx.mem_iff, hy.mem_iff, hs.mem_iff]; bands; omega
termination_by (m,p)
decreasing_by all_goals simp_wf; omega

private theorem int2 {n : Nat} {x : Int} {f : Nat → Int}
    (h : ∀ i, i < n → f i = f 0 + 2*i) :
    x ∈ (range n).map f ↔ f 0 ≤ x ∧ x < f 0 + 2*n ∧ x % 2 = f 0 % 2 := by
  simp only [mem_map, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; specialize h i hi; omega
  · intro hx; exact ⟨(x - f 0).toNat/2, by omega, by rw [h _ (by omega)]; omega⟩

/-! Period three. Carry the horizontal displacement `d` down the recursion
so each triple and the final base are written once. -/
private def layers (L d : Nat) : List (Nat × Nat) :=
  if L < 9 then
    (if L = 6 then [(3,0),(4,5),(5,4),(6,2)]
     else if L = 7 then [(3,3),(4,6),(5,0),(6,2),(7,5)]
     else [(3,2),(4,7),(5,6),(6,0),(7,4),(8,3)] : List (Nat × Nat)).map
      fun (k,t) => (d+k,t)
  else (d+3,L-6) :: (d+4,L-1) :: (d+5,L-2) :: layers (L-3) (d+3)
termination_by L

def solveLBlock (L : Nat) : List (Nat × Nat) :=
  if L = 2 then [(0,0),(1,2)]
  else if L = 3 then [(3,2),(0,0),(1,3)]
  else if L = 4 then [(4,2),(1,0),(3,4),(0,3)]
  else if L = 5 then [(3,0),(5,3),(4,4),(0,2),(1,5)]
  else (0,L-3) :: (1,L) :: layers L 0

private theorem layers_ok (L d : Nat) (h : 6 ≤ L) :
    let ps := layers L d
    (ps.map Prod.fst).Perm (range' (d+3) (L-2)) ∧
    (ps.map Prod.snd).Perm (0 :: (L-2) :: (L-1) :: range' 2 (L-5)) ∧
    (ps.map fun (k,t) => (t : Int) - k).Perm
      ((2 - (L : Int) - d) :: (range (L-3)).map fun j : Nat => 3 - (L : Int) - d + 2*j) := by
  dsimp only
  rw [layers]
  have ns : (0 :: (L-2) :: (L-1) :: range' 2 (L-5)).Nodup := by uniqueBands
  have nd : ((2 - (L : Int) - d) :: (range (L-3)).map fun j : Nat => 3 - (L : Int) - d + 2*j).Nodup := by
    uniqueBands
  split
  · (repeat' split) <;> refine ⟨cover ?_ (nodup_range' 1) ?_, cover ?_ ns ?_, cover ?_ nd ?_⟩
    all_goals first | lens | intro z; simp (disch := (intros; omega)) only [map_cons, map_nil, mem_cons,
      not_mem_nil, or_false, mem_range'_1, int2]; omega
  · obtain ⟨hx,hy,hs⟩ := layers_ok (L-3) (d+3) (by omega)
    have hl := hx.length_eq
    simp only [length_map, length_range'] at hl
    refine ⟨cover ?_ (nodup_range' 1) ?_, cover ?_ ns ?_, cover ?_ nd ?_⟩
    all_goals first | lens | intro z; simp (disch := (intros; omega)) only [map_cons, mem_cons,
      hx.mem_iff, hy.mem_iff, hs.mem_iff, mem_range'_1, int2]; omega
termination_by L

theorem solveLBlock_bijective (L : Nat) (hL : 2 ≤ L) :
    let ps := solveLBlock L
    (ps.map Prod.fst).Perm (0 :: 1 :: range' 3 (L-2)) ∧
    (ps.map Prod.snd).Perm (0 :: range' 2 (L-1)) ∧
    (ps.map fun (k,t) => (t : Int) - k).Perm
      ((2 - (L : Int)) :: (range (L-1)).map fun j : Nat => 3 - (L : Int) + 2*j) := by
  dsimp only [solveLBlock]
  by_cases h : 6 ≤ L
  · obtain ⟨hx,hy,hs⟩ := layers_ok L 0 h
    have hl := hx.length_eq
    simp only [length_map, length_range'] at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨cover ?_ ?_ ?_, cover ?_ ?_ ?_, cover ?_ ?_ ?_⟩
    all_goals first
      | lens
      | intro z; simp (disch := (intros; omega)) only [map_cons, mem_cons, hx.mem_iff,
          hy.mem_iff, hs.mem_iff, mem_range'_1, int2]; omega
      | uniqueBands
  · have cases : L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> decide

/-! Symmetric holes in [0,2A+1]. Write the even hole as 2e, and the
odd hole as 2p+1, p=A-e. The even column skips e; the odd column
uses PQ with parameter e, so its missing index is A-e. -/
private def symOdd (A p : Nat) : List (Nat × Nat) :=
  ((range (A-p)).map fun i => (2*i,2*i+3)) ++
  ((range p).map fun i => (2*(A-p+1+i),2*(A-p+i)+3)) ++
  ((solvePQBlock A (A-p)).map fun (x,y) => (2*x+1,2*y))

private theorem symOdd_ok (A p : Nat) (hp : p ≤ A) :
    let ps := symOdd A p
    ps.length = 2*A ∧
    (∀ z, z ≤ 2*A+1 → z ≠ 2*(A-p) → z ≠ 2*p+1 → z ∈ ps.map Prod.fst) ∧
    (∀ z, 2 ≤ z → z ≤ 2*A+1 → z ∈ ps.map Prod.snd) ∧
    (∀ z, 3 ≤ z → z ≤ 4*A+1 → z%2 = 1 → z ∈ ps.map fun a => a.1+a.2) := by
  obtain ⟨hx,hy,hs⟩ := solvePQBlock_bijective A (A-p) (by omega)
  have hl := hy.length_eq
  simp only [length_map, length_range'] at hl
  dsimp only [symOdd]
  refine ⟨by lens, ?_, ?_, ?_⟩
  · intro z hz he ho
    rw [map_append, mem_append]
    by_cases ev : z%2 = 1
    · right; rw [map_map]; refine liftHit hx (z/2) ?_ ?_
      · bands; omega
      · rintro ⟨x,y⟩ _ h; dsimp at h ⊢; omega
    · left; bands; omega
  · intro z hz ht
    rw [map_append, mem_append]
    by_cases ev : z%2 = 0
    · right; rw [map_map]; refine liftHit hy (z/2) ?_ ?_
      · bands; omega
      · rintro ⟨x,y⟩ _ h; dsimp at h ⊢; omega
    · left; bands; omega
  · intro z hz ht ho
    rw [map_append, mem_append]
    by_cases sub : z/2 ∈ ((range (A-p) |>.map fun j => 2*j+2) ++
        (range (A-(A-p)) |>.map fun j => 2*(A-p)+1+2*j))
    · right; rw [map_map]; refine liftHit hs (z/2) sub ?_
      rintro ⟨x,y⟩ _ h; dsimp at h ⊢; omega
    · left; revert sub; bands; omega

def solveSymOdd (H a : Nat) :=
  symOdd ((H-1)/2) (if a%2 = 0 then (H-a)/2 else a/2)

theorem solveSymOdd_bijective (H a : Nat) (ho : H%2 = 1) (hg : 3 ≤ H)
    (lo : 1 ≤ a) (hi : 2*a ≤ H-1) :
    let ps := solveSymOdd H a
    (ps.map Prod.fst).Perm (((range (H+1)).erase a).erase (H-a)) ∧
    (ps.map Prod.snd).Perm (range' 2 (H-1)) ∧
    (ps.map fun (x,y) => x+y).Perm ((range (H-1)).map fun j => 3+2*j) := by
  let p := if a%2 = 0 then (H-a)/2 else a/2
  have holes : (2*((H-1)/2-p) = a ∧ 2*p+1 = H-a) ∨
      (2*((H-1)/2-p) = H-a ∧ 2*p+1 = a) := by unfold p; split <;> omega
  obtain ⟨len,hx,hy,hs⟩ := symOdd_ok ((H-1)/2) p (by omega)
  have nd := (nodup_range (n := H+1)).erase a
  have hm : H-a ∈ (range (H+1)).erase a := by rw [eraseZero]; omega
  dsimp only
  change (solveSymOdd H a).length = _ at len
  refine ⟨cover ?_ (nd.erase _) ?_,cover ?_ (nodup_range' 1) ?_,cover ?_ (ndMap (by intros; omega)) ?_⟩
  · rw [length_map,length_erase_of_mem hm,length_erase_of_mem (by rw [mem_range]; omega),length_range]
    rw [len]; omega
  · intro z hz; rw [nd.mem_erase_iff,eraseZero] at hz; apply hx <;> omega
  · rw [length_map,length_range',len]; omega
  · intro z hz; rw [mem_range'_1] at hz; apply hy <;> omega
  · rw [length_map,length_map,length_range,len]; omega
  · intro z hz; obtain ⟨i,hi',rfl⟩ := mem_map.mp hz; rw [mem_range] at hi'
    exact hs _ (by omega) (by omega) (by omega)

private def stair (A n : Nat) : List (Nat × Nat) :=
  ((range (A-1)).map fun t => (t,t+3)) ++
  ((range n).map fun i => (A-1+i,A+3+i)) ++ [(2*A-1,2)]

private def peel (A B : Nat) : List (Nat × Nat) :=
  ((range (A-1)).map fun i => (i,i+3)) ++ ((range (B-A)).map fun i => (A+i,A+i+2))

private def fixedTK (A B : Nat) : List (Nat × Nat) :=
  if B = A+1 then
    let u := (A+1)/2
    let p := (A-1)/2
    peel A B ++ [(A-1+2*u,1)] ++
    ((range u).map fun i => (A-1+2*i,A+4+2*i)) ++
    ((range (A+1-u)).map fun i => (A-1+2*(u+1+i),A+2+2*(u+1+i))) ++
    [(A+2+2*(A-p),2)] ++ ((solvePQBlock A p).map fun (x,y) => (A+2+2*x,A+3+2*y))
  else if A = 3 then
    [(0,3),(1,4),(3,5),(4,6),(5,2),(7,8),(9,10),(11,12),(13,14),
     (2,9),(6,11),(8,13),(10,15),(12,1)]
  else
    let x := (A-3)/2
    let p := (A-5)/2
    peel A B ++ [(A+2+2*x,2)] ++
    ((range x).map fun i => (A+2+2*i,A+5+2*i)) ++
    ((range (A+1-x)).map fun i => (A+2+2*(x+1+i),A+3+2*(x+1+i))) ++
    [(A-1,A+6),(A+3+2*(A-p),1)] ++
    ((solvePQBlock A p).map fun (u,w) => (A+3+2*u,A+6+2*w))

def solveTK1Hole (L A B hk : Nat) : List (Nat × Nat) :=
  if A = 0 then (solvePQBlock L B).map fun (x,y) => (y-1,x+1)
  else if hk = A+2 then
    if B = 2*A then stair A A ++
      ((range (L-1-2*A)).map fun i => (2*A+i,2*A+i+3)) ++ [(L-1,1)]
    else if 2*A < B then stair A A ++ [(4*A+1,1)] ++
      ((solvePQBlock B (B-2*A-1)).map fun (x,y) => (2*A+x,2*A+2+y))
    else
      let p := if (2*A-B)%2 = 0 then B/2 else (2*A-B)/2
      stair A (B-A) ++ [(2*B,1)] ++
        ((symOdd A p).map fun (x,y) => (B-1+x,B+1+y))
  else if A = 1 then
    [(0,2*B+3)] ++ ((range (L-(B+2))).map fun i => (B+2+i,B+3+i)) ++ solveEqBlock (B+1)
  else fixedTK A B

private theorem tkND (L A B : Nat) (hAB : A < B) :
    (((range A).map fun j => 2*j+3) ++
      ((range (B-A)).map fun j => 2*A+2+2*j) ++
      ((range (L-B)).map fun j => 2*B+1+2*j)).Nodup := by uniqueBands

private theorem shiftHit {α : Type} {ps : List α} {f : α → Nat} {z k : Nat}
    (hk : k ≤ z) (h : z-k ∈ ps.map f) {g : α → Nat}
    (e : ∀ p, g p = k + f p) : z ∈ ps.map g := by
  obtain ⟨p,hp,he⟩ := mem_map.mp h
  exact mem_map.mpr ⟨p,hp,by rw [e,he]; omega⟩

private theorem restHit {P Q : Prop} (h : ¬P → Q) : P ∨ Q :=
  (Classical.em P).elim Or.inl (fun hn => Or.inr (h hn))

theorem solveTK1Hole_bijective (L A B hk : Nat)
    (hAB : A < B) (hBL : B < L) (hsum : A+B+hk = L+1)
    (hdom : A = 0 ∨ hk = A+2 ∨ (hk = B+2 ∧ A = 1)) :
    let ps := solveTK1Hole L A B hk
    (ps.map Prod.fst).Perm (range L) ∧
    (ps.map Prod.snd).Perm ((range' 1 (L+1)).erase hk) ∧
    (ps.map fun (t,k) => t+k).Perm
      ((range A |>.map fun j => 2*j+3) ++
       (range (B-A) |>.map fun j => 2*A+2+2*j) ++
       (range (L-B) |>.map fun j => 2*B+1+2*j)) := by
  have el : ((range' 1 (L+1)).erase hk).length = L := by
    rw [length_erase_of_mem (by simp; omega), length_range']; omega
  dsimp only [solveTK1Hole]
  have ny := (nodup_range' (s := 1) (n := L+1) 1).erase hk
  have ns := tkND L A B hAB
  split
  · obtain ⟨hx,hy,hs⟩ := solvePQBlock_bijective L B (by omega)
    have hl := hy.length_eq
    simp only [length_map, length_range'] at hl
    refine ⟨cover (by lens) nodup_range ?_, cover (by rw [el]; lens) ny ?_, cover (by lens) ns ?_⟩
    · intro z hz; rw [mem_range] at hz; rw [map_map]
      refine liftHit hy (z+1) (by bands; omega) ?_
      rintro ⟨x,y⟩ _ h; dsimp at h ⊢; omega
    · intro z hz; rw [eraseMem] at hz; rw [map_map]
      refine liftHit hx (z-1) (by bands; omega) ?_
      rintro ⟨x,y⟩ _ h; dsimp at h ⊢; omega
    · intro z hz; rw [map_map]
      refine liftHit hs z (by revert hz; bands; omega) ?_
      rintro ⟨x,y⟩ ha h; have v := proj hy ha; rw [mem_range'_1] at v; dsimp at v h ⊢; omega
  split
  · split
    · unfold stair
      refine ⟨cover (by lens) nodup_range ?_, cover (by rw [el]; lens) ny ?_, cover (by lens) ns ?_⟩
      all_goals intro z; bands; omega
    split
    · obtain ⟨hx,hy,hs⟩ := solvePQBlock_bijective B (B-2*A-1) (by omega)
      have hl := hy.length_eq
      simp only [length_map, length_range'] at hl
      unfold stair
      refine ⟨cover (by lens) nodup_range ?_, cover (by rw [el]; lens) ny ?_, cover (by lens) ns ?_⟩
      all_goals
        intro z hz; rw [map_append, mem_append]; apply restHit; intro miss
        rw [map_map]
      · refine shiftHit (k := 2*A) ?_ (hx.symm.subset ?_) ?_
        · revert hz miss; bands; omega
        · revert hz miss; bands; omega
        · rintro ⟨x,y⟩; rfl
      · refine shiftHit (k := 2*A+2) ?_ (hy.symm.subset ?_) ?_
        · revert hz miss; bands; omega
        · revert hz miss; bands; omega
        · rintro ⟨x,y⟩; rfl
      · refine shiftHit (k := 4*A+2) ?_ (hs.symm.subset ?_) ?_
        · revert hz miss; bands; omega
        · revert hz miss; bands; omega
        · rintro ⟨x,y⟩; dsimp; omega
    · let p := if (2*A-B)%2 = 0 then B/2 else (2*A-B)/2
      have holes : (2*(A-p) = 2*A-B ∧ 2*p+1 = B+1) ∨
          (2*(A-p) = B+1 ∧ 2*p+1 = 2*A-B) := by unfold p; split <;> omega
      obtain ⟨hl,hx,hy,hs⟩ := symOdd_ok A p (by omega)
      unfold p at hl
      unfold stair
      refine ⟨cover (by lens) nodup_range ?_, cover (by rw [el]; lens) ny ?_, cover (by lens) ns ?_⟩
      all_goals
        intro z hz; rw [map_append, mem_append]; apply restHit; intro miss
        rw [map_map]
      · refine shiftHit (k := B-1) ?_ (hx _ ?_ ?_ ?_) (by rintro ⟨x,y⟩; rfl)
        all_goals revert hz miss; bands; omega
      · refine shiftHit (k := B+1) ?_ (hy _ ?_ ?_) (by rintro ⟨x,y⟩; rfl)
        all_goals revert hz miss; bands; omega
      · refine shiftHit (k := 2*B) ?_ (hs _ ?_ ?_ ?_) (by rintro ⟨x,y⟩; dsimp; omega)
        all_goals revert hz miss; bands; omega
  · obtain ⟨hx,hy,hs⟩ := solveEqBlock_bijective (B+1) (by omega)
    rw [ite_eq_left (show A = 1 by omega)]
    have hl := hy.length_eq
    simp only [length_map, length_range'] at hl
    refine ⟨cover (by lens) nodup_range ?_, cover (by rw [el]; lens) ny ?_, cover (by lens) ns ?_⟩
    all_goals intro z; simp only [map_append, mem_append, hx.mem_iff, hy.mem_iff, hs.mem_iff]; bands; omega

def TKDomain (A B hk : Nat) : Prop :=
  A = 0 ∨ hk = A+2 ∨ (hk = B+2 ∧ (A = 1 ∨ (A%2 = 1 ∧ 3 ≤ A ∧ B ≤ A+2)))

private theorem twiceHit {ps : List (Nat × Nat)} {f g : Nat × Nat → Nat} {ys : List Nat}
    (h : (ps.map f).Perm ys) (b z : Nat) (e : ∀ p, g p = b + 2*f p)
    (hy : (z-b)/2 ∈ ys ∧ z = b + 2*((z-b)/2)) : z ∈ ps.map g := by
  refine liftHit h _ hy.1 ?_
  intro p _ he; rw [e, he]; exact hy.2.symm

private theorem pqSumHit {m p z : Nat} {ps : List (Nat × Nat)} {g : Nat × Nat → Nat}
    (h : (ps.map fun (x,y) => x+y).Perm
      (((range p).map fun j => 2*j+2) ++ ((range (m-p)).map fun j => 2*p+1+2*j)))
    (b : Nat) (e : ∀ x y, g (x,y) = b + 2*(x+y))
    (hz : z ∈ (((range p).map fun j => b+4+4*j) ++
      ((range (m-p)).map fun j => b+4*p+2+4*j))) : z ∈ ps.map g := by
  rcases mem_append.mp hz with hz | hz <;> obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
  · refine liftHit h (2*i+2) (mem_append_left _ (mem_map.mpr ⟨i,hi,rfl⟩)) ?_
    rintro ⟨x,y⟩ _ he; dsimp at he; rw [e]; omega
  · refine liftHit h (2*p+1+2*i) (mem_append_right _ (mem_map.mpr ⟨i,hi,rfl⟩)) ?_
    rintro ⟨x,y⟩ _ he; dsimp at he; rw [e]; omega

theorem solveTK1Hole_complete_bijective (L A B hk : Nat)
    (hAB : A < B) (hBL : B < L) (hsum : A+B+hk = L+1) (hdom : TKDomain A B hk) :
    let ps := solveTK1Hole L A B hk
    (ps.map Prod.fst).Perm (range L) ∧
    (ps.map Prod.snd).Perm ((range' 1 (L+1)).erase hk) ∧
    (ps.map fun (t,k) => t+k).Perm
      ((range A |>.map fun j => 2*j+3) ++
       (range (B-A) |>.map fun j => 2*A+2+2*j) ++
       (range (L-B) |>.map fun j => 2*B+1+2*j)) := by
  unfold TKDomain at hdom
  by_cases old : A = 0 ∨ hk = A+2 ∨ (hk = B+2 ∧ A = 1)
  · exact solveTK1Hole_bijective L A B hk hAB hBL hsum old
  obtain ⟨rfl,odd,hA,hB⟩ : hk = B+2 ∧ A%2 = 1 ∧ 3 ≤ A ∧ B ≤ A+2 := by omega
  have el : ((range' 1 (L+1)).erase (B+2)).length = L := by
    rw [length_erase_of_mem (by simp; omega), length_range']; omega
  have ny := (nodup_range' (s := 1) (n := L+1) 1).erase (B+2)
  have ns := tkND L A B hAB
  dsimp only [solveTK1Hole]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  clear old hdom
  unfold fixedTK
  split
  · obtain ⟨hx,hy,hs⟩ := solvePQBlock_bijective A ((A-1)/2) (by omega)
    have hl := hy.length_eq
    simp only [length_map, length_range'] at hl
    dsimp only [peel]
    refine ⟨cover (by lens) nodup_range ?_, cover (by rw [el]; lens) ny ?_, cover (by lens) ns ?_⟩
    all_goals intro z hz; rw [map_append, mem_append]; apply restHit; intro miss; rw [map_map]
    · refine twiceHit hx (A+2) z (by rintro ⟨x,y⟩; rfl) ?_; revert hz miss; bands; grind
    · refine twiceHit hy (A+3) z (by rintro ⟨x,y⟩; rfl) ?_; revert hz miss; bands; grind
    · refine pqSumHit hs (2*A+5) (by intros; dsimp; omega) ?_
      revert hz miss; bands
      rintro ((hz | hz) | hz) miss <;> grind
  split
  · subst A; have : B = 5 := by omega
    subst B; have : L = 14 := by omega
    subst L; decide
  · obtain ⟨hx,hy,hs⟩ := solvePQBlock_bijective A ((A-5)/2) (by omega)
    have hl := hy.length_eq
    simp only [length_map, length_range'] at hl
    dsimp only [peel]
    refine ⟨cover (by lens) nodup_range ?_, cover (by rw [el]; lens) ny ?_, cover (by lens) ns ?_⟩
    all_goals intro z hz; rw [map_append, mem_append]; apply restHit; intro miss; rw [map_map]
    · refine twiceHit hx (A+3) z (by rintro ⟨x,y⟩; rfl) ?_; revert hz miss; bands; grind
    · refine twiceHit hy (A+6) z (by rintro ⟨x,y⟩; rfl) ?_; revert hz miss; bands; grind
    · refine pqSumHit hs (2*A+9) (by intros; dsimp; omega) ?_
      revert hz miss; bands
      rintro ((hz | hz) | hz) miss <;> grind

/-! Box interface. Specialize `parent` to `H3Vertex.parent`. The definitions
are in a separate namespace to coexist with IntervalCover and SD62.Filled. -/
namespace Box

def natDist (a b : Nat) : Nat := if a ≤ b then b-a else a-b

def dist (e : Nat × Nat) : Nat := natDist e.2 e.1

variable {V : Type} (parent : V → V) (f : V → Nat)

def At (u x : Nat) : Prop := ∃ v, f v = x ∧ f (parent v) = u

def Filled (a c n : Nat) : Prop :=
  (∀ x, a ≤ x → x < a+n → ∃ v, f v = x) ∧
  (∀ d, c ≤ d → d < c+n → ∃ v, natDist (f v) (f (parent v)) = d)

end Box

structure BoxSpec {V : Type} (parent : V → V) (f : V → Nat) (a c n : Nat)
    (es : List (Nat × Nat)) : Prop where
  edges : ∀ e ∈ es, Box.At parent f e.1 e.2
  labels : (es.map Prod.snd).Perm (range' a n)
  weights : (es.map Box.dist).Perm (range' c n)

theorem cap_box_bijection {V : Type} {parent : V → V} {f : V → Nat}
    {a c N : Nat} {es : List (Nat × Nat)} (h : BoxSpec parent f a c (N+1) es) :
    Box.Filled parent f a c (N+1) := by
  constructor
  · intro x lo hi
    obtain ⟨e,he,rfl⟩ := mem_map.mp (h.labels.symm.subset (mem_range'_1.mpr ⟨lo,hi⟩))
    obtain ⟨v,hv,_⟩ := h.edges e he
    exact ⟨v,hv⟩
  · intro d lo hi
    obtain ⟨e,he,rfl⟩ := mem_map.mp (h.weights.symm.subset (mem_range'_1.mpr ⟨lo,hi⟩))
    obtain ⟨v,hv,hu⟩ := h.edges e he
    exact ⟨v,by rw [hv,hu]; rfl⟩

/-! Regime 3. With L = (x0+1)/2-2 we have x0 = 2L+3,
hp = p+L-3, N = 2p+2L+3, and the low host w0 = a-c = x0.
Only the order of the components is changed from the Python cap. -/
private def fixedEdges (a c p L : Nat) : List (Nat × Nat) :=
  let N := 2*p+2*L+3
  let w := a-c
  let v := a+N+c
  [(0,a),(w,a+(N-1)),(w,a+N),
   (v,a+(N-2)),(v-1,a+1),(v-1,a+2),(v-(p+L-2),a+(p+L+2)),
   (w+1,a+(N-3)),(w+2,a+3),(w+(p+1),a+(p+1))] ++
  ((range (p-3)).map fun i => (v-(2+i),a+(4+i))) ++
  ((range (L-1)).map fun i => (v-(p-1+i),a+(p+2+i))) ++
  ((range (p-2)).map fun i => (w+(1+i),a+(N-4-i)))

private def capEdges (a c p L : Nat) : List (Nat × Nat) :=
  fixedEdges a c p L ++ ((solveLBlock L).map fun (k,t) => (a-c+(p-1+k),a+(p+L+1+t)))

private theorem down1 {n x : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f 0 = f i + i) :
    x ∈ (range n).map f ↔ x ≤ f 0 ∧ f 0 < x+n := by
  simp only [mem_map, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; specialize h i hi; omega
  · intro hx; exact ⟨f 0 - x, by omega, by have := h (f 0 - x) (by omega); omega⟩

private theorem down2 {n x : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f 0 = f i + 2*i) :
    x ∈ (range n).map f ↔ x ≤ f 0 ∧ f 0 < x+2*n ∧ x%2 = f 0%2 := by
  simp only [mem_map, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; specialize h i hi; omega
  · intro hx
    exact ⟨(f 0 - x)/2, by omega, by have := h ((f 0 - x)/2) (by omega); omega⟩

private theorem capLength (a c p L : Nat) (hp : 3 ≤ p) (hL : 2 ≤ L) :
    (capEdges a c p L).length = 2*p+2*L+4 := by
  have hl := (solveLBlock_bijective L hL).1.length_eq
  simp only [length_map, length_cons, length_range'] at hl
  unfold capEdges fixedEdges; lens

private theorem capLabels (a c p L : Nat) (hp : 3 ≤ p) (hL : 2 ≤ L) :
    ((capEdges a c p L).map Prod.snd).Perm (range' a (2*p+2*L+4)) := by
  refine cover (by rw [length_map, length_range', capLength a c p L hp hL]) (nodup_range' 1) ?_
  intro z hz
  rw [capEdges, map_append, mem_append]
  apply restHit; intro miss
  have sub : z - (a+p+L+1) ∈ 0 :: range' 2 (L-1) ∧ a+p+L+1 ≤ z := by
    unfold fixedEdges at miss
    revert hz miss
    simp (disch := (intros; omega)) only [map_append, map_cons, map_nil, map_map, Function.comp_def,
      mem_append, mem_cons, not_mem_nil, up1, down1, mem_range'_1, or_false]
    omega
  rw [map_map]
  refine shiftHit sub.2 ((solveLBlock_bijective L hL).2.1.symm.subset sub.1) ?_
  rintro ⟨k,t⟩; dsimp; omega

private theorem fixedWeights (a c p L : Nat) (hp : 3 ≤ p) (hL : 2 ≤ L) (ha : a = c+2*L+3) :
    let N := 2*p+2*L+3
    (fixedEdges a c p L).map Box.dist =
      [c+2*L+3,c+(N-1),c+N,c+2,c+(N-2),c+(N-3),c+3,c+(N-4),c+1,c] ++
      ((range (p-3)).map fun i => c+(N-6-2*i)) ++
      ((range (L-1)).map fun i => c+(N-2*p-1-2*i)) ++
      ((range (p-2)).map fun i => c+(N-5-2*i)) := by
  dsimp only [fixedEdges]
  simp only [map_append, map_cons, map_nil, map_map, Function.comp_def]
  have cat {l r l' r' : List Nat} (e : l = l') (f : r = r') : l ++ r = l' ++ r' := by rw [e,f]
  refine cat (cat (cat ?_ ?_) ?_) ?_
  · simp only [cons.injEq, Box.dist, Box.natDist]
    repeat' first | apply And.intro | exact True.intro | split <;> omega
  all_goals
    apply map_congr_left; intro i hi; rw [mem_range] at hi
    dsimp only [Box.dist, Box.natDist]; split <;> omega

private theorem capWeights (a c p L : Nat) (hp : 3 ≤ p) (hL : 2 ≤ L) (ha : a = c+2*L+3) :
    ((capEdges a c p L).map Box.dist).Perm (range' c (2*p+2*L+4)) := by
  refine cover (by rw [length_map, length_range', capLength a c p L hp hL]) (nodup_range' 1) ?_
  intro z hz
  rw [capEdges, map_append, mem_append, fixedWeights a c p L hp hL ha]
  apply restHit; intro miss
  have sub : (z : Int) - c - L - 2 ∈ (2 - (L : Int)) ::
      (range (L-1)).map fun j : Nat => 3 - (L : Int) + 2*j := by
    revert hz miss
    simp (disch := (intros; omega)) only [mem_append, mem_cons, not_mem_nil, or_false,
      down2, int2, mem_range'_1]
    omega
  rw [map_map]
  refine liftHit (solveLBlock_bijective L hL).2.2 _ sub ?_
  rintro ⟨k,t⟩ _ he
  dsimp [Box.dist, Box.natDist] at he ⊢
  simp (disch := (intros; omega)) only [mem_cons, int2] at sub
  split <;> omega

def cap_e2_std_e1 (a c hp x0 : Nat) : List (Nat × Nat) :=
  capEdges a c (hp+5-(x0+1)/2) ((x0+1)/2-2)

theorem cap_e2_std_e1_bijective (a c hp x0 : Nat)
    (_hhp_odd : hp%2 = 1) (_hhp_ge : 3 ≤ hp)
    (hx0_odd : x0%2 = 1) (hx0_lo : 7 ≤ x0) (hx0_hi : x0 ≤ 2*hp+3)
    (ha : a = c+x0) :
    let es := cap_e2_std_e1 a c hp x0
    (es.map Prod.snd).Perm (range' a (2*hp+10)) ∧
    (es.map Box.dist).Perm (range' c (2*hp+10)) := by
  let p := hp+5-(x0+1)/2
  let L := (x0+1)/2-2
  have hp' : 3 ≤ p := by omega
  have hL : 2 ≤ L := by omega
  have size : 2*hp+10 = 2*p+2*L+4 := by omega
  dsimp only [cap_e2_std_e1]; rw [size]
  exact ⟨capLabels a c p L hp' hL, capWeights a c p L hp' hL (by omega)⟩

theorem cap_e2_std_e1_filled {V : Type} (parent : V → V) (f : V → Nat) (a c hp x0 : Nat)
    (hhp_odd : hp%2 = 1) (hhp_ge : 3 ≤ hp)
    (hx0_odd : x0%2 = 1) (hx0_lo : 7 ≤ x0) (hx0_hi : x0 ≤ 2*hp+3)
    (ha : a = c+x0)
    (edges : ∀ e ∈ cap_e2_std_e1 a c hp x0, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (2*hp+10) := by
  obtain ⟨hl,hw⟩ := cap_e2_std_e1_bijective a c hp x0 hhp_odd hhp_ge hx0_odd hx0_lo hx0_hi ha
  exact cap_box_bijection (N := 2*hp+9) (es := cap_e2_std_e1 a c hp x0) ⟨edges,hl,hw⟩

/-! For each new cap the four components occur in run_pipeline order:
low host, u, v, then the optional center. -/
private def low (a c i t : Nat) := (a-c+i,a+t)
private def high (a c N b s : Nat) := (a+N+c-b,a+s)

private theorem distL {a c i t : Nat} (ha : c ≤ a) (ht : i ≤ t) :
    Box.dist (low a c i t) = c+(t-i) := by
  dsimp [low, Box.dist, Box.natDist]; split <;> omega

private theorem distH {a c N b s : Nat} (ht : b+s ≤ N) :
    Box.dist (high a c N b s) = c+(N-(b+s)) := by
  dsimp [high, Box.dist, Box.natDist]; split <;> omega

private theorem distC (x : Nat) : Box.dist (0,x) = x := by
  dsimp [Box.dist, Box.natDist]; split <;> omega

private theorem sndL (a c i t : Nat) : (low a c i t).2 = a+t := rfl
private theorem sndH (a c N b s : Nat) : (high a c N b s).2 = a+s := rfl

private theorem cancel2 (c x y : Nat) : (c+x)%2 = (c+y)%2 ↔ x%2 = y%2 := by omega
private theorem cancel4 (c x y : Nat) : (c+x)%4 = (c+y)%4 ↔ x%4 = y%4 := by omega

private def duo {α : Type} (n : Nat) (f g : Nat → α) := (range n).flatMap fun i => [f i,g i]

private theorem duoLen {α : Type} (n : Nat) (f g : Nat → α) : (duo n f g).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold duo at *; rw [range_succ,flatMap_append,length_append,ih]; simp; omega

private theorem duoMem {α : Type} (n : Nat) (f g : Nat → α) (k : α → Nat) (z : Nat) :
    z ∈ (duo n f g).map k ↔ z ∈ ((range n).map f).map k ∨ z ∈ ((range n).map g).map k := by
  simp only [duo,mem_map,mem_flatMap,mem_cons,not_mem_nil,or_false]
  constructor
  · rintro ⟨x,⟨i,hi,rfl | rfl⟩,hz⟩
    · exact .inl ⟨_,⟨i,hi,rfl⟩,hz⟩
    · exact .inr ⟨_,⟨i,hi,rfl⟩,hz⟩
  · rintro (⟨_,⟨i,hi,rfl⟩,hz⟩ | ⟨_,⟨i,hi,rfl⟩,hz⟩)
    · exact ⟨_,⟨i,hi,.inl rfl⟩,hz⟩
    · exact ⟨_,⟨i,hi,.inr rfl⟩,hz⟩

private theorem down4 {n x : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f 0 = f i + 4*i) :
    x ∈ (range n).map f ↔ x ≤ f 0 ∧ f 0 < x+4*n ∧ x%4 = f 0%4 := by
  simp only [mem_map,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; specialize h i hi; omega
  · intro hx; exact ⟨(f 0-x)/4,by omega,by have := h ((f 0-x)/4) (by omega); omega⟩

local macro "edgeBands" : tactic => `(tactic|
  (simp (disch := (intro i hi; first | omega | (simp (disch := omega) only [distL, distH, sndL, sndH]; omega))) only
     [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_range'_1, or_false,
      up1, up2, up4, down1, down2, down4, duoMem]
   simp (disch := omega) only [distL, distH, distC, sndL, sndH, cancel2, cancel4] <;>
     grind))

local macro "capGoals" : tactic => `(tactic|
  (refine ⟨cover ?_ (List.nodup_range' 1) ?_, cover ?_ (List.nodup_range' 1) ?_⟩
   all_goals try (simp only [List.length_map, List.length_append, List.length_range,
     List.length_range', List.length_cons, List.length_nil, duoLen]; omega)
   all_goals
     intro z hz
     rw [List.mem_range'_1] at hz
     obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le hz.1
     subst z))

local macro "directCap" : tactic => `(tactic| (capGoals <;> edgeBands))

private def evenEdges (a c m e : Nat) : List (Nat × Nat) :=
  let N := 4*m+1-e
  let u := low a c
  let v := high a c N
  [u 0 N, u 0 (2*m+1-e), u m m] ++
  ((range m).map fun j => u (2*m-j) (2*m+2-e+j)) ++
  ((range (m-1)).map fun j => u (m-1-j) (3*m+2-e+j)) ++
  ((range m).map fun i => v (i+1) i) ++
  ((range (m-e)).map fun i => v (m+1+i) (m+1+i))

def cap_even_hp_e0 (a c hp : Nat) := evenEdges a c (hp/2) 0
def cap_even_hp_e1 (a c hp : Nat) := evenEdges a c (hp/2) 1

theorem cap_even_hp_e0_bijective (a c hp : Nat) (ho : hp%2 = 0) (hg : 2 ≤ hp) (ha : c ≤ a) :
    let es := cap_even_hp_e0 a c hp
    (es.map Prod.snd).Perm (range' a (2*hp+2)) ∧
    (es.map Box.dist).Perm (range' c (2*hp+2)) := by
  dsimp only [cap_even_hp_e0, evenEdges]; directCap

theorem cap_even_hp_e1_bijective (a c hp : Nat) (ho : hp%2 = 0) (hg : 2 ≤ hp) (ha : c ≤ a) :
    let es := cap_even_hp_e1 a c hp
    (es.map Prod.snd).Perm (range' a (2*hp+1)) ∧
    (es.map Box.dist).Perm (range' c (2*hp+1)) := by
  dsimp only [cap_even_hp_e1, evenEdges]; directCap

private def oddEdges (a c H q e : Nat) : List (Nat × Nat) :=
  let N := 2*H-e
  let p := H-q
  let u := low a c
  let v := high a c N
  [u 0 (N-1), u 0 N, u p p] ++
  ((range (q-1)).map fun j => u (H-1-j) (H+1-e+j)) ++
  ((range (p-1)).map fun j => u (p-1-j) (H+q-e+j)) ++
  ((range (p-1)).map fun j => v (1+j) (1+j)) ++
  ((range (q-e)).map fun j => v (p+j) (p+j+1)) ++ [(0,a)]

def cap_odd_hp_e0 (a c hp x0 : Nat) := oddEdges a c (hp+1) (x0/2) 0
def cap_odd_hp_e1 (a c hp x0 : Nat) := oddEdges a c (hp+1) ((x0+1)/2) 1

theorem cap_odd_hp_e0_bijective (a c hp x0 : Nat) (ho : hp%2 = 1)
    (hx : x0%2 = 0) (lo : 2 ≤ x0) (hi : x0 ≤ 2*hp) (ha : a = c+x0) :
    let es := cap_odd_hp_e0 a c hp x0
    (es.map Prod.snd).Perm (range' a (2*hp+3)) ∧
    (es.map Box.dist).Perm (range' c (2*hp+3)) := by
  dsimp only [cap_odd_hp_e0, oddEdges]; directCap

theorem cap_odd_hp_e1_bijective (a c hp x0 : Nat) (ho : hp%2 = 1)
    (hx : x0%2 = 1) (_lo : 1 ≤ x0) (hi : x0 ≤ 2*hp-1) (ha : a = c+x0) :
    let es := cap_odd_hp_e1 a c hp x0
    (es.map Prod.snd).Perm (range' a (2*hp+2)) ∧
    (es.map Box.dist).Perm (range' c (2*hp+2)) := by
  dsimp only [cap_odd_hp_e1, oddEdges]; directCap

def cap_e2_std_e0 (a c hp x0 : Nat) : List (Nat × Nat) :=
  let N := 2*hp+10
  let q := x0/2
  let p := hp+5-q
  let u := low a c
  let v := high a c N
  [u 0 (N-1), u 0 N] ++
  ((range (p-1)).map fun i => u (i+1) (N-2-i)) ++
  [u 1 5,u 2 2,u p (p+2)] ++
  ((range (q-3)).map fun j => u (p+1+j) (N-p-1-j)) ++
  [v 1 1,v 1 3,v 2 4,v 2 6] ++
  ((range (p-5)).map fun i => v (3+i) (7+i)) ++
  ((range q).map fun i => v (p-2+i) (p+3+i)) ++ [(0,a)]

theorem cap_e2_std_e0_bijective (a c hp x0 : Nat) (ho : hp%2 = 1) (hg : 3 ≤ hp)
    (hx : x0%2 = 0) (lo : 6 ≤ x0) (hi : x0 ≤ 2*hp) (ha : a = c+x0) :
    let es := cap_e2_std_e0 a c hp x0
    (es.map Prod.snd).Perm (range' a (2*hp+11)) ∧
    (es.map Box.dist).Perm (range' c (2*hp+11)) := by
  dsimp only [cap_e2_std_e0]; directCap

/-! M = (hp+1)/2. The reversed columns are indexed from their largest
host down. Splitting at deleted or repeated entries preserves zip order. -/
def cap_udu_uu_s1 (a c M d : Nat) : List (Nat × Nat) :=
  let H := 2*M
  let N := 4*M+8
  let u := low a c
  let v := high a c N
  (if d = 0 then
    [u 3 4,u 1 N,u 2 (N-1),u 3 (N-2),u 2 (N-4),u 1 (N-6),
     u (H+3) (H+3),u (H+2) (H+5)] ++
    ((range (M-1)).map fun i => u (H-2*i) (H+4+2*i)) ++
    ((range (M-1)).map fun i => u (H+1-2*i) (H+7+2*i))
   else
    [u 4 4,u 1 N,u 2 (N-1),u 3 (N-2),u 3 (N-3),u 2 (N-5),u 1 (N-7),
     u (H+3) (H+4),u (H+1) (H+3)] ++
    ((range (M-1)).map fun i => u (H+2-2*i) (H+6+2*i)) ++
    ((range (M-2)).map fun i => u (H-1-2*i) (H+5+2*i))) ++
  [v 0 0,v 0 2,v 1 3] ++ ((range (H-2)).map fun i => v (4+i) (5+i)) ++
  [v 1 (N-3-d),(0,a+1)]

theorem cap_udu_uu_s1_bijective (a c M d : Nat) (hm : 2 ≤ M) (hd : d ≤ 1)
    (ha : a = c+(4*M+8-9-2*d)) :
    let es := cap_udu_uu_s1 a c M d
    (es.map Prod.snd).Perm (range' a (4*M+9)) ∧
    (es.map Box.dist).Perm (range' c (4*M+9)) := by
  dsimp only [cap_udu_uu_s1]; split <;> directCap

def cap_udu_e0_s1 (a c M d : Nat) : List (Nat × Nat) :=
  let H := 2*M
  let N := 4*M+8
  let u := low a c
  let v := high a c N
  [u 0 (N-1),u 0 N] ++
  (if d = 0 then
    [u 1 (N-2),u 3 (N-3),u (H+2) (H+2)] ++
    ((range (M-1)).map fun i => u (H+1-2*i) (H+4+2*i)) ++ [u 1 (4*M+2)] ++
    ((range M).map fun i => u (H-2*i) (H+1+2*i)) ++ [u 2 (4*M+1)] ++
    [v 1 1,v 2 2] ++ ((range (H-2)).map fun i => v (5+i) (3+i)) ++
    [v 1 (N-5),v 2 (N-4),(0,a)]
   else if d = 1 then
    [u 1 (N-2),u 2 (N-3),u 1 (N-5),u (H+2) (H+2),u (H-1) (H+3),u (H+1) (H+4)] ++
    ((range (M-2)).map fun i => u (H-3-2*i) (H+6+2*i)) ++ [u H (H+1)] ++
    ((range (M-1)).map fun i => u (H-2-2*i) (H+5+2*i)) ++
    [v 1 1,v 2 2] ++ ((range (H-2)).map fun i => v (5+i) (3+i)) ++
    [v 1 (N-6),v 2 (N-4),(0,a)]
   else
    [u 1 (N-2),u 2 (N-3),u 2 (N-6),u (H+1) (H+1)] ++
    ((range M).map fun i => u (H-1-2*i) (H+2+2*i)) ++
    ((range M).map fun i => u (H+2-2*i) (H+3+2*i)) ++
    [v 2 0,v 5 1,v 1 3] ++ ((range (H-3)).map fun i => v (6+i) (4+i)) ++
    [v 1 (N-5),v 2 (N-4),(0,a+2)])

theorem cap_udu_e0_s1_bijective (a c M d : Nat) (hm : 2 ≤ M) (hd : d ≤ 2)
    (ha : a = c+(4*M+8-5-2*d)) :
    let es := cap_udu_e0_s1 a c M d
    (es.map Prod.snd).Perm (range' a (4*M+9)) ∧
    (es.map Box.dist).Perm (range' c (4*M+9)) := by
  dsimp only [cap_udu_e0_s1]; (repeat' split) <;> directCap

/-! In the collision case L = 6k+4. The odd zip skips 4k+3 in
the second column. In the even part the two short runs have length k-1. -/
def cap_udu_uu_s0_diag (a c k : Nat) : List (Nat × Nat) :=
  let L := 6*k+4
  let N := 2*L
  let t := 4*k+3
  let u := low a c
  let v := high a c N
  let pair := fun x y => u (L+2-y) (L-1+x)
  let even := fun x y => pair (2*x+2) (2*y+2)
  [u 1 N,u (t+1) (t+1),pair 0 t,pair 4 1] ++
  ((range (2*k)).map fun i => pair (3+2*i) (3+2*i)) ++
  ((range (k+1)).map fun i => pair (t+2*i) (t+2+2*i)) ++
  ((range (k+1)).map fun i => even (2*k+i) (2*k+i+1)) ++
  [even (3*k+1) (k-1)] ++
  ((range (k-1)).map fun i => even (k+1+i) (k+1+i)) ++
  ((range (k-1)).map fun i => even (2+i) i) ++ [even 0 (2*k)] ++
  ((range t).map fun i => v (2+i) i) ++
  ((range (2*k-2)).map fun i => v (t+2+i) (t+2+i)) ++
  [v (L-1) L,(0,a+t)]

theorem cap_udu_uu_s0_diag_bijective (a c k : Nat) (hk : 1 ≤ k)
    (ha : a = c+(4*(3*k+2)-(4*k+3))) :
    let es := cap_udu_uu_s0_diag a c k
    (es.map Prod.snd).Perm (range' a (4*(3*k+2)+1)) ∧
    (es.map Box.dist).Perm (range' c (4*(3*k+2)+1)) := by
  dsimp only [cap_udu_uu_s0_diag]; capGoals
  · edgeBands
  · rename_i i hz
    by_cases h : i < 8*k+3 <;> edgeBands

/-! H = 2*M. Write e = 0 for UU and e = 1 for E0. Both zips
skip t and h. With L = H-e their three runs leave the TK bands
for A = L-max t h, B = L-min t h, shifted down by 2-e. -/
def s0Domain (H t e : Nat) : Prop :=
  let L := H-e
  let h := L-(t-1)/2
  t ≠ h ∧ TKDomain (L-max t h) (L-min t h) (L+2-h)

private def zipHoles (a c H e lo hi : Nat) : List (Nat × Nat) :=
  let v := high a c (2*H)
  ((range lo).map fun i => v (2+e+i) i) ++
  ((range (hi-lo-1)).map fun i => v (2+e+lo+i) (lo+1+i)) ++
  ((range (H-hi-1)).map fun i => v (1+e+hi+i) (hi+1+i))

private def s0TK (a c H e t h A B : Nat) : List (Nat × Nat) :=
  let L := H-e
  let u := low a c
  (if e = 0 then [u 1 (2*H)] else [u 0 (2*H-1),u 0 (2*H)]) ++ [u h h] ++
  ((solveTK1Hole L A B (L+2-h)).map fun (x,y) => u (L+2-y) (H+x)) ++
  zipHoles a c H e (min t h) (max t h) ++ [(0,a+t)]

private def s0Edges (a c H e t : Nat) : List (Nat × Nat) :=
  let L := H-e
  let h := L-(t-1)/2
  s0TK a c H e t h (L-max t h) (L-min t h)

private theorem s0_ok (a c H e t : Nat) (he : e ≤ 1) (ht : t%2 = 1)
    (lo : 3 ≤ t+2*e) (hi : t+2*e < H) (ha : a+t+2*e = c+2*H)
    (hd : s0Domain H t e) :
    let es := s0Edges a c H e t
    (es.map Prod.snd).Perm (range' a (2*H+1)) ∧
    (es.map Box.dist).Perm (range' c (2*H+1)) := by
  dsimp only [s0Domain] at hd
  dsimp only [s0Edges]
  generalize hh : H-e-(t-1)/2 = h at hd ⊢
  obtain ⟨hne,dom⟩ := hd
  generalize hA : H-e-max t h = A at dom ⊢
  generalize hB : H-e-min t h = B at dom ⊢
  have hab : A < B := by omega
  have hb : B < H-e := by omega
  have sum : A+B+(H-e+2-h) = H-e+1 := by omega
  obtain ⟨hx,hy,hs⟩ := solveTK1Hole_complete_bijective (H-e) A B (H-e+2-h) hab hb sum dom
  have hl := hx.length_eq
  simp only [length_map, length_range] at hl
  have ca : c ≤ a := by omega
  dsimp only [s0TK]
  generalize hmin : min t h = l at hB ⊢
  generalize hmax : max t h = r at hA ⊢
  have order : (t = l ∧ h = r) ∨ (t = r ∧ h = l) := by omega
  have bounds : l < r ∧ r < H ∧ r ≤ H-e := by omega
  clear hmin hmax dom
  simp only [zipHoles]
  refine ⟨cover (by split <;> lens) (nodup_range' 1) ?_, cover (by split <;> lens) (nodup_range' 1) ?_⟩
  · intro z hz
    by_cases highLabel : a+H ≤ z ∧ z < a+H+(H-e)
    · rw [map_append,mem_append,map_append,mem_append,map_append,mem_append]
      left; left; right; rw [map_map]
      refine liftHit hx (z-(a+H)) (by rw [mem_range]; omega) ?_
      rintro ⟨x,y⟩ _ eq; dsimp [low] at eq ⊢; omega
    · revert hz; split <;> edgeBands
  · intro z hz
    rw [mem_range'_1] at hz
    rw [map_append,mem_append,map_append,mem_append,map_append,mem_append]
    rw [or_comm]; apply restHit; intro hc
    rw [or_comm]; apply restHit; intro hv
    apply restHit; intro hp
    rw [map_map]
    refine liftHit hs (z-c+(2-e)) ?_ ?_
    · obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le hz.1
      subst z
      rw [Nat.add_sub_cancel_left]
      clear hx hy hs hl hh order hne sum
      by_cases last : H-r-1 = 0
      · rw [last,range_zero,map_nil,append_nil] at hv
        revert hp hv hc; split <;> edgeBands
      · revert hp hv hc; split <;> edgeBands
    · rintro ⟨x,y⟩ mem eq
      have bound := proj hy mem
      rw [eraseMem] at bound
      dsimp at bound eq
      dsimp only [Function.comp_def]
      rw [distL ca (by omega)]; omega

def cap_udu_e0_s0 (a c M x0 : Nat) := s0Edges a c (2*M) 1 (4*M-2-x0)

theorem cap_udu_e0_s0_bijective (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0)
    (hd : s0Domain (2*M) (4*M-2-x0) 1) :
    let es := cap_udu_e0_s0 a c M x0
    (es.map Prod.snd).Perm (range' a (4*M+1)) ∧
    (es.map Box.dist).Perm (range' c (4*M+1)) := by
  rw [show 4*M+1 = 2*(2*M)+1 by omega]
  exact s0_ok a c (2*M) 1 (4*M-2-x0) (by omega) (by omega) (by omega) (by omega) (by omega) hd

def cap_udu_uu_s0 (a c M x0 : Nat) : List (Nat × Nat) :=
  let t := 4*M-x0
  if t = 2*M-(t-1)/2 then cap_udu_uu_s0_diag a c ((M-2)/3)
  else s0Edges a c (2*M) 0 t

theorem cap_udu_uu_s0_bijective (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0)
    (hd : s0Domain (2*M) (4*M-x0) 0 ∨ (5 ≤ M ∧ 4*M-x0 = 2*M-(4*M-x0-1)/2)) :
    let es := cap_udu_uu_s0 a c M x0
    (es.map Prod.snd).Perm (range' a (4*M+1)) ∧
    (es.map Box.dist).Perm (range' c (4*M+1)) := by
  dsimp only [cap_udu_uu_s0]; split
  · dsimp only [s0Domain] at hd
    rw [show 4*M+1 = 4*(3*((M-2)/3)+2)+1 by omega]
    exact cap_udu_uu_s0_diag_bijective a c ((M-2)/3) (by omega) (by omega)
  · rw [show 4*M+1 = 2*(2*M)+1 by omega]
    exact s0_ok a c (2*M) 0 (4*M-x0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hd.resolve_right (by omega))

/-! The two additional gap-2 caps tried before E0 s0. -/
def cap_udu_gap2_top (a c M : Nat) : List (Nat × Nat) :=
  let N := 4*M
  let u := low a c
  let v := high a c N
  [u 0 (N-2),u 0 N,u (2*M-1) (2*M-1),u (2*M) (2*M+1)] ++
  duo (M-1) (fun j => u (2*j+1) (N-4-2*j)) (fun j => u (2*j+2) (N-1-2*j)) ++
  ((range (2*M-2)).map fun i => v (3+i) (1+i)) ++ [(0,a)]

theorem cap_udu_gap2_top_bijective (a c M : Nat) (hm : 2 ≤ M) (ha : a = c+(4*M-1)) :
    let es := cap_udu_gap2_top a c M
    (es.map Prod.snd).Perm (range' a (4*M+1)) ∧
    (es.map Box.dist).Perm (range' c (4*M+1)) := by
  dsimp only [cap_udu_gap2_top]; directCap

def gapDomain (M x0 : Nat) : Prop :=
  let q := (x0-1)/2
  let t := 4*M-2-2*q
  let l := min t q
  let r := max t q
  let s := q-(4*M-2*r-1)
  let k := 2*l+2-r
  t ≠ q ∧ 2 ≤ l ∧ l%2 = 0 ∧ 1 ≤ s ∧ s ≤ l+1 ∧ 1 ≤ k ∧ k ≤ l+1 ∧ s ≠ k ∧ min s k = 1

private def gapEdges (a c M q t l r s k : Nat) : List (Nat × Nat) :=
  let N := 4*M
  let u := low a c
  [u 0 (N-2),u 0 N] ++
  ((range (2*M-r)).map fun j => u (2*M-j) (2*M+j)) ++
  ((range (r-l-1)).map fun j => u (r-j) (N-r+1+j)) ++
  [u s q,u k (N-r)] ++
  duo (l/2-1) (fun j => u (2*j+2) (N-4-2*j)) (fun j => u (2*j+3) (N-1-2*j)) ++
  [u (l+1) (N-l+1)] ++ zipHoles a c (2*M) 1 l r ++ [(0,a+t)]

def cap_udu_gap2_a1 (a c M x0 : Nat) : List (Nat × Nat) :=
  let q := (x0-1)/2
  let t := 4*M-2-2*q
  let l := min t q
  let r := max t q
  gapEdges a c M q t l r (q-(4*M-2*r-1)) (2*l+2-r)

theorem cap_udu_gap2_a1_bijective (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (_hi : x0 ≤ 4*M-3) (ha : a = c+x0) (hd : gapDomain M x0) :
    let es := cap_udu_gap2_a1 a c M x0
    (es.map Prod.snd).Perm (range' a (4*M+1)) ∧
    (es.map Box.dist).Perm (range' c (4*M+1)) := by
  dsimp only [cap_udu_gap2_a1,gapDomain] at hd ⊢
  generalize hq : (x0-1)/2 = q at hd ⊢
  generalize ht : 4*M-2-2*q = t at hd ⊢
  generalize hl : min t q = l at hd ⊢
  generalize hr : max t q = r at hd ⊢
  generalize hs : q-(4*M-2*r-1) = s at hd ⊢
  generalize hk : 2*l+2-r = k at hd ⊢
  have ord : (t = l ∧ q = r) ∨ (t = r ∧ q = l) := by omega
  have hb : 2 ≤ l ∧ l < r ∧ r ≤ 2*M-2 ∧ l%2 = 0 := by omega
  have sp : s + (4*M-2*r-1) = q ∧ k+r = 2*l+2 := by omega
  have hc : c ≤ a ∧ a+t = c+4*M-1 := by omega
  clear hd hl hr hs hk hq ht hx lo _hi ha
  dsimp only [gapEdges,zipHoles]; directCap

/-! Realization in a parent map only needs the edge witnesses. -/

theorem cap_even_hp_e0_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c hp : Nat) (ho : hp%2 = 0) (hg : 2 ≤ hp) (ha : c ≤ a)
    (edges : ∀ e ∈ cap_even_hp_e0 a c hp, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (2*hp+2) := by
  obtain ⟨hl,hw⟩ := cap_even_hp_e0_bijective a c hp ho hg ha
  exact cap_box_bijection (N := 2*hp+1) (es := cap_even_hp_e0 a c hp) ⟨edges,hl,hw⟩

theorem cap_even_hp_e1_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c hp : Nat) (ho : hp%2 = 0) (hg : 2 ≤ hp) (ha : c ≤ a)
    (edges : ∀ e ∈ cap_even_hp_e1 a c hp, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (2*hp+1) := by
  obtain ⟨hl,hw⟩ := cap_even_hp_e1_bijective a c hp ho hg ha
  exact cap_box_bijection (N := 2*hp) (es := cap_even_hp_e1 a c hp) ⟨edges,hl,hw⟩

theorem cap_odd_hp_e0_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c hp x0 : Nat) (ho : hp%2 = 1)
    (hx : x0%2 = 0) (lo : 2 ≤ x0) (hi : x0 ≤ 2*hp) (ha : a = c+x0)
    (edges : ∀ e ∈ cap_odd_hp_e0 a c hp x0, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (2*hp+3) := by
  obtain ⟨hl,hw⟩ := cap_odd_hp_e0_bijective a c hp x0 ho hx lo hi ha
  exact cap_box_bijection (N := 2*hp+2) (es := cap_odd_hp_e0 a c hp x0) ⟨edges,hl,hw⟩

theorem cap_odd_hp_e1_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c hp x0 : Nat) (ho : hp%2 = 1)
    (hx : x0%2 = 1) (_lo : 1 ≤ x0) (hi : x0 ≤ 2*hp-1) (ha : a = c+x0)
    (edges : ∀ e ∈ cap_odd_hp_e1 a c hp x0, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (2*hp+2) := by
  obtain ⟨hl,hw⟩ := cap_odd_hp_e1_bijective a c hp x0 ho hx _lo hi ha
  exact cap_box_bijection (N := 2*hp+1) (es := cap_odd_hp_e1 a c hp x0) ⟨edges,hl,hw⟩

theorem cap_e2_std_e0_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c hp x0 : Nat) (ho : hp%2 = 1) (hg : 3 ≤ hp)
    (hx : x0%2 = 0) (lo : 6 ≤ x0) (hi : x0 ≤ 2*hp) (ha : a = c+x0)
    (edges : ∀ e ∈ cap_e2_std_e0 a c hp x0, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (2*hp+11) := by
  obtain ⟨hl,hw⟩ := cap_e2_std_e0_bijective a c hp x0 ho hg hx lo hi ha
  exact cap_box_bijection (N := 2*hp+10) (es := cap_e2_std_e0 a c hp x0) ⟨edges,hl,hw⟩

theorem cap_udu_uu_s1_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c M d : Nat) (hm : 2 ≤ M) (hd : d ≤ 1)
    (ha : a = c+(4*M+8-9-2*d))
    (edges : ∀ e ∈ cap_udu_uu_s1 a c M d, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (4*M+9) := by
  obtain ⟨hl,hw⟩ := cap_udu_uu_s1_bijective a c M d hm hd ha
  exact cap_box_bijection (N := 4*M+8) (es := cap_udu_uu_s1 a c M d) ⟨edges,hl,hw⟩

theorem cap_udu_e0_s1_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c M d : Nat) (hm : 2 ≤ M) (hd : d ≤ 2)
    (ha : a = c+(4*M+8-5-2*d))
    (edges : ∀ e ∈ cap_udu_e0_s1 a c M d, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (4*M+9) := by
  obtain ⟨hl,hw⟩ := cap_udu_e0_s1_bijective a c M d hm hd ha
  exact cap_box_bijection (N := 4*M+8) (es := cap_udu_e0_s1 a c M d) ⟨edges,hl,hw⟩

theorem cap_udu_uu_s0_diag_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c k : Nat) (hk : 1 ≤ k)
    (ha : a = c+(4*(3*k+2)-(4*k+3)))
    (edges : ∀ e ∈ cap_udu_uu_s0_diag a c k, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (4*(3*k+2)+1) := by
  obtain ⟨hl,hw⟩ := cap_udu_uu_s0_diag_bijective a c k hk ha
  exact cap_box_bijection (N := 4*(3*k+2)) (es := cap_udu_uu_s0_diag a c k) ⟨edges,hl,hw⟩

theorem cap_udu_e0_s0_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0)
    (hd : s0Domain (2*M) (4*M-2-x0) 1)
    (edges : ∀ e ∈ cap_udu_e0_s0 a c M x0, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (4*M+1) := by
  obtain ⟨hl,hw⟩ := cap_udu_e0_s0_bijective a c M x0 hm hx lo hi ha hd
  exact cap_box_bijection (N := 4*M) (es := cap_udu_e0_s0 a c M x0) ⟨edges,hl,hw⟩

theorem cap_udu_uu_s0_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0)
    (hd : s0Domain (2*M) (4*M-x0) 0 ∨ (5 ≤ M ∧ 4*M-x0 = 2*M-(4*M-x0-1)/2))
    (edges : ∀ e ∈ cap_udu_uu_s0 a c M x0, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (4*M+1) := by
  obtain ⟨hl,hw⟩ := cap_udu_uu_s0_bijective a c M x0 hm hx lo hi ha hd
  exact cap_box_bijection (N := 4*M) (es := cap_udu_uu_s0 a c M x0) ⟨edges,hl,hw⟩

theorem cap_udu_gap2_top_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c M : Nat) (hm : 2 ≤ M) (ha : a = c+(4*M-1))
    (edges : ∀ e ∈ cap_udu_gap2_top a c M, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (4*M+1) := by
  obtain ⟨hl,hw⟩ := cap_udu_gap2_top_bijective a c M hm ha
  exact cap_box_bijection (N := 4*M) (es := cap_udu_gap2_top a c M) ⟨edges,hl,hw⟩

theorem cap_udu_gap2_a1_filled {V : Type} (parent : V → V) (f : V → Nat)
    (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0) (hd : gapDomain M x0)
    (edges : ∀ e ∈ cap_udu_gap2_a1 a c M x0, Box.At parent f e.1 e.2) :
    Box.Filled parent f a c (4*M+1) := by
  obtain ⟨hl,hw⟩ := cap_udu_gap2_a1_bijective a c M x0 hm hx lo hi ha hd
  exact cap_box_bijection (N := 4*M) (es := cap_udu_gap2_a1 a c M x0) ⟨edges,hl,hw⟩

/-! ### Direct bridges to `GracefulDiam6.SD62.Filled` -/

private theorem box_natDist_eq (a b : Nat) : Box.natDist a b = GracefulDiam6.natDist a b := rfl

theorem box_filled_to_sd62_filled {T : RootedH3Tree} {f : H3Vertex T → Nat} {a c n : Nat}
    (h : Box.Filled H3Vertex.parent f a c n) : Filled f a c n := by
  refine ⟨h.1, fun d lo hi => ?_⟩
  obtain ⟨v, hv⟩ := h.2 d lo hi
  exact ⟨v, by rw [IntervalCover.weight, ← box_natDist_eq]; exact hv⟩

theorem cap_box_sd62_filled {T : RootedH3Tree} {f : H3Vertex T → Nat}
    {a c N : Nat} {es : List (Nat × Nat)}
    (edges : ∀ e ∈ es, IntervalCover.At f e.1 e.2)
    (labels : (es.map Prod.snd).Perm (range' a (N+1)))
    (weights : (es.map Box.dist).Perm (range' c (N+1))) :
    Filled f a c (N+1) :=
  box_filled_to_sd62_filled (cap_box_bijection (parent := H3Vertex.parent) ⟨edges, labels, weights⟩)

theorem cap_e2_std_e1_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat) (a c hp x0 : Nat)
    (hhp_odd : hp%2 = 1) (hhp_ge : 3 ≤ hp)
    (hx0_odd : x0%2 = 1) (hx0_lo : 7 ≤ x0) (hx0_hi : x0 ≤ 2*hp+3)
    (ha : a = c+x0)
    (edges : ∀ e ∈ cap_e2_std_e1 a c hp x0, IntervalCover.At f e.1 e.2) :
    Filled f a c (2*hp+10) :=
  box_filled_to_sd62_filled (cap_e2_std_e1_filled H3Vertex.parent f a c hp x0
    hhp_odd hhp_ge hx0_odd hx0_lo hx0_hi ha edges)

theorem cap_even_hp_e0_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c hp : Nat) (ho : hp%2 = 0) (hg : 2 ≤ hp) (ha : c ≤ a)
    (edges : ∀ e ∈ cap_even_hp_e0 a c hp, IntervalCover.At f e.1 e.2) :
    Filled f a c (2*hp+2) :=
  box_filled_to_sd62_filled (cap_even_hp_e0_filled H3Vertex.parent f
    a c hp ho hg ha edges)

theorem cap_even_hp_e1_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c hp : Nat) (ho : hp%2 = 0) (hg : 2 ≤ hp) (ha : c ≤ a)
    (edges : ∀ e ∈ cap_even_hp_e1 a c hp, IntervalCover.At f e.1 e.2) :
    Filled f a c (2*hp+1) :=
  box_filled_to_sd62_filled (cap_even_hp_e1_filled H3Vertex.parent f
    a c hp ho hg ha edges)

theorem cap_odd_hp_e0_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c hp x0 : Nat) (ho : hp%2 = 1)
    (hx : x0%2 = 0) (lo : 2 ≤ x0) (hi : x0 ≤ 2*hp) (ha : a = c+x0)
    (edges : ∀ e ∈ cap_odd_hp_e0 a c hp x0, IntervalCover.At f e.1 e.2) :
    Filled f a c (2*hp+3) :=
  box_filled_to_sd62_filled (cap_odd_hp_e0_filled H3Vertex.parent f
    a c hp x0 ho hx lo hi ha edges)

theorem cap_odd_hp_e1_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c hp x0 : Nat) (ho : hp%2 = 1)
    (hx : x0%2 = 1) (_lo : 1 ≤ x0) (hi : x0 ≤ 2*hp-1) (ha : a = c+x0)
    (edges : ∀ e ∈ cap_odd_hp_e1 a c hp x0, IntervalCover.At f e.1 e.2) :
    Filled f a c (2*hp+2) :=
  box_filled_to_sd62_filled (cap_odd_hp_e1_filled H3Vertex.parent f
    a c hp x0 ho hx _lo hi ha edges)

theorem cap_e2_std_e0_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c hp x0 : Nat) (ho : hp%2 = 1) (hg : 3 ≤ hp)
    (hx : x0%2 = 0) (lo : 6 ≤ x0) (hi : x0 ≤ 2*hp) (ha : a = c+x0)
    (edges : ∀ e ∈ cap_e2_std_e0 a c hp x0, IntervalCover.At f e.1 e.2) :
    Filled f a c (2*hp+11) :=
  box_filled_to_sd62_filled (cap_e2_std_e0_filled H3Vertex.parent f
    a c hp x0 ho hg hx lo hi ha edges)

theorem cap_udu_uu_s1_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c M d : Nat) (hm : 2 ≤ M) (hd : d ≤ 1)
    (ha : a = c+(4*M+8-9-2*d))
    (edges : ∀ e ∈ cap_udu_uu_s1 a c M d, IntervalCover.At f e.1 e.2) :
    Filled f a c (4*M+9) :=
  box_filled_to_sd62_filled (cap_udu_uu_s1_filled H3Vertex.parent f
    a c M d hm hd ha edges)

theorem cap_udu_e0_s1_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c M d : Nat) (hm : 2 ≤ M) (hd : d ≤ 2)
    (ha : a = c+(4*M+8-5-2*d))
    (edges : ∀ e ∈ cap_udu_e0_s1 a c M d, IntervalCover.At f e.1 e.2) :
    Filled f a c (4*M+9) :=
  box_filled_to_sd62_filled (cap_udu_e0_s1_filled H3Vertex.parent f
    a c M d hm hd ha edges)

theorem cap_udu_uu_s0_diag_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c k : Nat) (hk : 1 ≤ k)
    (ha : a = c+(4*(3*k+2)-(4*k+3)))
    (edges : ∀ e ∈ cap_udu_uu_s0_diag a c k, IntervalCover.At f e.1 e.2) :
    Filled f a c (4*(3*k+2)+1) :=
  box_filled_to_sd62_filled (cap_udu_uu_s0_diag_filled H3Vertex.parent f
    a c k hk ha edges)

theorem cap_udu_e0_s0_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0)
    (hd : s0Domain (2*M) (4*M-2-x0) 1)
    (edges : ∀ e ∈ cap_udu_e0_s0 a c M x0, IntervalCover.At f e.1 e.2) :
    Filled f a c (4*M+1) :=
  box_filled_to_sd62_filled (cap_udu_e0_s0_filled H3Vertex.parent f
    a c M x0 hm hx lo hi ha hd edges)

theorem cap_udu_uu_s0_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0)
    (hd : s0Domain (2*M) (4*M-x0) 0 ∨ (5 ≤ M ∧ 4*M-x0 = 2*M-(4*M-x0-1)/2))
    (edges : ∀ e ∈ cap_udu_uu_s0 a c M x0, IntervalCover.At f e.1 e.2) :
    Filled f a c (4*M+1) :=
  box_filled_to_sd62_filled (cap_udu_uu_s0_filled H3Vertex.parent f
    a c M x0 hm hx lo hi ha hd edges)

theorem cap_udu_gap2_top_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c M : Nat) (hm : 2 ≤ M) (ha : a = c+(4*M-1))
    (edges : ∀ e ∈ cap_udu_gap2_top a c M, IntervalCover.At f e.1 e.2) :
    Filled f a c (4*M+1) :=
  box_filled_to_sd62_filled (cap_udu_gap2_top_filled H3Vertex.parent f
    a c M hm ha edges)

theorem cap_udu_gap2_a1_sd62_filled {T : RootedH3Tree} (f : H3Vertex T → Nat)
    (a c M x0 : Nat) (hm : 2 ≤ M) (hx : x0%2 = 1)
    (lo : 2*M+1 ≤ x0) (hi : x0 ≤ 4*M-3) (ha : a = c+x0) (hd : gapDomain M x0)
    (edges : ∀ e ∈ cap_udu_gap2_a1 a c M x0, IntervalCover.At f e.1 e.2) :
    Filled f a c (4*M+1) :=
  box_filled_to_sd62_filled (cap_udu_gap2_a1_filled H3Vertex.parent f
    a c M x0 hm hx lo hi ha hd edges)

end GracefulDiam6.SD62
