import GracefulDiam6.Superdock62Turn

/-! Four direct leaves. Two omitted ranks translate the alternating
    charges by two columns. The last root supplies the translation. -/
namespace GracefulDiam6.SD62
open Ranks
namespace DoubleGap
open List
variable {T : RootedH3Tree}

/-- The middle has even length. The first missing low host and the last
    missing high host let us pay the low hosts two columns to the right. -/
theorem shifted (n i a b : Nat) (ms : List Nat) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (even : ms.length % 2 = 0) (odd : ∀ v ∈ ms, v % 2 = 1) :
    Reach n (i+4) (i+1) (charges n (2*i+4) (a :: 0 :: (ms ++ [0,b]))) := by
  have high : label n (2*i+4) = n-(i+2) := by unfold label; split <;> omega
  have low : label n (2*i+4+1+1+1) = i+4 := by unfold label; split <;> omega
  match ms with
  | [] =>
    simp only [nil_append,charges,high,low,replicate_zero]
    exact ((Reach.stop.oddR ha).oddU hb).reorder (perm_append_comm_assoc _ _ _)
  | [_] => simp at even
  | c :: d :: rest =>
    have h := shifted n (i+1) c b rest (odd c (by simp)) hb
      (by simp only [length_cons] at even; omega) (fun v hv => odd v (by simp [hv]))
    rw [show 2*(i+1)+4 = 2*i+4+1+1 by omega, charges, charges, replicate_zero, nil_append] at h
    have step := (h.oddR ha).oddU (odd d (by simp))
    rw [charges, charges, high, replicate_zero, nil_append, cons_append, charges,
      cons_append, charges, low]
    apply step.reorder
    rw [← List.append_assoc (replicate a _) (replicate c _) _]
    simpa only [List.append_assoc] using
      (perm_append_comm_assoc (replicate d (i+4))
        (replicate a (n-(i+2)) ++ replicate c (label n (2*i+4+1+1)))
        (charges n (2*i+4+1+1+1+1) (rest ++ [0,b])))

private theorem advanceEven {n : Nat} {ps : List Nat} (h : Reach n 4 1 ps)
    (z w b : Nat) (eb : b % 2 = 0) (ez : z % 2 = 0) (ew : w % 2 = 0)
    (enough : 2 ≤ w) (room : z = 0 ∨ 4 ≤ w) :
    Reach n 2 1 (replicate z 1 ++ (replicate w (n-1) ++ (replicate b 3 ++ ps))) := by
  have init : Reach n 2 1 (replicate 2 (n-1) ++ (replicate b 3 ++ ps)) := by
    have t := ((h.r.low (b/2)).r)
    rw [show 2*(b/2) = b by omega] at t
    exact t.reorder ((List.perm_middle (a := n-1) (l₁ := replicate b 3) (l₂ := ps)).cons _)
  by_cases e : z = 0
  · subst z
    have t := init.high (w/2-1)
    rw [show w = 2*(w/2-1)+2 by omega, ← replicate_append_replicate, List.append_assoc]
    exact t
  have t := (((init.r).low (z/2)).l).high (w/2-2)
  rw [show 2*(z/2) = z by omega] at t
  have u : Reach n 2 1 (replicate (2*(w/2-2)+1) (n-1) ++
      (replicate z 1 ++ (replicate 3 (n-1) ++ (replicate b 3 ++ ps)))) := by
    rw [← replicate_append_replicate, List.append_assoc]
    exact t
  apply u.reorder
  have eq : replicate w (n-1) = replicate (2*(w/2-2)+1) (n-1) ++ replicate 3 (n-1) := by
    rw [replicate_append_replicate, show 2*(w/2-2)+1+3 = w by omega]
  rw [eq, List.append_assoc]
  exact perm_append_comm_assoc _ _ _

private abbrev wt (x : V T) := (third x).length

private theorem same {r : V T → Nat} {j k : Nat} {x : V T} (hx : r x = j)
    (xs : List (V T)) (p : ∀ v ∈ xs, v.parent = x) (e : xs.length % 2 = 0)
    (eq : k = j ∨ k = j+1) : Run r k k (xs.map H3Vertex.parent) := by
  match xs with
  | [] => exact .nil _
  | [_] => simp at e
  | u :: v :: tail =>
    have h := same hx tail (fun z hz => p z (by simp [hz]))
      (by simp only [length_cons] at e; omega) eq
    rw [map_cons,map_cons,p u (by simp),p v (by simp)]
    rcases eq with rfl|rfl
    · exact .forward hx (.back hx h)
    · exact .back hx (.forward hx h)

/-- The two zero slots of x must straddle the middle. A pair from x
    carries any even number of visits to y between the two crossings. -/
private theorem middle (x y : V T) (xs ys : List (V T))
    (px : ∀ v ∈ xs, v.parent = x) (py : ∀ v ∈ ys, v.parent = y)
    (ex : xs.length % 2 = 0) (ey : ys.length % 2 = 0) (ok : xs ≠ [] ∨ ys = []) :
    ∃ ms : List (V T), ms.Perm (xs ++ ys) ∧
      ∀ r : V T → Nat, r x = 1 → r y = 2 → Run r 1 1 (ms.map H3Vertex.parent) := by
  match xs with
  | [] =>
    have e := ok.resolve_left (by simp)
    subst ys
    exact ⟨[], .nil, fun _ _ _ => .nil _⟩
  | [_] => simp at ex
  | u :: v :: tail =>
    refine ⟨tail ++ u :: (ys ++ [v]), ?_, ?_⟩
    · have q := (List.perm_append_comm (l₁ := ys) (l₂ := [v])).cons u
      apply (q.append_left tail).trans
      simpa only [List.cons_append,List.nil_append,List.append_assoc] using
        perm_append_comm_assoc tail [u,v] ys
    · intro r hx hy
      rw [map_append,map_cons,map_append,map_singleton,px u (by simp),px v (by simp)]
      exact (same hx tail (fun z hz => px z (by simp [hz]))
        (by simp only [length_cons] at ex; omega) (.inl rfl)).join
        (.forward hx ((same hy ys py ey (.inl rfl)).join (.back hx (.nil _))))

private theorem layout (e a b z w : V T) (xs ys ms zs ts : List (V T))
    (perm : ms.Perm (xs ++ ys)) :
    ((e :: a :: z :: (ms ++ [w,b])) ++ (zs ++ ts)).Perm
      (e :: (a :: xs ++ (z :: w :: zs)) ++ (b :: ys ++ ts)) := by
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  apply Perm.cons
  apply Perm.cons
  refine ((perm.append_right _).cons z).trans ?_
  rw [List.append_assoc]
  apply List.perm_middle.symm.trans
  apply Perm.append_left
  have q := perm_append_comm_assoc ys (w :: b :: zs) ts
  have t : ((w :: b :: zs) ++ (ys ++ ts)).Perm (w :: (zs ++ b :: (ys ++ ts))) := by
    simp only [List.cons_append]
    exact (List.perm_middle.symm).cons w
  apply Perm.cons
  simpa only [List.cons_append,List.append_assoc] using q.trans t

private theorem lastOwner (v : V T) (u : V T) (h : u ∈ third v) : u.parent = v := by
  cases v <;> simp [third] at h
  obtain ⟨i,_,rfl⟩ := h
  rfl

private theorem zeroTerminal (x : V T) (z : V T) (h : z ∈ terminal x) : third z = [] := by
  cases x <;> simp [terminal] at h <;>
    obtain ⟨i,_,rfl⟩ := h <;> rfl

private theorem assemble (hc : T.centerLeaves = 0) (r x y : V T)
    (p : [r,x,y].Perm (roots T)) (slots zs ts : List (V T))
    (part : (slots ++ (zs ++ ts)).Perm ([r,x,y].flatMap children))
    (left : ∀ v ∈ zs, v ∈ terminal x) (right : ∀ v ∈ ts, v ∈ terminal y)
    (run : ∀ f, Span f 0 [r,x,y] → Run f 0 3 (slots.map H3Vertex.parent))
    (steps : ∀ n, Reach n 2 1 (replicate zs.length 1 ++
        (replicate ts.length (n-1) ++ charges n 3 (slots.map wt)))) : Zero T := by
  let rs := [r,x,y]
  let extra := zs ++ ts
  have no : extra.flatMap third = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨u,h,m⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp h with l|q
    · simp [zeroTerminal x u (left u l)] at m
    · simp [zeroTerminal y u (right u q)] at m
  have lp := part.flatMap_right third
  rw [List.flatMap_append,no,List.append_nil] at lp
  have full : (rs ++ slots ++ (extra ++ slots.flatMap third)).Perm T.nonRootVertices := by
    rw [← reassemble hc]
    have q := (children_group rs).trans (p.flatMap_right row)
    simpa only [List.append_assoc,extra,rs] using
      ((part.append lp).append_left rs).trans (by simpa only [List.append_assoc,rs] using q)
  have owner (v : V T) (h : v ∈ slots ++ extra) : v.parent ∈ rs := by
    obtain ⟨t,ht,m⟩ := List.mem_flatMap.mp (part.mem_iff.mp h)
    rw [children_parent _ _ m]
    exact ht
  apply realize_remaining (rs := rs) (slots := slots) (rest := extra ++ slots.flatMap third)
    (t := 3) full (fun v h => roots_parent v (p.mem_iff.mp h)) (by simp [rs])
    (fun v h => owner v (List.mem_append.mpr (.inl h))) _ run
  · intro n f s
    obtain ⟨h,g⟩ := span_append.mp s
    have rank := charges_eq g n (fun u => (third u).length)
    rw [Nat.zero_add] at rank
    change Span f 0 [r,x,y] at h
    have l : zs.map (label n ∘ f ∘ H3Vertex.parent) = replicate zs.length 1 := by
      apply List.map_eq_replicate_iff.mpr
      intro v hv
      simp only [Function.comp_apply,children_parent x v
        (List.mem_append.mpr (.inr (left v hv))),h.2.1]
      rfl
    have q : ts.map (label n ∘ f ∘ H3Vertex.parent) = replicate ts.length (n-1) := by
      apply List.map_eq_replicate_iff.mpr
      intro v hv
      simp only [Function.comp_apply,children_parent y v
        (List.mem_append.mpr (.inr (right v hv))),h.2.2.1]
      rfl
    rw [List.map_append,show extra = zs ++ ts from rfl,List.map_append,l,q,List.append_assoc]
    have ident := List.map_map (l := slots.flatMap third) (f := H3Vertex.parent)
      (g := label n ∘ f)
    rw [parents lastOwner,rank] at ident
    change charges n 3 (slots.map wt) = (slots.flatMap third).map
      (label n ∘ f ∘ H3Vertex.parent) at ident
    rw [← ident]
    exact steps n
  · intro v h
    rcases List.mem_append.mp h with a|a
    · exact List.mem_append.mpr (.inl (owner v (List.mem_append.mpr (.inr a))))
    obtain ⟨u,m,hu⟩ := List.mem_flatMap.mp a
    rw [lastOwner _ _ hu]
    exact List.mem_append.mpr (.inr m)

/-- The first row is one positive even star. The other two rows have
    odd positive star sizes and at least two terminal children each. -/
def Fits (r x y : V T) : Prop :=
  (active r).length = 1 ∧ terminal r = [] ∧
  (∀ e ∈ active r, (third e).length % 2 = 0) ∧
  (∀ v ∈ active x ++ active y, (third v).length % 2 = 1) ∧
  (active x).length % 2 = 1 ∧ (active y).length % 2 = 1 ∧
  2 ≤ (terminal x).length ∧ 2 ≤ (terminal y).length ∧
  (3 ≤ (active x).length ∨ (active y).length = 1) ∧
  ((terminal x).length = 2 ∨ 4 ≤ (terminal y).length)

def Plan (T : RootedH3Tree) : Prop :=
  ∃ r x y : V T, [r,x,y].Perm (roots T) ∧ Fits r x y

private theorem split {α : Type} (xs : List α) (h : 0 < xs.length) :
    ∃ a as, xs = a :: as := by
  cases xs with
  | nil => simp at h
  | cons a as => exact ⟨a,as,rfl⟩

/-- Two additional freedoms: odd pairs can make round trips to the first
    root, and the skipped low line can carry any even charge. -/
private theorem core (hc : T.centerLeaves = 0) (r x y : V T) (p : [r,x,y].Perm (roots T))
    (e a b z w : V T) (rs xs ys zs : List (V T))
    (pr : (e :: rs).Perm (children r))
    (px : ((a :: xs) ++ (z :: w :: zs)).Perm (children x))
    (py : ((b :: ys) ++ terminal y).Perm (children y))
    (he : wt e % 2 = 0) (hz : wt z % 2 = 0)
    (ho : ∀ v ∈ rs ++ ((a :: xs) ++ (b :: ys)), wt v % 2 = 1)
    (left : ∀ v ∈ w :: zs, v ∈ terminal x)
    (lr : rs.length % 2 = 0) (ex : xs.length % 2 = 0) (ey : ys.length % 2 = 0)
    (ez : zs.length % 2 = 0) (ew : (terminal y).length % 2 = 0)
    (ny : 2 ≤ (terminal y).length) (ok : xs ≠ [] ∨ ys = [])
    (room : zs.length = 0 ∨ 4 ≤ (terminal y).length) : Zero T := by
  have parentR (v : V T) (h : v ∈ rs) : v.parent = r :=
    children_parent r v (pr.mem_iff.mp (by simp [h]))
  obtain ⟨ms,perm,run⟩ := middle x y xs ys
    (fun v h => children_parent x v (px.mem_iff.mp (by simp [h])))
    (fun v h => children_parent y v (py.mem_iff.mp (by simp [h]))) ex ey ok
  refine assemble hc r x y p (e :: a :: z :: ((rs ++ ms) ++ [w,b])) zs (terminal y)
    ?_ (fun v h => left v (by simp [h])) (fun _ h => h) ?_ ?_
  · have move := (perm_append_comm_assoc [a,z] rs
        ((ms ++ [w,b]) ++ (zs ++ terminal y))).cons e
    have rest : ((a :: z :: (ms ++ [w,b])) ++ (zs ++ terminal y)).Perm
        (((a :: xs) ++ z :: w :: zs) ++ ((b :: ys) ++ terminal y)) :=
      (layout e a b z w xs ys ms zs (terminal y) perm).cons_inv
    have all := pr.append (px.append py)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply List.Perm.trans _ all
    simp only [List.append_assoc,List.cons_append,List.nil_append] at move ⊢
    apply move.trans
    apply List.Perm.cons
    apply List.Perm.append_left
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using rest
  · intro f s
    have pe := children_parent r e (pr.mem_iff.mp (by simp))
    have pa := children_parent x a (px.mem_iff.mp (by simp))
    have pb := children_parent y b (py.mem_iff.mp (by simp))
    have pz := children_parent x z (px.mem_iff.mp (by simp))
    have pw := children_parent x w (px.mem_iff.mp (by simp))
    simp only [List.map_cons,List.map_append,List.map_nil,pe,pa,pb,pz,pw]
    have u := s.2.1
    have v := s.2.2.1
    exact .forward s.1 (.forward u (.back u (((same s.1 rs parentR lr (.inr rfl)).join
      (run f u v)).join (.forward u (.forward v (.nil _))))))
  · intro n
    have wm : ((rs ++ ms).map wt).length % 2 = 0 := by
      rw [List.length_map,List.length_append,perm.length_eq,List.length_append]
      omega
    have odd (v : Nat) (h : v ∈ (rs ++ ms).map wt) : v % 2 = 1 := by
      obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
      apply ho u
      rcases List.mem_append.mp m with h|h
      · exact List.mem_append.mpr (.inl h)
      rcases List.mem_append.mp (perm.mem_iff.mp h) with hx|hy
      · simp [hx]
      · simp [hy]
    have st := shifted n 0 (wt a) (wt b) ((rs ++ ms).map wt)
      (ho a (by simp)) (ho b (by simp)) wm odd
    have moved := advanceEven st zs.length (terminal y).length (wt z) hz ez ew ny room
    have first := moved.low (wt e/2)
    rw [show 2*(wt e/2) = wt e by omega] at first
    have zeroW : wt w = 0 := by simp [wt,zeroTerminal x w (left w (by simp))]
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_append,List.map_cons,
        List.map_cons,List.map_nil,zeroW,charges,show label n 3 = 2 by rfl]
    apply first.reorder
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    apply List.Perm.append_left
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    apply List.Perm.append_left
    apply List.Perm.append_left
    simp only [charges,replicate_zero,List.nil_append]
    exact perm_append_comm_assoc _ _ _

theorem zero (hc : T.centerLeaves = 0)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : Plan T) : Zero T := by
  obtain ⟨r,x,y,p,one,empty,he,ho,lx,ly,nx,ny,ok,room⟩ := plan
  obtain ⟨e,es,re⟩ := split (active r) (by omega)
  obtain ⟨a,xs,ax⟩ := split (active x) (by omega)
  obtain ⟨b,ys,ay⟩ := split (active y) (by omega)
  obtain ⟨z,zz,zx⟩ := split (terminal x) (by omega)
  rw [zx,List.length_cons] at nx
  obtain ⟨w,zs,hz⟩ := split zz (by omega)
  rw [hz] at zx
  rw [re,List.length_cons] at one
  rw [List.eq_nil_of_length_eq_zero (show es.length = 0 by omega)] at re
  have rowx := lens x (p.mem_iff.mp (by simp))
  have rowy := lens y (p.mem_iff.mp (by simp))
  simp only [children,ax,ay,zx,List.length_append,List.length_cons] at rowx rowy lx ly ok room
  refine core hc r x y p e a b z w [] xs ys zs
    (by simp [children,re,empty]) (by simp [children,ax,zx]) (by simp [children,ay])
    (he e (by simp [re])) (by simp [wt,zeroTerminal x z (by simp [zx])])
    (fun v h => ho v (by simpa only [ax,ay,List.nil_append] using h))
    (fun v h => by simp [zx]; exact .inr (by simpa using h)) rfl (by omega) (by omega)
    (by omega) (by omega) ny ?_ (by omega)
  by_cases ne : xs = []
  · rw [ne,List.length_nil] at ok
    exact .inr (List.eq_nil_of_length_eq_zero (by omega))
  · exact .inl ne

def odds (x : V T) := (active x).filter fun u => decide ((third u).length % 2 = 1)
def evens (x : V T) := (active x).filter fun u => !decide ((third u).length % 2 = 1)

/-- The first row can have any number of odd pairs. The second can
    supply one positive even star in place of its first empty slot. -/
def Wide (r x y : V T) : Prop :=
  (evens r).length = 1 ∧ terminal r = [] ∧ (evens x).length ≤ 1 ∧
  (∀ v ∈ active y, (third v).length % 2 = 1) ∧
  (odds x).length % 2 = 1 ∧ (active y).length % 2 = 1 ∧
  2 ≤ (evens x ++ terminal x).length ∧ 2 ≤ (terminal y).length ∧
  (3 ≤ (odds x).length ∨ (active y).length = 1) ∧
  ((evens x ++ terminal x).length = 2 ∨ 4 ≤ (terminal y).length)

def WidePlan (T : RootedH3Tree) : Prop :=
  ∃ r x y : V T, [r,x,y].Perm (roots T) ∧ Wide r x y

private theorem evenW {x v : V T} (h : v ∈ evens x) : wt v % 2 = 0 := by
  have n : ¬ (third v).length % 2 = 1 := by simpa using (List.mem_filter.mp h).2
  unfold wt
  omega

theorem wide_zero (hc : T.centerLeaves = 0)
    (lens : ∀ x ∈ roots T, (children x).length % 2 = 1) (plan : WidePlan T) : Zero T := by
  obtain ⟨r,x,y,p,one,empty,bound,oy,lx,ly,nx,ny,ok,room⟩ := plan
  obtain ⟨e,es,re⟩ := split (evens r) (by omega)
  rw [re,List.length_cons] at one
  rw [List.eq_nil_of_length_eq_zero (show es.length = 0 by omega)] at re
  obtain ⟨a,xs,ax⟩ := split (odds x) (by omega)
  obtain ⟨b,ys,ay⟩ := split (active y) (by omega)
  obtain ⟨z,zz,zx⟩ := split (evens x ++ terminal x) (by omega)
  rw [zx,List.length_cons] at nx
  obtain ⟨w,zs,zw⟩ := split zz (by omega)
  rw [zw] at zx
  have pr : (e :: odds r).Perm (children r) := by
    have t : (odds r ++ evens r).Perm (active r) := List.filter_append_perm _ _
    rw [children,empty,List.append_nil]
    apply List.Perm.trans _ t
    rw [re]
    exact List.perm_append_comm (l₁ := [e]) (l₂ := odds r)
  have px : ((a :: xs) ++ z :: w :: zs).Perm (children x) := by
    have t : (odds x ++ evens x).Perm (active x) := List.filter_append_perm _ _
    rw [← ax,← zx,← List.append_assoc]
    exact t.append_right _
  have py : ((b :: ys) ++ terminal y).Perm (children y) := by
    rw [← ay]
    exact .refl _
  have hz : wt z % 2 = 0 ∧ ∀ v ∈ w :: zs, v ∈ terminal x := by
    cases h : evens x with
    | nil =>
      rw [h,List.nil_append] at zx
      exact ⟨by simp [wt,zeroTerminal x z (by simp [zx])],fun v m => by rw [zx]; simp [m]⟩
    | cons t ts =>
      rw [h,List.length_cons] at bound
      rw [List.eq_nil_of_length_eq_zero (show ts.length = 0 by omega)] at h
      rw [h,List.singleton_append] at zx
      obtain ⟨rfl,eq⟩ := List.cons.inj zx
      exact ⟨evenW (x := x) (by simp [h]),fun v m => eq.symm ▸ m⟩
  have lr := lens r (p.mem_iff.mp (by simp))
  have lenx := lens x (p.mem_iff.mp (by simp))
  have leny := lens y (p.mem_iff.mp (by simp))
  rw [← pr.length_eq,List.length_cons] at lr
  rw [← px.length_eq,List.length_append] at lenx
  rw [← py.length_eq,List.length_append] at leny
  simp only [ax,ay,zx,List.length_cons] at lx ly lenx leny ok room
  refine core hc r x y p e a b z w (odds r) xs ys zs pr px py
    (evenW (x := r) (by simp [re])) hz.1 ?_ hz.2 (by omega) (by omega)
    (by omega) (by omega) (by omega) ny ?_ (by omega)
  · intro v hv
    rw [← ax,← ay] at hv
    rcases List.mem_append.mp hv with h|h
    · exact of_decide_eq_true (List.mem_filter.mp h).2
    rcases List.mem_append.mp h with h|h
    · exact of_decide_eq_true (List.mem_filter.mp h).2
    · exact oy v h
  · by_cases e : xs = []
    · rw [e,List.length_nil] at ok
      exact .inr (List.eq_nil_of_length_eq_zero (by omega))
    · exact .inl e

end DoubleGap

theorem four_double_gap (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : DoubleGap.Plan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 _ odd => DoubleGap.zero h0 odd plan)

theorem four_wide_gap (D : Diam6Tree) (h : Hyp D) (hc : D.centerLeaves = 4)
    (plan : DoubleGap.WidePlan {D.toRootedH3Tree with centerLeaves := 0}) : Result D :=
  four_core D h hc (fun h0 _ odd => DoubleGap.wide_zero h0 odd plan)
end GracefulDiam6.SD62
