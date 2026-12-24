import GracefulDiam6.SD62Runs

/-! Two odd-star rows (one of even length and one of odd length) and
a row of 4h+2 positive even stars. The two direct leaves occupy internal
positions, changing the axes of the open cut. -/

namespace GracefulDiam6.SD62.Flex
open List Ranks TwoLane IntervalCover
theorem concat_price (n : Nat) (b : Bool) (k : Nat) (xs ys : List Nat) :
    price n b k (xs ++ ys) = price n b k xs ++ price n b (k+xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [price]
  | cons x xs ih =>
    rw [cons_append,price,price,ih,length_cons,append_assoc,show k+1+xs.length = k+(xs.length+1) by omega]

theorem dist_iff (i j d : Nat) : natDist i j = d ↔ i+d=j ∨ j+d=i := by
  unfold natDist
  split <;> omega

namespace Twin

variable {n a b h j t u v w : Nat} {al ah bl bh el eh : List Nat}

theorem pay (q : j = b+2*h+3)
    (la : al.length = a) (ha : ah.length = a+1)
    (lb : bl.length = b+1) (hb : bh.length = b)
    (le : el.length = 2*h) (he : eh.length = 2*h)
    (pa : All Odd al) (qa : All Odd ah) (pb : All Odd bl) (qb : All Odd bh)
    (pe : All Even el) (qe : All Even eh)
    (odd : Odd u) (low : Even v) (high : Even w) (n : Nat) :
    Reach n 1 2
      ((replicate u (n-(b+2)) ++ price n true (j+2) al ++ price n false (j+2) ah) ++
       ((price n true 2 bl ++ price n false 2 bh) ++
        (price n true (b+3) el ++ price n false (b+3) eh ++
          (replicate v (j+1) ++ replicate w (n-j))))) := by
  obtain ⟨ls,tail,rfl,sl,st,pl,pt⟩ := split_list ha qa
  obtain ⟨z,rfl⟩ := length_eq_one_iff.mp st
  have last : Reach n (j+1+a) (j+2+a) (replicate z (n-(j+2+a))) := by
    simpa only [append_nil] using Reach.oddR (n := n) (x := j+1+a) (y := j+2+a)
      (ps := []) .stop (pt z mem_cons_self)
  have pa' := ru la sl pa pl last
  have mid := bend (x := b+2+2*h) (y := b+3+2*h) (a := w) (b := v)
    (ps := price n false (j+2) ls ++ price n true (j+2) al ++ replicate z (n-(j+2+a)))
    (n := n) (by rw [show b+2+2*h+2 = j+1 by omega,show b+3+2*h+2 = j+2 by omega]; exact pa') high low
  have g₁ := cycle le he pe qe (x := b+2) (y := b+3) mid
  rw [show b+2+2*h+2 = j+1 by omega,show b+3+2*h = j by omega] at g₁
  have upper : All Odd (bh ++ [u]) := by
    intro r m
    rcases mem_append.mp m with t|t
    · exact qb r t
    · rw [mem_singleton.mp t]; exact odd
  have lowLen : (bh++[u]).length = b+1 := by simp [hb]
  rw [show b+2 = 1+(b+1) by omega,show b+3 = 2+(b+1) by omega] at g₁
  have p := ru lb lowLen pb upper g₁
  apply p.reorder
  simp only [concat_price,sl,hb,price,host,Bool.false_eq_true,ite_false,append_nil,show (1:Nat)+1=2 by rfl,show b+2+1=b+3 by rfl,
    show 2+b = b+2 by omega,show 1+(b+1) = b+2 by omega,show 2+(b+1) = b+3 by omega]
  apply perm_iff_count.mpr
  intro t
  simp only [count_append]
  ac_rfl

theorem free {as bs es : List Nat}
    (la : as.length = 2*a+2) (lb : bs.length = 2*b+1) (le : es.length = 4*h+2)
    (pa : All Odd as) (pb : All Odd bs) (pe : All Even es) :
    Free [[],[],as,bs,es] := by
  obtain ⟨u,r,rfl,odd,lr,pr⟩ := uncons (a := 2*a+1) la pa
  obtain ⟨al,ah,rfl,la',ha',pa',qa⟩ := split_list (a := a) (b := a+1) (by omega) pr
  obtain ⟨bl,bh,rfl,lb',hb',pb',qb⟩ := split_list (a := b+1) (b := b) (by omega) pb
  obtain ⟨el,z,rfl,le',lz,pe',pz⟩ := split_list (a := 2*h) (b := 2*h+2) (by omega) pe
  obtain ⟨eh,wz,rfl,he',lw,qe,pw⟩ := split_list (a := 2*h) (b := 2) lz pz
  obtain ⟨v,ws,rfl,low,lws,pws⟩ := uncons (a := 1) lw pw
  obtain ⟨w,rfl⟩ := length_eq_one_iff.mp lws
  have high := pws w mem_cons_self
  intro T slots
  let n := T.numEdges
  let j := b+2*h+3
  have g₁ := ((Slots.star 1 (n-(b+2)) u).join (Slots.strip 1 n true (j+2) al)).join
    (Slots.strip 1 n false (j+2) ah)
  have g₂ := (Slots.strip n n true 2 bl).join (Slots.strip n n false 2 bh)
  have g₃ := (Slots.strip (n-1) n true (b+3) el).join
    ((Slots.strip (n-1) n false (b+3) eh).join
      ((Slots.star (n-1) (j+1) v).join (Slots.star (n-1) (n-j) w)))
  have prf := Forest.cons (Slots.nil j) (Forest.cons (Slots.nil (n-1-j))
    (Forest.cons g₁ (Forest.cons g₂ (Forest.cons g₃ Forest.nil))))
  have forest := prf.perm slots
  have limit := forest.bound
  simp only [join,attach,star,strip,owed,blank,la',ha',lb',hb',le',he'] at limit
  change _ ≤ n at limit
  have q : j = b+2*h+3 := rfl
  apply forest.close (x := 1) (y := 2) (c := j+a+1)
  · simp only [join,attach,star,strip,owed,blank,la',ha',lb',hb',le',he']
    omega
  · have z := pay q la' ha' lb' hb' le' he' pa' qa pb' qb pe' qe odd low high n
    simp only [join,attach,star,strip,owed,blank,append_nil,nil_append,append_assoc] at z ⊢
    exact z
  · intro i pos small outside
    change i ≤ n at small
    change i < j+a+1+1 ∨ n < i+2+(j+a+1) at outside
    simp only [star,mark_join,mark_attach,mark_blank,mark_owed,mark_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la',ha',lb',hb',le',he',or_false]
    omega
  · intro d pos small outside
    change d ≤ n at small
    change d < j+a+1 ∨ n < d+1+2+(j+a+1) at outside
    simp only [star,weight_join,weight_attach,weight_blank,weight_owed,weight_strip,inside,
      Bool.false_eq_true,ite_false,ite_true,la',ha',lb',hb',le',he',or_false]
    simp only [dist_iff]
    omega

end Twin
end GracefulDiam6.SD62.Flex

