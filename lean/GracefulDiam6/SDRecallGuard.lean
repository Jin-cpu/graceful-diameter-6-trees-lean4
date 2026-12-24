import GracefulDiam6.SDRecallSplit
import GracefulDiam6.SD62RelayEO
import GracefulDiam6.SD62RelayCross
import GracefulDiam6.SD62RelayPin

/-! The guard on three singleton rows propagates to the whole tree.
The conclusion uses cut layouts, which need no translated continuation. -/

namespace GracefulDiam6.SD62.TwoLane.OddDegree.Recall
open List Prefix Flex
variable {a b x y z : List Nat} {rs os ps ss ts : Rows} {i : Bool} {j k n m : Nat}
variable {q : Kind} {qs cs ds : List Kind}

theorem singleOdd (g : FitsKind x (1,0,0)) : Light x := by
  have := counts x
  have ho := g.2.1 (by decide)
  have he := g.2.2 (by decide)
  simp only [Light,FitsKind,Fits] at g ⊢
  omega

theorem singleEven (g : FitsKind x (0,1,0)) : Plain x := by
  have := counts x
  have ho := g.2.1 (by decide)
  have he := g.2.2 (by decide)
  simp only [Plain,FitsKind,Fits] at g ⊢
  omega

theorem narrow (g : OddRow x) (h : Plain x) : FitsKind x (0,1,0) := by
  have := counts x
  simp only [Plain,FitsKind,Fits] at h ⊢
  exact ⟨⟨g.1,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem toList {P : List Nat → Prop} {Q : Nat → Prop}
    (each : ∀ {x}, OddRow x → P x → ∃ z, x = [z] ∧ Q z)
    (good : ∀ r ∈ rs, OddRow r) (h : ∀ r ∈ rs, P r) :
    ∃ zs, rs = Flex.singles zs ∧ All Q zs ∧ zs.length = rs.length := by
  induction rs with
  | nil => exact ⟨[],rfl,by simp [All],rfl⟩
  | cons x t ih =>
    simp only [forall_mem_cons] at good h
    obtain ⟨z,rfl,g⟩ := each good.1 h.1
    obtain ⟨zs,rfl,p,l⟩ := ih good.2 h.2
    exact ⟨z::zs,rfl,by simp only [All,forall_mem_cons]; exact ⟨g,p⟩,by simp only [length_cons,l]⟩

theorem listOdd (good : ∀ r ∈ rs, OddRow r) (h : ∀ r ∈ rs, Light r) :
    ∃ zs, rs = Flex.singles zs ∧ All Odd zs ∧ zs.length = rs.length := by
  refine toList ?_ good h
  intro x g m
  obtain ⟨z,rfl⟩ := length_eq_one_iff.mp m.1
  have q := m.2
  simp only [e,evens,filter_cons,isOdd,filter_nil] at q
  refine ⟨z,rfl,?_⟩
  split at q <;> simp_all [Odd]

theorem listEven (good : ∀ r ∈ rs, OddRow r) (h : ∀ r ∈ rs, Plain r) :
    ∃ zs, rs = Flex.singles zs ∧ All Even zs ∧ zs.length = rs.length := by
  refine toList ?_ good h
  intro x g m
  obtain ⟨z,rfl⟩ := length_eq_one_iff.mp m.1
  exact ⟨z,rfl,(allEven (narrow g m) (by decide)).1 _ mem_cons_self⟩

theorem four {u v w : Kind}
    (go : ∀ ⦃x a b z ps⦄, FitsKind x q → FitsKind a u → FitsKind b v → FitsKind z w →
      Pack ps → Guard ([x,a,b,z].filter (fun r => r.length%2 == 1)) ps →
      Three (x::a::b::z::ps)) : Finish [q,u,v,w] := by
  intro rs ps h p d
  cases h with
  | cons gx g =>
    cases g with
    | cons ga g =>
      cases g with
      | cons gb g =>
        cases g with
        | cons gz g =>
          cases g
          exact go gx ga gb gz p d

theorem guard3 (l : x.length%2=0) (ha : a.length%2=1)
    (hb : b.length%2=1) (hz : z.length%2=1)
    (d : Guard ([x,a,b,z].filter (fun r => r.length%2 == 1)) ps) :
    Guard [a,b,z] ps := by
  simpa [l,ha,hb,hz] using d

theorem Finish.eo (n : Nat) (mode : n=2 ∨ n=4) :
    Finish [(0,n,2),(1,0,0),(1,0,0),(1,0,0)] := by
  apply four
  intro x a b z ps gx ga gb gz p d
  obtain ⟨px,lx,nx⟩ := allEven gx (by decide)
  have pa := singleOdd ga
  have pb := singleOdd gb
  have pz := singleOdd gz
  have g := guard3 (x := x) (a := a) (b := b) (z := z) (by omega)
    (by have := pa.1; omega) (by have := pb.1; omega) (by have := pz.1; omega) d
  have past := g.1 (by simp only [forall_mem_cons]; exact ⟨pa,pb,pz,by simp⟩)
  have all : ∀ r ∈ a::b::z::ps, OddRow r := by
    simp only [forall_mem_cons,OddRow]
    exact ⟨⟨ga.1.1,by rw [pa.1]⟩,⟨gb.1.1,by rw [pb.1]⟩,⟨gz.1.1,by rw [pz.1]⟩,p.1⟩
  obtain ⟨ys,eq,py,len⟩ := listOdd all (by simp only [forall_mem_cons]; exact ⟨pa,pb,pz,past⟩)
  simp only [length_cons] at len
  rw [eq]
  have := p.2.1
  exact (Relay.eo (a := x.length/2-1) (q := ps.length/2) (by omega) (by omega) px py).many 3

theorem Finish.oe :
    Finish [(2,0,1),(0,1,0),(0,1,0),(0,1,0)] := by
  apply four
  intro x a b z ps gx ga gb gz p d
  obtain ⟨px,lx,nx⟩ := allOdd gx (by decide)
  have pa := singleEven ga
  have pb := singleEven gb
  have pz := singleEven gz
  have g := guard3 (x := x) (a := a) (b := b) (z := z) (by omega)
    (by have := pa.1; omega) (by have := pb.1; omega) (by have := pz.1; omega) d
  have past := g.2 (by simp only [forall_mem_cons]; exact ⟨pa.2,pb.2,pz.2,by simp⟩)
    (by simp [long,pa.1,pb.1,pz.1])
  have all : ∀ r ∈ a::b::z::ps, OddRow r := by
    simp only [forall_mem_cons,OddRow]
    exact ⟨⟨ga.1.1,by rw [pa.1]⟩,⟨gb.1.1,by rw [pb.1]⟩,⟨gz.1.1,by rw [pz.1]⟩,p.1⟩
  obtain ⟨ys,eq,py,len⟩ := listEven all (by simp only [forall_mem_cons]; exact ⟨pa,pb,pz,past⟩)
  simp only [length_cons] at len
  rw [eq]
  have := p.2.1
  by_cases mod : ps.length%4=0
  · exact (Relay.crossed (a := x.length/2-1) (q := ps.length/2)
      (by omega) (by omega) (by omega) px py).more
  · exact (Relay.pinned (a := x.length/2-1) (q := ps.length/2-1)
      (by omega) (by omega) (by omega) px py).many 3

end GracefulDiam6.SD62.TwoLane.OddDegree.Recall
