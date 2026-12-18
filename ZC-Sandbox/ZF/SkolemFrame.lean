import ZF.SkolemCover

/-! Checking the restricted incidence frame, including negative occurrences
of the pair condition. An element outside the hull could otherwise be
the only witness to a failure of that condition. -/
namespace ZF.Skolem
open Stage Codes Window Inc
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
variable {M : Type} (s : Str M)

structure Hull (D E S P W A B : M) : Prop where
  mem : ∀ x, s.mem x B ↔ s.mem x D ∧ s.mem x A
  start : s.mem S A
  dense : Dense s D E S P W A

variable {s} {D E S P W A B N T x y z : M}

theorem getHull (h : Models s) (hn : Omega s N) (D E S P : M) (tw : s.mem T W) :
    ∃ A B g, Hull s D E S P W A B ∧ Emb s N B g ∧ s.mem T A ∧ s.mem P A := by
  obtain ⟨A,g,emb,ta,sa,pa,d⟩ := cover h hn D E S P tw
  obtain ⟨B,m⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x D ∧ s.mem x A := by separate_fo h
  exact ⟨A,B,g,⟨m,sa,d⟩,⟨fun _ q => emb.1 _ ((m _).mp q).2,
    fun _ _ _ a b => emb.2 _ _ _ ((m _).mp a).2 ((m _).mp b).2⟩,ta,pa⟩

namespace Hull
variable (p : Hull s D E S P W A B)
include p

theorem sub : Sub s B D := fun _ e => ((p.mem _).mp e).1
theorem inside : Sub s B A := fun _ e => ((p.mem _).mp e).2
theorem up {C : M} (a : On s B E C x) : On s D E C x := ⟨p.sub _ a.1,a.2⟩

theorem req (a : s.mem x B) (b : s.mem y B) (c : s.mem z B) : FrameReq s D E S P x y z A :=
  (p.dense x y z (p.inside _ a) (p.inside _ b) (p.inside _ c)).1

theorem pair (a : s.mem x B) (b : s.mem y B) (c : s.mem z B) :
    Pair s B E x y z ↔ Pair s D E x y z := by
  refine ⟨?_,fun e _ q => e _ (p.sub _ q)⟩
  intro e t ht
  apply Classical.byContradiction
  intro no
  obtain ⟨u,d,m,v⟩ := (p.req a b c).2.2.1 ⟨t,ht,no⟩
  exact v (e _ ((p.mem u).mpr ⟨d,m⟩))

theorem edge (c : s.mem z B) (a : s.mem x B) (b : s.mem y B) :
    Edge s B E z x y ↔ Edge s D E z x y := by
  constructor
  · rintro ⟨u,m,q,v⟩
    exact ⟨u,p.sub _ m,q,(p.pair a b m).mp v⟩
  · intro e
    obtain ⟨u,d,m,q,v⟩ := (p.req a b c).2.2.2.1 e
    have bu := (p.mem _).mpr ⟨d,m⟩
    exact ⟨u,bu,q,(p.pair a b bu).mpr v⟩

theorem overlap (a : s.mem x B) (b : s.mem y B) :
    Overlap s B E x y ↔ Overlap s D E x y := by
  constructor
  · rintro ⟨u,m,q,v⟩
    exact ⟨u,p.sub _ m,q,v⟩
  · intro e
    obtain ⟨u,d,m,q,v⟩ := (p.req a b b).2.2.2.2.1 e
    exact ⟨u,(p.mem _).mpr ⟨d,m⟩,q,v⟩

theorem read (c : s.mem z B) (a : s.mem x B) (b : s.mem y B) :
    ReadPair s B E P z x y ↔ ReadPair s D E P z x y := by
  constructor
  · rintro ⟨u,m,q,v⟩
    exact ⟨u,p.up m,(p.edge c m.1 m.1).mp q,(p.pair a b m.1).mp v⟩
  · rintro ⟨t,⟨d,r⟩,l,k⟩
    obtain ⟨u,du,m,q,v,g⟩ := (p.req a b c).2.2.2.2.2.1 ⟨t,d,r,l,k⟩
    have bu := (p.mem _).mpr ⟨du,m⟩
    exact ⟨u,⟨bu,q⟩,(p.edge c bu bu).mpr v,(p.pair a b bu).mpr g⟩

theorem unite (a : s.mem x B) (b : s.mem y B) :
    (∃ u, On s B E P u ∧ Edge s B E y u u ∧ Graph s E x u) ↔
    (∃ u, On s D E P u ∧ Edge s D E y u u ∧ Graph s E x u) := by
  constructor
  · rintro ⟨u,m,q,v⟩
    exact ⟨u,p.up m,(p.edge b m.1 m.1).mp q,v⟩
  · rintro ⟨t,⟨d,r⟩,l,k⟩
    obtain ⟨u,du,m,q,v,g⟩ := (p.req a b b).2.2.2.2.2.2.1 ⟨t,d,r,l,k⟩
    have bu := (p.mem _).mpr ⟨du,m⟩
    exact ⟨u,⟨bu,q⟩,(p.edge b bu bu).mpr v,g⟩

theorem compose (a : s.mem x B) (b : s.mem y B) (c : s.mem z B) :
    ComposeTest s B E S P x y z ↔ ComposeTest s D E S P x y z := by
  constructor
  · rintro ⟨i,j,k,u,v,w,t,r,q⟩
    exact ⟨i,j,k,p.up u,p.up v,p.up w,(p.pair u.1 w.1 c).mp t,
      (p.read a u.1 v.1).mp r,(p.read b v.1 w.1).mp q⟩
  · rintro ⟨i,j,k,u,v,w,t,r,q⟩
    obtain ⟨i',j',k',d,e,f,g,l,m,si,sj,sk,h,g',v'⟩ := (p.req a b c).2.2.2.2.2.2.2.1
      ⟨i,j,k,u.1,v.1,w.1,u.2,v.2,w.2,t,r,q⟩
    have bi := (p.mem _).mpr ⟨d,g⟩
    have bj := (p.mem _).mpr ⟨e,l⟩
    have bk := (p.mem _).mpr ⟨f,m⟩
    exact ⟨i',j',k',⟨bi,si⟩,⟨bj,sj⟩,⟨bk,sk⟩,(p.pair bi bk c).mpr h,
      (p.read a bi bj).mpr g',(p.read b bj bk).mpr v'⟩

theorem relation (a : s.mem x B) (b : s.mem y B) :
    RelationTest s B E S x y ↔ RelationTest s D E S x y := by
  constructor
  · rintro ⟨i,j,u,v,t,r⟩
    exact ⟨i,j,p.up u,p.up v,(p.pair u.1 v.1 b).mp t,(p.edge a u.1 v.1).mp r⟩
  · rintro ⟨i,j,u,v,t,r⟩
    obtain ⟨i',j',_,d,e,_,g,l,_,si,sj,h,g'⟩ := (p.req a b b).2.2.2.2.2.2.2.2.1
      ⟨i,j,j,u.1,v.1,v.1,u.2,v.2,t,r⟩
    have bi := (p.mem _).mpr ⟨d,g⟩
    have bj := (p.mem _).mpr ⟨e,l⟩
    exact ⟨i',j',⟨bi,si⟩,⟨bj,sj⟩,(p.pair bi bj b).mpr h,(p.edge a bi bj).mpr g'⟩

theorem weak (w : Weak s D E S P) : Weak s B E S P := by
  obtain ⟨ne,ext,subP,shef,sing,loop,uni,trace,comp,rel,ov⟩ := w
  have zero := (p.dense S S S p.start p.start p.start).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨x,d,m,g⟩ := zero.1 ne
    exact ⟨x,(p.mem _).mpr ⟨d,m⟩,g⟩
  · intro u v a b e
    apply ext _ _ (p.up a) (p.up b)
    intro t ht
    apply Classical.byContradiction
    intro no
    obtain ⟨x,d,m,q⟩ := (p.req a.1 b.1 b.1).2.1 ⟨t,ht,no⟩
    exact q (e _ ((p.mem _).mpr ⟨d,m⟩))
  · exact fun _ a _ b => subP _ (p.up a) _ (p.sub _ b)
  · intro x y a b
    obtain ⟨u,⟨d,g⟩,t⟩ := shef _ _ (p.up a) (p.up b)
    obtain ⟨v,dv,m,q,r⟩ := (p.req a.1 b.1 b.1).2.2.2.2.2.2.2.2.2.1 ⟨u,d,g,t⟩
    exact ⟨v,⟨(p.mem _).mpr ⟨dv,m⟩,q⟩,fun _ z => r _ (p.up z)⟩
  · intro x a
    obtain ⟨u,⟨d,g⟩,t⟩ := sing _ (p.up a)
    obtain ⟨v,dv,m,q,r⟩ := (p.req a.1 a.1 a.1).2.2.2.2.2.2.2.2.2.2.1 ⟨u,d,g,t⟩
    exact ⟨v,⟨(p.mem _).mpr ⟨dv,m⟩,q⟩,fun _ z => r _ (p.up z)⟩
  · intro x a
    obtain ⟨u,⟨d,g⟩,t⟩ := loop _ (p.sub _ a)
    obtain ⟨v,dv,m,q,r⟩ := (p.req a a a).2.2.2.2.2.2.2.2.2.2.2.1 ⟨u,d,g,t⟩
    exact ⟨v,⟨(p.mem _).mpr ⟨dv,m⟩,q⟩,fun _ z =>
      (r _ (p.up z)).trans (p.edge a z.1 z.1).symm⟩
  · intro x a
    obtain ⟨u,⟨d,g⟩,t⟩ := uni _ (p.sub _ a)
    obtain ⟨v,dv,m,q,r⟩ := (p.req a a a).2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨u,d,g,t⟩
    exact ⟨v,⟨(p.mem _).mpr ⟨dv,m⟩,q⟩,fun _ z =>
      (r _ (p.up z)).trans (p.unite z.1 a).symm⟩
  · intro x a
    obtain ⟨v,dv,m,r⟩ := (p.req a.1 a.1 a.1).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (trace _ (p.up a))
    have bv := (p.mem _).mpr ⟨dv,m⟩
    exact ⟨v,bv,fun _ z => (p.edge bv z.1 z.1).trans (r _ (p.up z))⟩
  · intro x y a b
    obtain ⟨v,dv,m,r⟩ := (p.req a b b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (comp _ _ (p.sub _ a) (p.sub _ b))
    have bv := (p.mem _).mpr ⟨dv,m⟩
    exact ⟨v,bv,fun _ z => (p.edge bv z.1 z.1).trans
      ((r _ (p.up z)).trans (p.compose a b z.1).symm)⟩
  · intro x a
    obtain ⟨v,dv,m,r⟩ := (p.req a a a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (rel _ (p.sub _ a))
    have bv := (p.mem _).mpr ⟨dv,m⟩
    exact ⟨v,bv,fun _ z => (p.edge bv z.1 z.1).trans
      ((r _ (p.up z)).trans (p.relation a z.1).symm)⟩
  · obtain ⟨v,dv,m,r⟩ := zero.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ov
    have bv := (p.mem _).mpr ⟨dv,m⟩
    exact ⟨v,bv,fun _ _ a b => (p.edge bv a.1 b.1).trans
      ((r _ _ (p.up a) (p.up b)).trans (p.overlap a.1 b.1).symm)⟩

end Hull
end ZF.Skolem
