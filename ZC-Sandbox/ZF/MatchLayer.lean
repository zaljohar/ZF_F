import ZF.MatchTag
namespace ZF.Factor
open Stage
variable {M : Type} (s : Str M)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def Cut (X x y p : M) := ∀ t, s.mem t X → (s.mem t p ↔ t = x ∨ t = y)
def Test (X Y R x y : M) := ∃ p, s.mem p Y ∧ s.mem p R ∧ Cut s X x y p
def Shows (X Y L D E i R r : M) :=
  s.mem r L ∧ ∀ x y, s.mem x X → s.mem y X →
    (Inc.Edge s D E R (s.pair i x) (s.pair i y) ↔ Test s X Y r x y)
variable {s} {X Y L T D E i j k l x y p q R Q U A I n : M}


theorem Layer.on' (a : Layer s X Y D E i j) (xx : s.mem X Y) (hx : s.mem x X) :
    Inc.On s D E (s.pair j X) (s.pair i x) :=
  ⟨a.1 _ hx,(a.2.2.1 _ _).mpr ⟨X,rfl,hx,xx,hx⟩⟩

theorem Layer.take (a : Layer s X Y D E i j) (hp : Inc.On s D E (s.pair j X) p) :
    ∃ x, s.mem x X ∧ p = s.pair i x := by
  obtain ⟨x,rfl,hx,_⟩ := (a.2.2.2 _ _).mp hp.2
  exact ⟨x,hx,rfl⟩

theorem Layer.mem (a : Layer s X Y D E i j) (h : Models s) (hx : s.mem x X) (hy : s.mem y Y) :
    Graph s E (s.pair i x) (s.pair j y) ↔ s.mem x y := by
  refine (a.2.2.1 _ _).trans ⟨?_,fun z => ⟨_,rfl,hx,hy,z⟩⟩
  rintro ⟨y',e,_,_,t⟩
  exact (h.pair_inj.mp e).2.symm ▸ t

theorem Layer.cut (a : Layer s X Y D E i j) (h : Models s)
    (hx : s.mem x X) (hy : s.mem y X) (hp : s.mem p Y) :
    Inc.Pair s D E (s.pair i x) (s.pair i y) (s.pair j p) ↔ Cut s X x y p := by
  constructor
  · intro pa z hz
    simpa only [h.pair_inj,true_and] using ((a.mem h hz hp).symm.trans (pa _ (a.1 _ hz)))
  · intro pa z _
    constructor
    · intro e
      obtain ⟨t,rfl,ht,_,m⟩ := (a.2.2.2 _ _).mp e
      exact ((pa t ht).mp m).imp (congrArg _) (congrArg _)
    · rintro (rfl|rfl)
      · exact (a.mem h hx hp).mpr ((pa _ hx).mpr (.inl rfl))
      · exact (a.mem h hy hp).mpr ((pa _ hy).mpr (.inr rfl))

theorem Layer.edge (a : Layer s X Y D E i j) (b : Layer s Y L D E j k) (h : Models s)
    (hx : s.mem x X) (hy : s.mem y X) :
    Inc.Edge s D E R (s.pair i x) (s.pair i y) ↔
      ∃ r, s.mem r L ∧ R = s.pair k r ∧ Test s X Y r x y := by
  constructor
  · rintro ⟨p,_,ep,pa⟩
    obtain ⟨u,rfl,_,hu,_⟩ := (a.2.2.1 _ _).mp ((pa _ (a.1 _ hx)).mpr (.inl rfl))
    obtain ⟨r,rfl,_,hr,m⟩ := (b.2.2.1 _ _).mp ep
    exact ⟨r,hr,rfl,u,hu,m,(a.cut h hx hy hu).mp pa⟩
  · rintro ⟨r,hr,rfl,u,hu,m,pa⟩
    exact ⟨_,b.1 _ hu,(b.mem h hu hr).mpr m,(a.cut h hx hy hu).mpr pa⟩

theorem Layer.shows (a : Layer s X Y D E i j) (b : Layer s Y L D E j k) (h : Models s)
    (hr : s.mem R L) : Shows s X Y L D E i (s.pair k R) R := by
  refine ⟨hr, fun x y hx hy => (a.edge b h hx hy).trans ⟨?_,fun m => ⟨_,hr,rfl,m⟩⟩⟩
  rintro ⟨r,_,e,m⟩
  exact (h.pair_inj.mp e).2.symm ▸ m

theorem Layer.code (a : Layer s X Y D E i j) (b : Layer s Y L D E j k) (h : Models s)
    (z : s.mem s.zero L) (R : M) : ∃ r, Shows s X Y L D E i R r := by
  by_cases e : ∃ r, s.mem r L ∧ R = s.pair k r
  · obtain ⟨r,hr,rfl⟩ := e
    exact ⟨r,a.shows b h hr⟩
  refine ⟨s.zero,z,fun x y hx hy => (a.edge b h hx hy).trans ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,eq,_⟩
    exact (e ⟨r,hr,eq⟩).elim
  · rintro ⟨u,_,m,_⟩
    exact (h.empty _ m).elim

end ZF.Factor
