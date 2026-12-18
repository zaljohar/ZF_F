import ZF.MatchLayer
namespace ZF.Factor
open Stage
variable {M : Type} (s : Str M)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000


def Trace (X Y : M) (p : M → Prop) :=
  ∃ u, s.mem u Y ∧ ∀ x, s.mem x X → (s.mem x u ↔ p x)
def Loop (X Y L : M) (p : M → Prop) :=
  ∃ r, s.mem r L ∧ ∀ x, s.mem x X → (Test s X Y r x x ↔ p x)
def Read (X Y L Q x y : M) :=
  ∃ u, s.mem u Y ∧ Test s Y L Q u u ∧ Cut s X x y u
def Composition (X Y L Q R u : M) :=
  ∃ x y z, s.mem x X ∧ s.mem y X ∧ s.mem z X ∧ Cut s X x z u ∧
    Read s X Y L Q x y ∧ Read s X Y L R y z
def Relation (X Y R u : M) :=
  ∃ x y, s.mem x X ∧ s.mem y X ∧ Cut s X x y u ∧ Test s X Y R x y

def Closed (X Y L T : M) :=
  s.mem X Y ∧ s.mem Y L ∧ s.mem s.zero L ∧ s.mem s.zero T ∧
  (∃ x, s.mem x X) ∧ (∀ u, s.mem u Y → Window.Sub s u X) ∧
  (∀ a b, s.mem a Y → s.mem b Y → Trace s X Y (fun x => ¬s.mem x a ∨ ¬s.mem x b)) ∧
  (∀ a, s.mem a X → Trace s X Y (fun x => x = a)) ∧
  (∀ R, s.mem R L → Trace s X Y (fun x => Test s X Y R x x)) ∧
  (∀ Q, s.mem Q T → Trace s X Y (fun x => ∃ u, s.mem u Y ∧ Test s Y L Q u u ∧ s.mem x u)) ∧
  (∀ a, s.mem a Y → Loop s X Y L (fun x => s.mem x a)) ∧
  (∀ Q R, s.mem Q T → s.mem R T → Loop s Y L T (Composition s X Y L Q R)) ∧
  (∀ R, s.mem R L → Loop s Y L T (Relation s X Y R)) ∧
  (∃ Q, s.mem Q T ∧ ∀ u v, s.mem u Y → s.mem v Y →
    (Test s Y L Q u v ↔ ∃ x, s.mem x X ∧ s.mem x u ∧ s.mem x v))
variable {s} {X Y L T D E i j k l x y p q R Q U A I n : M}


theorem Layer.collect (a : Layer s X Y D E i j) (b : Layer s Y L D E j k)
    (h : Models s) (yy : s.mem Y L) {f g : M → Prop} (tr : Trace s X Y g)
    (e : ∀ x, s.mem x X → (f (s.pair i x) ↔ g x)) :
    Inc.Collect s D E (s.pair j X) (s.pair k Y) f := by
  obtain ⟨u,hu,t⟩ := tr
  refine ⟨_,b.on' yy hu,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := a.take hy
  exact (a.mem h hx hu).trans ((t _ hx).trans (e _ hx).symm)

theorem Layer.loops (a : Layer s X Y D E i j) (b : Layer s Y L D E j k)
    (h : Models s) {f g : M → Prop} (tr : Loop s X Y L g)
    (e : ∀ x, s.mem x X → (f (s.pair i x) ↔ g x)) :
    Inc.Loops s D E (s.pair j X) f := by
  obtain ⟨r,hr,t⟩ := tr
  refine ⟨_,b.2.1 _ hr,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := a.take hy
  exact ((a.shows b h hr).2 _ _ hx hx).trans ((t _ hx).trans (e _ hx).symm)

theorem Layer.read (a : Layer s X Y D E i j) (b : Layer s Y L D E j k)
    (h : Models s) (yy : s.mem Y L) {r} (sr : Shows s Y L T D E j R r)
    (hx : s.mem x X) (hy : s.mem y X) :
    Inc.ReadPair s D E (s.pair k Y) R (s.pair i x) (s.pair i y) ↔ Read s X Y L r x y := by
  constructor
  · rintro ⟨u,hu,eu,pa⟩
    obtain ⟨v,hv,rfl⟩ := b.take hu
    exact ⟨v,hv,(sr.2 _ _ hv hv).mp eu,(a.cut h hx hy hv).mp pa⟩
  · rintro ⟨u,hu,eu,pa⟩
    exact ⟨_,b.on' yy hu,(sr.2 _ _ hu hu).mpr eu,(a.cut h hx hy hu).mpr pa⟩

theorem weak (h : Models s) (a : Layer s X Y D E i j)
    (b : Layer s Y L D E j k) (c : Layer s L T D E k l) (cl : Closed s X Y L T) :
    Inc.Weak s D E (s.pair j X) (s.pair k Y) := by
  obtain ⟨xx,yy,zl,zt,⟨x,hx⟩,sub,nand,sing,diag,un,loop,comp,rel,Q,hQ,ov⟩ := cl
  refine ⟨⟨_,a.on' xx hx⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,_,c.2.1 _ hQ,?_⟩
  · intro u v hu hv e
    obtain ⟨p,hp,rfl⟩ := b.take hu
    obtain ⟨q,hq,rfl⟩ := b.take hv
    apply congrArg _
    apply h.ext
    intro t
    have iff (m : s.mem t X) := (a.mem h m hp).symm.trans
      ((e _ (a.1 _ m)).trans (a.mem h m hq))
    exact ⟨fun m => (iff (sub _ hp _ m)).mp m, fun m => (iff (sub _ hq _ m)).mpr m⟩
  · intro u hu t _ e
    obtain ⟨p,hp,rfl⟩ := b.take hu
    obtain ⟨v,rfl,hv,_⟩ := (a.2.2.2 _ _).mp e
    exact (a.on' xx hv).2
  · intro u v hu hv
    obtain ⟨p,hp,rfl⟩ := b.take hu
    obtain ⟨q,hq,rfl⟩ := b.take hv
    exact a.collect b h yy (nand p q hp hq) fun _ m =>
      or_congr (not_congr (a.mem h m hp)) (not_congr (a.mem h m hq))
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := a.take hu
    exact a.collect b h yy (sing p hp) fun _ _ => h.pair_inj.trans (and_iff_right rfl)
  · intro R _
    obtain ⟨r,sr⟩ := a.code b h zl R
    exact a.collect b h yy (diag _ sr.1) fun _ m => sr.2 _ _ m m
  · intro R _
    obtain ⟨r,sr⟩ := b.code c h zt R
    apply a.collect b h yy (un _ sr.1)
    intro t ht
    constructor
    · rintro ⟨u,hu,eu,tu⟩
      obtain ⟨v,hv,rfl⟩ := b.take hu
      exact ⟨_,hv,(sr.2 _ _ hv hv).mp eu,(a.mem h ht hv).mp tu⟩
    · rintro ⟨u,hu,eu,tu⟩
      exact ⟨_,b.on' yy hu,(sr.2 _ _ hu hu).mpr eu,(a.mem h ht hu).mpr tu⟩
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := b.take hu
    exact a.loops b h (loop _ hp) fun _ m => a.mem h m hp
  · intro U R _ _
    obtain ⟨q,sq⟩ := b.code c h zt U
    obtain ⟨r,sr⟩ := b.code c h zt R
    apply b.loops c h (comp _ _ sq.1 sr.1)
    intro u hu
    constructor
    · rintro ⟨x,y,z,m,n,p,pair,f,g⟩
      obtain ⟨x',m',rfl⟩ := a.take m
      obtain ⟨y',n',rfl⟩ := a.take n
      obtain ⟨z',p',rfl⟩ := a.take p
      exact ⟨x',y',z',m',n',p',(a.cut h m' p' hu).mp pair,
        (a.read b h yy sq m' n').mp f,(a.read b h yy sr n' p').mp g⟩
    · rintro ⟨x,y,z,m,n,p,pair,f,g⟩
      exact ⟨_,_,_,a.on' xx m,a.on' xx n,a.on' xx p,(a.cut h m p hu).mpr pair,
        (a.read b h yy sq m n).mpr f,(a.read b h yy sr n p).mpr g⟩
  · intro R _
    obtain ⟨r,sr⟩ := a.code b h zl R
    apply b.loops c h (rel _ sr.1)
    intro u hu
    constructor
    · rintro ⟨x,y,m,n,pair,f⟩
      obtain ⟨x',m',rfl⟩ := a.take m
      obtain ⟨y',n',rfl⟩ := a.take n
      exact ⟨_,_,m',n',(a.cut h m' n' hu).mp pair,(sr.2 _ _ m' n').mp f⟩
    · rintro ⟨x,y,m,n,pair,f⟩
      exact ⟨_,_,a.on' xx m,a.on' xx n,(a.cut h m n hu).mpr pair,(sr.2 _ _ m n).mpr f⟩
  · intro u v m n
    obtain ⟨p,hp,rfl⟩ := b.take m
    obtain ⟨q,hq,rfl⟩ := b.take n
    refine ((b.shows c h hQ).2 _ _ hp hq).trans ((ov _ _ hp hq).trans ?_)
    constructor
    · rintro ⟨t,ht,pt,qt⟩
      exact ⟨_,a.1 _ ht,(a.mem h ht hp).mpr pt,(a.mem h ht hq).mpr qt⟩
    · rintro ⟨t,_,pt,qt⟩
      obtain ⟨w,rfl,hw,_,wt⟩ := (a.2.2.2 _ _).mp pt
      exact ⟨_,hw,wt,(a.mem h hw hq).mp qt⟩

end ZF.Factor
