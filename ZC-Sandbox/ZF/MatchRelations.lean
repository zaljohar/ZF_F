import ZF.MatchSupport
import ZF.HomAction
namespace ZF.Factor
open Stage Hom Window Ray
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000
variable {M : Type} (s : Str M)

def Chosen (X : M) (f : M → M → Prop) (p : M) :=
  ∃ x y, s.mem x X ∧ s.mem y X ∧ Cut s X x y p ∧ f x y

def Realizes (X Y L : M) (f : M → M → Prop) :=
  ∃ R, s.mem R L ∧ ∀ x y, s.mem x X → s.mem y X → (Test s X Y R x y ↔ f x y)

variable {s} {W C E X Y A B L T H D F R Q g x y z u v w m n p q N J K : M}


theorem Cut.eq (c : Cut s X x y p) (d : Cut s X u v p) (hx : s.mem x X)
    (hy : s.mem y X) (hu : s.mem u X) (hv : s.mem v X) : x = u ∧ y = v ∨ x = v ∧ y = u := by
  have a := (d _ hx).mp ((c _ hx).mpr (.inl rfl))
  have b := (d _ hy).mp ((c _ hy).mpr (.inr rfl))
  have e := (c _ hu).mp ((d _ hu).mpr (.inl rfl))
  have f := (c _ hv).mp ((d _ hv).mpr (.inr rfl))
  grind

theorem Graphs.realize (a : Graphs s W C E X A Y L) (pi : PairsIn s X Y)
    {f : M → M → Prop} (sy : ∀ x y, s.mem x X → s.mem y X → (f x y ↔ f y x))
    (e : ∃ R, ∀ p, s.mem p R ↔ s.mem p Y ∧ Chosen s X f p)
    (sh : Small s W H) (st : Stable s W C E X A H f)
    (pa : ∀ g, Auto s W C E g → Perm s X A g) : Realizes s X Y L f := by
  obtain ⟨R,hr⟩ := e
  have eq (x y) (hx : s.mem x X) (hy : s.mem y X) : Test s X Y R x y ↔ f x y := by
    constructor
    · rintro ⟨p,_,m,c⟩
      obtain ⟨_,u,v,hu,hv,d,n⟩ := (hr _).mp m
      rcases c.eq d hx hy hu hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact n
      · exact (sy x y hx hy).mpr n
    · intro m
      obtain ⟨p,hp,c⟩ := pi _ _ hx hy
      exact ⟨p,hp,(hr _).mpr ⟨hp,x,y,hx,hy,c,m⟩,c⟩
  refine ⟨R,(a _).mpr ⟨fun _ m => ((hr _).mp m).1,H,sh,?_⟩,eq⟩
  intro g ag fg x y u v hx hu m n
  have mem := (pa _ ag).2.2.1
  exact (eq _ _ hx hu).trans ((st _ ag fg _ _ _ _ hx hu m n).trans
    (eq _ _ (mem _ _ hx m) (mem _ _ hu n)).symm)

theorem Graphs.loop (a : Graphs s W C E X A Y L) (pi : PairsIn s X Y)
    {f : M → Prop} (e : ∃ R, ∀ p, s.mem p R ↔ s.mem p Y ∧ Chosen s X (fun x y => f x ∧ f y) p)
    (sh : Small s W H) (st : Stable1 s W C E X A H f)
    (pa : ∀ g, Auto s W C E g → Perm s X A g) : Loop s X Y L f := by
  obtain ⟨R,m,r⟩ := a.realize pi (fun _ _ _ _ => and_comm) e sh
    (fun _ ag fg _ _ _ _ hx hu xy uv => and_congr
      (st _ ag fg _ _ hx xy) (st _ ag fg _ _ hu uv)) pa
  exact ⟨_,m,fun _ hx => (r _ _ hx hx).trans ⟨And.left,fun m => ⟨m,m⟩⟩⟩

theorem smallZero (h : Models s) (W : M) : Small s W s.zero :=
  ⟨emptyFin s,fun _ m => (h.empty _ m).elim⟩

theorem Graphs.empty (a : Graphs s W C E X A Y L) (h : Models s) : s.mem s.zero L := by
  refine (a _).mpr ⟨fun _ m => (h.empty _ m).elim,_,smallZero h W,?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun ⟨_,_,m,_⟩ => (h.empty _ m).elim,fun ⟨_,_,m,_⟩ => (h.empty _ m).elim⟩

theorem Graphs.full (a : Graphs s W C E X A Y L) (h : Models s)
    (pi : PairsIn s X Y) (pa : ∀ g, Auto s W C E g → Perm s X A g) : s.mem Y L := by
  have full {x y} (hx : s.mem x X) (hy : s.mem y X) : Test s X Y Y x y := by
    obtain ⟨u,m,c⟩ := pi _ _ hx hy
    exact ⟨u,m,m,c⟩
  refine (a _).mpr ⟨fun _ m => m,_,smallZero h W,?_⟩
  intro _ ag _ _ _ _ _ hx hu m n
  have mem := (pa _ ag).2.2.1
  exact ⟨fun _ => full (mem _ _ hx m) (mem _ _ hu n),fun _ => full hx hu⟩

theorem Sets.full (a : Sets s W C E X A Y) (h : Models s)
    (pa : ∀ g, Auto s W C E g → Perm s X A g) : s.mem X Y :=
  (a _).mpr ⟨fun _ m => m,_,smallZero h W,fun _ ag _ _ _ hx m =>
    ⟨fun _ => (pa _ ag).2.2.1 _ _ hx m,fun _ => hx⟩⟩

theorem join (h : Models s) (d : Small s W D) (f : Small s W F) :
    ∃ H, Small s W H ∧ ∀ g, Fixes s g H → Fixes s g D ∧ Fixes s g F := by
  obtain ⟨H,j⟩ := h.binUnion D F
  exact ⟨H,d.join h f j,fun _ fg => ⟨fun _ m => fg _ ((j _).mpr (.inl m)),
    fun _ m => fg _ ((j _).mpr (.inr m))⟩⟩

theorem Sets.pairs (a : Sets s W C E X A Y) (h : Models s)
    (pa : ∀ g, Auto s W C E g → Perm s X A g) (ca : Covered s W C E X A W) :
    PairsIn s X Y := by
  intro x y hx hy
  obtain ⟨D,sd,dx⟩ := ca _ hx
  obtain ⟨F,sf,fy⟩ := ca _ hy
  obtain ⟨H,sh,j⟩ := join h sd sf
  obtain ⟨p,hp⟩ := h.pairing x y
  refine ⟨p,(a _).mpr ⟨?_,H,sh,?_⟩,fun _ _ => hp _⟩
  · intro t ht
    rcases (hp t).mp ht with rfl|rfl
    · exact hx
    · exact hy
  · intro g ag fg u v hu uv
    have e := (pa _ ag).2.2.2
    exact (hp _).trans ((or_congr (e _ _ _ _ hu hx uv (dx _ ag (j _ fg).1))
      (e _ _ _ _ hu hy uv (fy _ ag (j _ fg).2))).trans (hp _).symm)

theorem Graphs.pairs (a : Graphs s W C E X A Y L) (h : Models s)
    (pa : ∀ g, Auto s W C E g → Perm s X A g) (cb : Covered s W C E Y B W)
    (nat : ∀ g, Auto s W C E g → Respects s X A Y B g) : PairsIn s Y L := by
  intro x y hx hy
  obtain ⟨D,sd,dx⟩ := cb _ hx
  obtain ⟨F,sf,fy⟩ := cb _ hy
  obtain ⟨H,sh,j⟩ := join h sd sf
  obtain ⟨p,hp⟩ := h.pairing x y
  refine ⟨p,(a _).mpr ⟨?_,H,sh,?_⟩,fun _ _ => hp _⟩
  · intro t ht
    rcases (hp t).mp ht with rfl|rfl
    · exact hx
    · exact hy
  · intro g ag fg u v w z hu hw uv wz
    have e {t} (ht : s.mem t p) : Cut s X u w t ↔ Cut s X v z t := by
      rcases (hp _).mp ht with rfl | rfl
      · exact (pa g ag).cut (nat _ ag) hu hw hx uv wz (dx _ ag (j _ fg).1)
      · exact (pa g ag).cut (nat _ ag) hu hw hy uv wz (fy _ ag (j _ fg).2)
    exact ⟨fun ⟨_,m,n,c⟩ => ⟨_,m,n,(e n).mp c⟩,fun ⟨_,m,n,c⟩ => ⟨_,m,n,(e n).mpr c⟩⟩

end ZF.Factor
