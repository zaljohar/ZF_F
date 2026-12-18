import ZF.HomRun

/-!
# Finite partial isomorphisms extend, internally

Here finite means Kuratowski finite in the structure. In particular the
proof is uniform in the size of the partial isomorphism.
-/

namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
variable {M : Type} (s : Str M)

def Diagonal (C R : M) := ∀ a b, Graph s R a b ↔ s.mem a C ∧ a = b

def SameColour (T x y : M) :=
  ∃ i c b X j a Y, Node s T x i c b X ∧ Node s T y j c a Y

def Isometry (W T E f : M) :=
  Pairs s W f ∧
  (∀ x y, Graph s f x y → SameColour s T x y) ∧
  ∀ x y u v, Graph s f x y → Graph s f u v →
    (x = u ↔ y = v) ∧ (Graph s E x u ↔ Graph s E y v)

def Auto (W T E f : M) :=
  Isometry s W T E f ∧ (∀ x, s.mem x W → ∃ y, Graph s f x y) ∧
    ∀ y, s.mem y W → ∃ x, Graph s f x y

variable {s} {N C H W T E K R f : M}

theorem endsFin (h : Models s) (pf : Pairs s W f) (fin : KFinite s f) :
    ∃ U, KFinite s U ∧ Sub s U W ∧ ∀ x y, Graph s f x y → s.mem x U ∧ s.mem y U := by
  obtain ⟨P,hP⟩ := h.power f
  obtain ⟨D,hD⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u P ∧
    ∃ U, KFinite s U ∧ Sub s U W ∧ ∀ x y, Graph s u x y → s.mem x U ∧ s.mem y U := by separate_fo h
  have base : s.mem s.zero D := (hD _).mpr ⟨(hP _).mpr (fun _ hv => (h.empty _ hv).elim),
    s.zero,emptyFin s,fun _ hv => (h.empty _ hv).elim,fun _ _ e => (h.empty _ e).elim⟩
  have step : ClosedUnder s f D := by
    intro u i v hu hi av
    obtain ⟨up,B,fb,bw,mv⟩ := (hD _).mp hu
    refine (hD _).mpr ⟨(hP _).mpr (sub_add ((hP _).mp up) hi av),?_⟩
    obtain ⟨x,y,wx,wy,rfl⟩ := pf _ hi
    obtain ⟨X,ax⟩ := h.adjoin B x
    obtain ⟨Y,ay⟩ := h.adjoin X y
    refine ⟨Y,addFin (addFin fb ax) ay,sub_add (sub_add bw wx ax) wy ay,?_⟩
    intro a b ab
    rcases (av _).mp ab with z|e
    · obtain ⟨p,q⟩ := mv a b z
      exact ⟨(ay _).mpr (.inl ((ax _).mpr (.inl p))),(ay _).mpr (.inl ((ax _).mpr (.inl q)))⟩
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact ⟨(ay _).mpr (.inl ((ax _).mpr (.inr rfl))),(ay _).mpr (.inr rfl)⟩
  exact ((hD _).mp (fin D base step)).2

theorem finite_start (h : Models s) (hn : Omega s N) (t : Table s N C H W T)
    (mf : Match s W T E R f) (fin : KFinite s f) :
    Part s N W T E R s.zero s.zero f := by
  obtain ⟨U,fu,uw,ends⟩ := endsFin h mf.1 fin
  obtain ⟨m,nm,early⟩ := cutoff h hn t fu uw
  refine ⟨mf,⟨m,nm,?_⟩,?_,?_⟩
  · intro x y i c b X j d a Y xy nx ny
    obtain ⟨xu,yu⟩ := ends _ _ xy
    exact ⟨early _ _ _ _ _ xu nx, early _ _ _ _ _ yu ny⟩
  · exact fun _ _ _ _ _ _ _ _ => ⟨U,fu,fun _ _ uv _ => (ends _ _ uv).1⟩
  · exact fun _ _ _ _ _ _ _ _ => ⟨U,fu,fun _ _ uv _ => (ends _ _ uv).2⟩

theorem finite_total (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (rr : Pairs s C R) (compat : Compatible s K R) (mf : Match s W T E R f)
    (fin : KFinite s f) : ∃ G, Sub s f G ∧ Full s C W T E R G :=
  total h hn law rr compat (finite_start h hn law.2.1 mf fin)

theorem empty_full (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (rr : Pairs s C R) (compat : Compatible s K R) : ∃ G, Full s C W T E R G := by
  have mf : Match s W T E R s.zero := ⟨fun _ e => (h.empty _ e).elim,
    fun _ _ e => (h.empty _ e).elim,fun _ _ _ _ e => (h.empty _ e).elim⟩
  obtain ⟨G,_,g⟩ := finite_total h hn law rr compat mf (emptyFin s)
  exact ⟨G,g⟩

theorem diagonal (h : Models s) (C : M) : ∃ R, Pairs s C R ∧ Diagonal s C R := by
  obtain ⟨P,hP⟩ := product h C C
  obtain ⟨R,hR⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z P ∧ ∃ a, z = s.pair a a := by separate_fo h
  refine ⟨R,fun _ m => (hP _).mp ((hR _).mp m).1,?_⟩
  intro a b
  refine (hR _).trans ⟨?_,?_⟩
  · rintro ⟨p,x,e⟩
    obtain ⟨u,v,cu,_,eq⟩ := (hP _).mp p
    exact ⟨(h.pair_inj.mp eq).1.symm ▸ cu,(h.pair_inj.mp e).1.trans (h.pair_inj.mp e).2.symm⟩
  · rintro ⟨ca,rfl⟩
    exact ⟨(hP _).mpr ⟨a,a,ca,ca,rfl⟩,a,rfl⟩

theorem Diagonal.compatible (d : Diagonal s C R) (K : M) : Compatible s K R := by
  intro a b u v ab uv
  obtain rfl := ((d _ _).mp ab).2
  obtain rfl := ((d _ _).mp uv).2
  exact Iff.rfl

theorem Diagonal.isometry (d : Diagonal s C R) (t : Table s N C H W T) :
    Match s W T E R f ↔ Isometry s W T E f := by
  constructor
  · intro mf
    refine ⟨mf.1,?_,mf.2.2⟩
    intro x y xy
    obtain ⟨i,c,b,X,j,e,a,Y,nx,ny,ce⟩ := mf.2.1 x y xy
    obtain rfl := ((d _ _).mp ce).2
    exact ⟨_,_,_,_,_,_,_,nx,ny⟩
  · intro iso
    refine ⟨iso.1,?_,iso.2.2⟩
    intro x y xy
    obtain ⟨i,c,b,X,j,a,Y,nx,ny⟩ := iso.2.1 x y xy
    exact ⟨_,_,_,_,_,_,_,_,nx,ny,(d _ _).mpr ⟨(t.spec nx).2.1,rfl⟩⟩

theorem Diagonal.auto (d : Diagonal s C R) (t : Table s N C H W T)
    (fg : Full s C W T E R f) : Auto s W T E f := by
  refine ⟨(d.isometry t).mp fg.1,?_,?_⟩
  · intro x wx
    obtain ⟨i,c,b,X,nx⟩ := (t.2.1 _).mp wx
    have cc := (t.spec nx).2.1
    exact (fg.2 i).1 x c b X c nx cc ((d _ _).mpr ⟨cc,rfl⟩)
  · intro y wy
    obtain ⟨i,c,a,Y,ny⟩ := (t.2.1 _).mp wy
    have cc := (t.spec ny).2.1
    exact (fg.2 i).2 y c a Y c ny cc ((d _ _).mpr ⟨cc,rfl⟩)

theorem extend_auto (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (fin : KFinite s f) (iso : Isometry s W T E f) :
    ∃ G, Sub s f G ∧ Auto s W T E G := by
  obtain ⟨R,rr,d⟩ := diagonal h C
  obtain ⟨G,sub,fg⟩ := finite_total h hn law rr (d.compatible K)
    ((d.isometry law.2.1).mpr iso) fin
  exact ⟨G,sub,d.auto law.2.1 fg⟩

end ZF.Hom
