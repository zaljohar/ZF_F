import ZF.FiniteGraph
import ZF.Run

/-!
# Partial colour and graph matches in the finite-contact graph

An unmatched vertex has only finitely many older neighbours. It can have
arbitrarily many younger neighbours in a bounded set of birth times. In
a back-and-forth construction we retain an extra sparsity invariant at
the two frontiers. This invariant holds for all internally finite starts.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
variable {M : Type} (s : Str M)

/-- The colour relation may be a partial bijection, or any relation
preserving and reflecting compatibility on every pair of matches. -/
def Compatible (K R : M) :=
  ∀ a b c d, Graph s R a b → Graph s R c d → (Graph s K a c ↔ Graph s K b d)

def Pairs (W f : M) := ∀ z, s.mem z f → InProduct s W W z

def Coloured (T R x y : M) :=
  ∃ i c b X j d a Y, Node s T x i c b X ∧ Node s T y j d a Y ∧ Graph s R c d

def Match (W T E R f : M) :=
  Pairs s W f ∧
  (∀ x y, Graph s f x y → Coloured s T R x y) ∧
  ∀ x y u v, Graph s f x y → Graph s f u v →
    (x = u ↔ y = v) ∧ (Graph s E x u ↔ Graph s E y v)

def Bounded (N T f : M) :=
  ∃ m, s.mem m N ∧ ∀ x y i c b X j d a Y, Graph s f x y →
    Node s T x i c b X → Node s T y j d a Y → s.mem i m ∧ s.mem j m

def Sparse (T E n : M) (r : M → M → Prop) :=
  ∀ x i c b X, Node s T x i c b X → Up s i n → (¬∃ y, r x y) →
    ∃ L, KFinite s L ∧ ∀ u v, r u v → Graph s E x u → s.mem u L

def Part (N W T E R n j f : M) :=
  Match s W T E R f ∧ Bounded s N T f ∧
  Sparse s T E n (Graph s f) ∧ Sparse s T E j (fun y x => Graph s f x y)

def CoversAt (C T R n f : M) :=
  ∀ x c b X d, Node s T x n c b X → s.mem d C → Graph s R c d → ∃ y, Graph s f x y

def CoversBoth (C T R n f : M) :=
  CoversAt s C T R n f ∧
  ∀ y d a Y c, Node s T y n d a Y → s.mem c C → Graph s R c d → ∃ x, Graph s f x y

def Full (C W T E R f : M) :=
  Match s W T E R f ∧ ∀ i, CoversBoth s C T R i f

def Reverse (f g : M) :=
  ∀ x y, Graph s g y x ↔ Graph s f x y

def Wanted (C T R n f x : M) :=
  (∃ c b X d, Node s T x n c b X ∧ s.mem d C ∧ Graph s R c d) ∧ ¬∃ y, Graph s f x y

def Reply (T E R k f x y : M) :=
  Coloured s T R x y ∧
  (∃ d Y, Node s T y k d x Y) ∧
  (∀ u v, Graph s f u v → (Graph s E x u ↔ Graph s E y v)) ∧
  (∀ z j d a Y, Node s T z j d a Y → s.mem j k → Graph s E y z → ∃ u, Graph s f u z)

variable {s} {N C H W T E K R R' n m f f' x y u v i j : M}

theorem Pairs.ends (pf : Pairs s W f) (h : Models s) (m : Graph s f x y) :
    s.mem x W ∧ s.mem y W := by
  obtain ⟨a,b,ha,hb,e⟩ := pf _ m
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact ⟨ha,hb⟩

theorem Match.colours {c b X d a Y} (mf : Match s W T E R f)
    (t : Table s N C H W T) (m : Graph s f x y)
    (px : Node s T x i c b X) (py : Node s T y j d a Y) : Graph s R c d := by
  obtain ⟨_,_,_,_,_,_,_,_,p,q,r⟩ := mf.2.1 _ _ m
  obtain rfl := (t.unique px p).2.1
  obtain rfl := (t.unique py q).2.1
  exact r

theorem reverse (h : Models s) (pf : Pairs s W f) :
    ∃ g, Pairs s W g ∧ Reverse s f g := by
  obtain ⟨B,hB⟩ := product h W W
  obtain ⟨g,e⟩ : ∃ g, ∀ z, s.mem z g ↔ s.mem z B ∧
    ∃ x y, z = s.pair y x ∧ Graph s f x y := by separate_fo h
  refine ⟨g,fun z hz => (hB _).mp ((e z).mp hz).1,fun x y => (e _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,u,v,eq,m⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact m
  · intro m
    obtain ⟨hx,hy⟩ := pf.ends h m
    exact ⟨(hB _).mpr ⟨_,_,hy,hx,rfl⟩,x,y,rfl,m⟩

theorem Reverse.symm (rf : Reverse s f f') : Reverse s f' f :=
  fun _ _ => (rf _ _).symm

theorem Compatible.flip (r : Compatible s K R) (rr : Reverse s R R') :
    Compatible s K R' :=
  fun _ _ _ _ a b => (r _ _ _ _ ((rr _ _).mp a) ((rr _ _).mp b)).symm

theorem Part.flip (p : Part s N W T E R n j f) (rr : Reverse s R R')
    (pf : Pairs s W f') (rf : Reverse s f f') : Part s N W T E R' j n f' := by
  refine ⟨⟨pf,?_,?_⟩,?_,?_,?_⟩
  · intro y x z
    obtain ⟨_,_,_,_,_,_,_,_,a,b,r⟩ := p.1.2.1 _ _ ((rf _ _).mp z)
    exact ⟨_,_,_,_,_,_,_,_,b,a,(rr _ _).mpr r⟩
  · intro y x v u z w
    have e := p.1.2.2 _ _ _ _ ((rf _ _).mp z) ((rf _ _).mp w)
    exact ⟨e.1.symm,e.2.symm⟩
  · obtain ⟨k,nk,bd⟩ := p.2.1
    exact ⟨k,nk,fun _ _ _ _ _ _ _ _ _ _ z a b =>
      (bd _ _ _ _ _ _ _ _ _ _ ((rf _ _).mp z) b a).symm⟩
  · intro y i c b X l le e
    obtain ⟨L,z,w⟩ := p.2.2.2 y i c b X l le (fun ⟨x,u⟩ => e ⟨x,(rf _ _).mpr u⟩)
    exact ⟨L,z,fun v u m => w v u ((rf _ _).mp m)⟩
  · intro x i c b X l le e
    obtain ⟨L,z,w⟩ := p.2.2.1 x i c b X l le (fun ⟨y,u⟩ => e ⟨y,(rf _ _).mpr u⟩)
    exact ⟨L,z,fun u v m => w u v ((rf _ _).mp m)⟩

/-- A partial function sends any internally finite set into a finite set.
No image set for an unbounded family is needed. -/
theorem finiteRange (h : Models s) {L : M} (fl : KFinite s L)
    (one : ∀ x a b, Graph s f x a → Graph s f x b → a = b) :
    ∃ V, KFinite s V ∧ ∀ x y, s.mem x L → Graph s f x y → s.mem y V := by
  obtain ⟨P,hP⟩ := h.power L
  obtain ⟨D,hD⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u P ∧
      ∃ V, KFinite s V ∧ ∀ x y, s.mem x u → Graph s f x y → s.mem y V := by separate_fo h
  have base : s.mem s.zero D := (hD _).mpr ⟨(hP _).mpr (fun z hz => (h.empty _ hz).elim),
    s.zero,emptyFin s,fun x _ hx => (h.empty x hx).elim⟩
  have step : ClosedUnder s L D := by
    intro u i v hu hi av
    obtain ⟨up,B,fb,mv⟩ := (hD _).mp hu
    refine (hD _).mpr ⟨(hP _).mpr (sub_add ((hP _).mp up) hi av),?_⟩
    by_cases hit : ∃ a, Graph s f i a
    · obtain ⟨a,ia⟩ := hit
      obtain ⟨Y,hy⟩ := h.adjoin B a
      refine ⟨Y,addFin fb hy,?_⟩
      intro x y hx xy
      apply (hy y).mpr
      rcases (av x).mp hx with z|rfl
      · exact .inl (mv x y z xy)
      · exact .inr (one _ _ _ xy ia)
    · refine ⟨B,fb,?_⟩
      intro x y hx xy
      rcases (av x).mp hx with z|rfl
      · exact mv x y z xy
      · exact (hit ⟨y,xy⟩).elim
  exact ((hD _).mp (fl D base step)).2

end ZF.Hom
