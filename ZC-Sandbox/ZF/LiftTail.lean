import ZF.LiftZone

/-!
# Tail correspondence of the two graph regions

The matching is total on both expanded regions and carries the inner
region precisely to the other inner region. It preserves and reflects
both adjacency and equality of colours.
-/
namespace ZF.Hom.Tail
open Stage Ray Codes
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

def Corr (W T E U V F : M) :=
  Pairs s W F ∧
  (∀ x, Expanded s E U x → ∃ y, Graph s F x y) ∧
  (∀ y, Expanded s E V y → ∃ x, Graph s F x y) ∧
  (∀ x y, Graph s F x y → (s.mem x U ↔ s.mem y V)) ∧
  ∀ x y a b, Graph s F x y → Graph s F a b →
    (x = a ↔ y = b) ∧ (Graph s E x a ↔ Graph s E y b) ∧
    (SameColour s T x a ↔ SameColour s T y b)

variable {s} {N n f d b c i j k l m x y z w a o X C K R H W T E U V F : M}

theorem same_iff (t : Table s N C H W T) {e p Y}
    (nx : Node s T x m a o X) (ny : Node s T y l e p Y) :
    SameColour s T x y ↔ a = e := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,nx',ny'⟩
    exact (t.unique nx nx').2.1.trans (t.unique ny' ny).2.1
  · rintro rfl
    exact ⟨_,_,_,_,_,_,_,nx,ny⟩

theorem Corr.flip (c : Corr s W T E U V F) (h : Models s) :
    ∃ G, Reverse s F G ∧ Corr s W T E V U G := by
  obtain ⟨G,pg,r⟩ := reverse h c.1
  refine ⟨G,r,pg,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,xy⟩ := c.2.2.1 _ hy
    exact ⟨_,(r _ _).mpr xy⟩
  · intro x hx
    obtain ⟨y,xy⟩ := c.2.1 _ hx
    exact ⟨_,(r _ _).mpr xy⟩
  · exact fun _ _ m => (c.2.2.2.1 _ _ ((r _ _).mp m)).symm
  · intro y x b a yx ba
    obtain ⟨e,f,g⟩ := c.2.2.2.2 _ _ _ _ ((r _ _).mp yx) ((r _ _).mp ba)
    exact ⟨e.symm,f.symm,g.symm⟩

theorem tail_transport (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (pc : Palette s N n f C) (cg : ColourGraph s N n f K)
    (bc : s.mem b c) (cd : s.mem c d) (u : Lower s N n f T b c U)
    (v : Upper s N n f T b c d V) : ∃ F, Corr s W T E U V F := by
  have t := law.2.1
  obtain ⟨R,pr,r⟩ := graph h pc d
  obtain ⟨F,m,cover⟩ := empty_full h hn law pr (fun _ _ _ _ a b =>
    ((r _ _).mp a).compat h ((r _ _).mp b) cg)
  refine ⟨F,m.1,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,_,_,_,_,_,nx,la,pos⟩ := expanded_lower h hn law cg bc cd u hx
    obtain ⟨y,sl⟩ := left h hn la pos
    have g := (r _ _).mpr sl
    exact (cover _).1 _ _ _ _ _ nx (pr.ends h g).2 g
  · intro y hy
    obtain ⟨Y,yy⟩ := lower h t n f c d
    obtain ⟨_,_,_,_,_,_,ny,la,p⟩ := (yy _).mp (expanded_upper h hn law cg bc cd v yy hy)
    have tr := (numGood h ((hn _).mp la.1)).1
    obtain ⟨x,sl⟩ := right (d:=d) h hn la
      (fun di => ⟨fun e => p.1 e (tr _ _ di cd),fun e => p.2 e di⟩)
    have g := (r _ _).mpr sl
    exact (cover _).2 _ _ _ _ _ ny (pr.ends h g).1 g
  · intro x y xy
    obtain ⟨_,_,_,_,_,_,_,_,nx,ny,g⟩ := m.2.1 _ _ xy
    obtain ⟨_,_,_,la,lb,p,_⟩ := (r _ _).mp g
    exact (Zone.test u h t nx la).trans ((p.cuts h (numGood h ((hn _).mp la.1)).1 cd b).trans
      (Zone.test v h t ny lb).symm)
  · intro x y a e xy ae
    obtain ⟨eq,adj⟩ := m.2.2 _ _ _ _ xy ae
    obtain ⟨_,_,_,_,_,_,_,_,nx,ny,g⟩ := m.2.1 _ _ xy
    obtain ⟨_,_,_,_,_,_,_,_,na,ne,k⟩ := m.2.1 _ _ ae
    refine ⟨eq,adj,(same_iff t nx na).trans (Iff.trans ?_ (same_iff t ny ne).symm)⟩
    constructor
    · rintro rfl
      exact ((r _ _).mp g).one h ((r _ _).mp k)
    · rintro rfl
      exact ((r _ _).mp g).inj h ((r _ _).mp k)

end ZF.Hom.Tail
