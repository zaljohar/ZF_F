import ZF.LiftSlide

/-!
# Internal ray regions and their expanded domains
-/
namespace ZF.Hom.Tail
open Stage Ray Codes Code.Coding
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

def Zone (N n f T V : M) (P : M → M → Prop) :=
  ∀ x, s.mem x V ↔ ∃ m a o X i j,
    Node s T x m a o X ∧ Located s N n f a i j ∧ P i j

def Lower (N n f T b c U : M) := Zone s N n f T U (Low s b c)
def Upper (N n f T b c d V : M) := Zone s N n f T V (High s b c d)

variable {s} {N n f d b c i j k l m x y z w u v C K R H W T E U V : M}
variable {P : M → M → Prop} {a o X : M}

theorem lower (h : Models s) (t : Table s N C H W T) (n f b c : M) :
    ∃ U, Lower s N n f T b c U := by
  obtain ⟨U,e⟩ : ∃ U, ∀ x, s.mem x U ↔ s.mem x W ∧ ∃ m a o X i j,
    Node s T x m a o X ∧ Located s N n f a i j ∧ Low s b c i j := by separate_fo h
  refine ⟨U,fun _ => (e _).trans ⟨And.right,fun p => ⟨?_,p⟩⟩⟩
  obtain ⟨_,_,_,_,_,_,v,_⟩ := p
  exact t.mem v

theorem upper (h : Models s) (t : Table s N C H W T) (n f b c d : M) :
    ∃ V, Upper s N n f T b c d V := by
  obtain ⟨V,e⟩ : ∃ V, ∀ x, s.mem x V ↔ s.mem x W ∧ ∃ m a o X i j,
    Node s T x m a o X ∧ Located s N n f a i j ∧ High s b c d i j := by separate_fo h
  refine ⟨V,fun _ => (e _).trans ⟨And.right,fun p => ⟨?_,p⟩⟩⟩
  obtain ⟨_,_,_,_,_,_,v,_⟩ := p
  exact t.mem v

theorem Zone.test (v : Zone s N n f T V P) (h : Models s) (t : Table s N C H W T)
    (nx : Node s T x m a o X) (la : Located s N n f a i j) :
    s.mem x V ↔ P i j := by
  refine (v _).trans ⟨?_,fun p => ⟨_,_,_,_,_,_,nx,la,p⟩⟩
  rintro ⟨_,_,_,_,_,_,ny,lb,p⟩
  obtain rfl := (t.unique nx ny).2.1
  obtain ⟨rfl,rfl⟩ := la.unique h lb
  exact p

theorem Zone.invariant (v : Zone s N n f T V P) (t : Table s N C H W T) (E : M) :
    Invariant s W T E V := by
  constructor
  · intro x hx
    obtain ⟨_,_,_,_,_,_,nx,_⟩ := (v _).mp hx
    exact t.mem nx
  · intro g x y ag hx xy
    obtain ⟨_,_,_,_,_,_,nx,la,p⟩ := (v _).mp hx
    obtain ⟨_,_,_,_,_,_,_,nx',ny⟩ := ag.1.2.1 _ _ xy
    obtain rfl := (t.unique nx nx').2.1
    exact (v _).mpr ⟨_,_,_,_,_,_,ny,la,p⟩

theorem isolate (h : Models s) (hn : Omega s N) (t : Table s N C H W T)
    (pc : Palette s N n f C) (cg : ColourGraph s N n f K) (v : Upper s N n f T b c d V)
    (u : Lower s N n f T c d U) {x m a o X} (hx : s.mem x U) (nx : Node s T x m a o X) :
    ∃ e, s.mem e C ∧ Graph s K e a ∧ ∀ y l p Y, Node s T y l e p Y → s.mem y V := by
  obtain ⟨_,_,_,_,i,j,nx',la,lo⟩ := (u _).mp hx
  obtain rfl := (t.unique nx nx').2.1
  obtain ⟨k,sk⟩ := h.adjoin j j
  have nk := (hn _).mpr (succNum h ((hn _).mp la.2.1) sk)
  have he : Located s N n f (high s i j) i k :=
    ⟨la.1,nk,.inr ⟨j,la.2.1,sk,rfl⟩⟩
  refine ⟨_,(pc _).mpr ⟨_,_,he⟩,(cg.edge h).mpr ⟨_,_,_,he,la,.inr sk⟩,?_⟩
  intro y l p Y ny
  refine (v _).mpr ⟨_,_,_,_,_,_,ny,he,⟨fun e => (succNz h sk e).elim,?_⟩,?_⟩
  · intro e
    exact lo.1 (succInj h sk e)
  · intro a sa ak
    obtain rfl := succInj h sk ak
    exact lo.2 sa

theorem atTip (h : Models s) (hn : Omega s N) (v : Upper s N n f T b c d V)
    {B z x m o X} (nb : s.mem b N) (bn : s.mem b n) (fb : Graph s f b B) (zb : s.mem z B)
    (nx : Node s T x m (tip s b z) o X) : s.mem x V := by
  have a : Located s N n f (tip s b z) b s.zero :=
    ⟨nb,(hn _).mpr (numZero s),.inl ⟨rfl,bn,B,z,fb,zb,rfl⟩⟩
  exact (v _).mpr ⟨_,_,_,_,_,_,nx,a,⟨fun _ => h.mem_irrefl _,
    fun e => (succNz h e rfl).elim⟩,fun _ _ e => (succNz h e rfl).elim⟩

theorem Zone.expanded (v : Zone s N n f T V P) (h : Models s)
    (law : LocalLaws s N C K H W T E) (cg : ColourGraph s N n f K)
    (hx : Expanded s E V x) :
    ∃ m a o X i j, Node s T x m a o X ∧ Located s N n f a i j ∧
      (P i j ∨ ∃ k, (Succ s j k ∨ Succ s k j) ∧ P i k) := by
  rcases hx with hx|⟨y,hy,xy⟩
  · obtain ⟨_,_,_,_,_,_,nx,la,p⟩ := (v _).mp hx
    exact ⟨_,_,_,_,_,_,nx,la,.inl p⟩
  · obtain ⟨x',y',_,_,_,_,_,_,_,_,eq,nx,ny,g,_⟩ := (law.2.2.1 _).mp xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨i,j,k,la,lb,adj⟩ := (cg.edge h).mp g
    exact ⟨_,_,_,_,_,_,nx,la,.inr ⟨_,adj,(v.test h law.2.1 ny lb).mp hy⟩⟩

theorem expanded_upper (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (cg : ColourGraph s N n f K)
    (bc : s.mem b c) (cd : s.mem c d) (v : Upper s N n f T b c d V)
    (u : Lower s N n f T c d U) (hx : Expanded s E V x) : s.mem x U := by
  obtain ⟨m,a,o,X,i,j,nx,la,p⟩ := Zone.expanded v h law cg hx
  have tr := (numGood h ((hn _).mp la.1)).1
  refine (u _).mpr ⟨_,_,_,_,_,_,nx,la,?_⟩
  rcases p with p|⟨k,sjk|skj,p⟩
  · exact ⟨fun z ci => p.1.1 z (tr _ _ ci bc),fun e di => p.1.2 e (tr _ _ di cd)⟩
  · constructor
    · rintro rfl
      exact p.1.2 sjk
    · exact fun e => p.2 _ e sjk
  · refine ⟨fun z => (succNz h skj z).elim,?_⟩
    intro e di
    exact p.1.1 (succInj h skj e) (tr _ _ (tr _ _ di cd) bc)

theorem expanded_lower (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (cg : ColourGraph s N n f K)
    (bc : s.mem b c) (cd : s.mem c d) (u : Lower s N n f T b c U)
    (hx : Expanded s E U x) :
    ∃ m a o X i j, Node s T x m a o X ∧ Located s N n f a i j ∧
      (s.mem d i → j ≠ s.zero) := by
  obtain ⟨m,a,o,X,i,j,nx,la,p⟩ := Zone.expanded u h law cg hx
  have tr := (numGood h ((hn _).mp la.1)).1
  refine ⟨_,_,_,_,_,_,nx,la,?_⟩
  intro di
  rcases p with p|⟨k,sjk|skj,p⟩
  · exact fun z => p.1 z (tr _ _ (tr _ _ di cd) bc)
  · rintro rfl
    exact p.2 sjk (tr _ _ di cd)
  · exact succNz h skj

end ZF.Hom.Tail
