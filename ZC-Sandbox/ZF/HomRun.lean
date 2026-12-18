import ZF.HomAdvance

/-!
# An internal run on the power set of W × W

The step relation permits arbitrary output on inputs that do not satisfy
the invariant at the prescribed time. Starting from an admissible partial
match, induction over the model's own naturals excludes that alternative
at every stage. The set of all stages is bounded from the outset.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 17000000
set_option maxRecDepth 52000
variable {M : Type} (s : Str M)

def Move (N C W T E R i f g : M) :=
  Part s N W T E R i i f →
    Sub s f g ∧ CoversBoth s C T R i g ∧ ∀ j, Succ s i j → Part s N W T E R j j g

def Sequence (N C W T E R f r : M) :=
  Graph s r s.zero f ∧
  (∀ i, s.mem i N → ∃ a, ∀ b, Graph s r i b ↔ b = a) ∧
  ∀ i j a b, s.mem i N → Succ s i j → Graph s r i a → Graph s r j b →
    Move s N C W T E R i a b

def Increasing (N W T E R r i : M) :=
  ∀ a, Graph s r i a → Part s N W T E R i i a ∧
    ∀ j b, Up s i j → Graph s r j b → Sub s b a

variable {s} {N C K H W T E R n m f i j r G : M}

theorem sequence (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (rr : Pairs s C R) (compat : Compatible s K R)
    (part : Part s N W T E R s.zero s.zero f) :
    ∃ r, Sequence s N C W T E R f r := by
  obtain ⟨D,hD⟩ := product h W W
  obtain ⟨A,hA⟩ := h.power D
  have memA (a) (pa : Pairs s W a) : s.mem a A :=
    (hA a).mpr (fun z hz => (hD z).mpr (pa z hz))
  obtain ⟨P,hP⟩ := product h N A
  obtain ⟨B,hB⟩ := product h P A
  obtain ⟨L,hL⟩ : ∃ L, ∀ z, s.mem z L ↔ s.mem z B ∧
      ∃ i a b, z = s.pair (s.pair i a) b ∧ Move s N C W T E R i a b := by separate_fo h
  have total : ∀ i a, s.mem i N → s.mem a A → ∃ b, s.mem b A ∧ Run.Step s L i a b := by
    intro i a ni aa
    have pick : ∃ b, s.mem b A ∧ Move s N C W T E R i a b := by
      by_cases pa : Part s N W T E R i i a
      · obtain ⟨j,sj⟩ := h.adjoin i i
        obtain ⟨b,pb,ab,c⟩ := both h hn law rr compat pa ni sj
        refine ⟨b,memA _ pb.1.1,fun _ => ⟨ab,c,?_⟩⟩
        intro k sk
        exact succEq h sj sk ▸ pb
      · exact ⟨a,aa,fun p => (pa p).elim⟩
    obtain ⟨b,ba,mv⟩ := pick
    have ia := (hP _).mpr ⟨i,a,ni,aa,rfl⟩
    exact ⟨b,ba,(hL _).mpr ⟨(hB _).mpr ⟨_,_,ia,ba,rfl⟩,i,a,b,rfl,mv⟩⟩
  obtain ⟨q,hq⟩ := Run.dc h N A L f hn (memA _ part.1.1) total
  refine ⟨q,hq.1,?_,?_⟩
  · intro i ni
    obtain ⟨a,_,e⟩ := hq.2.1 i ni
    exact ⟨a,e⟩
  · intro i j a b ni sj ia jb
    obtain ⟨k,u,v,eq,mv⟩ := ((hL _).mp (hq.2.2.1 _ _ _ _ ni sj ia jb)).2
    obtain ⟨ib,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ib
    exact mv

theorem Sequence.unique (q : Sequence s N C W T E R f r)
    {a b} (ni : s.mem i N) (ia : Graph s r i a) (ib : Graph s r i b) : a = b := by
  obtain ⟨_,e⟩ := q.2.1 i ni
  exact ((e _).mp ia).trans ((e _).mp ib).symm

theorem increasing (h : Models s) (hn : Omega s N) (p : Part s N W T E R s.zero s.zero f)
    (q : Sequence s N C W T E R f r) :
    ∀ i, s.mem i N → Increasing s N W T E R r i := by
  obtain ⟨D,hD⟩ : ∃ D, ∀ i, s.mem i D ↔ s.mem i N ∧ Increasing s N W T E R r i := by
    separate_fo h
  have ind : Ind s D := by
    constructor
    · have nz := (hn _).mpr (numZero s)
      refine (hD _).mpr ⟨nz,?_⟩
      intro a za
      obtain rfl := q.unique nz za q.1
      refine ⟨p,?_⟩
      intro i b le ib
      rcases le with rfl|lt
      · obtain rfl := q.unique nz ib q.1
        exact fun _ => id
      · exact (h.empty _ lt).elim
    intro i hi
    obtain ⟨ni,inc⟩ := (hD i).mp hi
    obtain ⟨j,sj⟩ := h.adjoin i i
    have nj := (hn _).mpr (succNum h ((hn _).mp ni) sj)
    refine ⟨j,(hD _).mpr ⟨nj,?_⟩,sj⟩
    intro b jb
    obtain ⟨a,ea⟩ := q.2.1 _ ni
    have ia := (ea _).mpr rfl
    obtain ⟨pa,small⟩ := inc _ ia
    obtain ⟨ab,_,pb⟩ := q.2.2 _ _ _ _ ni sj ia jb pa
    refine ⟨pb _ sj,?_⟩
    intro k c le kc
    rcases le with rfl|lt
    · obtain rfl := q.unique nj kc jb
      exact fun _ => id
    · exact fun z hz => ab _ (small k c ((sj _).mp lt).symm kc z hz)
  exact fun i ni => ((hD _).mp (((hn _).mp ni) D ind)).2

theorem extension (h : Models s) (hn : Omega s N) (p : Part s N W T E R s.zero s.zero f)
    (q : Sequence s N C W T E R f r) (t : Table s N C H W T) :
    ∃ G, Sub s f G ∧ Full s C W T E R G := by
  have chain := increasing h hn p q
  obtain ⟨D,hD⟩ := product h W W
  obtain ⟨G,hG⟩ : ∃ G, ∀ z, s.mem z G ↔ s.mem z D ∧
      ∃ i a, s.mem i N ∧ Graph s r i a ∧ s.mem z a := by separate_fo h
  have eq (z) : s.mem z G ↔ ∃ i a, s.mem i N ∧ Graph s r i a ∧ s.mem z a := by
    refine (hG _).trans ⟨And.right,?_⟩
    rintro ⟨i,a,ni,ia,za⟩
    exact ⟨(hD _).mpr ((chain i ni a ia).1.1.1 _ za),i,a,ni,ia,za⟩
  have hit (i) (ni : s.mem i N) : CoversBoth s C T R i G := by
    obtain ⟨j,sj⟩ := h.adjoin i i
    have nj := (hn _).mpr (succNum h ((hn _).mp ni) sj)
    obtain ⟨a,ea⟩ := q.2.1 _ ni
    obtain ⟨b,eb⟩ := q.2.1 _ nj
    have ia := (ea a).mpr rfl
    have jb := (eb b).mpr rfl
    have cover := (q.2.2 i j a b ni sj ia jb (chain i ni a ia).1).2.1
    have sub : Sub s b G := fun z hz => (eq _).mpr ⟨j,b,nj,jb,hz⟩
    constructor
    · intro x c l X d nx cd g
      obtain ⟨y,xy⟩ := cover.1 _ _ _ _ _ nx cd g
      exact ⟨y,sub _ xy⟩
    · intro y d l Y c ny cc g
      obtain ⟨x,xy⟩ := cover.2 _ _ _ _ _ ny cc g
      exact ⟨x,sub _ xy⟩
  refine ⟨G,fun z hz => (eq _).mpr ⟨_,_,(hn _).mpr (numZero s),q.1,hz⟩,
    ⟨fun z hz => (hD _).mp ((hG z).mp hz).1,?_,?_⟩,?_⟩
  · intro x y xy
    obtain ⟨i,a,ni,ia,m⟩ := (eq _).mp xy
    exact (chain i ni a ia).1.1.2.1 x y m
  · intro x y u v xy uv
    obtain ⟨i,a,ni,ia,m⟩ := (eq _).mp xy
    obtain ⟨j,b,nj,jb,l⟩ := (eq _).mp uv
    rcases compareNum h ((hn _).mp ni) ((hn _).mp nj) with le|lt
    · exact (chain i ni a ia).1.1.2.2 x y u v m ((chain i ni a ia).2 j b le jb _ l)
    · exact (chain j nj b jb).1.1.2.2 x y u v ((chain j nj b jb).2 i a (.inr lt) ia _ m) l
  · intro i
    constructor
    · intro x c b X d nx
      exact (hit i (t.spec nx).1).1 x c b X d nx
    · intro y d a Y c ny
      exact (hit i (t.spec ny).1).2 y d a Y c ny

theorem total (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (rr : Pairs s C R) (compat : Compatible s K R) (p : Part s N W T E R s.zero s.zero f) :
    ∃ G, Sub s f G ∧ Full s C W T E R G := by
  obtain ⟨r,q⟩ := sequence h hn law rr compat p
  exact extension h hn p q law.2.1

end ZF.Hom
