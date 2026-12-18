import ZF.HomComparison

/-!
# A uniform bound for the triple-indexed record spaces and actions

For a fixed cap, the tags lie in the power set of the union of the range
of the given power chain. The word sets are bounded by two powers of
N × W. The resulting common bound permits collection of the whole table
by Separation, even when the cap is nonstandard.
-/
namespace ZF.Factor
open Stage Hom Hom.Tail Window Ray Codes Arena
set_option maxHeartbeats 14000000
set_option maxRecDepth 46000
variable {M : Type} (s : Str M)

/-- A canonical graph of the record action. The usual action laws only
prescribe values on legal inputs, so they do not determine a unique set. -/
def ExactAct (W T E X A : M) :=
  ∀ z, s.mem z A ↔ ∃ g x y, z = s.pair (s.pair g x) y ∧
    Auto s W T E g ∧ s.mem x X ∧ s.mem y X ∧ Record.Move s g x y

def Triple (N n f W T E a b c X A : M) :=
  ∃ I V, Graph s f a I ∧ Lower s N n f T b c V ∧
    Record.Space s N V I X ∧ ExactAct s W T E X A

variable {s} {N n f W T E C K H a b c d g x y z I J U V X A Y B Z D F G P Q : M}

theorem exactAct (h : Models s) (W T E X : M) : ∃ A, ExactAct s W T E X A := by
  obtain ⟨D,hd⟩ := autoBound h W T E
  obtain ⟨L,hl⟩ := pairBox h D X
  obtain ⟨R,hr⟩ := pairBox h L X
  obtain ⟨A,ha⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z R ∧ ∃ g x y, z = s.pair (s.pair g x) y ∧
    Auto s W T E g ∧ s.mem x X ∧ s.mem y X ∧ Record.Move s g x y := by separate_fo h
  refine ⟨A,fun _ => (ha _).trans ⟨And.right,fun p => ⟨?_,p⟩⟩⟩
  obtain ⟨g,x,y,rfl,ag,hx,hy,_⟩ := p
  exact hr _ _ (hl _ _ (hd _ ag) hx) hy

theorem ExactAct.act (e : ExactAct s W T E X A) (h : Models s) (v : Invariant s W T E V)
    (sp : Record.Space s N V I X) : Record.Act s W T E X A := by
  have read (g x y) (ag : Auto s W T E g) (hx : s.mem x X) :
      Acts s A g x y ↔ s.mem y X ∧ Record.Move s g x y := by
    refine (e _).trans ⟨?_,fun p => ⟨g,x,y,rfl,ag,hx,p⟩⟩
    rintro ⟨k,u,w,eq,_,_,wy,m⟩
    obtain ⟨inner,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp inner
    exact ⟨wy,m⟩
  obtain ⟨B,ab,b⟩ := Record.action h v sp
  have eq (g x y) (ag : Auto s W T E g) (hx : s.mem x X) : Acts s A g x y ↔ Acts s B g x y :=
    (read _ _ _ ag hx).trans (b _ _ _ ag hx).symm
  refine ⟨⟨?_,?_,?_⟩,read⟩
  · intro g x ag hx
    obtain ⟨y,hy,ey⟩ := ab.1 _ _ ag hx
    exact ⟨y,hy,fun z => (eq _ _ _ ag hx).trans (ey z)⟩
  · intro g k p ag ak ap comp x y z hx m l
    have xy := (eq _ _ _ ag hx).mp m
    exact (eq _ _ _ ap hx).mpr (ab.2.1 _ _ _ ag ak ap comp _ _ _ hx xy
      ((eq _ _ _ ak (ab.mem ag hx xy)).mp l))
  · exact fun _ ag fg _ hx => (eq _ _ _ ag hx).mpr (ab.2.2 _ ag fg _ hx)

theorem Triple.unique (t : Triple s N n f W T E a b c X A) (h : Models s)
    (chain : PowerChain s N n f) (u : Triple s N n f W T E a b c Y B) : X = Y ∧ A = B := by
  obtain ⟨I,V,gi,v,sp,e⟩ := t
  obtain ⟨J,U,gj,w,sq,r⟩ := u
  obtain rfl := chain.single (chain.index h gi) gi gj
  have eq : V = U := h.ext fun _ => (v _).trans (w _).symm
  subst U
  have ex : X = Y := h.ext fun _ => (sp _).trans (sq _).symm
  subst Y
  exact ⟨rfl,h.ext fun _ => (e _).trans (r _).symm⟩

theorem tripleBox (h : Models s) (t : Table s N C H W T) (n f E : M) :
    ∃ D F, ∀ a b c X A, Triple s N n f W T E a b c X A → s.mem X D ∧ s.mem A F := by
  obtain ⟨L,hl⟩ := rangeBox h f
  obtain ⟨S,hs⟩ := h.union L
  obtain ⟨R,hr⟩ := h.power S
  obtain ⟨J,hj⟩ := pairBox h N W
  obtain ⟨P,hp⟩ := h.power J
  obtain ⟨Q,hq⟩ := h.power P
  obtain ⟨U,hu⟩ := pairBox h R Q
  obtain ⟨D,hd⟩ := h.power U
  obtain ⟨G,hg⟩ := autoBound h W T E
  obtain ⟨B,hb⟩ := pairBox h G U
  obtain ⟨Z,hz⟩ := pairBox h B U
  obtain ⟨F,hf⟩ := h.power Z
  refine ⟨D,F,?_⟩
  rintro a b c X A ⟨I,V,gi,v,sp,e⟩
  have sub : Sub s V W := (Zone.invariant v t E).1
  have xu : Sub s X U := by
    intro x hx
    obtain ⟨tag,Y,rfl,tagi,names⟩ := (sp _).mp hx
    apply hu
    · exact (hr _).mpr fun _ m => (hs _).mpr ⟨I,hl _ _ gi,tagi _ m⟩
    · apply (hq _).mpr
      intro i yi
      apply (hp _).mpr
      intro z iz
      obtain ⟨r,w,nr,vw,rfl⟩ := (names.word yi).1 _ iz
      exact hj _ _ nr (sub _ vw)
  refine ⟨(hd _).mpr xu,(hf _).mpr ?_⟩
  intro z za
  obtain ⟨g,x,y,rfl,ag,hx,hy,_⟩ := (e _).mp za
  exact hz _ _ (hb _ _ (hg _ ag) (xu _ hx)) (xu _ hy)

/-- The two columns of the table are collected simultaneously for all
triples below n. -/
theorem tripleTables (h : Models s) (t : Table s N C H W T) (chain : PowerChain s N n f)
    (E : M) :
    ∃ P Q, ∀ a b c X A, s.mem a n → s.mem b n → s.mem c n → Triple s N n f W T E a b c X A →
      Entry s P Q (key s a b c) X A := by
  obtain ⟨D,F,box⟩ := tripleBox h t n f E
  obtain ⟨L,hl⟩ := pairBox h n n
  obtain ⟨R,hr⟩ := pairBox h L n
  obtain ⟨V,hv⟩ := pairBox h R D
  obtain ⟨U,hu⟩ := pairBox h R F
  obtain ⟨P,hp⟩ : ∃ P, ∀ z, s.mem z P ↔ s.mem z V ∧
    ∃ a b c X A, z = s.pair (key s a b c) X ∧ Triple s N n f W T E a b c X A :=
    by separate_fo h
  obtain ⟨Q,hq⟩ : ∃ Q, ∀ z, s.mem z Q ↔ s.mem z U ∧
    ∃ a b c X A, z = s.pair (key s a b c) A ∧ Triple s N n f W T E a b c X A :=
    by separate_fo h
  refine ⟨P,Q,?_⟩
  intro a b c X A an bn cn tx
  obtain ⟨xd,af⟩ := box a b c X A tx
  have kr : s.mem (key s a b c) R := hr _ _ (hl _ _ an bn) cn
  constructor
  · intro Y
    refine (hp _).trans ⟨?_,?_⟩
    · rintro ⟨_,i,j,k,V,B,eq,ty⟩
      obtain ⟨ek,rfl⟩ := h.pair_inj.mp eq
      obtain ⟨ep,rfl⟩ := h.pair_inj.mp ek
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ep
      exact (ty.unique h chain tx).1
    · rintro rfl
      exact ⟨hv _ _ kr xd,a,b,c,_,A,rfl,tx⟩
  · intro B
    refine (hq _).trans ⟨?_,?_⟩
    · rintro ⟨_,i,j,k,V,D,eq,ty⟩
      obtain ⟨ek,rfl⟩ := h.pair_inj.mp eq
      obtain ⟨ep,rfl⟩ := h.pair_inj.mp ek
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ep
      exact (ty.unique h chain tx).2
    · rintro rfl
      exact ⟨hu _ _ kr af,a,b,c,X,_,rfl,tx⟩

/-- Assemble all point domains, supported symmetric relations and
incidences using the common bound. -/
theorem collectTriples (h : Models s) (t : Table s N C H W T) (chain : PowerChain s N n f)
    (E : M) :
    ∃ P Q U Z I, ∀ a b c X A, s.mem a n → s.mem b n → s.mem c n →
      Triple s N n f W T E a b c X A →
      Entry s P Q (key s a b c) X A ∧ At s W T E X A U Z I (key s a b c) := by
  obtain ⟨P,Q,entry⟩ := tripleTables h t chain E
  obtain ⟨U,Z,I,tab⟩ := tables h W T E P Q
  refine ⟨P,Q,U,Z,I,?_⟩
  intro a b c X A an bn cn tx
  have e := entry a b c X A an bn cn tx
  exact ⟨e,tab _ _ _ e⟩

/-- No emptiness assumption on the region or tag set is needed. -/
theorem spaceNonempty (h : Models s) (sp : Record.Space s N V I X) :
    ∃ x, s.mem x X := by
  have zero (D : M) : Sub s s.zero D := fun z hz => (h.empty _ hz).elim
  exact ⟨_,(sp _).mpr ⟨s.zero,s.zero,rfl,zero I,s.zero,s.zero,
    ⟨emptyFin s,zero N⟩,⟨emptyFin s,zero V⟩,fun _ z => (h.empty _ z).elim⟩⟩

end ZF.Factor
