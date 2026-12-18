import ZF.HomLaws

/-!
# A concrete starting action, and four supported levels above any action

The fixed number of levels in this file is independent of the depth
parameter of the games. It does not assert that adjacent levels are
equivalent in those games.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 45000000
set_option maxRecDepth 80000
variable {M : Type} (s : Str M)

def VertexAction (W T E V A : M) :=
  Action s W T E V A ∧ Covered s W T E V A V ∧
  ∀ g x y, Auto s W T E g → s.mem x V → (Acts s A g x y ↔ Graph s g x y)

def FourLevels (W T E X A : M) :=
  ∃ Y B Z D U F G I,
    PowerStep s W T E X A Y B ∧ PowerStep s W T E Y B Z D ∧
    PowerStep s W T E Z D U F ∧ GraphFamily s W T E X A G ∧ GraphFamily s W T E Y B I ∧
    ∀ V, Invariant s W T E V → Covered s W T E X A V →
      ∃ L M' P, Expansion s W E V L ∧ Expansion s W E L M' ∧ Expansion s W E M' P ∧
        Covered s W T E Y B L ∧ Covered s W T E Z D M' ∧ Covered s W T E U F P ∧
        (∀ R, s.mem R G → ∃ S, BinarySupport s W T E X A R S ∧ Sub s S L) ∧
        (∀ R, s.mem R I → ∃ S, BinarySupport s W T E Y B R S ∧ Sub s S M')

def HasFourLevels :=
  ∀ N C K H W T E, Omega s N → LocalLaws s N C K H W T E →
    (∀ c, s.mem c C → ¬ Graph s K c c) →
    (∀ V, Invariant s W T E V → ∃ A, VertexAction s W T E V A ∧ FourLevels s W T E V A) ∧
    (∀ X A, Action s W T E X A → FourLevels s W T E X A)

variable {s} {N C K H W T E V X A : M}

theorem vertexAction (h : Models s) (inv : Invariant s W T E V) :
    ∃ A, VertexAction s W T E V A := by
  obtain ⟨D,hd⟩ := autoBound h W T E
  obtain ⟨R,hr⟩ := product h D V
  obtain ⟨P,hp⟩ := product h R V
  obtain ⟨A,ha⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z P ∧
    ∃ g x y, z = s.pair (s.pair g x) y ∧ Graph s g x y := by separate_fo h
  have e (g x y) (ag : Auto s W T E g) (vx : s.mem x V) :
      Acts s A g x y ↔ Graph s g x y := by
    refine (ha _).trans ⟨?_,?_⟩
    · rintro ⟨_,k,u,v,eq,m⟩
      obtain ⟨inner,rfl⟩ := h.pair_inj.mp eq
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp inner
      exact m
    · intro xy
      have vy := inv.2 _ _ _ ag vx xy
      exact ⟨(hp _).mpr ⟨_,_,(hr _).mpr ⟨_,_,hd _ ag,vx,rfl⟩,vy,rfl⟩,g,x,y,rfl,xy⟩
  refine ⟨A,⟨?_,?_,?_⟩,?_,e⟩
  · intro g x ag vx
    obtain ⟨y,xy⟩ := ag.2.1 _ (inv.1 _ vx)
    exact ⟨y,inv.2 _ _ _ ag vx xy,fun z => (e _ _ _ ag vx).trans
      ⟨fun xz => ag.one xz xy,fun q => q.symm ▸ xy⟩⟩
  · intro g k p ag ak ap c x y z vx a b
    have xy := (e _ _ _ ag vx).mp a
    exact (e _ _ _ ap vx).mpr (c _ _ _ xy ((e _ _ _ ak (inv.2 _ _ _ ag vx xy)).mp b))
  · exact fun g ag fg x vx => (e _ _ _ ag vx).mpr (fg _ (inv.1 _ vx))
  · intro x vx
    obtain ⟨L,l⟩ := h.adjoin s.zero x
    exact ⟨L,⟨addFin (emptyFin s) l,sub_add (fun _ q => (h.empty _ q).elim) vx l⟩,
      fun g ag fg => (e _ _ _ ag vx).mpr (fg x ((l _).mpr (.inr rfl)))⟩

theorem fourLevels (laws : SupportLaws s W T E) (a : Action s W T E X A) :
    FourLevels s W T E X A := by
  obtain ⟨Y,B,G,xy,g,c⟩ := (laws X A a).2.2
  obtain ⟨Z,D,I,yz,i,d⟩ := (laws Y B xy.2.1).2.2
  obtain ⟨U,F,_,zu,_,e⟩ := (laws Z D yz.2.1).2.2
  refine ⟨Y,B,Z,D,U,F,G,I,xy,yz,zu,g,i,?_⟩
  intro V inv cov
  obtain ⟨L,el,il,cl,sg⟩ := c V inv cov
  obtain ⟨Q,eq,iq,cq,si⟩ := d L il cl
  obtain ⟨P,ep,_,cp,_⟩ := e Q iq cq
  exact ⟨L,Q,P,el,eq,ep,cl,cq,cp,sg,si⟩

theorem levels (h : Models s) : HasFourLevels s := by
  intro N C K H W T E hn law irr
  have laws := supportLaws h N C K H W T E hn law irr
  refine ⟨?_,fun _ _ => fourLevels laws⟩
  intro V inv
  obtain ⟨A,a⟩ := vertexAction h inv
  exact ⟨A,a,fourLevels laws a.1⟩

def levelsSentence : Sentence HasFourLevels := by reify_fo
theorem levels_closed : levelsSentence.form.Closed := by check_fo_closed
def Levels := purify levelsSentence.form
theorem levels_pure : PureForm Levels ∧ Levels.Closed :=
  ⟨purify_pure _,purify_closed levels_closed⟩

theorem pure_levels : Proves PureZC Levels := by
  apply (pure_iff levelsSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (levelsSentence.correct s v).mpr (levels h)

end ZF.Hom
