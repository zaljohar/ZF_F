import ZF.HomAction

/-!
# Supported powers carry their induced action

The transported support is obtained by separation in W. All powers,
relations, actions and automorphisms are internal sets.
-/

namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 14000000
set_option maxRecDepth 42000
variable {M : Type} (s : Str M)

def SupportedPower (W T E X A Y : M) :=
  ∀ U, s.mem U Y ↔ Sub s U X ∧ ∃ L, UnarySupport s W T E X A U L

def ImageSet (X A g U V : M) :=
  Sub s V X ∧ ∀ x y, s.mem x X → Acts s A g x y → (s.mem x U ↔ s.mem y V)

def Induced (W T E X A Y B : M) :=
  ∀ g U V, Auto s W T E g → s.mem U Y →
    (Acts s B g U V ↔ s.mem V Y ∧ ImageSet s X A g U V)

def PowerStep (W T E X A Y B : M) :=
  SupportedPower s W T E X A Y ∧ Action s W T E Y B ∧ Induced s W T E X A Y B ∧
    Covered s W T E Y B W

variable {s} {N C K H W T E L F D x y z u v g p k f P U V X A Y B : M}

theorem Action.back (a : Action s W T E X A) (h : Models s) (t : Table s N C H W T)
    (ag : Auto s W T E g) (ak : Auto s W T E k) (r : Reverse s g k)
    (xx : s.mem x X) (xy : Acts s A g x y) : Acts s A k y x := by
  obtain ⟨p,ap,c⟩ := compose h t ag ak
  have fp : Fixes s p W := by
    intro u wu
    obtain ⟨v,uv⟩ := ag.2.1 _ wu
    exact c _ _ _ uv ((r _ _).mpr uv)
  obtain ⟨z,_,xz,zx⟩ := a.split ag ak ap c xx (a.2.2 p ap fp x xx)
  obtain rfl := a.one ag xx xy xz
  exact zx

theorem Action.onto (a : Action s W T E X A) (h : Models s) (t : Table s N C H W T)
    (ag : Auto s W T E g) (yx : s.mem y X) : ∃ x, s.mem x X ∧ Acts s A g x y := by
  obtain ⟨k,ak,r⟩ := ag.inverse h
  obtain ⟨x,xx,yx'⟩ := a.hit ak yx
  exact ⟨x,xx,a.back h t ak ag r.symm yx yx'⟩

theorem Action.inj (a : Action s W T E X A) (h : Models s) (t : Table s N C H W T)
    (ag : Auto s W T E g) (xx : s.mem x X) (zx : s.mem z X)
    (xy : Acts s A g x y) (zy : Acts s A g z y) : x = z := by
  obtain ⟨k,ak,r⟩ := ag.inverse h
  exact a.one ak (a.mem ag xx xy) (a.back h t ag ak r xx xy) (a.back h t ag ak r zx zy)

theorem imageExists (h : Models s) (t : Table s N C H W T) (a : Action s W T E X A)
    (ag : Auto s W T E g) (ux : Sub s U X) : ∃ V, ImageSet s X A g U V := by
  obtain ⟨V,hv⟩ : ∃ V, ∀ y, s.mem y V ↔ s.mem y X ∧ ∃ x, s.mem x U ∧ Acts s A g x y :=
    by separate_fo h
  refine ⟨V,fun _ vy => ((hv _).mp vy).1,?_⟩
  intro x y xx xy
  refine ⟨fun xu => (hv _).mpr ⟨a.mem ag xx xy,x,xu,xy⟩,?_⟩
  intro vy
  obtain ⟨_,z,zu,zy⟩ := (hv _).mp vy
  obtain rfl := a.inj h t ag xx (ux _ zu) xy zy
  exact zu

theorem imageUnique (h : Models s) (t : Table s N C H W T) (a : Action s W T E X A)
    (ag : Auto s W T E g) (im : ImageSet s X A g U V) (im' : ImageSet s X A g U D) : V = D := by
  apply h.ext
  intro y
  by_cases yx : s.mem y X
  · obtain ⟨x,xx,xy⟩ := a.onto h t ag yx
    exact (im.2 x y xx xy).symm.trans (im'.2 x y xx xy)
  · exact iff_of_false (fun vy => yx (im.1 _ vy)) (fun dy => yx (im'.1 _ dy))

theorem smallImage (h : Models s) (ag : Auto s W T E g) (l : Small s W L) :
    ∃ F, Small s W F ∧ ∀ v, s.mem v F ↔ ∃ u, s.mem u L ∧ Graph s g u v := by
  obtain ⟨D,fd,b⟩ := finiteRange h l.1 (f := g) (fun _ _ _ x y => ag.one x y)
  obtain ⟨F,hf⟩ : ∃ F, ∀ v, s.mem v F ↔ s.mem v W ∧ ∃ u, s.mem u L ∧ Graph s g u v :=
    by separate_fo h
  refine ⟨F,⟨subsetFin h fd ?_,fun _ z => ((hf _).mp z).1⟩,?_⟩
  · intro v fv
    obtain ⟨_,u,lu,uv⟩ := (hf _).mp fv
    exact b u v lu uv
  · intro v
    refine (hf _).trans ⟨And.right,?_⟩
    rintro ⟨u,lu,uv⟩
    exact ⟨(ag.1.1.ends h uv).2,u,lu,uv⟩

theorem transportUnary (h : Models s) (t : Table s N C H W T) (a : Action s W T E X A)
    (ag : Auto s W T E g) (su : UnarySupport s W T E X A U L) (im : ImageSet s X A g U V) :
    ∃ F, UnarySupport s W T E X A V F := by
  obtain ⟨F,sf,hf⟩ := smallImage h ag su.1
  refine ⟨F,sf,?_⟩
  intro k ak fk
  obtain ⟨p,ap,c⟩ := compose h t ag ak
  have agree : Agree s p g L := by
    intro u v lu uv
    obtain ⟨z,uz⟩ := ag.2.1 _ (su.1.2 _ lu)
    obtain rfl := ap.one uv (c _ _ _ uz (fk _ ((hf _).mpr ⟨u,lu,uz⟩)))
    exact uz
  obtain ⟨q,aq,fq,cc⟩ := factor h t ap ag su.1.2 agree
  intro y z yx yz
  obtain ⟨x,xx,xy⟩ := a.onto h t ag yx
  have xz := a.2.1 _ _ _ ag ak ap c _ _ _ xx xy yz
  obtain ⟨w,wx,xw,wz⟩ := a.split aq ag ap cc xx xz
  exact (im.2 x y xx xy).symm.trans ((su.2 _ aq fq x w xx xw).trans (im.2 w z wx wz))

theorem supportedPower (h : Models s) (W T E X A : M) :
    ∃ Y, SupportedPower s W T E X A Y := by
  obtain ⟨D,hd⟩ := h.power X
  obtain ⟨Y,hy⟩ : ∃ Y, ∀ U, s.mem U Y ↔ s.mem U D ∧ ∃ L, UnarySupport s W T E X A U L :=
    by separate_fo h
  exact ⟨Y,fun U => (hy _).trans (and_congr (hd _) Iff.rfl)⟩

theorem induced (h : Models s) (W T E X A Y : M) : ∃ B, Induced s W T E X A Y B := by
  obtain ⟨D,hd⟩ := autoBound h W T E
  obtain ⟨R,hr⟩ := product h D Y
  obtain ⟨P,hp⟩ := product h R Y
  obtain ⟨B,hb⟩ : ∃ B, ∀ z, s.mem z B ↔ s.mem z P ∧
    ∃ g U V, z = s.pair (s.pair g U) V ∧ ImageSet s X A g U V := by separate_fo h
  refine ⟨B,?_⟩
  intro g U V ag uy
  refine (hb _).trans ⟨?_,?_⟩
  · rintro ⟨m,k,I,J,e,im⟩
    obtain ⟨eq,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨u,v,_,vy,eq⟩ := (hp _).mp m
    obtain ⟨_,rfl⟩ := h.pair_inj.mp eq
    exact ⟨vy,im⟩
  · rintro ⟨vy,im⟩
    exact ⟨(hp _).mpr ⟨_,_,(hr _).mpr ⟨_,_,hd _ ag,uy,rfl⟩,vy,rfl⟩,g,U,V,rfl,im⟩

theorem inducedAction (h : Models s) (t : Table s N C H W T) (a : Action s W T E X A)
    (pow : SupportedPower s W T E X A Y) (ind : Induced s W T E X A Y B) :
    Action s W T E Y B := by
  refine ⟨?_,?_,?_⟩
  · intro g U ag uy
    obtain ⟨ux,L,su⟩ := (pow U).mp uy
    obtain ⟨V,im⟩ := imageExists h t a ag ux
    have vy := (pow _).mpr ⟨im.1,transportUnary h t a ag su im⟩
    refine ⟨V,vy,fun D => (ind _ _ _ ag uy).trans ⟨?_,?_⟩⟩
    · exact fun w => imageUnique h t a ag w.2 im
    · rintro rfl
      exact ⟨vy,im⟩
  · intro g k p ag ak ap c U V D uy uv vd
    obtain ⟨vy,i⟩ := (ind _ _ _ ag uy).mp uv
    obtain ⟨dy,j⟩ := (ind _ _ _ ak vy).mp vd
    apply (ind _ _ _ ap uy).mpr
    refine ⟨dy,j.1,?_⟩
    intro x z xx xz
    obtain ⟨y,yx,xy,yz⟩ := a.split ag ak ap c xx xz
    exact (i.2 _ _ xx xy).trans (j.2 _ _ yx yz)
  · intro g ag fg U uy
    apply (ind _ _ _ ag uy).mpr
    refine ⟨uy,((pow _).mp uy).1,?_⟩
    intro x y xx xy
    obtain rfl := a.one ag xx (a.2.2 _ ag fg x xx) xy
    exact Iff.rfl

theorem powerStep (h : Models s) (t : Table s N C H W T) (a : Action s W T E X A) :
    ∃ Y B, PowerStep s W T E X A Y B := by
  obtain ⟨Y,pow⟩ := supportedPower h W T E X A
  obtain ⟨B,ind⟩ := induced h W T E X A Y
  refine ⟨Y,B,pow,inducedAction h t a pow ind,ind,?_⟩
  intro U uy
  obtain ⟨ux,L,sl⟩ := (pow _).mp uy
  exact ⟨L,sl.1,fun g ag fg => (ind _ _ _ ag uy).mpr ⟨uy,ux,sl.2 _ ag fg⟩⟩

def Expansion (s : Str M) (W E V D : M) :=
  ∀ v, s.mem v D ↔ s.mem v W ∧ Expanded s E V v

theorem expansion (h : Models s) (inv : Invariant s W T E V) :
    ∃ D, Expansion s W E V D ∧ Invariant s W T E D := by
  obtain ⟨D,e⟩ : ∃ D, Expansion s W E V D := by unfold Expansion; separate_fo h
  refine ⟨D,e,fun _ z => ((e _).mp z).1,?_⟩
  intro g x y ag dx xy
  refine (e _).mpr ⟨(ag.1.1.ends h xy).2,?_⟩
  rcases ((e _).mp dx).2 with vx|⟨u,vu,xu⟩
  · exact .inl (inv.2 g x y ag vx xy)
  · obtain ⟨z,uz⟩ := ag.2.1 _ (inv.1 _ vu)
    exact .inr ⟨z,inv.2 _ _ _ ag vu uz,(ag.1.2.2 _ _ _ _ xy uz).2.mp xu⟩

theorem PowerStep.covered (step : PowerStep s W T E X A Y B) (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (irr : ∀ c, s.mem c C → ¬ Graph s K c c)
    (a : Action s W T E X A) (inv : Invariant s W T E V)
    (cov : Covered s W T E X A V) (e : Expansion s W E V D) : Covered s W T E Y B D := by
  intro U uy
  obtain ⟨ux,L,sl⟩ := (step.1 _).mp uy
  obtain ⟨F,sf,_,loc⟩ := (unary h hn law irr a U).1 _ sl
  exact ⟨F,⟨sf.1.1,fun w fw => (e _).mpr ⟨sf.1.2 _ fw,loc V inv cov w fw⟩⟩,
    fun g ag fg => (step.2.2.1 _ _ _ ag uy).mpr ⟨uy,ux,sf.2 _ ag fg⟩⟩

def GraphFamily (s : Str M) (W T E X A G : M) :=
  ∀ R, s.mem R G ↔ Pairs s X R ∧ Symmetric s R ∧ ∃ L, BinarySupport s W T E X A R L

theorem graphFamily (h : Models s) (W T E X A : M) : ∃ G, GraphFamily s W T E X A G := by
  obtain ⟨R,hr⟩ := product h X X
  obtain ⟨D,hd⟩ := h.power R
  obtain ⟨G,hg⟩ : ∃ G, ∀ B, s.mem B G ↔ s.mem B D ∧ Symmetric s B ∧
    ∃ L, BinarySupport s W T E X A B L := by separate_fo h
  refine ⟨G,fun B => (hg _).trans (and_congr ((hd _).trans ?_) Iff.rfl)⟩
  exact ⟨fun z _ m => (hr _).mp (z _ m),fun z _ m => (hr _).mpr (z _ m)⟩

theorem GraphFamily.local (family : GraphFamily s W T E X A P) (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (irr : ∀ c, s.mem c C → ¬ Graph s K c c)
    (a : Action s W T E X A) (inv : Invariant s W T E V)
    (cov : Covered s W T E X A V) (e : Expansion s W E V D) (pb : s.mem B P) :
    ∃ F, BinarySupport s W T E X A B F ∧ Sub s F D := by
  obtain ⟨_,_,L,sl⟩ := (family _).mp pb
  obtain ⟨F,sf,_,loc⟩ := (binary h hn law irr a B).1 _ sl
  exact ⟨F,sf,fun w fw => (e _).mpr ⟨sf.1.2 _ fw,loc V inv cov w fw⟩⟩

end ZF.Hom
