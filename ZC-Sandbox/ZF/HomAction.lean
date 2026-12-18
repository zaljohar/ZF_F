import ZF.HomSupport

/-!
# Arbitrary internal actions and supports of unary and binary relations

Actions are coded as sets of pairs ((g,x),y). Only the values on graph
automorphisms and on the carrier X matter. Functional action, composition
and the identity law are required on those inputs.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000
variable {M : Type} (s : Str M)

def Acts (A g x y : M) := Graph s A (s.pair g x) y

def Action (W T E X A : M) :=
  (∀ g x, Auto s W T E g → s.mem x X →
    ∃ y, s.mem y X ∧ ∀ z, Acts s A g x z ↔ z = y) ∧
  (∀ g k p, Auto s W T E g → Auto s W T E k → Auto s W T E p → Comp s g k p →
    ∀ x y z, s.mem x X → Acts s A g x y → Acts s A k y z → Acts s A p x z) ∧
  (∀ g, Auto s W T E g → Fixes s g W → ∀ x, s.mem x X → Acts s A g x x)

def Holds (W T E A x L : M) :=
  ∀ g, Auto s W T E g → Fixes s g L → Acts s A g x x

def Covered (W T E X A V : M) :=
  ∀ x, s.mem x X → ∃ L, Small s V L ∧ Holds s W T E A x L

def Unary (X A Y g : M) :=
  ∀ x y, s.mem x X → Acts s A g x y → (s.mem x Y ↔ s.mem y Y)

def Binary (X A B g : M) :=
  ∀ x y u v, s.mem x X → s.mem u X → Acts s A g x y → Acts s A g u v →
    (Graph s B x u ↔ Graph s B y v)

def UnarySupport (W T E X A Y L : M) :=
  Small s W L ∧ ∀ g, Auto s W T E g → Fixes s g L → Unary s X A Y g

def BinarySupport (W T E X A B L : M) :=
  Small s W L ∧ ∀ g, Auto s W T E g → Fixes s g L → Binary s X A B g

def Consequences (W T E X A : M) (supp : M → Prop) :=
  (∀ L, supp L → ∃ F, supp F ∧ (∀ D, supp D → Sub s F D) ∧
    ∀ V, Invariant s W T E V → Covered s W T E X A V → ∀ v, s.mem v F → Expanded s E V v) ∧
  ∀ L D, supp L → supp D → ∃ F, (∀ w, s.mem w F ↔ s.mem w L ∧ s.mem w D) ∧ supp F

variable {s} {N C K H W T E L F D x y z u v g p k f P V X A Y B : M}

theorem Action.hit (act : Action s W T E X A) (ag : Auto s W T E g) (xx : s.mem x X) :
    ∃ y, s.mem y X ∧ Acts s A g x y := by
  obtain ⟨y,yx,hy⟩ := act.1 g x ag xx
  exact ⟨y,yx,(hy _).mpr rfl⟩

theorem Action.one (act : Action s W T E X A) (ag : Auto s W T E g) (xx : s.mem x X)
    (xy : Acts s A g x y) (xz : Acts s A g x z) : y = z := by
  obtain ⟨_,_,e⟩ := act.1 g x ag xx
  exact ((e _).mp xy).trans ((e _).mp xz).symm

theorem Action.mem (act : Action s W T E X A) (ag : Auto s W T E g) (xx : s.mem x X)
    (xy : Acts s A g x y) : s.mem y X := by
  obtain ⟨z,zx,xz⟩ := act.hit ag xx
  obtain rfl := act.one ag xx xy xz
  exact zx

theorem Action.split (act : Action s W T E X A) (ag : Auto s W T E g)
    (ak : Auto s W T E k) (ap : Auto s W T E p) (c : Comp s g k p) (xx : s.mem x X)
    (xz : Acts s A p x z) : ∃ y, s.mem y X ∧ Acts s A g x y ∧ Acts s A k y z := by
  obtain ⟨y,yx,xy⟩ := act.hit ag xx
  obtain ⟨u,_,yu⟩ := act.hit ak yx
  obtain rfl := act.one ap xx xz (act.2.1 _ _ _ ag ak ap c _ _ _ xx xy yu)
  exact ⟨y,yx,xy,yu⟩

theorem Holds.agree (hx : Holds s W T E A x L) (h : Models s) (t : Table s N C H W T)
    (act : Action s W T E X A) (xx : s.mem x X) (lw : Sub s L W)
    (ag : Auto s W T E g) (ak : Auto s W T E k) (eq : Agree s g k L)
    (xy : Acts s A g x y) : Acts s A k x y := by
  obtain ⟨p,ap,fp,c⟩ := factor h t ag ak lw eq
  obtain ⟨z,_,xz,zy⟩ := act.split ap ak ag c xx xy
  obtain rfl := act.one ap xx (hx p ap fp) xz
  exact zy

theorem autoBound (h : Models s) (W T E : M) :
    ∃ D, ∀ g, Auto s W T E g → s.mem g D := by
  obtain ⟨U,hu⟩ := product h W W
  obtain ⟨D,hd⟩ := h.power U
  exact ⟨D,fun g a => (hd _).mpr (fun _ z => (hu _).mpr (a.1.1 _ z))⟩

theorem unaryStabilizer (h : Models s) (t : Table s N C H W T)
    (act : Action s W T E X A) (Y : M) :
    ∃ P, MultClosed s W T E P ∧ (∀ L, UnarySupport s W T E X A Y L ↔ Supports s W T E P L) ∧
      ∀ V, Invariant s W T E V → Covered s W T E X A V → Confined s W T E P V := by
  obtain ⟨D,hd⟩ := autoBound h W T E
  obtain ⟨P,hp⟩ : ∃ P, ∀ g, s.mem g P ↔ s.mem g D ∧ Unary s X A Y g := by separate_fo h
  have eq (g) (a : Auto s W T E g) : s.mem g P ↔ Unary s X A Y g :=
    (hp g).trans ⟨And.right,fun u => ⟨hd g a,u⟩⟩
  refine ⟨P,?_,?_,?_⟩
  · intro g k p ag ak ap c pg pk
    apply (eq _ ap).mpr
    intro x z xx xz
    obtain ⟨y,yx,xy,yz⟩ := act.split ag ak ap c xx xz
    exact ((eq _ ag).mp pg _ _ xx xy).trans ((eq _ ak).mp pk _ _ yx yz)
  · intro L
    exact ⟨fun l => ⟨l.1,fun g a b => (eq _ a).mpr (l.2 g a b)⟩,
      fun l => ⟨l.1,fun g a b => (eq _ a).mp (l.2 g a b)⟩⟩
  · intro V inv cov g ag approx
    apply (eq _ ag).mpr
    intro x y xx xy
    obtain ⟨L,sl,hx⟩ := cov _ xx
    obtain ⟨k,ak,pk,e⟩ := approx L sl
    exact (eq _ ak).mp pk _ _ xx
      (hx.agree h t act xx (fun _ z => inv.1 _ (sl.2 _ z)) ag ak e xy)

theorem binaryStabilizer (h : Models s) (t : Table s N C H W T)
    (act : Action s W T E X A) (B : M) :
    ∃ P, MultClosed s W T E P ∧ (∀ L, BinarySupport s W T E X A B L ↔ Supports s W T E P L) ∧
      ∀ V, Invariant s W T E V → Covered s W T E X A V → Confined s W T E P V := by
  obtain ⟨D,hd⟩ := autoBound h W T E
  obtain ⟨P,hp⟩ : ∃ P, ∀ g, s.mem g P ↔ s.mem g D ∧ Binary s X A B g := by separate_fo h
  have eq (g) (a : Auto s W T E g) : s.mem g P ↔ Binary s X A B g :=
    (hp g).trans ⟨And.right,fun u => ⟨hd g a,u⟩⟩
  refine ⟨P,?_,?_,?_⟩
  · intro g k p ag ak ap c pg pk
    apply (eq _ ap).mpr
    intro x z u w xx ux xz uw
    obtain ⟨y,yx,xy,yz⟩ := act.split ag ak ap c xx xz
    obtain ⟨v,vx,uv,vw⟩ := act.split ag ak ap c ux uw
    exact ((eq _ ag).mp pg _ _ _ _ xx ux xy uv).trans ((eq _ ak).mp pk _ _ _ _ yx vx yz vw)
  · intro L
    exact ⟨fun l => ⟨l.1,fun g a b => (eq _ a).mpr (l.2 g a b)⟩,
      fun l => ⟨l.1,fun g a b => (eq _ a).mp (l.2 g a b)⟩⟩
  · intro V inv cov g ag approx
    apply (eq _ ag).mpr
    intro x y u v xx ux xy uv
    obtain ⟨L,sl,hx⟩ := cov _ xx
    obtain ⟨F,sf,hu⟩ := cov _ ux
    obtain ⟨J,j⟩ := h.binUnion L F
    obtain ⟨k,ak,pk,e⟩ := approx J (sl.join h sf j)
    exact (eq _ ak).mp pk _ _ _ _ xx ux
      (hx.agree h t act xx (fun _ z => inv.1 _ (sl.2 _ z)) ag ak
        (fun _ _ z => e _ _ ((j _).mpr (.inl z))) xy)
      (hu.agree h t act ux (fun _ z => inv.1 _ (sf.2 _ z)) ag ak
        (fun _ _ z => e _ _ ((j _).mpr (.inr z))) uv)

theorem consequences (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c) (supp : M → Prop)
    (stab : ∃ P, MultClosed s W T E P ∧ (∀ L, supp L ↔ Supports s W T E P L) ∧
      ∀ V, Invariant s W T E V → Covered s W T E X A V → Confined s W T E P V) :
    Consequences s W T E X A supp := by
  obtain ⟨P,mc,eq,conf⟩ := stab
  constructor
  · intro L sl
    obtain ⟨F,lf⟩ := least h hn law irr mc ((eq _).mp sl)
    exact ⟨F,(eq _).mpr lf.1,fun D sd => lf.2 _ ((eq _).mp sd),
      fun V inv cov => least_local h hn law lf inv (conf V inv cov)⟩
  · intro L D sl sd
    obtain ⟨F,e,sf⟩ := intersection h hn law irr mc ((eq _).mp sl) ((eq _).mp sd)
    exact ⟨F,e,(eq _).mpr sf⟩

theorem unary (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c) (act : Action s W T E X A) (Y : M) :
    Consequences s W T E X A (UnarySupport s W T E X A Y) :=
  consequences h hn law irr _ (unaryStabilizer h law.2.1 act Y)

theorem binary (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c) (act : Action s W T E X A) (B : M) :
    Consequences s W T E X A (BinarySupport s W T E X A B) :=
  consequences h hn law irr _ (binaryStabilizer h law.2.1 act B)

end ZF.Hom
