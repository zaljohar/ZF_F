import ZF.SkolemRun
import ZF.MatchBase

namespace ZF.Skolem
open Stage Codes Window Inc
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
variable {M : Type} (s : Str M)

/-- A finite set of witnesses, enough for the predicate in all larger sets. -/
def Small (U : M) (P : M → Prop) :=
  ∃ V, FinIn s U V ∧ ∀ Y, Sub s V Y → P Y

def Req (D Y : M) (P : M → Prop) :=
  (∃ a, s.mem a D ∧ P a) → ∃ a, s.mem a D ∧ s.mem a Y ∧ P a

def Three (D Y : M) (P : M → M → M → Prop) :=
  (∃ a b c, s.mem a D ∧ s.mem b D ∧ s.mem c D ∧ P a b c) →
    ∃ a b c, s.mem a D ∧ s.mem b D ∧ s.mem c D ∧ s.mem a Y ∧ s.mem b Y ∧ s.mem c Y ∧ P a b c

variable {s} {U D W X x : M} {P Q : M → Prop}

theorem smallAnd (h : Models s) (p : Small s U P) (q : Small s U Q) :
    Small s U (fun Y => P Y ∧ Q Y) := by
  obtain ⟨A,a,u⟩ := p
  obtain ⟨B,b,v⟩ := q
  obtain ⟨C,w⟩ := h.binUnion A B
  refine ⟨C,⟨joinFin h a.1 b.1 w,?_⟩,fun Y hy =>
    ⟨u Y (fun _ z => hy _ ((w _).mpr (.inl z))),v Y (fun _ z => hy _ ((w _).mpr (.inr z)))⟩⟩
  intro t ht
  exact ((w _).mp ht).elim (a.2 _) (b.2 _)

theorem smallMem (h : Models s) (u : s.mem x U) : Small s U (fun Y => s.mem x Y) := by
  obtain ⟨A,a⟩ := h.adjoin s.zero x
  exact ⟨A,⟨addFin (emptyFin _) a,sub_add (emptySub h _) u a⟩,
    fun _ b => b _ ((a _).mpr (.inr rfl))⟩

theorem smallReq (h : Models s) (du : Sub s D U) (P : M → Prop) :
    Small s U (fun Y => Req s D Y P) := by
  by_cases q : ∃ a, s.mem a D ∧ P a
  · obtain ⟨a,ha,p⟩ := q
    obtain ⟨A,f,b⟩ := smallMem h (du _ ha)
    exact ⟨A,f,fun _ t _ => ⟨a,ha,b _ t,p⟩⟩
  exact ⟨s.zero,⟨emptyFin _,emptySub h _⟩,fun _ _ t => (q t).elim⟩

theorem smallThree (h : Models s) (du : Sub s D U) (P : M → M → M → Prop) :
    Small s U (fun Y => Three s D Y P) := by
  by_cases q : ∃ a b c, s.mem a D ∧ s.mem b D ∧ s.mem c D ∧ P a b c
  · obtain ⟨a,b,c,ha,hb,hc,p⟩ := q
    obtain ⟨A,f,w⟩ := smallAnd h (smallMem h (du _ ha))
      (smallAnd h (smallMem h (du _ hb)) (smallMem h (du _ hc)))
    exact ⟨A,f,fun _ t _ => ⟨a,b,c,ha,hb,hc,(w _ t).1,(w _ t).2.1,(w _ t).2.2,p⟩⟩
  exact ⟨s.zero,⟨emptyFin _,emptySub h _⟩,fun _ _ t => (q t).elim⟩

theorem smallAll (h : Models s) (f : KFinite s X) (B : M → M → Prop)
    (a : ∀ x, s.mem x X → Small s U (B x))
    (sep : ∀ L, ∃ Z, ∀ t, s.mem t Z ↔ s.mem t L ∧
      Small s U (fun Y => ∀ x, s.mem x t → B x Y)) :
    Small s U (fun Y => ∀ x, s.mem x X → B x Y) := by
  obtain ⟨L,hl⟩ := h.power X
  obtain ⟨Z,hz⟩ := sep L
  have z : s.mem s.zero Z := (hz _).mpr ⟨(hl _).mpr (emptySub h _),s.zero,
    ⟨emptyFin _,emptySub h _⟩,fun _ _ x e => (h.empty x e).elim⟩
  have step : ClosedUnder s X Z := by
    intro u x v hu hx add
    obtain ⟨b,p⟩ := (hz _).mp hu
    obtain ⟨A,m,w⟩ := smallAnd h p (a _ hx)
    refine (hz _).mpr ⟨(hl _).mpr (sub_add ((hl _).mp b) hx add),A,m,?_⟩
    intro Y t y e
    rcases (add _).mp e with q|rfl
    · exact (w _ t).1 _ q
    · exact (w _ t).2
  exact ((hz _).mp (f Z z step)).2

/-- Instance of the witness requests for incidence frames. -/
def FrameReq (s : Str M) (D E S P x y z Y : M) :=
  Req s D Y (fun a => Graph s E a S) ∧
  Req s D Y (fun a => ¬(Graph s E a x ↔ Graph s E a y)) ∧
  Req s D Y (fun a => ¬(Graph s E a z ↔ a = x ∨ a = y)) ∧
  Req s D Y (fun a => Graph s E a z ∧ Pair s D E x y a) ∧
  Req s D Y (fun a => Graph s E a x ∧ Graph s E a y) ∧
  Req s D Y (fun a => Graph s E a P ∧ Edge s D E z a a ∧ Pair s D E x y a) ∧
  Req s D Y (fun a => Graph s E a P ∧ Edge s D E y a a ∧ Graph s E x a) ∧
  Three s D Y (fun a b c => Graph s E a S ∧ Graph s E b S ∧ Graph s E c S ∧
    Pair s D E a c z ∧ ReadPair s D E P x a b ∧ ReadPair s D E P y b c) ∧
  Three s D Y (fun a b _ => Graph s E a S ∧ Graph s E b S ∧ Pair s D E a b y ∧ Edge s D E x a b) ∧
  Req s D Y (fun a => Graph s E a P ∧ ∀ t, On s D E S t →
    (Graph s E t a ↔ ¬Graph s E t x ∨ ¬Graph s E t y)) ∧
  Req s D Y (fun a => Graph s E a P ∧ ∀ t, On s D E S t → (Graph s E t a ↔ t = x)) ∧
  Req s D Y (fun a => Graph s E a P ∧ ∀ t, On s D E S t → (Graph s E t a ↔ Edge s D E x t t)) ∧
  Req s D Y (fun a => Graph s E a P ∧ ∀ t, On s D E S t →
    (Graph s E t a ↔ ∃ u, On s D E P u ∧ Edge s D E x u u ∧ Graph s E t u)) ∧
  Req s D Y (fun a => ∀ t, On s D E S t → (Edge s D E a t t ↔ Graph s E t x)) ∧
  Req s D Y (fun a => ∀ t, On s D E P t → (Edge s D E a t t ↔ ComposeTest s D E S P x y t)) ∧
  Req s D Y (fun a => ∀ t, On s D E P t → (Edge s D E a t t ↔ RelationTest s D E S x t)) ∧
  Req s D Y (fun a => ∀ u v, On s D E P u → On s D E P v →
    (Edge s D E a u v ↔ Overlap s D E u v))

def BoardReq (s : Str M) (D E S P W x y Y : M) :=
  Req s W Y (fun a => ∃ k l b c, x = s.pair l b ∧ a = s.pair k c ∧ Succ s k l ∧
    Play.Sub s b c ∧ Play.Answers s D E S P c y) ∧
  Req s D Y (fun a => ∃ k b, x = s.pair k b ∧ Play.Pt s b y a) ∧
  Req s D Y (fun a => ∃ k b, x = s.pair k b ∧ Play.Pt s b a y) ∧
  Req s D Y (fun a => ∃ k b, x = s.pair k b ∧ Play.Rel s b y a) ∧
  Req s D Y (fun a => ∃ k b, x = s.pair k b ∧ Play.Rel s b a y) ∧
  Req s W Y (fun a => Play.Sub s x a ∧ Play.Answers s D E S P a y) ∧
  Req s D Y (fun a => Play.Pt s x y a) ∧
  Req s D Y (fun a => Play.Pt s x a y) ∧
  Req s D Y (fun a => Play.Rel s x y a) ∧
  Req s D Y (fun a => Play.Rel s x a y)

def Ask (s : Str M) (D E S P W x y z Y : M) :=
  FrameReq s D E S P x y z Y ∧ BoardReq s D E S P W x y Y

theorem smallAsk (h : Models s) (du : Sub s D U) (wu : Sub s W U) (E S P x y z : M) :
    Small s U (Ask s D E S P W x y z) := by
  unfold Ask FrameReq BoardReq
  repeat' first | apply smallAnd h | exact smallReq h du _ | exact smallReq h wu _ | exact smallThree h du _

def Batch (s : Str M) (D E S P W T X Y : M) :=
  (s.mem T Y ∧ s.mem S Y ∧ s.mem P Y) ∧
  ∀ x, s.mem x X → ∀ y, s.mem y X → ∀ z, s.mem z X → Ask s D E S P W x y z Y

def Dense (s : Str M) (D E S P W A : M) :=
  ∀ x y z, s.mem x A → s.mem y A → s.mem z A → Ask s D E S P W x y z A

variable {N E S T A : M}

theorem smallBatch (h : Models s) (du : Sub s D U) (wu : Sub s W U) {P : M}
    (su : s.mem S U) (pu : s.mem P U) (tu : s.mem T U) (f : KFinite s X) (E : M) :
    Small s U (Batch s D E S P W T X) := by
  unfold Batch
  apply smallAnd h (smallAnd h (smallMem h tu) (smallAnd h (smallMem h su) (smallMem h pu)))
  apply smallAll h f (fun x Y => ∀ y, s.mem y X → ∀ z, s.mem z X → Ask s D E S P W x y z Y)
  · intro x _
    apply smallAll h f (fun y Y => ∀ z, s.mem z X → Ask s D E S P W x y z Y)
    · intro y _
      apply smallAll h f (fun z => Ask s D E S P W x y z)
      · exact fun z _ => smallAsk h du wu E S P x y z
      · intro L; separate_fo h
    · intro L; separate_fo h
  · intro L; separate_fo h

theorem cover (h : Models s) (hn : Omega s N) (D E S P : M) (tw : s.mem T W) :
    ∃ A g, Emb s N A g ∧ s.mem T A ∧ s.mem S A ∧ s.mem P A ∧ Dense s D E S P W A := by
  obtain ⟨I,j⟩ := h.binUnion D W
  obtain ⟨J,a⟩ := h.adjoin I S
  obtain ⟨U,b⟩ := h.adjoin J P
  have iu : Sub s I U := fun x t => (b _).mpr (.inl ((a _).mpr (.inl t)))
  have du : Sub s D U := fun x t => iu _ ((j _).mpr (.inl t))
  have wu : Sub s W U := fun x t => iu _ ((j _).mpr (.inr t))
  have su := (b _).mpr (.inl ((a _).mpr (.inr rfl)))
  have pu := (b _).mpr (.inr rfl)
  obtain ⟨B,hB⟩ := h.power U
  obtain ⟨C,hC⟩ := product h B B
  obtain ⟨R,hR⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t C ∧ ∃ X Y, t = s.pair X Y ∧
      ∀ Z, Sub s Y Z → Batch s D E S P W T X Z := by separate_fo h
  have total : TotalStep s U R := by
    intro X fx
    obtain ⟨V,fv,k⟩ := smallBatch h du wu su pu (wu _ tw) fx.1 E
    obtain ⟨Y,q⟩ := h.binUnion X V
    have yu : Sub s Y U := fun _ t => ((q _).mp t).elim (fx.2 _) (fv.2 _)
    exact ⟨Y,⟨joinFin h fx.1 fv.1 q,yu⟩,fun _ t => (q _).mpr (.inl t),
      (hR _).mpr ⟨(hC _).mpr ⟨X,Y,(hB _).mpr fx.2,(hB _).mpr yu,rfl⟩,X,Y,rfl,
        fun Z z => k Z (fun _ t => z _ ((q _).mpr (.inr t)))⟩⟩
  obtain ⟨A,g,_,emb,r⟩ := closure h _ _ _ hn total
  have cof (L) (fl : FinIn s A L) : ∃ X, Sub s L X ∧ Batch s D E S P W T X A := by
    obtain ⟨X,Y,_,_,lx,_,ya,xy⟩ := r _ fl
    obtain ⟨_,m,n,e,w⟩ := (hR _).mp xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨_,lx,w _ ya⟩
  obtain ⟨_,_,⟨ta,sa,pa⟩,_⟩ := cof s.zero ⟨emptyFin _,emptySub h _⟩
  refine ⟨A,g,emb,ta,sa,pa,?_⟩
  intro x y z hx hy hz
  obtain ⟨L,f,p⟩ := smallAnd h (smallMem h hx) (smallAnd h (smallMem h hy) (smallMem h hz))
  obtain ⟨X,lx,_,k⟩ := cof L f
  obtain ⟨u,v,w⟩ := p _ lx
  exact k _ u _ v _ w

end ZF.Skolem
