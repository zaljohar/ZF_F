import ZF.RecordMove

/-! A finite partial word is read by testing it at each of its occupied
positions. Selection is over its internal domain, with finite range. -/
namespace ZF.Record.Probe
open Stage Window Codes Hom Ray
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000
variable {M : Type} (s : Str M)

def Hits (E d e : M) :=
  (∀ i x, Graph s e i x → ∃ y, Graph s d i y ∧ Graph s E y x) ∧
  (∀ i y, Graph s d i y → ∃ x, Graph s e i x ∧ Graph s E y x)

def Detect (E L x y : M) := ∀ z, s.mem z L → (Graph s E y z ↔ x = z)

def Probes (U V E : M) :=
  ∀ L, Small s U L → ∀ x, s.mem x L → ∃ y, s.mem y V ∧ Detect s E L x y

variable {s} {N C K H W T E U V I J X A Y B Z R b g k : M}
variable {i x y z a m e d D L F L' D' t p q r u v w : M}

theorem probes (h : Models s) (law : LocalLaws s N C K H W T E) (sub : Sub s U W)
    (iso : ∀ x i a m F, s.mem x U → Node s T x i a m F → ∃ c, s.mem c C ∧
      Graph s K c a ∧ ∀ y l p Y, Node s T y l c p Y → s.mem y V) : Probes s U V E := by
  intro L sl x xl
  have lw : Sub s L W := fun _ j => sub _ (sl.2 _ j)
  obtain ⟨i,a,m,F,nx⟩ := (law.2.1.2.1 _).mp (lw _ xl)
  obtain ⟨c,hc,ca,cv⟩ := iso _ _ _ _ _ (sl.2 _ xl) nx
  obtain ⟨P,hp⟩ : ∃ P, ∀ z, s.mem z P ↔ s.mem z L ∧ x = z := by separate_fo h
  obtain ⟨y,l,p,Y,_,_,ny,_,test⟩ := law.2.2.2.2.2.2.2 c L P hc sl.1 lw
    (fun _ hz => ((hp _).mp hz).1)
  refine ⟨y,cv _ _ _ _ ny,?_⟩
  intro z hz
  obtain ⟨j,d,b',Q,nz⟩ := (law.2.1.2.1 _).mp (lw _ hz)
  refine (test _ _ _ _ _ hz nz).trans ⟨fun g => ((hp _).mp g.2).2,?_⟩
  rintro rfl
  obtain rfl := (law.2.1.unique nx nz).2.1
  exact ⟨ca,(hp _).mpr ⟨hz,rfl⟩⟩

theorem detectWord (h : Models s) (probe : Probes s U V E) (l : Small s U L)
    (f : KFinite s D) (we : Word s D L e) :
    ∃ d F, Small s V F ∧ Word s D F d ∧ Hits s E d e ∧
      ∀ w D', Word s D' L w → Hits s E d w → e = w := by
  obtain ⟨P,hp⟩ : ∃ P, ∀ i, s.mem i P ↔ s.mem i D ∧ ∃ x, Graph s e i x := by separate_fo h
  obtain ⟨B,hB⟩ := product h P V
  obtain ⟨R,wR⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z B ∧
      ∃ i x y, z = s.pair i y ∧ Graph s e i x ∧ Detect s E L x y := by separate_fo h
  have tot : Total s P V R := by
    intro i hi
    obtain ⟨x,ix⟩ := ((hp _).mp hi).2
    obtain ⟨y,hy,t⟩ := probe _ l _ (we.ends h ix).2
    exact ⟨y,hy,(wR _).mpr ⟨(hB _).mpr ⟨_,_,hi,hy,rfl⟩,i,x,y,rfl,ix,t⟩⟩
  obtain ⟨d,sel⟩ := select h tot
  have wd : Word s P V d := by
    refine ⟨fun _ m => (sel.1 _ m).1,?_⟩
    intro i x y ix iy
    obtain ⟨a,b,ha,_,eq⟩ := (sel.1 _ ix).1
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨v,_,_,t⟩ := sel.2 _ ha
    exact ((t _).mp ix).trans ((t _).mp iy).symm
  have pd : Sub s P D := fun _ m => ((hp _).mp m).1
  obtain ⟨G,fg,rg⟩ := finiteRange h (subsetFin h f pd) wd.2
  obtain ⟨F,hF⟩ : ∃ F, ∀ x, s.mem x F ↔ s.mem x G ∧ s.mem x V := by separate_fo h
  refine ⟨d,F,⟨subsetFin h fg (fun _ m => ((hF _).mp m).1),fun _ m => ((hF _).mp m).2⟩,
    ⟨?_,wd.2⟩,?_⟩
  · intro z hz
    obtain ⟨i,y,hi,hy,rfl⟩ := wd.1 _ hz
    exact ⟨_,_,pd _ hi,(hF _).mpr ⟨rg _ _ hi hz,hy⟩,rfl⟩

  have first {i x} (ix : Graph s e i x) : ∃ y, Graph s d i y := by
    obtain ⟨y,_,_,j⟩ := sel.2 i ((hp _).mpr ⟨(we.ends h ix).1,x,ix⟩)
    exact ⟨y,(j _).mpr rfl⟩
  have second {i y} (iy : Graph s d i y) : ∃ x, Graph s e i x ∧ Detect s E L x y := by
    obtain ⟨j,x,z,eq,jx,v⟩ := ((wR _).mp (sel.1 _ iy).2).2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨x,jx,v⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i x ix
    obtain ⟨y,iy⟩ := first ix
    obtain ⟨z,iz,t⟩ := second iy
    exact ⟨y,iy,(t x (we.ends h ix).2).mpr (we.2 _ _ _ iz ix)⟩
  · intro i y iy
    obtain ⟨x,ix,t⟩ := second iy
    exact ⟨x,ix,(t x (we.ends h ix).2).mpr rfl⟩
  · intro w D' ww test
    apply h.ext
    intro z
    constructor
    · intro hz
      obtain ⟨i,x,_,_,rfl⟩ := we.1 _ hz
      obtain ⟨y,iy⟩ := first hz
      obtain ⟨a,ia,t⟩ := second iy
      obtain ⟨b,ib,g⟩ := test.2 _ _ iy
      have eq := (we.2 _ _ _ hz ia).trans ((t _ (ww.ends h ib).2).mp g)
      subst b
      exact ib
    · intro hz
      obtain ⟨i,x,_,xl,rfl⟩ := ww.1 _ hz
      obtain ⟨y,iy,g⟩ := test.1 _ _ hz
      obtain ⟨a,ia,t⟩ := second iy
      obtain rfl := (t _ xl).mp g
      exact ia

end ZF.Record.Probe
