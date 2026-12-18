import ZF.ProdDef

/-! Families of definable choices can be selected from any fixed box. -/
namespace ZF.Prod
open Stage Codes Ultra
variable {M : Type} {s : Str M} {N C U T D E S P V : M}
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

theorem box (h : Models s) (A : M) :
    ∃ B, ∀ i j, Graph s A i j → s.mem i B ∧ s.mem j B := by
  obtain ⟨C,hC⟩ := h.union A
  obtain ⟨B,hB⟩ := h.union C
  refine ⟨B,?_⟩
  intro i j hij
  obtain ⟨d,hd⟩ := h.pairing i j
  have m := (hC d).mpr ⟨_,hij,(h.kap i j d).mpr (.inr hd)⟩
  exact ⟨(hB i).mpr ⟨_,m,(hd i).mpr (.inl rfl)⟩,(hB j).mpr ⟨_,m,(hd j).mpr (.inr rfl)⟩⟩

def Map (s : Str M) (N C f : M) :=
  (∀ z, s.mem z f → InProduct s N C z) ∧
  ∀ i, s.mem i N → ∃ x, s.mem x C ∧ ∀ y, Graph s f i y ↔ y = x

theorem Map.spec {f i} (m : Map s N C f) (hi : s.mem i N) :
    s.mem (rd s f i) C ∧ ∀ x, Graph s f i x ↔ x = rd s f i := by
  obtain ⟨x,hx,e⟩ := m.2 _ hi
  rw [read_eq e]; exact ⟨hx,e⟩

theorem choose {p : M → M → Prop} (h : Models s) (d : Def s p)
    (t : ∀ i, s.mem i N → ∃ x, s.mem x C ∧ p i x) :
    ∃ f, Map s N C f ∧ ∀ i, s.mem i N → p i (rd s f i) := by
  obtain ⟨R,e⟩ := d.relation h N C
  obtain ⟨f,sub,entry⟩ := select (I:=N) (C:=C) (R:=R) h (by
    intro i hi
    obtain ⟨x,hx,r⟩ := t i hi
    exact ⟨x,hx,(e i x).mpr ⟨hi,hx,r⟩⟩)
  refine ⟨f,⟨fun _ m => (sub _ m).1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,hx,_,r⟩ := entry _ hi
    exact ⟨x,hx,r⟩
  · intro i hi
    obtain ⟨x,_,gx,r⟩ := entry _ hi
    rw [read_eq r]
    exact ((e _ _).mp gx).2.2

def Rows (s : Str M) (N D E S P V : M) :=
  ∀ i, s.mem i N → s.mem (rd s S i) (rd s D i) ∧ s.mem (rd s P i) (rd s D i) ∧
    Inc.Weak s (rd s D i) (rd s E i) (rd s S i) (rd s P i) ∧
    Play.Finite s (rd s D i) (rd s E i) (rd s S i) (rd s P i) i (rd s V i)

def Fields (s : Str M) (N T D E S P V : M) :=
  ∀ i, s.mem i N → At s T i (rd s D i) (rd s E i) (rd s S i) (rd s P i) (rd s V i)

theorem family_rows (h : Models s) (t : Family s N T) :
    ∃ D E S P V X Y, Rows s N D E S P V ∧
      (∀ i, s.mem i N → Sub s (rd s D i) X) ∧ (∀ i, s.mem i N → Sub s (rd s V i) Y) := by
  obtain ⟨A,ha⟩ := box h T
  obtain ⟨B,hb⟩ := box h A
  obtain ⟨C,hc⟩ := box h B
  obtain ⟨F,hf⟩ := box h C
  obtain ⟨X,hx⟩ := h.union C
  have bounds {i d e a b v} (m : At s T i d e a b v) :
      s.mem d C ∧ s.mem e C ∧ s.mem a F ∧ s.mem b F ∧ s.mem v C := by
    obtain ⟨de,av⟩ := hb _ _ (ha _ _ m).2
    obtain ⟨ab,v⟩ := hc _ _ av
    exact ⟨(hc _ _ de).1,(hc _ _ de).2,(hf _ _ ab).1,(hf _ _ ab).2,v⟩
  obtain ⟨D,_,hd⟩ := choose (N:=N) (C:=C) (p:=fun i d => ∃ e a b v, At s T i d e a b v)
    h (by product_def) (by
      intro i hi; obtain ⟨d,e,a,b,v,m,_⟩ := t _ hi
      exact ⟨d,(bounds m).1,e,a,b,v,m⟩)
  obtain ⟨E,_,he⟩ := choose (N:=N) (C:=C)
    (p:=fun i e => ∃ a b v, At s T i (rd s D i) e a b v)
    h (by product_def) (by
      intro i hi; obtain ⟨e,a,b,v,m⟩ := hd _ hi
      exact ⟨e,(bounds m).2.1,a,b,v,m⟩)
  obtain ⟨S,_,hs⟩ := choose (N:=N) (C:=F)
    (p:=fun i a => ∃ b v, At s T i (rd s D i) (rd s E i) a b v)
    h (by product_def) (by
      intro i hi; obtain ⟨a,b,v,m⟩ := he _ hi
      exact ⟨a,(bounds m).2.2.1,b,v,m⟩)
  obtain ⟨P,_,hp⟩ := choose (N:=N) (C:=F)
    (p:=fun i b => ∃ v, At s T i (rd s D i) (rd s E i) (rd s S i) b v)
    h (by product_def) (by
      intro i hi; obtain ⟨b,v,m⟩ := hs _ hi
      exact ⟨b,(bounds m).2.2.2.1,v,m⟩)
  obtain ⟨V,_,hv⟩ := choose (N:=N) (C:=C)
    (p:=fun i v => At s T i (rd s D i) (rd s E i) (rd s S i) (rd s P i) v)
    h (by product_def) (by
      intro i hi; obtain ⟨v,m⟩ := hp _ hi
      exact ⟨v,(bounds m).2.2.2.2,m⟩)
  refine ⟨D,E,S,P,V,X,X,?_,?_,?_⟩
  · intro i hi
    obtain ⟨d,e,a,b,v,_,sd,pd,w,g,o⟩ := t _ hi
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := o _ _ _ _ _ (hv _ hi)
    exact ⟨sd,pd,w,g⟩
  · exact fun i hi z hz => (hx z).mpr ⟨_,(bounds (hv _ hi)).1,hz⟩
  · exact fun i hi z hz => (hx z).mpr ⟨_,(bounds (hv _ hi)).2.2.2.2,hz⟩

end ZF.Prod
