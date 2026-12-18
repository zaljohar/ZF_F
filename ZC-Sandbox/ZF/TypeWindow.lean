import ZF.Window
import ZF.Selectors

/-!
# Internal finite game alphabets and a horizon independent of any graph

Use the same index set d for point and graph slots. At positions with
p,r ≤ d, unused slots in the three diagram tables can be padded by false.
The empty-slot data need not distinguish positions with different p,r:
both sides of each comparison have identical slot counts. A depth-zero
code is a diagram. At each next depth, append two sets of extension
codes. This file concerns the alphabet of possible codes, independently
of which of them actually arise in any particular arena.
-/

namespace ZF.Window
open Stage Codes
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {M : Type} {s : Str M}
variable {A B C D E n k f : M}

theorem subsetFin (h : Models s) (fa : KFinite s A) (sub : Sub s B A) :
    KFinite s B := by
  obtain ⟨P,hp⟩ := h.power A
  obtain ⟨W,hW⟩ : ∃ W, ∀ u, s.mem u W ↔ s.mem u P ∧
      ∀ V, Sub s V u → KFinite s V := by separate_fo h
  have base : s.mem s.zero W := by
    refine (hW _).mpr ⟨(hp _).mpr (fun z hz => (h.empty z hz).elim),?_⟩
    intro V hv
    have e : V = s.zero := h.ext fun z => ⟨hv z,fun hz => (h.empty z hz).elim⟩
    exact e.symm ▸ emptyFin s
  have step : ClosedUnder s A W := by
    intro u x v hu hx hv
    obtain ⟨up,ih⟩ := (hW u).mp hu
    refine (hW v).mpr ⟨(hp _).mpr (sub_add ((hp _).mp up) hx hv),?_⟩
    intro Y hy
    by_cases yx : s.mem x Y
    · obtain ⟨Z,hZ⟩ : ∃ Z, ∀ t, s.mem t Z ↔ s.mem t Y ∧ ¬ t = x := by separate_fo h
      have zu : Sub s Z u := by
        intro t ht
        obtain ⟨ty,ne⟩ := (hZ t).mp ht
        exact ((hv t).mp (hy t ty)).resolve_right ne
      refine addFin (ih Z zu) (x := x) ?_
      intro t
      by_cases e : t = x
      · subst t
        simp [yx]
      · simp [hZ,e]
    · exact ih Y fun t ht => ((hv t).mp (hy t ht)).resolve_right (fun e => yx (e ▸ ht))
  exact ((hW _).mp (fa W base step)).2 B sub

theorem productFin (h : Models s) (fa : KFinite s A) (fb : KFinite s B)
    (hc : ProductSpace s A B C) : KFinite s C := by
  obtain ⟨U,hU⟩ := h.binUnion A B
  obtain ⟨P,hP⟩ := h.power U
  obtain ⟨Q,hQ⟩ := h.power P
  apply subsetFin h (powerFin h (powerFin h (joinFin h fa fb hU) hP) hQ)
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := (hc z).mp hz
  refine (hQ _).mpr fun t ht => (hP _).mpr fun a ha => (hU _).mpr ?_
  rcases (h.kap x y _).mp ht with e|e
  · rcases (e _).mp ha with rfl|rfl <;> exact .inl hx
  · rcases (e _).mp ha with rfl|rfl
    · exact .inl hx
    · exact .inr hy

/-- P(d) × (P(d × d) × P(d × (d × d))). -/
def DiagramSpace (s : Str M) (d D : M) :=
  ∃ sq cube p q r qr, ProductSpace s d d sq ∧ ProductSpace s d sq cube ∧
    Power s d p ∧ Power s sq q ∧ Power s cube r ∧
    ProductSpace s q r qr ∧ ProductSpace s p qr D

/-- D × (P(A) × P(A)), separating extensions by a point (or pass)
from extensions by a relation. -/
def TypeStep (s : Str M) (D A B : M) :=
  ∃ P R, Power s A P ∧ ProductSpace s P P R ∧ ProductSpace s D R B

theorem diagram (h : Models s) {d} (hd : Num s d) :
    ∃ D, DiagramSpace s d D ∧ KFinite s D := by
  obtain ⟨sq,hs⟩ := product h d d
  obtain ⟨cube,hc⟩ := product h d sq
  obtain ⟨p,hp⟩ := h.power d
  obtain ⟨q,hq⟩ := h.power sq
  obtain ⟨r,hr⟩ := h.power cube
  obtain ⟨qr,hqr⟩ := product h q r
  obtain ⟨D,hD⟩ := product h p qr
  have fd := numFin h hd
  have fs := productFin h fd fd hs
  have fc := productFin h fd fs hc
  exact ⟨D,⟨sq,cube,p,q,r,qr,hs,hc,hp,hq,hr,hqr,hD⟩,
    productFin h (powerFin h fd hp)
      (productFin h (powerFin h fs hq) (powerFin h fc hr) hqr) hD⟩

theorem typeStep (h : Models s) (fd : KFinite s D) (fa : KFinite s A) :
    ∃ B, TypeStep s D A B ∧ KFinite s B := by
  obtain ⟨P,hP⟩ := h.power A
  obtain ⟨R,hR⟩ := product h P P
  obtain ⟨B,hB⟩ := product h D R
  have fp := powerFin h fa hP
  exact ⟨B,⟨P,R,hP,hR,hB⟩,productFin h fd (productFin h fp fp hR) hB⟩

/-- One internal finite table, explicitly recording only its own levels. -/
def TypeChain (s : Str M) (D n f : M) :=
  (∀ t, s.mem t f → ∃ i A, Up s n i ∧ t = s.pair i A) ∧
  (∀ i, Up s n i → ∃ A, ∀ B, Graph s f i B ↔ B = A) ∧
  Graph s f s.zero D ∧
  (∀ i j A B, s.mem i n → Succ s i j → Graph s f i A → Graph s f j B →
    TypeStep s D A B) ∧
  ∀ i A, Graph s f i A → KFinite s A

theorem typeStart (h : Models s) (fd : KFinite s D) :
    ∃ f, TypeChain s D s.zero f := by
  obtain ⟨f,hf⟩ := h.pairing (s.pair s.zero D) (s.pair s.zero D)
  have he (t) : s.mem t f ↔ t = s.pair s.zero D := by simp [hf]
  refine ⟨f,fun t ht => ⟨s.zero,D,.inl rfl,(he _).mp ht⟩,?_,
    (he _).mpr rfl,fun i _ _ _ hi => (h.empty i hi).elim,?_⟩
  · intro i hi
    have e : i = s.zero := Or.resolve_right hi (h.empty _)
    subst i
    exact ⟨D,fun y => (he _).trans ((h.pair_inj).trans (and_iff_right rfl))⟩
  · intro i A ha
    obtain ⟨_,rfl⟩ := h.pair_inj.mp ((he _).mp ha)
    exact fd

theorem typeExtend (h : Models s) (fd : KFinite s D) (hn : Num s n)
    (hk : Succ s n k) (hf : TypeChain s D n f) :
    ∃ g, TypeChain s D k g := by
  obtain ⟨A,ha⟩ := hf.2.1 n (.inl rfl)
  have hnA := (ha A).mpr rfl
  obtain ⟨B,hb,fb⟩ := typeStep h fd (hf.2.2.2.2 _ _ hnA)
  obtain ⟨g,hg⟩ := h.adjoin f (s.pair k B)
  have old (i) (hi : Up s n i) (z) : Graph s g i z ↔ Graph s f i z := by
    have ne : i ≠ k := by
      intro e
      subst i
      exact h.mem_irrefl k (promote hk hi)
    exact (hg _).trans (or_iff_left (fun e => ne (h.pair_inj.mp e).1))
  have top (z) : Graph s g k z ↔ z = B := by
    have miss : ¬ Graph s f k z := by
      intro hz
      obtain ⟨i,y,hi,eq⟩ := hf.1 _ hz
      obtain ⟨rfl,_⟩ := h.pair_inj.mp eq
      exact h.mem_irrefl k (promote hk hi)
    exact (hg _).trans ((or_iff_right miss).trans (h.pair_inj.trans (and_iff_right rfl)))
  refine ⟨g,?_,?_,(hg _).mpr (.inl hf.2.2.1),?_,?_⟩
  · intro t ht
    rcases (hg t).mp ht with hf'|e
    · obtain ⟨i,z,hi,rfl⟩ := hf.1 _ hf'
      exact ⟨i,z,.inr (promote hk hi),rfl⟩
    · exact ⟨k,B,.inl rfl,e⟩
  · intro i hi
    rcases hi with rfl|hi
    · exact ⟨B,top⟩
    · have im : Up s n i := ((hk i).mp hi).symm
      obtain ⟨z,hz⟩ := hf.2.1 i im
      exact ⟨z,fun u => (old i im u).trans (hz u)⟩
  · intro i j u v hi hj hu hv
    rcases (hk i).mp hi with hi|rfl
    · have hj' := (numGood h hn).2.2 i j hi hj
      exact hf.2.2.2.1 i j u v hi hj ((old i (.inr hi) _).mp hu) ((old j hj' _).mp hv)
    · obtain rfl := succEq h hj hk
      obtain rfl := (top v).mp hv
      obtain rfl := (ha u).mp ((old _ (.inl rfl) _).mp hu)
      exact hb
  · intro i X hX
    rcases (hg _).mp hX with hx|eq
    · exact hf.2.2.2.2 _ _ hx
    · obtain ⟨_,rfl⟩ := h.pair_inj.mp eq
      exact fb

theorem typeChain (h : Models s) (fd : KFinite s D) (hn : Num s n) :
    ∃ f, TypeChain s D n f := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ i, s.mem i A ↔ s.mem i N ∧
      ∃ f, TypeChain s D i f := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hN _).mpr (numZero s),typeStart h fd⟩,?_⟩
    intro i hi
    obtain ⟨hiN,f,hf⟩ := (hA _).mp hi
    obtain ⟨k,hk⟩ := h.adjoin i i
    have ni := (hN _).mp hiN
    exact ⟨k,(hA _).mpr ⟨(hN _).mpr (succNum h ni hk),typeExtend h fd ni hk hf⟩,hk⟩
  exact ((hA n).mp (hn A ind)).2

def HasTypeWindow (s : Str M) :=
  ∀ d, Num s d → ∃ D f C n, DiagramSpace s d D ∧ TypeChain s D d f ∧
    Graph s f d C ∧ KFinite s C ∧ Num s n ∧ ∀ g, Covers s n C g → Overlap s n C g

theorem typeWindow (h : Models s) : HasTypeWindow s := by
  intro d hd
  obtain ⟨D,hD,fd⟩ := diagram h hd
  obtain ⟨f,hf⟩ := typeChain h fd hd
  obtain ⟨C,hc⟩ := hf.2.1 d (.inl rfl)
  have gc := (hc C).mpr rfl
  have fc := hf.2.2.2.2 _ _ gc
  obtain ⟨n,hn,w⟩ := adjacent h C fc
  exact ⟨D,f,C,n,hD,hf,gc,fc,hn,w⟩

def typeWindowSentence : Sentence HasTypeWindow := by reify_fo
theorem typeWindow_closed : typeWindowSentence.form.Closed := by check_fo_closed

def TypeWindow := purify typeWindowSentence.form
theorem typeWindow_pure : PureForm TypeWindow ∧ TypeWindow.Closed :=
  ⟨purify_pure _,purify_closed typeWindow_closed⟩

theorem pure_type_window : Proves PureZC TypeWindow := by
  apply (pure_iff typeWindowSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (typeWindowSentence.correct s v).mpr (typeWindow h)

end ZF.Window
