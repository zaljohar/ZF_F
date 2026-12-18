import ZF.FinitePower

/-!
# Truncated palette on countably many rays

With internal cap n, ray i has a distinct tip for each element of the ith
power iterate when i < n. All rays have all positive heights. A colour's
location is its ray and height. Compatibility is a set of ordered pairs of
colours in the same ray with consecutive heights, in either orientation.
-/

namespace ZF.Stage
variable {M : Type} (s : Str M)

def tip (i t : M) := s.pair s.zero (s.pair i t)
def high (i k : M) := s.pair (s.pair s.zero s.zero) (s.pair i k)

/-- The argument k of high is one below the height. -/
def Located (N n f c i j : M) :=
  s.mem i N ∧ s.mem j N ∧
   ((j = s.zero ∧ s.mem i n ∧
      ∃ X t, Graph s f i X ∧ s.mem t X ∧ c = tip s i t) ∨
    ∃ k, s.mem k N ∧ Succ s k j ∧ c = high s i k)

def Palette (N n f C : M) :=
  ∀ c, s.mem c C ↔ ∃ i j, Located s N n f c i j

def Compatible (N n f c d : M) :=
  ∃ i j k, Located s N n f c i j ∧ Located s N n f d i k ∧
    (Succ s j k ∨ Succ s k j)

def ColourGraph (N n f R : M) :=
  ∀ t, s.mem t R ↔ ∃ c d, t = s.pair c d ∧ Compatible s N n f c d

def FinitePalette :=
  ∃ N, Omega s N ∧ ∀ n, s.mem n N → ∃ f C R,
    PowerChain s N n f ∧ Palette s N n f C ∧ ColourGraph s N n f R ∧
    (∀ c, s.mem c C → ¬ Graph s R c c) ∧
    (∀ c d, Graph s R c d → Graph s R d c) ∧
    (∀ c i j, Located s N n f c i j → ∃ d k,
      Located s N n f d i k ∧ Succ s j k ∧ Graph s R c d)

variable {s} {N n f C R c d i j : M}

theorem rangeBox (h : Models s) (f : M) : ∃ Y, ∀ i y, Graph s f i y → s.mem y Y := by
  obtain ⟨U,hU⟩ := h.union f
  obtain ⟨V,hV⟩ := h.union U
  refine ⟨V,fun i y hy => ?_⟩
  obtain ⟨p,hp⟩ := h.pairing i y
  have hmem := (h.kap i y p).mpr (.inr hp)
  exact (hV y).mpr ⟨p,(hU p).mpr ⟨s.pair i y,hy,hmem⟩,(hp y).mpr (.inr rfl)⟩

theorem palette (h : Models s) (N n f : M) : ∃ C, Palette s N n f C := by
  obtain ⟨V,hV⟩ := rangeBox h f
  obtain ⟨U,hU⟩ := h.union V
  obtain ⟨X,hX⟩ := h.binUnion N U
  obtain ⟨P,hP⟩ := pairBox h N X
  obtain ⟨T,hT⟩ := h.pairing s.zero (s.pair s.zero s.zero)
  obtain ⟨Y,hY⟩ := pairBox h T P
  obtain ⟨C,hC⟩ : ∃ C, ∀ z, s.mem z C ↔ s.mem z Y ∧
      ∃ i j, Located s N n f z i j := by separate_fo h
  refine ⟨C,fun z => (hC z).trans ⟨And.right,fun hz => ⟨?_,hz⟩⟩⟩
  obtain ⟨i,j,hi,_,hc⟩ := hz
  rcases hc with ⟨_,_,L,t,hl,ht,rfl⟩ | ⟨k,hk,_,rfl⟩
  · have hu := (hU _).mpr ⟨L,hV _ _ hl,ht⟩
    exact hY _ _ ((hT _).mpr (.inl rfl)) (hP _ _ hi ((hX _).mpr (.inr hu)))
  · exact hY _ _ ((hT _).mpr (.inr rfl)) (hP _ _ hi ((hX _).mpr (.inl hk)))

theorem colourGraph (h : Models s) (pc : Palette s N n f C) :
    ∃ R, ColourGraph s N n f R := by
  obtain ⟨Y,hY⟩ := pairBox h C C
  obtain ⟨R,hR⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t Y ∧
      ∃ c d, t = s.pair c d ∧ Compatible s N n f c d := by separate_fo h
  refine ⟨R,fun t => (hR _).trans ⟨And.right,fun ht => ⟨?_,ht⟩⟩⟩
  obtain ⟨c,d,rfl,i,j,k,hc,hd,_⟩ := ht
  exact hY c d ((pc _).mpr ⟨_,_,hc⟩) ((pc _).mpr ⟨_,_,hd⟩)

theorem ColourGraph.edge (h : Models s) (hr : ColourGraph s N n f R) :
    Graph s R c d ↔ Compatible s N n f c d := by
  refine (hr _).trans ⟨?_,fun hc => ⟨_,_,rfl,hc⟩⟩
  rintro ⟨u,v,e,hc⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact hc

theorem Located.unique (h : Models s) (hc : Located s N n f c i j)
    {u v} (hd : Located s N n f c u v) : i = u ∧ j = v := by
  rcases hc.2.2 with ⟨rfl,_,_,_,_,_,rfl⟩ | ⟨k,_,hk,rfl⟩ <;>
    rcases hd.2.2 with ⟨rfl,_,_,_,_,_,e⟩ | ⟨t,_,ht,e⟩
  · exact ⟨(h.pair_inj.mp (h.pair_inj.mp e).2).1,rfl⟩
  · exact (h.pair_ne_zero _ _ (h.pair_inj.mp e).1.symm).elim
  · exact (h.pair_ne_zero _ _ (h.pair_inj.mp e).1).elim
  · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp e).2
    exact ⟨rfl,succEq h hk ht⟩

theorem finitePalette (h : Models s) : FinitePalette s := by
  obtain ⟨N,hN⟩ := numbers h
  refine ⟨N,hN,?_⟩
  intro n hn
  obtain ⟨f,hf⟩ := powerChain_exists h N ((hN n).mp hn)
  obtain ⟨C,hC⟩ := palette h N n f
  obtain ⟨R,hR⟩ := colourGraph h hC
  refine ⟨f,C,R,hf,hC,hR,?_,?_,?_⟩
  · intro c _ he
    obtain ⟨i,j,k,hc,hd,hk⟩ := (hR.edge h).mp he
    obtain rfl := (hc.unique h hd).2
    exact h.mem_irrefl j (succMem (hk.elim id id))
  · intro c d he
    obtain ⟨i,j,k,hc,hd,hk⟩ := (hR.edge h).mp he
    exact (hR.edge h).mpr ⟨i,k,j,hd,hc,hk.symm⟩
  · intro c i j hc
    obtain ⟨k,hk⟩ := h.adjoin j j
    have nk := (hN _).mpr (succNum h ((hN _).mp hc.2.1) hk)
    have hd : Located s N n f (high s i j) i k :=
      ⟨hc.1,nk,.inr ⟨j,hc.2.1,hk,rfl⟩⟩
    exact ⟨_,_,hd,hk,(hR.edge h).mpr ⟨i,j,k,hc,hd,.inl hk⟩⟩

set_option maxHeartbeats 3500000 in
def finitePaletteSentence : Sentence FinitePalette := by reify_fo
theorem finitePalette_closed : finitePaletteSentence.form.Closed := by check_fo_closed

end ZF.Stage
