import ZF.TheoryClosure
import ZF.QuoteClosed

/-!
# A separate finite power-set chain for every internal length

All quantifiers, including those for n, range over the first-order structure.
The chain is one set of ordered pairs. The induction predicate quantifies
over arbitrary candidate chains and uses full Separation. No step assembles
the chains for different lengths into one set.
-/

namespace ZF.Stage
variable {M : Type} (s : Str M)

def Power (x y : M) := ∀ t, s.mem t y ↔ ∀ u, s.mem u t → s.mem u x

/-- Exact domain {0,…,n}, functionality, initial level and recurrence. -/
def PowerChain (a n f : M) :=
  (∀ t, s.mem t f → ∃ i x, Up s n i ∧ t = s.pair i x) ∧
  (∀ i, Up s n i → ∃ x, ∀ y, Graph s f i y ↔ y = x) ∧
  Graph s f s.zero a ∧
  (∀ i j x y, s.mem i n → Succ s i j → Graph s f i x → Graph s f j y → Power s x y)

def FinitePower :=
  ∀ a n, Num s n → ∃ f, PowerChain s a n f ∧ ∀ g, PowerChain s a n g → g = f

variable {s} {a n f g : M}

theorem PowerChain.value (hf : PowerChain s a n f) {i} (hi : Up s n i) :
    ∃ x, Graph s f i x := by
  obtain ⟨x,hx⟩ := hf.2.1 _ hi
  exact ⟨x,(hx x).mpr rfl⟩

theorem PowerChain.single (hf : PowerChain s a n f) {i x y}
    (hi : Up s n i) (hx : Graph s f i x) (hy : Graph s f i y) : x = y := by
  obtain ⟨z,hz⟩ := hf.2.1 _ hi
  exact ((hz x).mp hx).trans ((hz y).mp hy).symm

theorem PowerChain.index (h : Models s) (hf : PowerChain s a n f) {i x}
    (hx : Graph s f i x) : Up s n i := by
  obtain ⟨k,z,hk,eq⟩ := hf.1 _ hx
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact hk

theorem powerStart (h : Models s) (a : M) : ∃ f, PowerChain s a s.zero f := by
  obtain ⟨f,hf⟩ := h.pairing (s.pair s.zero a) (s.pair s.zero a)
  have he (t) : s.mem t f ↔ t = s.pair s.zero a := by simp [hf]
  refine ⟨f,fun t ht => ⟨s.zero,a,.inl rfl,(he _).mp ht⟩,?_,
    (he _).mpr rfl,fun i _ _ _ hi => (h.empty i hi).elim⟩
  intro i hi
  have e : i = s.zero := Or.resolve_right hi (h.empty _)
  subst i
  exact ⟨a,fun y => (he _).trans ((h.pair_inj).trans (and_iff_right rfl))⟩

theorem powerExtend (h : Models s) (hn : Num s n) {k} (hk : Succ s n k)
    (hf : PowerChain s a n f) : ∃ g, PowerChain s a k g := by
  obtain ⟨x,hx⟩ := hf.value (.inl rfl)
  obtain ⟨y,hy⟩ := h.power x
  obtain ⟨g,hg⟩ := h.adjoin f (s.pair k y)
  have old (i) (hi : Up s n i) (z) : Graph s g i z ↔ Graph s f i z := by
    have ne : i ≠ k := by
      intro e
      subst i; exact h.mem_irrefl k (promote hk hi)
    exact (hg _).trans (or_iff_left (fun e => ne (h.pair_inj.mp e).1))
  have top (z) : Graph s g k z ↔ z = y := by
    have miss : ¬ Graph s f k z :=
      fun hz => h.mem_irrefl k (promote hk (hf.index h hz))
    exact (hg _).trans ((or_iff_right miss).trans
      (h.pair_inj.trans (and_iff_right rfl)))
  refine ⟨g,?_,?_,(hg _).mpr (.inl hf.2.2.1),?_⟩
  · intro t ht
    rcases (hg t).mp ht with hf'|e
    · obtain ⟨i,z,hi,rfl⟩ := hf.1 _ hf'
      exact ⟨i,z,.inr (promote hk hi),rfl⟩
    · exact ⟨k,y,.inl rfl,e⟩
  · intro i hi
    rcases hi with rfl|hi
    · exact ⟨y,top⟩
    · have him : Up s n i := ((hk i).mp hi).symm
      obtain ⟨z,hz⟩ := hf.2.1 i him
      exact ⟨z,fun u => (old i him u).trans (hz u)⟩
  · intro i j u v hi hj hu hv
    rcases (hk i).mp hi with hi|rfl
    · have hj' := (numGood h hn).2.2 i j hi hj
      exact hf.2.2.2 i j u v hi hj ((old i (.inr hi) _).mp hu) ((old j hj' _).mp hv)
    · obtain rfl := succEq h hj hk
      obtain rfl := (top v).mp hv
      have e := hf.single (.inl rfl) ((old _ (.inl rfl) _).mp hu) hx
      exact e.symm ▸ hy

theorem powerChain_exists (h : Models s) (a : M) (hn : Num s n) :
    ∃ f, PowerChain s a n f := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ i, s.mem i A ↔ s.mem i N ∧
      ∃ f, PowerChain s a i f := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hN _).mpr (numZero s),powerStart h a⟩,?_⟩
    intro i hi
    obtain ⟨hiN,f,hf⟩ := (hA _).mp hi
    obtain ⟨k,hk⟩ := h.adjoin i i
    have ni := (hN _).mp hiN
    exact ⟨k,(hA _).mpr ⟨(hN _).mpr (succNum h ni hk),powerExtend h ni hk hf⟩,hk⟩
  exact ((hA n).mp (hn A ind)).2

theorem PowerChain.unique (h : Models s) (hn : Num s n)
    (hf : PowerChain s a n f) (hg : PowerChain s a n g) : f = g := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨B,hB⟩ : ∃ B, ∀ i, s.mem i B ↔ s.mem i N ∧
      (Up s n i → ∀ x y, Graph s f i x → Graph s g i y → x = y) := by separate_fo h
  have ind : Ind s B := by
    constructor
    · refine (hB _).mpr ⟨(hN _).mpr (numZero s),?_⟩
      intro hi x y hx hy
      exact (hf.single hi hx hf.2.2.1).trans (hg.single hi hg.2.2.1 hy)
    intro i hi
    obtain ⟨ni,ih⟩ := (hB _).mp hi
    obtain ⟨j,hj⟩ := h.adjoin i i
    refine ⟨j,(hB _).mpr ⟨(hN _).mpr (succNum h ((hN _).mp ni) hj),?_⟩,hj⟩
    intro bj x y hx hy
    have bi := strip (numGood h hn).1 bj (succMem hj)
    obtain ⟨u,hu⟩ := hf.value (.inr bi)
    obtain ⟨v,hv⟩ := hg.value (.inr bi)
    obtain rfl := ih (.inr bi) u v hu hv
    exact h.ext fun z => (hf.2.2.2 i j u x bi hj hu hx z).trans
      (hg.2.2.2 i j u y bi hj hv hy z).symm
  have ev (i) (hi : Up s n i) (x y) : Graph s f i x → Graph s g i y → x = y := by
    have ni : Num s i := Or.elim hi (fun e => e.symm ▸ hn) (numLt h hn)
    exact ((hB i).mp (ni B ind)).2 hi x y
  apply h.ext
  intro t
  constructor
  · intro ht
    obtain ⟨i,x,hi,rfl⟩ := hf.1 _ ht
    obtain ⟨y,hy⟩ := hg.value hi
    have eq := ev i hi x y ht hy
    subst y
    exact hy
  · intro ht
    obtain ⟨i,y,hi,rfl⟩ := hg.1 _ ht
    obtain ⟨x,hx⟩ := hf.value hi
    have eq := ev i hi x y hx ht
    subst y
    exact hx

theorem finitePower (h : Models s) : FinitePower s := by
  intro a n hn
  obtain ⟨f,hf⟩ := powerChain_exists h a hn
  exact ⟨f,hf,fun _ hg => PowerChain.unique h hn hg hf⟩

set_option maxHeartbeats 1800000 in
def finitePowerSentence : Sentence FinitePower := by reify_fo
theorem finitePower_closed : finitePowerSentence.form.Closed := by check_fo_closed

theorem pairBox (h : Models s) (A B : M) :
    ∃ U, ∀ x y, s.mem x A → s.mem y B → s.mem (s.pair x y) U := by
  obtain ⟨W,hw⟩ := h.binUnion A B
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨Q,hq⟩ := h.power P
  refine ⟨Q,fun x y hx hy => (hq _).mpr ?_⟩
  intro p hmem
  refine (hp _).mpr fun t ht => (hw _).mpr ?_
  rcases (h.kap x y _).mp hmem with e|e
  · rcases (e _).mp ht with rfl|rfl <;> exact .inl hx
  · rcases (e _).mp ht with rfl|rfl
    · exact .inl hx
    · exact .inr hy

end ZF.Stage
