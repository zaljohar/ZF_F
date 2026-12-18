import ZF.Boards
import ZF.Run
import ZF.Interpret

/-!
# From a set of positions to a comparison

The carrier D is a subset of the model's own natural numbers N.
At stage i, extend the position to answer i if i belongs to D.
Dependent choice produces an internal path. Internal induction gives
directedness even when N contains externally nonstandard elements.
-/

namespace ZF.Play
open Stage Codes Inc
variable {M : Type} (s : Str M)

def Climb (N D E S P W r : M) :=
  (∀ i, s.mem i N → ∃ b, s.mem b W ∧ ∀ c, Graph s r i c ↔ c = b) ∧
  ∀ i j b c, s.mem i N → Succ s i j → Graph s r i b → Graph s r j c →
    Sub s b c ∧ (s.mem i D → Answers s D E S P c i)

def StrategyBasis :=
  ∀ N D E S P W, Omega s N → (∀ x, s.mem x D → s.mem x N) →
    Weak s D E S P → Strategy s D E S P W → ∃ A B, Basis s A B

variable {s} {N D E S P W r : M}

/-- The step relation is a subset of (N × W) × W. -/
theorem choosePath (h : Models s) (hN : Omega s N) (w : Strategy s D E S P W) :
    ∃ r, Climb s N D E S P W r := by
  obtain ⟨L,hL⟩ := product h N W
  obtain ⟨B,hB⟩ := product h L W
  obtain ⟨R,hR⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z B ∧
      ∃ i b c, z = s.pair (s.pair i b) c ∧ Sub s b c ∧
        (s.mem i D → Answers s D E S P c i) := by separate_fo h
  have total : ∀ i b, s.mem i N → s.mem b W →
      ∃ c, s.mem c W ∧ Run.Step s R i b c := by
    intro i b hi hb
    have ext : ∃ c, s.mem c W ∧ Sub s b c ∧ (s.mem i D → Answers s D E S P c i) := by
      by_cases hd : s.mem i D
      · obtain ⟨c,hc,bc,ans⟩ := w.2.2 b i hb hd
        exact ⟨c,hc,bc,fun _ => ans⟩
      · exact ⟨b,hb,fun _ => id,fun d => (hd d).elim⟩
    obtain ⟨c,hc,bc,ans⟩ := ext
    have ib := (hL _).mpr ⟨i,b,hi,hb,rfl⟩
    exact ⟨c,hc,(hR _).mpr ⟨(hB _).mpr ⟨_,c,ib,hc,rfl⟩,i,b,c,rfl,bc,ans⟩⟩
  obtain ⟨a,ha⟩ := w.1
  obtain ⟨r,hr⟩ := Run.dc h N W R a hN ha total
  refine ⟨r,hr.2.1,?_⟩
  intro i j b c hi ij ib jc
  have step := hr.2.2.1 i j b c hi ij ib jc
  obtain ⟨k,x,y,e,cond⟩ := ((hR _).mp step).2
  obtain ⟨e',rfl⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
  exact cond

/-- Fix j and separate the indices comparable to j inside N. -/
private theorem compareNum (h : Models s) (hN : Omega s N) {i j : M}
    (hi : s.mem i N) (hj : s.mem j N) : Up s j i ∨ s.mem j i := by
  obtain ⟨_,hz,hs⟩ := numGood h ((hN _).mp hj)
  obtain ⟨A,hA⟩ : ∃ A, ∀ k, s.mem k A ↔ s.mem k N ∧ (Up s j k ∨ s.mem j k) := by
    separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hN _).mpr (numZero s), .inl hz⟩,?_⟩
    intro k hk
    obtain ⟨nk,ih⟩ := (hA _).mp hk
    obtain ⟨l,kl⟩ := h.adjoin k k
    refine ⟨l,(hA _).mpr ⟨(hN _).mpr (succNum h ((hN _).mp nk) kl),?_⟩,kl⟩
    rcases ih with (rfl|lt)|gt
    · exact .inr (succMem kl)
    · exact .inl (hs k l lt kl)
    · exact .inr ((kl j).mpr (.inl gt))
  exact ((hA i).mp ((hN i).mp hi A ind)).2

theorem monotone (h : Models s) (hN : Omega s N) (t : Climb s N D E S P W r)
    {k : M} (hk : s.mem k N) :
    ∀ m x y, Up s k m → Graph s r m x → Graph s r k y → Sub s x y := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ j, s.mem j A ↔ s.mem j N ∧
      ∀ m x y, Up s j m → Graph s r m x → Graph s r j y → Sub s x y := by separate_fo h
  have refl (i x y) (hi : s.mem i N) (hx : Graph s r i x) (hy : Graph s r i y) :
      Sub s x y := by
    obtain ⟨_,_,e⟩ := t.1 i hi
    obtain rfl : x = y := ((e _).mp hx).trans ((e _).mp hy).symm
    exact fun _ => id
  have ind : Ind s A := by
    constructor
    · have hz := (hN _).mpr (numZero s)
      refine (hA _).mpr ⟨hz,?_⟩
      intro m x y hm hx hy
      rcases hm with rfl|lt
      · exact refl _ _ _ hz hx hy
      · exact (h.empty _ lt).elim
    intro i hi
    obtain ⟨ni,ih⟩ := (hA i).mp hi
    obtain ⟨j,ij⟩ := h.adjoin i i
    have nj := (hN _).mpr (succNum h ((hN _).mp ni) ij)
    refine ⟨j,(hA _).mpr ⟨nj,?_⟩,ij⟩
    intro m x y hm hx hy
    rcases hm with rfl|lt
    · exact refl _ _ _ nj hx hy
    obtain ⟨b,_,e⟩ := t.1 i ni
    have hb := (e b).mpr rfl
    have xb := ih m x b ((ij m).mp lt).symm hx hb
    have by' := (t.2 i j b y ni ij hb hy).1
    exact fun z hz => by' z (xb z hz)
  exact ((hA k).mp ((hN k).mp hk A ind)).2

theorem trace (h : Models s) (hN : Omega s N) (hD : ∀ x, s.mem x D → s.mem x N)
    (w : Strategy s D E S P W) (t : Climb s N D E S P W r) :
    Trace s N D E S P r := by
  refine ⟨?_,?_,?_⟩
  · rintro b ⟨i,hi,ib⟩
    obtain ⟨c,hc,e⟩ := t.1 i hi
    obtain rfl := (e b).mp ib
    exact w.2.1 _ hc
  · rintro b c ⟨i,hi,ib⟩ ⟨j,hj,jc⟩
    rcases compareNum h hN hi hj with le|gt
    · exact ⟨c,⟨j,hj,jc⟩,monotone h hN t hj i b c le ib jc,fun _ => id⟩
    · exact ⟨b,⟨i,hi,ib⟩,fun _ => id,monotone h hN t hi j c b (.inr gt) jc ib⟩
  · intro i hd
    have hi := hD i hd
    obtain ⟨j,ij⟩ := h.adjoin i i
    have hj := (hN _).mpr (succNum h ((hN _).mp hi) ij)
    obtain ⟨b,_,eb⟩ := t.1 i hi
    obtain ⟨c,_,ec⟩ := t.1 j hj
    have jc := (ec c).mpr rfl
    exact ⟨c,⟨j,hj,jc⟩,(t.2 i j b c hi ij ((eb b).mpr rfl) jc).2 hd⟩

theorem passage (h : Models s) : Passage s := by
  intro N D E S P W hN hD w
  obtain ⟨r,t⟩ := choosePath h hN w
  exact takeUnion h (trace h hN hD w t)

theorem strategyBasis (h : Models s) : StrategyBasis s := by
  intro N D E S P W hN hD weak w
  obtain ⟨f,l⟩ := passage h N D E S P W hN hD w
  exact Inc.interpret h weak l

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

def passageSentence : Sentence Passage := by reify_fo
theorem passage_closed : passageSentence.form.Closed := by check_fo_closed
def PassageStatement := purify passageSentence.form

theorem passage_pure_closed : PureForm PassageStatement ∧ PassageStatement.Closed :=
  ⟨purify_pure _,purify_closed passage_closed⟩

theorem zc_passage : Proves PureZC PassageStatement := by
  apply (pure_iff passageSentence.form).mpr
  apply complete
  intro T _ r hr v
  exact (passageSentence.correct r v).mpr (passage hr)

def strategyBasisSentence : Sentence StrategyBasis := by reify_fo
theorem strategyBasis_closed : strategyBasisSentence.form.Closed := by check_fo_closed
def StrategyBasisStatement := purify strategyBasisSentence.form

theorem strategyBasis_pure_closed :
    PureForm StrategyBasisStatement ∧ StrategyBasisStatement.Closed :=
  ⟨purify_pure _,purify_closed strategyBasis_closed⟩

theorem zc_strategyBasis : Proves PureZC StrategyBasisStatement := by
  apply (pure_iff strategyBasisSentence.form).mpr
  apply complete
  intro T _ r hr v
  exact (strategyBasisSentence.correct r v).mpr (strategyBasis hr)

end ZF.Play
