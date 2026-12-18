import ZF.TheoryPure
import ZF.FinitePower

/-!
# Selecting coded structures in first-order ZC

A code is ((D,E),(a,b)), where D is a subset of a fixed set N, E is
a subset of N × N and a,b belong to D. The relation used on D can
restrict E to D × D. In particular N can be the model's own omega.

Choice is applied once to the power set of the common space of codes.
The fibres need never be collected by an unbounded image operation.
-/

namespace ZF.Codes
open Stage
variable {M : Type} (s : Str M)

def InProduct (X Y z : M) :=
  ∃ x y, s.mem x X ∧ s.mem y Y ∧ z = s.pair x y

def ProductSpace (X Y L : M) := ∀ z, s.mem z L ↔ InProduct s X Y z

def ValidCode (N c : M) :=
  ∃ D E a b, c = s.pair (s.pair D E) (s.pair a b) ∧
    (∀ x, s.mem x D → s.mem x N) ∧ (∀ z, s.mem z E → InProduct s N N z) ∧
    s.mem a D ∧ s.mem b D

def Space (N C : M) := ∀ c, s.mem c C ↔ ValidCode s N c

/-- Only the values of R inside the rectangle I × C are relevant. -/
def Total (I C R : M) := ∀ i, s.mem i I → ∃ c, s.mem c C ∧ Graph s R i c

/-- Every member of g is an eligible pair. Every i in I occurs with
exactly one second coordinate, including when some fibres coincide. -/
def Selection (I C R g : M) :=
  (∀ z, s.mem z g → InProduct s I C z ∧ s.mem z R) ∧
  ∀ i, s.mem i I → ∃ c, s.mem c C ∧ Graph s R i c ∧
    ∀ d, Graph s g i d ↔ d = c

def Selectors := ∀ N, ∃ C, Space s N C ∧
  ∀ I R, Total s I C R → ∃ g, Selection s I C R g

variable {s}

theorem product (h : Models s) (X Y : M) : ∃ L, ProductSpace s X Y L := by
  obtain ⟨U,hU⟩ := pairBox h X Y
  obtain ⟨L,hL⟩ : ∃ L, ∀ z, s.mem z L ↔ s.mem z U ∧ InProduct s X Y z := by
    separate_fo h
  refine ⟨L,fun z => (hL z).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := e
  exact hU x y hx hy

/-- Bound the codes by (P(N) × P(N × N)) × (N × N), then separate. -/
theorem space (h : Models s) (N : M) : ∃ C, Space s N C := by
  obtain ⟨L,hL⟩ := product h N N
  obtain ⟨V,hV⟩ := h.power N
  obtain ⟨W,hW⟩ := h.power L
  obtain ⟨X,hX⟩ := product h V W
  obtain ⟨Y,hY⟩ := product h X L
  obtain ⟨C,hC⟩ : ∃ C, ∀ c, s.mem c C ↔ s.mem c Y ∧ ValidCode s N c := by
    separate_fo h
  refine ⟨C,fun c => (hC c).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨D,E,a,b,rfl,hd,he,ha,hb⟩ := e
  exact (hY _).mpr ⟨_,_,(hX _).mpr ⟨D,E,(hV _).mpr hd,
    (hW _).mpr (fun z hz => (hL z).mpr (he z hz)),rfl⟩,
    (hL _).mpr ⟨a,b,hd _ ha,hd _ hb,rfl⟩,rfl⟩

def Fibre (s : Str M) (C R i A : M) :=
  ∀ c, s.mem c A ↔ s.mem c C ∧ Graph s R i c

def Chosen (s : Str M) (C R f z : M) :=
  ∃ i c A, z = s.pair i c ∧ Fibre s C R i A ∧ Graph s f A c

theorem select {I C R : M} (h : Models s) (ht : Total s I C R) :
    ∃ g, Selection s I C R g := by
  obtain ⟨V,hV⟩ := h.power C
  obtain ⟨f,hf⟩ := h.choice V
  obtain ⟨X,hX⟩ := product h I C
  obtain ⟨g,hg⟩ : ∃ g, ∀ z, s.mem z g ↔ s.mem z X ∧ Chosen s C R f z := by
    separate_fo h
  have one (i : M) (hi : s.mem i I) :
      ∃ c, s.mem c C ∧ Graph s R i c ∧ ∀ d, Graph s g i d ↔ d = c := by
    obtain ⟨A,hA⟩ : ∃ A, Fibre s C R i A := by
      unfold Fibre
      separate_fo h
    have av : s.mem A V := (hV _).mpr (fun x hx => ((hA _).mp hx).1)
    obtain ⟨y,hy⟩ := ht i hi
    obtain ⟨c,hc,eq⟩ := hf A av ⟨y,(hA y).mpr hy⟩
    obtain ⟨cv,cr⟩ := (hA _).mp hc
    refine ⟨c,cv,cr,fun d => ⟨?_,?_⟩⟩
    · intro hd
      obtain ⟨j,u,B,e,hB,hu⟩ := ((hg _).mp hd).2
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      have ba : B = A := h.ext fun z => (hB z).trans (hA z).symm
      exact (eq _).mp (ba ▸ hu)
    · rintro rfl
      exact (hg _).mpr ⟨(hX _).mpr ⟨i,d,hi,cv,rfl⟩,i,d,A,rfl,hA,(eq _).mpr rfl⟩
  refine ⟨g,fun z hz => ⟨(hX _).mp ((hg z).mp hz).1,?_⟩,one⟩
  obtain ⟨i,d,hi,_,rfl⟩ := (hX _).mp ((hg z).mp hz).1
  obtain ⟨c,_,hr,e⟩ := one i hi
  obtain rfl := (e d).mp hz
  exact hr

theorem selectors (h : Models s) : Selectors s := by
  intro N
  obtain ⟨C,hC⟩ := space h N
  exact ⟨C,hC,fun _ _ => select h⟩

set_option maxHeartbeats 1800000 in
def selectorSentence : Sentence Selectors := by reify_fo

theorem selector_closed : selectorSentence.form.Closed := by check_fo_closed

def SelectorStatement := purify selectorSentence.form

theorem selector_is_sentence : PureForm SelectorStatement ∧ SelectorStatement.Closed :=
  ⟨purify_pure _,purify_closed selector_closed⟩

theorem zc_selectors : Proves PureZC SelectorStatement := by
  apply (pure_iff selectorSentence.form).mpr
  apply complete
  intro T _ r hr v
  exact (selectorSentence.correct r v).mpr (selectors hr)

open Function SetAx

/-- Regard a binary formula as a unary test of an ordered pair.
Shift all variable names, including binders, to free slot zero for the pair. -/
def onPair (q : Form) : Form :=
  .ex 1 (.ex 2 (both (.eq (.var 0) (.pair (.var 1) (.var 2))) (shift 1 q)))

theorem eval_onPair (q : Form) (v : Nat → M) (z : M) :
    (onPair q).eval s (update (padV v 1) 0 z) ↔
      ∃ i c, z = s.pair i c ∧ q.eval s (update (update v 0 i) 1 c) := by
  simp only [onPair,Form.eval,evBoth,evShift,Term.eval]
  apply exists_congr
  intro i
  apply exists_congr
  intro c
  rw [drop_update 1 1 c,drop_update 1 0 i,drop_fresh (show 0 < 1 by decide),drop_pad]
  simp

/-- This is an instance for any first-order formula with any valuation
of the parameter slots 2, 3, ... . There is no quantifier in ZC over
external predicates. -/
theorem relation_for_formula (h : Models s) (I C : M) (q : Form) (v : Nat → M) :
    ∃ R, (∀ z, s.mem z R → InProduct s I C z) ∧
      ∀ i c, Graph s R i c ↔
        s.mem i I ∧ s.mem c C ∧ q.eval s (update (update v 0 i) 1 c) := by
  obtain ⟨X,hX⟩ := product h I C
  obtain ⟨R,hR⟩ := h.sep X (onPair q) (padV v 1)
  refine ⟨R,fun z hz => (hX _).mp ((hR _).mp hz).1,fun i c => ?_⟩
  unfold Graph
  rw [hR,hX,eval_onPair]
  constructor
  · rintro ⟨⟨j,d,hj,hd,e⟩,k,w,eq,hq⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨hj,hd,hq⟩
  · rintro ⟨hi,hc,hq⟩
    exact ⟨⟨i,c,hi,hc,rfl⟩,i,c,rfl,hq⟩

theorem select_form (h : Models s) (N I : M) (q : Form) (v : Nat → M)
    (ht : ∀ i, s.mem i I → ∃ c, ValidCode s N c ∧ q.eval s (update (update v 0 i) 1 c)) :
    ∃ g, (∀ z, s.mem z g → ∃ i c, s.mem i I ∧ ValidCode s N c ∧
      z = s.pair i c ∧ q.eval s (update (update v 0 i) 1 c)) ∧
    ∀ i, s.mem i I → ∃ c, ∀ d, Graph s g i d ↔ d = c := by
  obtain ⟨C,hC⟩ := space h N
  obtain ⟨R,hR,e⟩ := relation_for_formula h I C q v
  have total : Total s I C R := by
    intro i hi
    obtain ⟨c,hc,hq⟩ := ht i hi
    have hc' := (hC _).mpr hc
    exact ⟨c,hc',(e i c).mpr ⟨hi,hc',hq⟩⟩
  obtain ⟨g,bound,one⟩ := select h total
  refine ⟨g,?_,?_⟩
  · intro z hz
    obtain ⟨⟨i,c,hi,hc,rfl⟩,hr⟩ := bound z hz
    exact ⟨i,c,hi,(hC _).mp hc,rfl,((e i c).mp hr).2.2⟩
  · intro i hi
    obtain ⟨c,_,_,eq⟩ := one i hi
    exact ⟨c,eq⟩

end ZF.Codes
