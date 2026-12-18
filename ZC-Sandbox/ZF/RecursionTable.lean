import ZF.RecursionBase

/-! Tabulate a three-place relation, with arbitrary fixed parameters,
using a single instance of first-order Separation. -/
namespace ZF.TreeRec
open SetAx Function
variable {M : Type} {s : Str M}

/-- Reserve variable zero for the triple being tested. -/
def test3 (q : Form) :=
  Form.ex 1 (.ex 2 (.ex 3
    (both (.eq (.var 0) (.pair (.var 1) (.pair (.var 2) (.var 3)))) (shift 1 q))))

theorem test3_eval (q : Form) (v : Nat → M) (t : M) :
    (test3 q).eval s (update (padV v 1) 0 t) ↔
    ∃ y x G, t = s.pair y (s.pair x G) ∧ q.eval s (put3 v y x G) := by
  simp only [test3,Form.eval,evBoth,Term.eval,evShift]
  apply exists_congr
  intro y
  apply exists_congr
  intro x
  apply exists_congr
  intro G
  rw [drop_update 1 2 G,drop_update 1 1 x,drop_update 1 0 y,
      drop_fresh (show 0 < 1 by decide),drop_pad]
  simp [put3]

def Entry (s : Str M) (R y x G : M) := s.mem (s.pair y (s.pair x G)) R

theorem table (h : CodeModels s) {n : Nat}
    {P : {A : Type} → Str A → (Nat → A) → Prop} (q : Relation n P)
    (v : Nat → M) (X H U : M) :
    ∃ R, ∀ y x G, s.mem y X → s.mem x H → Sub s G U →
      (Entry s R y x G ↔ P s (put3 v y x G)) := by
  obtain ⟨V,hV⟩ := h.power U
  obtain ⟨W,hW⟩ := pairBox h H V
  obtain ⟨A,hA⟩ := pairBox h X W
  obtain ⟨R,hR⟩ := h.sep A (test3 q.form) (padV v 1)
  refine ⟨R,fun y x G hy hx hG => ?_⟩
  have hm := hA y (s.pair x G) hy (hW x G hx ((hV _).mpr hG))
  unfold Eval at hm
  unfold Entry
  rw [hR, test3_eval,and_iff_right hm]
  constructor
  · rintro ⟨a,b,c,e,hq⟩
    obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    exact (q.correct s _).mp hq
  · exact fun e => ⟨y,x,G,rfl,(q.correct s _).mpr e⟩

/-- A table restricts the possible graph parameter to subsets of U, where
U contains all pairs in H × X. The last field expresses locality only on
downward closed sets containing the immediate children. -/
structure Operator (s : Str M) (H X U R : M) : Prop where
  box : ∀ x y, s.mem x H → s.mem y X → Eval s U x y
  total : ∀ x G, s.mem x H → Sub s G U → SingleValue (fun y => s.mem y X ∧ Entry s R y x G)
  localEq : ∀ x y F G D, s.mem x H → s.mem y X → Sub s F U → Sub s G U →
    Down s D → Ready s D x → Agree s F G D → (Entry s R y x F ↔ Entry s R y x G)

theorem operator (h : CodeModels s) {H X : M} (hh : Good s H) {n : Nat}
    {P : {A : Type} → Str A → (Nat → A) → Prop} (q : Relation n P) (v : Nat → M)
    (ht : ∀ x G, s.mem x H → SingleValue (fun y => s.mem y X ∧ P s (put3 v y x G)))
    (hz : ∀ y F G, s.mem y X → (P s (put3 v y s.zero F) ↔ P s (put3 v y s.zero G)))
    (hp : ∀ a b y F G D, s.mem a H → s.mem b H → s.mem y X →
      Down s D → s.mem a D → s.mem b D → (∀ u w, s.mem u D → (Eval s F u w ↔ Eval s G u w)) →
      (P s (put3 v y (s.pair a b) F) ↔ P s (put3 v y (s.pair a b) G))) :
    ∃ U R, Operator s H X U R ∧
      ∀ y x G, s.mem y X → s.mem x H → Sub s G U →
      (Entry s R y x G ↔ P s (put3 v y x G)) := by
  obtain ⟨U,hu⟩ := pairBox h H X
  obtain ⟨R,hr⟩ := table h q v X H U
  refine ⟨U,R,⟨hu,?_,?_⟩,hr⟩
  · intro x G hx hG
    obtain ⟨y,⟨hy,hp'⟩,hy'⟩ := ht x G hx
    exact ⟨y,⟨hy,(hr y x G hy hx hG).mpr hp'⟩,
      fun z h' => hy' z ⟨h'.1,(hr z x G h'.1 hx hG).mp h'.2⟩⟩
  · intro x y F G D hx hy hF hG hd hready e
    rw [hr y x F hy hx hF,hr y x G hy hx hG]
    rcases decomp h hh x hx with rfl | ⟨a,b,ha,hb,rfl⟩
    · exact hz y F G hy
    · exact hp a b y F G D ha hb hy hd (hready a b rfl).1 (hready a b rfl).2 e

end ZF.TreeRec
