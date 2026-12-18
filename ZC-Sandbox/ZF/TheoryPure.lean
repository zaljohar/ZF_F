import ZF.TheoryErase

/-!
# Ordinary ZC and the conservativity theorem

`PureZC` uses plain equality and membership, and full Separation. All of its formulas are proved pure.
The theorem `pure_iff` transfers *syntactic* provability in both directions.
Its proof uses the checked completeness and soundness of the finite calculus.
-/

namespace ZF
open Erase Function SetAx Henkin

namespace SetAx
variable {M : Type} {s : Str M} {v : Nat → M}


theorem pure_shiftT (n : Nat) {a : Term} (ha : Bare a) : Bare (shiftT n a) := by
  cases a <;> trivial

theorem pure_shift (n : Nat) {p : Form} (hp : PureForm p) : PureForm (shift n p) := by
  induction p with
  | bot => trivial
  | eq | mem => exact ⟨pure_shiftT _ hp.1,pure_shiftT _ hp.2⟩
  | imp _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩
  | ex _ _ ih => exact ih hp


theorem pure_base {p : Form} (hp : Base p) : PureForm p := by
  cases hp <;> simp [extensionality,emptySet,pairing,unionAx,power,infinityAx,foundation,
    choice,kpF,upairF,allV,bic,e,m,both,neg,either,PureForm,Bare]

end SetAx

/-- Pure first-order ZC. There are no set constants or operation symbols
in the object formulas of this theory. -/
inductive PureZC : Form → Prop where
  | base {p} : Base p → PureZC p
  | sep (q) : PureForm q → PureZC (SetAx.sep q)

theorem PureZC.pure {p} (h : PureZC p) : PureForm p := by
  cases h with
  | base h => exact pure_base h
  | sep q h => simp [SetAx.sep,allV,bic,m,both,neg,PureForm,Bare,pure_shift 2 h]

variable {M : Type} {s t : Str M}

def PureModels (s : Str M) : Prop := ∀ q, PureZC q → ∀ v, q.eval s v

theorem Models.reduct (h : Models s) : PureModels s := by
  intro q hq v
  cases hq with
  | base hb => exact h _ (.base hb) _
  | sep q _ => exact h _ (.sep q) _

theorem PureModels.transfer (h : PureModels s) (hm : s.mem = t.mem) : PureModels t :=
  fun p hp v => (pure_eval hm hp.pure).mp (h p hp v)

theorem PureModels.psep (h : PureModels s) (A : M) (q : Form) (hq : PureForm q)
    (v : Nat → M) : ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ q.eval s (update v 0 x) := by
  have t := (evSep q).mp (h _ (.sep q hq) (padV v 2))
  rw [drop_pad] at t
  exact t A


theorem PureModels.withDefs (h : PureModels s) (hd : Defined s) : Models s := by
  intro q hq v
  cases hq with
  | base hb => exact h _ (.base hb) _
  | zeroDef =>
    have he := (hd.zero s.zero).mp rfl
    simpa [zeroDef,evAll,evNeg,Form.eval,Term.eval] using he
  | pairDef =>
    simp [pairDef,kpF,upairF,evAll,evBic,evEither,e,m,Form.eval,Term.eval]
    intro p a b
    simpa [Kuratowski,Unordered] using hd.pair p a b
  | sep q =>
    apply (evSep _).mpr
    intro A
    obtain ⟨B,hB⟩ := h.psep A (purify q) (purify_pure q) (dropV 2 v)
    exact ⟨B,fun x => (hB x).trans (and_congr Iff.rfl (eval_purify hd _ _))⟩

/-- The definitional expansion itself requires only three pure axioms. -/
theorem expand_basic
    (hExt : extensionality.eval s (fun _ => s.zero))
    (he : emptySet.eval s (fun _ => s.zero))
    (hp : pairing.eval s (fun _ => s.zero)) :
    ∃ t : Str M, s.mem = t.mem ∧ Defined t := by
  simp [extensionality,evAll,evBic,e,m,Form.eval,Term.eval] at hExt
  simp [emptySet,evAll,evNeg,m,Form.eval,Term.eval] at he
  obtain ⟨z,hz⟩ := he
  simp [pairing,upairF,evAll,evBic,evEither,e,m,Form.eval,Term.eval] at hp
  let u : M → M → M := fun a b => Classical.choose (hp a b)
  have hu : ∀ a b, Unordered s (u a b) a b := fun a b => Classical.choose_spec (hp a b)
  have ui : ∀ a b x, x = u a b ↔ Unordered s x a b := by
    intro a b x
    refine ⟨fun he => he.symm ▸ hu a b,fun hx => ?_⟩
    exact hExt x (u a b) (fun t => (hx t).trans (hu a b t).symm)
  let k := fun a b => u (u a a) (u a b)
  let t : Str M := ⟨s.mem,z,k⟩
  have hd : Defined t := by
    constructor
    · change ∀ x, x = z ↔ ∀ y, ¬ s.mem y x
      intro x
      refine ⟨fun e => e.symm ▸ hz,fun hx => ?_⟩
      exact hExt x z (fun y => ⟨fun h1 => (hx y h1).elim,fun h1 => (hz y h1).elim⟩)
    · change ∀ x a b, x = k a b ↔ Kuratowski s x a b
      intro x a b
      unfold k
      rw [ui]
      exact forall_congr' fun y => iff_congr Iff.rfl (or_congr (ui a a y) (ui a b y))
  exact ⟨t,rfl,hd⟩

/-- Expand any pure model on its existing domain and membership relation.
The two original uninterpreted fields, unused by every pure formula, are
replaced by the objects supplied by Empty Set and Pairing. -/
theorem PureModels.expand (h : PureModels s) : ∃ t : Str M, s.mem = t.mem ∧ Models t := by
  obtain ⟨t,e,hd⟩ := expand_basic (s:=s) (h _ (.base .ext) _)
    (h _ (.base .empty) _) (h _ (.base .pair) _)
  exact ⟨t,e,(h.transfer e).withDefs hd⟩

/-- Every formal proof in the expanded presentation yields a formal proof
of the translated statement from ordinary first-order ZC, and conversely. -/
theorem pure_iff (p : Form) : Proves PureZC (purify p) ↔ Proves ZC p := by
  constructor
  · intro hp
    apply complete
    intro M _ s hs v
    have hm : Models s := hs
    exact (eval_purify hm.defined v p).mp (sound hp M s hm.reduct v)
  · intro hp
    apply complete
    intro M _ s hs v
    have hm : PureModels s := hs
    obtain ⟨t,he,ht⟩ := hm.expand
    exact (pure_eval he (purify_pure p)).mpr ((eval_purify ht.defined v p).mpr (sound hp M t ht v))

end ZF
