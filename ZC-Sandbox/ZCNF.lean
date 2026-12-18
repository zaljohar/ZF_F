import ZF.Conclusion
import Bounded
import NF.GraphTransfer
import NF.Uniform
import NF.Fixed
import ZF.Towers
import ZF.Horizon
import ZF.FiniteGraph
import ZF.BoundedLinks
import ZF.Passage
import ZF.FreeFilter

/-!
# Direct graph proof in Zermelo set theory with Choice

The unconditional theorem ZCNF.zc_con_nf is imported from ZF.Conclusion.
The earlier arguments at each standard cutoff are retained here for
comparison. The final three results discharge the successor condition,
the no-refutation sentence and safety at every internal height.
-/
namespace ZCNF
open ZF ZF.Code ZF.Code.Finite

/-- Full graph semantics applied to the very calculus used for the internal codes. -/
theorem graphDB : ¬ Direct.DB.Derives [] .bot := by
  obtain ⟨_,_,b,c,_⟩ := ZFF.Small.NF.boundedModel
  exact Direct.DB.no_refutation_of_graph b c

/-- Each externally chosen certificate depth gives a pure first-order ZC proof. -/
theorem zc_each_bound (n : Nat) : Proves PureZC (NoDepth n) := each_bound graphDB n

/-- One finite fragment suffices simultaneously for every externally
specified depth. It also proves the existence of the coding and the
elementary properties used for all admissible codings. -/
theorem zc_fixed_fragment :
    ∃ A : List Form, (∀ q ∈ A, PureZC q) ∧
      Proves (fun q => q ∈ A) CodingExists ∧ Proves (fun q => q ∈ A) AllElementary ∧
      ∀ n : Nat, Proves (fun q => q ∈ A) (NoDepth n) :=
  fixed_fragment graphDB

theorem zc_finite_support (n : Nat) :
    ∃ A : List Form, (∀ p ∈ A, PureZC p) ∧ Proves (fun p => p ∈ A) (NoDepth n) :=
  (zc_each_bound n).finite_support

theorem zc_omega_models {M : Type} {s : Str M} (h : Models s) (std : StandardOmega s)
    (v : Nat → M) : NFConsistency.eval s v := (omega_correct h std v).mpr graphDB

/-- The pure language carries no distinguished empty set. Test standardness
in the definitional expansion whose zero denotes the empty set. -/
theorem zc_pure_omega_models {M : Type} {s : Str M} (h : PureModels s)
    (std : ∀ t : Str M, s.mem = t.mem → Models t → StandardOmega t)
    (v : Nat → M) : NFConsistency.eval s v := by
  obtain ⟨t,e,m⟩ := h.expand
  exact (Erase.pure_eval e consistency_pure).mpr (zc_omega_models m (std t e m) v)

theorem remaining : Proves PureZC NFConsistency ↔ NoNonstandardTrace :=
  nonstandard_gap graphDB

theorem if_unprovable (no : ¬ Proves PureZC NFConsistency) :
    ∃ (L : Type) (u : Str L), Models u ∧ ∃ i, Stage.Num u i ∧ ¬ Numeral u i :=
  nonstandard_number graphDB no

theorem zc_successor_iff : Proves PureZC (SetAx.bic NFConsistency HeightInduction) :=
  zc_step_iff graphDB

theorem zc_successor : Proves PureZC HeightInduction := by
  apply complete
  intro M _ s h v
  exact ((SetAx.evBic _ _).mp (sound zc_successor_iff M s h v)).mp (sound zc_con_nf M s h v)

theorem zc_no_refutation : Proves PureZC NoRefutation := by
  apply complete
  intro M _ s h v
  exact ((SetAx.evBic _ _).mp (sound zc_trace_iff M s h v)).mp (sound zc_con_nf M s h v)

/-- Any separated set of refuting trees is empty, hence safe at all
heights in every admissible coding and for any candidate height graph. -/
theorem zc_safe_all {M : Type} {s t : Str M} {H G A : M} (h : Models s)
    (a : Admissible s H G) (i : Interprets s H G t) (e : BadSet s t H A) :
    ∀ B k, Safe s A B k := by
  intro B k j x _ _ bad
  exact zc_every_certificate h H G t a i x (((e x).mp bad).2)

end ZCNF
