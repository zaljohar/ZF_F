import ZF.ProbeCombine
import ZF.BridgeAll
import ZF.ProofSupport

/-!
# Pure ZC proves the consistency of the stratified comprehension calculus

The proof below uses the internal record comparison, for arbitrary
natural numbers of the structure. Every implication before the final
application is itself proved in the object theory. The external NF
model and the individual numeral cutoffs are unnecessary for this route.
-/
namespace ZCNF
open ZF ZF.Code ZF.Code.Finite ZF.Bridge

theorem zc_record_comparison : Proves PureZC Factor.PowerComparison :=
  record_comparison Record.bothDirections

theorem zc_internal_games : Proves PureZC Compare.Games :=
  applyProof Factor.zc_record_games zc_record_comparison

theorem zc_internal_basis : Proves PureZC Basis :=
  applyProof zc_games_basis zc_internal_games

theorem zc_internal_model : Proves PureZC BoundedModel :=
  applyProof zc_basis_model zc_internal_basis

/-- One derivation, without a bound or a standardness premise. -/
theorem zc_con_nf : ZF.Proves ZF.PureZC ZF.Code.NFConsistency :=
  zc_finish zc_internal_model

/-- A single pure sentence with universal quantification over pair codings. -/
theorem zc_all_codings : Proves PureZC AllCodings :=
  applyProof zc_basis_all zc_internal_basis

theorem zc_every_certificate {M : Type} {s : Str M} (h : Models s) :
    ∀ H G t, Admissible s H G → Interprets s H G t → ∀ u, ¬ Refutes t u :=
  fun _ _ _ => omitEverywhere h (basis_in zc_internal_basis h)

theorem zc_nonstandard : NoNonstandardTrace := by
  intro M s h
  obtain ⟨H,G,a⟩ := exists_admissible h
  obtain ⟨t,i⟩ := a.interpret
  exact ⟨H,G,t,a,i,fun w _ => zc_every_certificate h H G t a i w⟩

theorem zc_single_fragment :
    ∃ A : List Form, (∀ q ∈ A, PureZC q) ∧ Proves (fun q => q ∈ A) NFConsistency :=
  zc_con_nf.finite_support

end ZCNF
