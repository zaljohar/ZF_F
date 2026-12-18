import NF.Embed
import ZF.TheoryPure
import ZF.BoundedNF
import ZF.ProofSupport

/-!
An actual NF refutation makes the purified consistency sentence false
in every pure ZC model. The syntax here is the de Bruijn calculus in
NF/Calculus.lean, with its own constructors for all deductions. The
proof is valid even for externally ill-founded models. It provides
the one direction needed for refutation transfer.
-/
namespace ZF.Code

theorem refutation_falsifies {M : Type} {s : Str M} (h : PureModels s)
    (bad : Direct.DB.Derives [] .bot) (v : Nat → M) :
    ¬ NFConsistency.eval s v := by
  intro yes
  obtain ⟨t,eq,ht⟩ := h.expand
  have ev := (Erase.pure_eval eq consistency_pure).mp yes
  obtain ⟨H,G,r,a,i,c⟩ := (nf_consistency_iff ht v).mp ev
  exact c.external (i.free ht a) bad

theorem refutation_negation (bad : Direct.DB.Derives [] .bot) :
    Proves PureZC (.imp NFConsistency .bot) := by
  apply complete
  intro M _ s h v
  exact refutation_falsifies h bad v

theorem refutation_transfer (certificate : Proves PureZC NFConsistency)
    (bad : Direct.DB.Derives [] .bot) : Proves PureZC .bot := by
  apply complete
  intro M _ s h v
  exact refutation_falsifies h bad v (sound certificate M s h v)

theorem finite_refutation_transfer (certificate : Proves PureZC NFConsistency)
    (bad : Direct.DB.Derives [] .bot) :
    ∃ A : List Form, (∀ q ∈ A, PureZC q) ∧ Proves (fun q => q ∈ A) .bot :=
  (refutation_transfer certificate bad).finite_support

end ZF.Code
