import ZF.NormFormula

/-!
# A pure first-order ZC reduction to a family of assignment predicates

The hypothesis uses no truth table, satisfaction clauses, stratification
relation or NF proof predicate in the proposed algebra. The number codes
are those of canonical internal syntax. All inductions over codes have
already been discharged by the normalization theorem.
-/
namespace ZF.Code.Norm
open TreeRec Compile SetAx Lift
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

def NeedAlgebra : Prop :=
  ∀ H b, Good s H → Canonical s H b →
    ∃ u r Z F, (∃ x, s.mem x u) ∧ Extensional s u r ∧ Levels s b u r Z F ∧
      ∀ a, FullAssignments s b u a → ∃ C, Algebra s b u r a Z C

def algebraSentence : Sentence NeedAlgebra := by reify_fo

theorem algebra_closed : algebraSentence.form.Closed := by check_fo_closed

def AlgebraExistence := purify (existsCoding algebraSentence.form)

theorem algebra_is_sentence : PureForm AlgebraExistence ∧ AlgebraExistence.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed algebra_closed)⟩

variable {s}

theorem toRelation (z : CodeModels s) (h : NeedAlgebra s) : NeedRelation s := by
  intro H b hh hb
  obtain ⟨hs,ni,si,_⟩ := canonicalFacts z hh hb
  obtain ⟨u,r,Z,F,inh,ext,hp,cls⟩ := h H b hh hb
  refine ⟨u,r,inh,?_⟩
  intro a t l full ht
  obtain ⟨C,alg⟩ := cls _ full
  exact normalize z hs ni si full inh ht ext hp alg

theorem zc_algebra_realization : Proves PureZC (.imp AlgebraExistence Realization) := by
  apply (pure_iff (.imp (existsCoding algebraSentence.form) (existsCoding relationSentence.form))).mpr
  apply complete
  intro X _ r h v hf
  obtain ⟨H,G,t,a,i,f⟩ := (existsCoding_iff algebraSentence v).mp hf
  exact (existsCoding_iff relationSentence v).mpr ⟨H,G,t,a,i,toRelation (i.core h a) f⟩

theorem zc_algebra_consistency : Proves PureZC (.imp AlgebraExistence NFConsistency) := by
  apply complete
  intro X _ r h v hf
  exact sound zc_relation_consistency X r h v (sound zc_algebra_realization X r h v hf)

end ZF.Code.Norm
