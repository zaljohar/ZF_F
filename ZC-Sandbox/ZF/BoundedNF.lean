import ZF.CompilePair
import ZF.PairExistence
import ZF.Soundness

/-!
An internal reduction for Zermelo set theory with Choice. Both formulas
use a set of codes closed under an injective pairing, not the unbounded
tree of iterated Kuratowski pairs. All object-level variables range over
the domain of an arbitrary first-order model, including nonstandard syntax.
The theorem zc_soundness is conditional on the internal model sentence.
-/

namespace ZF.Code
open SetAx Function
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Compile

def admissibleRelation : Relation 3 (fun s v => Admissible s (v 1) (v 2)) := by reify_fo

theorem admissible_scoped : admissibleRelation.form.scoped (fun i => i < 3) := by
  unfold admissibleRelation Quote.relation
  exact Quote.Tree.compile_scoped (by rfl) (fun i hi => hi)

/-- Slot 0 is a dummy, uniformly bound in all sentences. -/
def existsCoding (p : Form) : Form :=
  .ex 0 (.ex 1 (.ex 2 (both admissibleRelation.form (translate p))))

theorem existsCoding_closed {p : Form} (hp : p.Closed) : (existsCoding p).Closed := by
  let w := fun i : Nat => i = 2 ∨ i = 1 ∨ i = 0 ∨ False
  have hw : ∀ i, i < 3 → w i := by intro i hi; unfold w; omega
  have h1 : admissibleRelation.form.scoped w := by
    have ew : (fun i : Nat => i < 3) = w := by
      funext i
      apply propext
      refine ⟨hw i, ?_⟩
      rintro (rfl|rfl|rfl|h)
      all_goals first | decide | contradiction
    exact ew ▸ admissible_scoped
  have h2 := translate_scoped (w:=w) (u:=fun _ => False) hp
    (fun _ h => h.elim) (hw 1 (by decide)) (hw 2 (by decide))
  exact ⟨⟨h1,⟨h2,trivial⟩⟩,trivial⟩

variable {M : Type} {s : Str M}
theorem existsCoding_iff {P : {X : Type} → Str X → Prop} (p : Sentence P)
    (v : Nat → M) :
    (existsCoding p.form).eval s v ↔
      ∃ H G t, Admissible s H G ∧ Interprets s H G t ∧ P t := by
  simp only [existsCoding,Form.eval,evBoth,admissibleRelation.correct,
    update_self,update_of_ne (show 1 ≠ 2 by decide)]
  constructor
  · rintro ⟨x,H,G,h,he⟩
    obtain ⟨t,i⟩ := h.interpret
    exact ⟨H,G,t,h,i,(p.correct t _).mp ((eval i _ (by simp) (by simp)).mp he)⟩
  · rintro ⟨H,G,t,h,i,he⟩
    refine ⟨s.zero,H,G,h,?_⟩
    exact (eval i _ (by simp) (by simp)).mpr ((p.correct t _).mpr he)

end Compile
open Compile

/-- A closed pure sentence asserting existence of an internal NF model,
with syntax, assignment, satisfaction and comprehension tables. -/
def BoundedModel := purify (existsCoding internalSentence.form)

/-- A closed pure sentence asserting that a set of tagged judgements
is closed under the NF rules and omits falsity from the empty context. -/
def NFConsistency := purify (existsCoding conSentence.form)

theorem bounded_pure : PureForm BoundedModel := purify_pure _
theorem bounded_closed : BoundedModel.Closed := purify_closed (existsCoding_closed internal_closed)
theorem consistency_pure : PureForm NFConsistency := purify_pure _
theorem consistency_closed : NFConsistency.Closed := purify_closed (existsCoding_closed con_closed)

variable {M : Type} {s t : Str M} {H G : M}

theorem nf_consistency_iff (h : Models s) (v : Nat → M) :
    NFConsistency.eval s v ↔ ∃ H G t, Admissible s H G ∧ Interprets s H G t ∧ ConNF t :=
  (eval_purify h.defined v _).trans (existsCoding_iff conSentence v)

theorem bounded_iff (h : Models s) (v : Nat → M) :
    BoundedModel.eval s v ↔ ∃ H G t, Admissible s H G ∧ Interprets s H G t ∧ InternalModel t :=
  (eval_purify h.defined v _).trans (existsCoding_iff internalSentence v)

theorem interpreted_consistency (h : Models s) (a : Admissible s H G)
    (i : Interprets s H G t) (m : InternalModel t) : ConNF t := by
  apply free_consistency (i.free h a) m
  intro K b u r A T L
  let v : Nat → M
    | 1 => b
    | 2 => u
    | 3 => r
    | 4 => A
    | 5 => T
    | 6 => L
    | _ => s.zero
  obtain ⟨B,hB⟩ := Compile.sep i h K invariantRelation.form v
  exact ⟨B,fun x => (hB x).trans (and_congr Iff.rfl (invariantRelation.correct t _))⟩

/-- A first-order proof of the model-to-consistency implication.
The antecedent and consequent can use the very same pair coding. -/
theorem zc_soundness : Proves PureZC (.imp BoundedModel NFConsistency) := by
  apply (pure_iff (.imp (existsCoding internalSentence.form) (existsCoding conSentence.form))).mpr
  apply complete
  intro X _ r h v hm
  obtain ⟨H,G,t,a,i,m⟩ := (existsCoding_iff internalSentence v).mp hm
  exact (existsCoding_iff conSentence v).mpr ⟨H,G,t,a,i,interpreted_consistency h a i m⟩

theorem zc_finish (m : Proves PureZC BoundedModel) : Proves PureZC NFConsistency := by
  apply complete
  intro X _ r h v
  exact sound zc_soundness X r h v (sound m X r h v)

end ZF.Code
