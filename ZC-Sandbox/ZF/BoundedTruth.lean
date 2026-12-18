import ZF.Generate
import ZF.Truth
import ZF.CodeSound

/-!
In pure first-order ZC, canonical syntax, the assignment space, satisfaction
and context tables all exist for any admissible coding. The remaining model
existence premise concerns only a domain and relation with extensionality and
stratified comprehension. All statements include internally coded formulas
even in externally nonstandard models.
-/

namespace ZF.Code
open TreeRec Compile SetAx
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

variable {M : Type} (s : Str M)
def Canonical (H b : M) : Prop :=
  ∀ z, s.mem z b ↔ s.mem z H ∧ Fact s (Gen.raw s) z

def HasCodes : Prop :=
  ∃ H b, Good s H ∧ Canonical s H b ∧ Syntax s (store s b) H ∧
    Shift.NumInd s (store s b) ∧ Shift.StratInd s (store s b) ∧
    FmInd s (store s b) ∧ CtxInd s (store s b)

def HasTruth : Prop :=
  ∀ H b u r, Good s H → Canonical s H b → (∃ x, s.mem x u) →
    ∃ a t l, FullAssignments s b u a ∧ Assignments s (store s b) (tables s u r a t l) ∧
      Truth s (store s b) (tables s u r a t l)

def TablesExist : Prop := HasCodes s ∧ HasTruth s

def NeedRelation : Prop :=
  ∀ H b, Good s H → Canonical s H b →
    ∃ u r, (∃ x, s.mem x u) ∧
      ∀ a t l, FullAssignments s b u a → Truth s (store s b) (tables s u r a t l) →
        NFconditions (store s b) (tables s u r a t l)

def tablesSentence : Sentence TablesExist := by reify_fo
def relationSentence : Sentence NeedRelation := by reify_fo
theorem tables_closed : tablesSentence.form.Closed := by check_fo_closed
theorem relation_closed : relationSentence.form.Closed := by check_fo_closed

variable {s} {H b : M}
theorem canonicalFacts (h : CodeModels s) (hh : Good s H) (hb : Canonical s H b) :
    Syntax s (store s b) H ∧ Shift.NumInd s (store s b) ∧ Shift.StratInd s (store s b) ∧
      FmInd s (store s b) ∧ CtxInd s (store s b) := by
  have tree : Trees s H := ⟨hh.1,hh.2.1⟩
  rw [pack (h.free) tree.1 tree.2 (Gen.bounded tree) hb]
  exact ⟨Gen.syntax_raw h tree,Gen.numInd h tree,Gen.stratInd h tree,
    Gen.fmInd h tree,Gen.ctxInd h tree⟩

theorem canonicalCodes (h : CodeModels s) : HasCodes s := by
  obtain ⟨K,hK⟩ := existsGood h
  obtain ⟨B,hB⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x K ∧ Fact s (Gen.raw s) x := by
    code_sep h
  exact ⟨K,B,hK,hB,canonicalFacts h hK hB⟩

theorem allTruth (h : CodeModels s) : HasTruth s := by
  intro K B u r hh hb inh
  have sy := (canonicalFacts h hh hb).1
  obtain ⟨A,full⟩ := fullAssignments h sy u
  obtain ⟨T,L,tr⟩ := makeTruth h hh sy full inh r
  exact ⟨A,T,L,full,full_assign h sy full inh,tr⟩

theorem realize_relation (h : CodeModels s) (f : NeedRelation s) : InternalModel s := by
  obtain ⟨K,B,hk,can,sy,_⟩ := canonicalCodes h
  obtain ⟨u,r,inh,nf⟩ := f _ _ hk can
  obtain ⟨A,T,L,full,vls,tr⟩ := allTruth h K B u r hk can inh
  exact ⟨K,B,u,r,A,T,L,sy,vls,tr,nf A T L full tr⟩

def UniformTables := purify (guardAll tablesSentence.form)
def HasTables := purify (existsCoding tablesSentence.form)
def Realization := purify (existsCoding relationSentence.form)

theorem uniform_tables_is_sentence : PureForm UniformTables ∧ UniformTables.Closed := by
  exact ⟨purify_pure _,purify_closed
    ⟨existsCoding_closed (p:=neg tablesSentence.form) ⟨tables_closed,trivial⟩,trivial⟩⟩

theorem tables_is_sentence : PureForm HasTables ∧ HasTables.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed tables_closed)⟩

theorem realization_is_sentence : PureForm Realization ∧ Realization.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed relation_closed)⟩

theorem zc_tables : Proves PureZC HasTables := by
  apply (pure_iff (existsCoding tablesSentence.form)).mpr
  apply complete
  intro X _ r h v
  obtain ⟨H,G,a⟩ := exists_admissible h
  obtain ⟨t,i⟩ := a.interpret
  have m := i.core h a
  exact (existsCoding_iff tablesSentence v).mpr ⟨H,G,t,a,i,canonicalCodes m,allTruth m⟩

theorem zc_uniform_tables : Proves PureZC UniformTables := by
  apply (pure_iff (guardAll tablesSentence.form)).mpr
  apply complete
  intro X _ r h v hx
  let q : Sentence (fun t => ¬ TablesExist t) :=
    ⟨neg tablesSentence.form,fun t w => not_congr (tablesSentence.correct t w)⟩
  obtain ⟨H,G,t,a,i,n⟩ := (existsCoding_iff q (s:=r) v).mp hx
  have m := i.core h a
  exact n ⟨canonicalCodes m,allTruth m⟩

theorem zc_realization : Proves PureZC (.imp Realization BoundedModel) := by
  apply (pure_iff (.imp (existsCoding relationSentence.form) (existsCoding internalSentence.form))).mpr
  apply complete
  intro X _ r h v hf
  obtain ⟨H,G,t,a,i,f⟩ := (existsCoding_iff relationSentence v).mp hf
  exact (existsCoding_iff internalSentence v).mpr ⟨H,G,t,a,i,realize_relation (i.core h a) f⟩

theorem zc_relation_consistency : Proves PureZC (.imp Realization NFConsistency) := by
  apply complete
  intro X _ r h v hf
  exact sound zc_soundness X r h v (sound zc_realization X r h v hf)

end ZF.Code
