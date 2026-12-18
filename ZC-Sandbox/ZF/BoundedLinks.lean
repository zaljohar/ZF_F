import ZF.BoundedTruth
import ZF.Shift
import ZF.Iterate
import ZF.TypedUnique

/-!
Pure first-order reduction via typed links with one simultaneous shift.
The input relation acts on a single carrier with one edge table indexed by
ordered pairs of internal levels. The power table of the shift, syntax,
labels, assignments and evaluations are all constructed in ZC.
-/

namespace ZF.Code
open TreeRec Compile
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

/-- Given arbitrary input links, use the least labelling relation and
the compositional truth clauses. Only adjacent comprehension is needed
once one common shift has been obtained. -/
def TypedRequirement (H b u E : M) : Prop :=
  ∀ a L T, FullAssignments s b u a → ExactLab s b H L →
    Shift.Evaluation s (store s b) (tables s u s.zero a s.zero s.zero)
      (Shift.read s E s.zero L T) →
    Shift.TypedTheory s (store s b) (tables s u s.zero a s.zero s.zero)
      (Shift.read s E s.zero L T)

def NeedLinks : Prop :=
  ∀ H b, Good s H → Canonical s H b →
    ∃ u E f, (∃ x, s.mem x u) ∧ Iter.Permutation s u f ∧ Iter.ShiftLaw s b u E f ∧
      TypedRequirement s H b u E

def HasTypedEvaluation : Prop :=
  ∀ H b u E, Good s H → Canonical s H b → ∃ a L T,
    FullAssignments s b u a ∧ ExactLab s b H L ∧
    Shift.Evaluation s (store s b) (tables s u s.zero a s.zero s.zero) (Shift.read s E s.zero L T)

def typedSentence : Sentence HasTypedEvaluation := by reify_fo
theorem typed_closed : typedSentence.form.Closed := by check_fo_closed

def linksSentence : Sentence NeedLinks := by reify_fo
theorem links_closed : linksSentence.form.Closed := by check_fo_closed

def TypedEvaluation := purify (existsCoding typedSentence.form)
def LinkExistence := purify (existsCoding linksSentence.form)

theorem typed_is_sentence : PureForm TypedEvaluation ∧ TypedEvaluation.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed typed_closed)⟩

theorem links_is_sentence : PureForm LinkExistence ∧ LinkExistence.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed links_closed)⟩

def LinkWitnesses : Prop :=
  ∃ H b u E f a L T, Good s H ∧ Canonical s H b ∧ (∃ x, s.mem x u) ∧
    Iter.Permutation s u f ∧ Iter.ShiftLaw s b u E f ∧ FullAssignments s b u a ∧
    ExactLab s b H L ∧ TypedTruth s b u a E L T ∧ TypedConditions s b u a E L T

def witnessSentence : Sentence LinkWitnesses := by reify_fo
theorem witnessClosed : witnessSentence.form.Closed := by check_fo_closed

def WitnessExistence : Form := purify (existsCoding witnessSentence.form)
theorem witness_is_sentence : PureForm WitnessExistence ∧ WitnessExistence.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed witnessClosed)⟩

variable {s} {H K b c' u a a' E : M}

theorem good_unique (h : CodeModels s) (hH : Good s H) (hK : Good s K) : H = K :=
  h.ext fun z => ⟨hH.2.2.2 K hK.1 hK.2.1 z,hK.2.2.2 H hH.1 hH.2.1 z⟩

theorem canonical_unique (h : CodeModels s) (hb : Canonical s H b) (hc : Canonical s H c') :
    b = c' := h.ext fun z => (hb z).trans (hc z).symm

theorem FullAssignments.unique (h : CodeModels s)
    (ha : FullAssignments s b u a) (ha' : FullAssignments s b u a') : a = a' :=
  h.ext fun z => (ha z).trans (ha' z).symm

theorem typed_requirement_iff (h : CodeModels s) (good : Good s H)
    (sy : Syntax s (store s b) H) :
    TypedRequirement s H b u E ↔ ∃ a L T,
      FullAssignments s b u a ∧ ExactLab s b H L ∧
      TypedTruth s b u a E L T ∧ TypedConditions s b u a E L T := by
  constructor
  · intro req
    obtain ⟨A,full⟩ := fullAssignments h sy u
    obtain ⟨L,T,hl,ev⟩ := typedTables h good sy full E
    exact ⟨A,L,T,full,hl,ev,req A L T full hl ev⟩
  · rintro ⟨A,L,T,full,hl,ev,th⟩ a L' T' fa hl' ev'
    obtain rfl := FullAssignments.unique h full fa
    exact (typed_invariant h sy full hl ev hl' ev').mp th

theorem links_iff_witnesses (h : CodeModels s) : NeedLinks s ↔ LinkWitnesses s := by
  constructor
  · intro links
    obtain ⟨H,b,good,hb,sy,_⟩ := canonicalCodes h
    obtain ⟨u,E,f,inh,perm,law,req⟩ := links H b good hb
    obtain ⟨a,L,T,rest⟩ := (typed_requirement_iff h good sy).mp req
    exact ⟨H,b,u,E,f,a,L,T,good,hb,inh,perm,law,rest⟩
  · rintro ⟨H,b,u,E,f,a,L,T,good,hb,inh,perm,law,rest⟩ K d hK hd
    obtain rfl := good_unique h good hK
    obtain rfl := canonical_unique h hb hd
    exact ⟨u,E,f,inh,perm,law,(typed_requirement_iff h good (canonicalFacts h good hb).1).mpr
      ⟨a,L,T,rest⟩⟩

theorem arbitraryTypedEvaluation (h : CodeModels s) : HasTypedEvaluation s := by
  intro H b u E hh hc
  have hs := (canonicalFacts h hh hc).1
  obtain ⟨a,full⟩ := fullAssignments h hs u
  obtain ⟨L,T,el,ev⟩ := typedTables h hh hs full E
  exact ⟨a,L,T,full,el,ev⟩

theorem zc_typed_evaluation : Proves PureZC TypedEvaluation := by
  apply (pure_iff (existsCoding typedSentence.form)).mpr
  apply complete
  intro X _ r h v
  obtain ⟨H,G,a⟩ := exists_admissible h
  obtain ⟨t,i⟩ := a.interpret
  exact (existsCoding_iff typedSentence v).mpr ⟨H,G,t,a,i,arbitraryTypedEvaluation (i.core h a)⟩

theorem zc_links_iff_witnesses :
    Proves PureZC (SetAx.bic LinkExistence WitnessExistence) := by
  apply (pure_iff (SetAx.bic (existsCoding linksSentence.form)
    (existsCoding witnessSentence.form))).mpr
  apply complete
  intro X _ r h v
  rw [SetAx.evBic,existsCoding_iff linksSentence,existsCoding_iff witnessSentence]
  constructor
  · rintro ⟨H,G,t,a,i,l⟩
    exact ⟨H,G,t,a,i,(links_iff_witnesses (i.core h a)).mp l⟩
  · rintro ⟨H,G,t,a,i,w⟩
    exact ⟨H,G,t,a,i,(links_iff_witnesses (i.core h a)).mpr w⟩

/-- One erased relation works simultaneously for all admissible valuations
and compositional truth tables. -/
theorem links_to_relation (h : CodeModels s) (hL : NeedLinks s) : NeedRelation s := by
  intro K d good can
  obtain ⟨hs,ni,si,_⟩ := canonicalFacts h good can
  obtain ⟨u,E,f,inh,perm,law,theory⟩ := hL K d good can
  obtain ⟨F,r,iteration⟩ := Iter.build h hs perm law
  refine ⟨u,r,inh,?_⟩
  intro a t l full tr
  obtain ⟨L,T,el,ev⟩ := typedTables h good hs full E
  have th := theory a L T full el ev
  obtain ⟨pw,lk⟩ := iteration a t l L T
  have va := full_assign (r := r) (t := t) (l := l) h hs full inh
  have vl := full_liftable h hs full ni pw lk
  have allK := Shift.powers_all h hs ni pw lk
  have allP := Shift.good_all (t := Shift.read s E F L T) hs va tr ev allK si (Shift.separate_good h K d u r a t l E F L T)
  exact Shift.erase hs va lk allK vl th allP

theorem zc_links_to_relation : Proves PureZC (.imp LinkExistence Realization) := by
  apply (pure_iff (.imp (existsCoding linksSentence.form) (existsCoding relationSentence.form))).mpr
  apply complete
  intro X _ r h v hf
  obtain ⟨H,G,t,a,i,f⟩ := (existsCoding_iff linksSentence v).mp hf
  exact (existsCoding_iff relationSentence v).mpr ⟨H,G,t,a,i,links_to_relation (i.core h a) f⟩

theorem zc_links_to_consistency : Proves PureZC (.imp LinkExistence NFConsistency) := by
  apply complete
  intro X _ r h v hf
  exact sound zc_relation_consistency X r h v (sound zc_links_to_relation X r h v hf)

theorem zc_witnesses_to_consistency : Proves PureZC (.imp WitnessExistence NFConsistency) := by
  apply complete
  intro X _ r h v hf
  have e := (SetAx.evBic _ _).mp (sound zc_links_iff_witnesses X r h v)
  exact sound zc_links_to_consistency X r h v (e.mpr hf)

theorem finite_reduction :
    ∃ A : List Form, (∀ q ∈ A, PureZC q) ∧
      Proves (fun q => q ∈ A) (.imp LinkExistence NFConsistency) :=
  zc_links_to_consistency.finite_support

end ZF.Code
