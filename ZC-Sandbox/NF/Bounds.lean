import NF.EachBound
import NF.External

/-!
# Finite cutoffs in first-order Zermelo set theory with Choice

For every ordinary natural n, a first-order ZC derivation excludes all
refutation certificates of tree depth at most n in every admissible coding.
The bound concerns the entire certificate, including its formula and
context codes. The quantifier over n in each_bound is external.
The equivalence nonstandard_gap is discharged in ZF.Conclusion.
-/
namespace ZF.Code.Finite
open Compile SetAx Direct.DB

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

variable {M : Type} {s t : Str M} {H G : M}

theorem codeSpace (h : Models s) (a : Admissible s H G)
    (i : Interprets s H G t) : CodeSpace t where
  free := i.free h a
  empty := by rw [i.1,i.2.1]; exact h.empty
  binUnion := by rw [i.1]; exact h.binUnion
  adjoin := by rw [i.1]; exact h.adjoin
  sep := Compile.sep i h
  bound := ⟨H,i.closed a⟩

/-- A finite formula at each depth, with the depth expressed by
nesting pair decompositions. -/
def denied (n : Nat) : Sentence (fun s => ¬ ∀ u, Depth s n u → ¬ Refutes s u) :=
  ⟨neg (noShortTrace n),fun s v => not_congr (short_correct n s v)⟩

/-- No choice of coding system admits a refutation within the cutoff. -/
def NoDepth (n : Nat) : Form := purify (neg (existsCoding (denied n).form))

theorem depth_sentence (n : Nat) : PureForm (NoDepth n) ∧ (NoDepth n).Closed :=
  ⟨purify_pure _,purify_closed
    ⟨existsCoding_closed (p := (denied n).form) ⟨short_closed n,trivial⟩,trivial⟩⟩

theorem depth_iff (h : Models s) (n : Nat) (v : Nat → M) :
    (NoDepth n).eval s v ↔
      ∀ H G t, Admissible s H G → Interprets s H G t →
        ∀ u, Depth t n u → ¬ Refutes t u := by
  rw [NoDepth,eval_purify h.defined,evNeg,existsCoding_iff (denied n)]
  constructor
  · intro hn K g r a i
    exact Classical.byContradiction (fun bad => hn ⟨K,g,r,a,i,bad⟩)
  · rintro ok ⟨K,g,r,a,i,bad⟩
    exact bad (ok K g r a i)

/-- For every external depth, obtain an actual derivation in pure ZC. -/
theorem each_bound (hn : ¬ Derives [] .bot) (n : Nat) :
    Proves PureZC (NoDepth n) := by
  apply (pure_iff _).mpr
  apply complete
  intro N _ r hr v
  apply (eval_purify (Models.defined hr) v _).mp
  apply (depth_iff hr n v).mpr
  intro K g u hK hu
  exact (short_correct n u v).mp (each_standard_bound (codeSpace hr hK hu) hn n v)

/-- Equivalence of the stored consistency statement to the absence
of a certificate in the model's own least set of pair trees. -/
def traceSentence : Sentence NoTrace := by reify_fo
theorem trace_closed : traceSentence.form.Closed := by check_fo_closed
def NoRefutation := purify (existsCoding traceSentence.form)
theorem trace_pure : PureForm NoRefutation ∧ NoRefutation.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed trace_closed)⟩

theorem internal_trace_iff (h : Models s) (v : Nat → M) :
    NFConsistency.eval s v ↔ NoRefutation.eval s v := by
  rw [nf_consistency_iff h,NoRefutation,eval_purify h.defined,existsCoding_iff traceSentence]
  constructor
  · rintro ⟨K,g,r,a,i,c⟩
    exact ⟨K,g,r,a,i,(trace_iff (codeSpace h a i)).mp c⟩
  · rintro ⟨K,g,r,a,i,c⟩
    exact ⟨K,g,r,a,i,(trace_iff (codeSpace h a i)).mpr c⟩

theorem zc_trace_iff : Proves PureZC (bic NFConsistency NoRefutation) := by
  apply complete
  intro N _ r hr v
  apply (evBic _ _).mpr
  obtain ⟨u,e,h⟩ := PureModels.expand hr
  exact (Erase.pure_eval e consistency_pure).trans
    ((internal_trace_iff h v).trans (Erase.pure_eval e trace_pure.1).symm)

/-- For every ZC model, some admissible coding must work for all its
internally finite trees that escape every external depth bound. -/
def NoNonstandardTrace : Prop :=
  ∀ (N : Type) (r : Str N), Models r → ∃ H G u, Admissible r H G ∧
    Interprets r H G u ∧ ∀ w, (∀ n, ¬ Depth u n w) → ¬ Refutes u w

theorem nonstandard_gap (hn : ¬ Derives [] .bot) :
    Proves PureZC NFConsistency ↔ NoNonstandardTrace := by
  constructor
  · intro proof N r hr
    let _ : Nonempty N := ⟨r.zero⟩
    obtain ⟨K,g,u,a,i,c⟩ := (nf_consistency_iff hr _).mp
      (sound proof N r hr.reduct (fun _ => r.zero))
    refine ⟨K,g,u,a,i,?_⟩
    rintro w _ ⟨D,d,wd,p⟩
    exact (trace_iff (codeSpace hr a i)).mp c ⟨D,d,w,wd,p⟩
  · intro rem
    apply complete
    intro N _ r hr v
    obtain ⟨r',e,h⟩ := PureModels.expand hr
    apply (Erase.pure_eval e consistency_pure).mpr
    obtain ⟨K,g,u,a,i,nonstd⟩ := rem N r' h
    refine (nf_consistency_iff h _).mpr ⟨K,g,u,a,i,?_⟩
    apply (trace_iff (codeSpace h a i)).mpr
    rintro ⟨D,d,w,wd,p⟩
    apply nonstd w _ ⟨D,d,wd,p⟩
    intro n small
    exact hn (certificate_derivation (codeSpace h a i)
      (generated_iff_depth.mpr ⟨n,small⟩) p)

/-- A failure gives a single ZC model in which *every* admissible
coding has a nonstandard certificate. Admissible codings always exist. -/
theorem obstruction (hn : ¬ Derives [] .bot) (no : ¬ Proves PureZC NFConsistency) :
    ∃ (N : Type) (r : Str N), Models r ∧ (∃ H G, Admissible r H G) ∧
      ∀ H G u, Admissible r H G → Interprets r H G u →
        ∃ w, (∀ n, ¬ Depth u n w) ∧ Refutes u w := by
  apply Classical.byContradiction
  intro contra
  apply no
  apply (nonstandard_gap hn).mpr
  intro N r h
  apply Classical.byContradiction
  intro bad
  apply contra
  refine ⟨N,r,h,exists_admissible h,?_⟩
  intro K g u a i
  apply Classical.byContradiction
  intro safe
  exact bad ⟨K,g,u,a,i,fun w hw ref => safe ⟨w,hw,ref⟩⟩

end ZF.Code.Finite
