import ZF.Bridge
import NF.Bounds

/-!
# All admissible codings, with no depth bound

The same finite basis is recoded using the given pair operation. In
particular, changing the coding cannot hide a refutation.
-/
namespace ZF.Bridge
open Code Code.Compile Code.Finite SetAx
variable {M : Type} {s t : Str M} {H G : M}
set_option maxRecDepth 60000
set_option maxHeartbeats 15000000

theorem modelsEverywhere (h : Models s) (w : hasBasis s)
    (a : Admissible s H G) (i : Interprets s H G t) : InternalModel t := by
  obtain ⟨u,r,v⟩ := w
  obtain ⟨r',w'⟩ := Lift.recode h a i v
  exact realize_relation (i.core h a) (Norm.basisToRelation (i.core h a) w')

theorem omitEverywhere (h : Models s) (w : hasBasis s)
    (a : Admissible s H G) (i : Interprets s H G t) :
    ∀ u, ¬ Refutes t u := by
  have c := interpreted_consistency h a i (modelsEverywhere h w a i)
  rintro u ⟨D,d,f,g⟩
  exact (con_iff (codeSpace h a i) d).mp c ⟨u,f,g⟩

def NoCertificate (s : Str M) := ∀ u, ¬ Refutes s u
def allSentence : Sentence NoCertificate := by reify_fo
theorem all_closed : allSentence.form.Closed := by check_fo_closed
def AllCodings := purify (guardAll allSentence.form)
theorem all_pure : PureForm AllCodings ∧ AllCodings.Closed :=
  ⟨purify_pure _,purify_closed
    ⟨existsCoding_closed (p:=neg allSentence.form) ⟨all_closed,trivial⟩,trivial⟩⟩

theorem all_iff (h : Models s) (v : Nat → M) :
    AllCodings.eval s v ↔
    ∀ H G t, Admissible s H G → Interprets s H G t → ∀ u, ¬ Refutes t u := by
  rw [AllCodings,eval_purify h.defined]
  let q : Sentence (fun t => ¬ NoCertificate t) :=
    ⟨neg allSentence.form,fun t w => not_congr (allSentence.correct t w)⟩
  change (¬ (existsCoding q.form).eval s v) ↔ _
  rw [existsCoding_iff q]
  constructor
  · intro no H G t a i
    exact Classical.byContradiction fun e => no ⟨H,G,t,a,i,e⟩
  · rintro ok ⟨H,G,t,a,i,n⟩
    exact n (ok H G t a i)

theorem zc_basis_all : Proves PureZC (.imp Basis AllCodings) := by
  apply (pure_iff (.imp basisSentence.form (guardAll allSentence.form))).mpr
  apply complete
  intro M _ s h v b
  apply (eval_purify (Models.defined h) v _).mp
  exact (all_iff h v).mpr fun _ _ _ => omitEverywhere h ((basisSentence.correct s v).mp b)

theorem zc_basis_model : Proves PureZC (.imp Basis BoundedModel) :=
  chain zc_basis_algebra (chain Norm.zc_algebra_realization zc_realization)

theorem applyProof {p q : Form} (f : Proves PureZC (.imp p q)) (g : Proves PureZC p) :
    Proves PureZC q := by
  apply complete
  intro M _ s h v
  exact sound f M s h v (sound g M s h v)

theorem basis_in (p : Proves PureZC Basis) (h : Models s) : hasBasis s := by
  letI : Nonempty M := ⟨s.zero⟩
  have q := (pure_iff basisSentence.form).mp p
  exact (basisSentence.correct s (fun _ => s.zero)).mp (sound q M s h _)

end ZF.Bridge
