import ZCNF
import Numbered
import LogicalTests
import NamedTranslation
import FiniteWitness

/-! Only this audit module imports the conclusion under review. -/
namespace EncodingAudit
open ZF ZF.Code ZF.Code.Finite ZF.Code.Finite.Numbered ZF.Code.Compile ZF.SetAx
open Direct.DB
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

theorem zc_numbered : Proves PureZC NoNumberedProof := by
  apply complete
  intro M _ s h v
  exact ((evBic _ _).mp (sound zc_numbered_iff M s h v)).mp
    (sound ZCNF.zc_con_nf M s h v)

def AllNumbered := purify (guardAll sentence.form)
theorem all_pure : PureForm AllNumbered ∧ AllNumbered.Closed :=
  ⟨purify_pure _,purify_closed
    ⟨existsCoding_closed (p:=neg sentence.form) ⟨sentence_closed,trivial⟩,trivial⟩⟩

theorem all_iff {M : Type} {s : Str M} (h : Models s) (v : Nat → M) :
    AllNumbered.eval s v ↔
    ∀ H G t, Admissible s H G → Interprets s H G t → NoProofs t := by
  rw [AllNumbered,eval_purify h.defined]
  let q : Sentence (fun t => ¬ NoProofs t) :=
    ⟨neg sentence.form,fun t w => not_congr (sentence.correct t w)⟩
  change (¬ (existsCoding q.form).eval s v) ↔ _
  rw [existsCoding_iff q]
  constructor
  · intro no H G t a i
    exact Classical.byContradiction fun e => no ⟨H,G,t,a,i,e⟩
  · rintro ok ⟨H,G,t,a,i,n⟩
    exact n (ok H G t a i)

/-- The universal version uses the repository's all-codings theorem. -/
theorem zc_all_numbered : Proves PureZC AllNumbered := by
  apply complete
  intro M _ r hr v
  obtain ⟨u,e,h⟩ := PureModels.expand hr
  apply (Erase.pure_eval e all_pure.1).mpr
  apply (all_iff h v).mpr
  intro H G t a i
  apply (Numbered.each_coding h a i).mp
  apply (trace_iff (codeSpace h a i)).mpr
  rintro ⟨D,d,w,f,g⟩
  exact (Bridge.all_iff h v).mp (sound ZCNF.zc_all_codings M u h.reduct v)
    H G t a i w ⟨D,d,f,g⟩

theorem checked_iff_forced {M : Type} {s : Str M} (fr : Free s)
    (Γ : List Formula) (p : Formula) :
    (∃ d : FiniteWitness.Tree, d.accepts Γ p = true) ↔
    (∀ r : Data M, Closed s r → r.pr (ctxCode s Γ) (fmCode s p)) :=
  (FiniteWitness.derives_iff Γ p).symm.trans (derivation_iff_forced fr Γ p)

theorem named_checked {Γ : List NamedAudit.Wff} {p : NamedAudit.Wff} (d : NamedAudit.ND Γ p) :
    ∃ w : FiniteWitness.Tree, w.accepts (Γ.map (NamedAudit.Wff.toDB id)) (p.toDB id) = true :=
  (FiniteWitness.derives_iff _ _).mp (NamedAudit.translate d id)

theorem relative (h : ¬ ZF.Proves ZF.PureZC .bot) : ¬ NamedAudit.ND [] .bot :=
  fun d => h (refutation_transfer ZCNF.zc_con_nf (NamedAudit.refutation d))

#check ZCNF.zc_con_nf
#check ZCNF.zc_single_fragment
#check zc_numbered_iff
#check zc_numbered
#check zc_all_numbered
#print axioms ZCNF.zc_con_nf
#print axioms checked_iff_forced
#print axioms named_checked
#print axioms relative
#print axioms zc_numbered
#print axioms zc_all_numbered
end EncodingAudit
