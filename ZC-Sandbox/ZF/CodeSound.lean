import ZF.BoundedNF

/-!
Internal non-vacuity and uniformity of the coding. A choice of coding
whose carrier is the second power set of the natural numbers is constructed
in PairExistence. Every admissible coding permits the proof of soundness.
-/
namespace ZF.Code
open SetAx Function Compile
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Existence of H and G giving a binary injection on H avoiding zero. -/
def codingSentence : Sentence (fun s => ∃ H G, Admissible s H G) := by reify_fo
theorem coding_closed : codingSentence.form.Closed := by check_fo_closed
def CodingExists := purify codingSentence.form
theorem coding_is_sentence : PureForm CodingExists ∧ CodingExists.Closed :=
  ⟨purify_pure _,purify_closed coding_closed⟩

theorem zc_coding : Proves PureZC CodingExists := by
  apply (pure_iff codingSentence.form).mpr
  apply complete
  intro X _ r h v
  exact (codingSentence.correct r v).mpr (exists_admissible h)

def localSound : Form := .imp internalSentence.form conSentence.form
def guardAll (p : Form) : Form := neg (existsCoding (neg p))
def UniformSoundness : Form := purify (guardAll localSound)

theorem uniform_is_sentence : PureForm UniformSoundness ∧ UniformSoundness.Closed := by
  refine ⟨purify_pure _,purify_closed ?_⟩
  exact ⟨existsCoding_closed (p:=neg localSound)
    ⟨⟨internal_closed,con_closed⟩,trivial⟩,trivial⟩

variable {M : Type} {s : Str M}

/-- A pure first-order universal statement. A coding of the internal
model is also a coding of the database, with the same parameters. -/
theorem uniform_iff (h : Models s) (v : Nat → M) :
    UniformSoundness.eval s v ↔
    (∀ H G t, Admissible s H G → Interprets s H G t → InternalModel t → ConNF t) := by
  rw [UniformSoundness,eval_purify h.defined]
  let q : Sentence (fun t => ¬ (InternalModel t → ConNF t)) :=
    ⟨neg localSound,fun r w => not_congr
      (imp_congr (internalSentence.correct r w) (conSentence.correct r w))⟩
  change (¬ (existsCoding q.form).eval s v) ↔ _
  rw [existsCoding_iff q]
  constructor
  · intro hn H G t a i m
    exact Classical.byContradiction fun n => hn ⟨H,G,t,a,i,fun k => n (k m)⟩
  · rintro f ⟨H,G,t,a,i,k⟩
    exact k (f H G t a i)

theorem zc_uniform_soundness : Proves PureZC UniformSoundness := by
  apply complete
  intro X _ s h v
  obtain ⟨r,e,hr⟩ := PureModels.expand h
  apply (Erase.pure_eval e uniform_is_sentence.1).mpr
  exact (uniform_iff hr _).mpr (fun _ _ _ => interpreted_consistency hr)

theorem zc_coding_and_soundness :
    Proves PureZC CodingExists ∧ Proves PureZC UniformSoundness ∧
    Proves PureZC (.imp BoundedModel NFConsistency) :=
  ⟨zc_coding,zc_uniform_soundness,zc_soundness⟩

end ZF.Code
