import ZF.ProofRules


namespace ZF

namespace Henkin
variable {T : Form → Prop} {p : Form}

theorem no_branch (b : Atom → Prop)
    (h : ∀ c, Rule T p c → ok b c) {Γ} (d : Closed T p Γ) :
    ¬ ∀ l ∈ Γ, yes b l := by
  induction d with
  | leaf r falsified =>
    intro bΓ
    obtain ⟨l,hl,hy⟩ := (ok_iff _ _).mp (h _ r)
    exact (yes_flip b l).mp (bΓ _ (falsified l hl)) hy
  | fork a _ _ ih jh =>
    intro bΓ
    by_cases ha : b a
    · apply ih
      rintro l hl
      rcases List.mem_cons.mp hl with rfl|h'
      · exact ha
      · exact bΓ l h'
    · apply jh
      rintro l hl
      rcases List.mem_cons.mp hl with rfl|h'
      · exact ha
      · exact bΓ l h'

variable {M : Type} [Nonempty M] (s : Str M) (u : Nat → M)

noncomputable def valG : Ground → M
  | .free i => u i
  | .zero => s.zero
  | .pair x y => s.pair (valG x) (valG y)
  | .witness i q n xs =>
      Classical.epsilon (fun a =>
        q.eval s (Function.update
          (fun j => if h : j < n then valG (xs ⟨j,h⟩) else u j) i a))

noncomputable def valV (v : Args) : Nat → M := valG s u ∘ read v

theorem valV_put (v : Args) (i : Nat) (x : Ground) :
    valV s u (put v i x) = Function.update (valV s u v) i (valG s u x) := by
  unfold valV
  rw [read_put, Function.comp_update]

theorem valV_start : valV s u start = u := by
  funext i
  simp [valV,read,start,valG]

theorem valG_witness (v : Args) (i : Nat) (q : Form) :
    valG s u (.witness i q v.1 v.2) =
    Classical.epsilon (fun a => q.eval s (Function.update (valV s u v) i a)) := by
  have he : valV s u v =
      fun j => if h : j < v.1 then valG s u (v.2 ⟨j,h⟩) else u j := by
    funext j
    by_cases hj : j < v.1 <;> simp [valV, read, hj, valG]
  rw [he, valG]

theorem valG_inst (v : Args) (x : Term) :
    valG s u (inst v x) = x.eval s (valV s u v) := by
  induction x with
  | var => rfl
  | zero => rfl
  | pair x y ih jh => rw [inst, valG, ih, jh, Term.eval]

def interp : Atom → Prop
  | .eq x y => valG s u x = valG s u y
  | .mem x y => s.mem (valG s u x) (valG s u y)
  | .val q v => q.eval s (valV s u v)

theorem interp_rule (hT : ∀ q, T q → ∀ v, q.eval s v)
    (hp : ¬ p.eval s u) (c : Clause) (hc : Rule T p c) : ok (interp s u) c := by
  classical
  cases hc with
  | deny => simpa [ok,yes,interp,valV_start] using hp
  | premise q v hq => simpa [ok,yes,interp] using hT q hq (valV s u v)
  | bot v => simp [ok,yes,interp,Form.eval]
  | refl x => simp [ok,yes,interp]
  | symm x y =>
    simp only [ok,yes,interp, Bool.false_eq_true, ↓reduceIte, or_false]
    exact or_iff_not_imp_left.mpr fun h => (not_not.mp h).symm
  | trans x y z =>
    simp only [ok,yes,interp, Bool.false_eq_true, ↓reduceIte, or_false]
    exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr
      fun h' => (not_not.mp h).trans (not_not.mp h')
  | pair x y a b =>
    simp only [ok,yes,interp, Bool.false_eq_true, ↓reduceIte, or_false]
    exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr
      fun h' => congrArg₂ s.pair (not_not.mp h) (not_not.mp h')
  | mem x y a b =>
    simp only [ok,yes,interp, Bool.false_eq_true, ↓reduceIte, or_false]
    apply or_iff_not_imp_left.mpr
    intro h
    apply or_iff_not_imp_left.mpr
    intro h'
    rw [not_not.mp h, not_not.mp h']
    grind
  | eqL | eqR | memL | memR =>
    simp only [ok,yes,interp,Form.eval,valG_inst, Bool.false_eq_true, ↓reduceIte, or_false]
    grind
  | impL | impR1 | impR2 =>
    simp only [ok,yes,interp,Form.eval, Bool.false_eq_true, ↓reduceIte, or_false]
    grind
  | exL i q v =>
    simp only [ok,yes,interp,Form.eval,valV_put,valG_witness,
      Bool.false_eq_true, ↓reduceIte, or_false]
    exact or_iff_not_imp_left.mpr fun h => Classical.epsilon_spec (not_not.mp h)
  | exR i q v x =>
    simp only [ok,yes,interp,Form.eval,valV_put,
      Bool.false_eq_true, ↓reduceIte, or_false]
    exact or_iff_not_imp_right.mpr fun h => ⟨valG s u x, not_not.mp h⟩

end Henkin

/-- Every derivation is valid under any interpretation of the two function
symbols, with no extensionality or well-foundedness presupposed. -/
theorem sound {T : Form → Prop} {p : Form} (h : Proves T p) :
    ∀ (M : Type) [Nonempty M] (s : Str M), (∀ q, T q → ∀ v, q.eval s v) → ∀ v, p.eval s v := by
  intro M _ s hT v
  apply Classical.byContradiction
  intro hp
  apply Henkin.no_branch (Henkin.interp s v) (Henkin.interp_rule s v hT hp) h
  intro l hl
  cases hl

end ZF
