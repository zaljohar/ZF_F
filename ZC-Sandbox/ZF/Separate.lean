import ZF.Quote
import ZF.Theory

/-!
Use a first-order certificate to instantiate the Separation scheme of ZC.
An arbitrary external predicate may not be used without its certificate.
-/
namespace ZF
open Function

variable {M : Type} {s : Str M} (h : Models s) {n : Nat}
  {P : {X : Type} → Str X → (Nat → X) → Prop}

include h

theorem separate (q : Relation n P) (A : M) (v : Nat → M) :
    ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ P s (update v 0 x) := by
  obtain ⟨B,hB⟩ := h.sep A q.form v
  exact ⟨B,fun x => (hB x).trans (and_congr_right fun _ => q.correct s _)⟩

end ZF
