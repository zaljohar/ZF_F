import ZFF.Controls
import ZFF.Incidence

/-!
Checks for the user-supplied sentences, independent of the constructed model.
These equivalences hold for every world, even one failing every ZF axiom.
-/

namespace ZFF.FOL.Review

universe u
variable {M : Type u} (w : World M) (ρ : Nat → M)

example : Sentence.extensionality.trueAt w ρ ↔
    ∀ a b, (∀ x, w.B.mem x a ↔ w.B.mem x b) → a = b := Iff.rfl

example : Sentence.empty.trueAt w ρ ↔ ∃ a, ∀ x, ¬ w.B.mem x a := Iff.rfl

example : Sentence.pairing.trueAt w ρ ↔
    ∀ a b, ∃ p, ∀ x, w.B.mem x p ↔ x = a ∨ x = b := Iff.rfl

example : Sentence.union.trueAt w ρ ↔
    ∀ a, ∃ b, ∀ y, w.B.mem y b ↔ ∃ x, w.B.mem x a ∧ w.B.mem y x := Iff.rfl

example : Sentence.power.trueAt w ρ ↔
    ∀ a, ∃ b, ∀ y, w.B.mem y b ↔ ∀ x, w.B.mem x y → w.B.mem x a := Iff.rfl

example : Sentence.infinity.trueAt w ρ ↔
    ∃ i, (∃ e, w.B.mem e i ∧ ∀ x, ¬ w.B.mem x e) ∧
      ∀ x, w.B.mem x i → ∃ y, w.B.mem y i ∧
        ∀ a, w.B.mem a y ↔ w.B.mem a x ∨ a = x := Iff.rfl

example : Sentence.foundation.trueAt w ρ ↔
    ∀ a, (∃ y, w.B.mem y a) → ∃ x, w.B.mem x a ∧
      ¬ ∃ z, w.B.mem z x ∧ w.B.mem z a := Iff.rfl

/-- Only pure formulas give axiom instances. The slot calculation itself
requires no purity, even under further binders inside the supplied formula. -/
example (φ : Formula) : (Sentence.sep φ).trueAt w ρ ↔
    ∀ a, ∃ b, ∀ x, w.B.mem x b ↔ w.B.mem x a ∧ φ.trueAt w (push x ρ) := by
  have inst (x b a : M) : reval w (push x (push b (push a ρ)))
      (push (.v 0) (fun i => .v (i+3))) = push x ρ := by
    funext i
    cases i <;> rfl
  simp only [Sentence.sep, Formula.trueAt, Formula.sub_true, inst]
  exact Iff.rfl

example (φ : Formula) : (Sentence.repl φ).trueAt w ρ ↔
    ∀ a, (∀ x, w.B.mem x a → ∃ y, φ.trueAt w (push y (push x ρ)) ∧
      ∀ z, φ.trueAt w (push z (push x ρ)) → z = y) →
    ∃ b, ∀ y, w.B.mem y b ↔ ∃ x, w.B.mem x a ∧ φ.trueAt w (push y (push x ρ)) := by
  simp only [Sentence.repl, Formula.trueAt, rel_true]
  exact Iff.rfl

example : Sentence.domain.trueAt w ρ ↔
    ∀ x, (∃ y, w.F x y) ↔ w.B.mem x w.S := Iff.rfl

example : Sentence.codomain.trueAt w ρ ↔
    ∀ x y, w.F x y → ∀ z, w.B.mem z y → w.B.mem z w.S := Iff.rfl

example : Sentence.injectivity.trueAt w ρ ↔
    ∀ a b c d, w.F a b ∧ w.F c d → (a = c ↔ b = d) := by
  constructor
  · exact fun h a b c d k => h a b c d k.1 k.2
  · exact fun h a b c d u v => h a b c d ⟨u,v⟩

example : Sentence.surjectivity.trueAt w ρ ↔
    ∀ y, (∀ z, w.B.mem z y → w.B.mem z w.S) → ∃ x, w.F x y := Iff.rfl

example : Sentence.imageUnion.trueAt w ρ ↔
    ∀ a, (∀ x, w.B.mem x a → w.B.mem x w.S) → ∃ b, ∀ y, w.B.mem y b ↔
      ∃ x z, w.B.mem x a ∧ w.F x z ∧ w.B.mem y z := Iff.rfl

set_option maxHeartbeats 800000 in
example : Sentence.composition.trueAt w ρ ↔
    ∀ A B, (∀ x, w.B.mem x A → w.B.mem x w.S) ∧
      (∀ x, w.B.mem x B → w.B.mem x w.S) →
    ∃ C, ∀ c, w.B.mem c C ↔ ∃ a b u v r,
      w.B.mem a A ∧ w.B.mem b B ∧ w.F a u ∧ w.F b v ∧ w.F c r ∧
        ∃ x y z, (∀ m, w.B.mem m u ↔ m = x ∨ m = y) ∧
          (∀ m, w.B.mem m v ↔ m = y ∨ m = z) ∧
          (∀ m, w.B.mem m r ↔ m = x ∨ m = z) := by
  constructor
  · exact fun h A B k => h A B k.1 k.2
  · exact fun h A B u v => h A B ⟨u,v⟩

example : Sentence.intersection.trueAt w ρ ↔
    ∃ J, ∀ x, w.B.mem x J ↔ ∃ y a b,
      w.F x y ∧ (∀ z, w.B.mem z y ↔ z = a ∨ z = b) ∧
      ∃ u v, w.F a u ∧ w.F b v ∧ ∃ c, w.B.mem c u ∧ w.B.mem c v := Iff.rfl

/- Equality replacement applies to the entire expanded language. -/
example (a b : T) : Derives [.eq a b] (.eq b a) := by
  have d : Derives [.eq a b] (.eq a b) := .hyp (by simp)
  have e := Derives.subst (.eq (.v 0) (a.sub shift)) d
  cases a <;> exact e (Derives.refl _)

example (a b c : T) : Derives [.eq a b,.graph c a] (.graph c b) := by
  have d : Derives [.eq a b,.graph c a] (.eq a b) := .hyp (by simp)
  have e : Derives [.eq a b,.graph c a] (.graph c a) := .hyp (by simp)
  have k := Derives.subst (.graph (c.sub shift) (.v 0)) d
  cases c <;> exact k e

example (a b : T) :
    Derives [.eq a b,.ex (.graph (a.sub shift) (.v 0))]
      (.ex (.graph (b.sub shift) (.v 0))) :=
  Derives.subst (src := a) (t := b) (.ex (.graph (.v 1) (.v 0)))
    (.hyp (by simp)) (.hyp (List.mem_cons.mpr (.inr (.head _))))

example : ZFF.Con ↔ ¬ Derives [] Formula.bot := Iff.rfl

#print axioms Formula.sub_true
#print axioms Formula.definable
#print axioms Axiom.sound
#print axioms Derives.sound
#print axioms ZFF.con_of_model
#print axioms ZFF.Comparison.models
#print axioms fixed_axioms_closed
#print axioms mixed_not_an_axiom
#print axioms no_full_separation
#print axioms ZFF.Models.no_graph

end ZFF.FOL.Review
