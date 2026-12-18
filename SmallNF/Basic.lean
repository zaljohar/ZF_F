import ZFF.Incidence

namespace ZFF.Small
variable {M : Type}

structure Weak (B : Base M) (S P : M) : Prop where
  inhabited : ∃ x, B.mem x S
  ext : ∀ u v, B.mem u P → B.mem v P → (∀ x, B.mem x u ↔ B.mem x v) → u = v
  sub : ∀ u, B.mem u P → Sub B u S
  sep : ∀ (φ : M → Prop), Pure B 1 (fun ρ => φ ρ.1) →
    ∃ u, B.mem u P ∧ ∀ x, B.mem x u ↔ B.mem x S ∧ φ x
  graphs : ∀ T, T = S ∨ T = P → ∀ (φ : M → M → Prop),
    Pure B 2 (fun ρ => φ ρ.2.1 ρ.1) → ∃ Q, ∀ x y, B.mem x T → B.mem y T →
    (Edge B Q x y ↔ φ x y ∨ φ y x)

structure Link (B : Base M) (S P : M) where
  f : M → M
  range : ∀ x, B.mem x S → B.mem (f x) P
  inject : ∀ x y, B.mem x S → B.mem y S → f x = f y → x = y
  onto : ∀ y, B.mem y P → ∃ x, B.mem x S ∧ f x = y
  forward : ∀ R, ∃ Q, ∀ x y, B.mem x S → B.mem y S →
    (Edge B Q (f x) (f y) ↔ Edge B R x y)
  backward : ∀ Q, ∃ R, ∀ x y, B.mem x S → B.mem y S →
    (Edge B R x y ↔ Edge B Q (f x) (f y))

structure Basis (B : Base M) : Prop where
  inhabited : Nonempty M
  ext : ∀ a b, (∀ x, B.mem x a ↔ B.mem x b) → a = b
  sheffer : ∀ a b, ∃ d, ∀ x, B.mem x d ↔ ¬ B.mem x a ∨ ¬ B.mem x b
  singleton : ∀ a, ∃ d, ∀ x, B.mem x d ↔ x = a
  union : ∀ a, ∃ d, ∀ x, B.mem x d ↔ ∃ y, B.mem y a ∧ B.mem x y
  compose : ∀ a b, ∃ d, ∀ p, B.mem p d ↔ ∃ x y z,
    Pair B x z p ∧ Edge B a x y ∧ Edge B b y z
  intersection : ∃ d, ∀ p, B.mem p d ↔ ∃ x y, Pair B x y p ∧ Overlap B x y

end ZFF.Small
