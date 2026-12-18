import Init

/-!
# First-order definability for pure membership

`Pure B n φ` is a derivation of first-order definability in a context
of n variables. Terms are parameters or projections. Each quantifier
takes one uniform subderivation in the extended context, so a family of
formulas depending on the value of a bound variable is not allowed.

The only nonlogical predicate available to these derivations is B.mem.
The constant S is permitted as a parameter, just like every other
element of the model.
-/

namespace ZFF
universe u

structure Base (M : Type u) where
  mem : M → M → Prop

variable {M : Type u}

def Sub (B : Base M) (a b : M) : Prop :=
  ∀ x, B.mem x a → B.mem x b

def Pair (B : Base M) (a b p : M) : Prop :=
  ∀ x, B.mem x p ↔ x = a ∨ x = b

def Overlap (B : Base M) (a b : M) : Prop :=
  ∃ x, B.mem x a ∧ B.mem x b

/-- The variable with de Bruijn index zero is the first projection. -/
def Ctx (M : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => M × Ctx M n

inductive Term : (n : Nat) → (Ctx M n → M) → Prop where
  | param {n : Nat} (a : M) : Term n (fun _ => a)
  | here {n : Nat} : Term (n+1) (fun (ρ : Ctx M (n+1)) => ρ.1)
  | up {n : Nat} {t : Ctx M n → M} (ht : Term n t) :
      Term (n+1) (fun (ρ : Ctx M (n+1)) => t ρ.2)

namespace Term
variable {n : Nat}
theorem v0 : Term (n+1) (fun (ρ : Ctx M (n+1)) => ρ.1) :=
  Term.here (M := M) (n := n)

theorem v1 : Term (n+2) (fun (ρ : Ctx M (n+2)) => ρ.2.1) :=
  Term.up (Term.here (M := M) (n := n))

theorem v2 : Term (n+3) (fun (ρ : Ctx M (n+3)) => ρ.2.2.1) :=
  Term.up (Term.up (Term.here (M := M) (n := n)))

theorem v3 : Term (n+4) (fun (ρ : Ctx M (n+4)) => ρ.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))

theorem v4 : Term (n+5) (fun (ρ : Ctx M (n+5)) => ρ.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))

theorem v5 : Term (n+6) (fun (ρ : Ctx M (n+6)) => ρ.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))

theorem v6 : Term (n+7) (fun (ρ : Ctx M (n+7)) => ρ.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))

theorem v7 : Term (n+8) (fun (ρ : Ctx M (n+8)) => ρ.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))))

theorem v8 : Term (n+9) (fun (ρ : Ctx M (n+9)) => ρ.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))))

theorem v9 : Term (n+10) (fun (ρ : Ctx M (n+10)) => ρ.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))))))

theorem v10 : Term (n+11) (fun (ρ : Ctx M (n+11)) => ρ.2.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))))))

theorem v11 : Term (n+12) (fun (ρ : Ctx M (n+12)) => ρ.2.2.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))))))))

theorem v12 : Term (n+13) (fun (ρ : Ctx M (n+13)) => ρ.2.2.2.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))))))))

end Term

inductive Pure (B : Base M) : (n : Nat) → (Ctx M n → Prop) → Prop where
  | mem {n} {s t : Ctx M n → M} (hs : Term n s) (ht : Term n t) :
      Pure B n (fun ρ => B.mem (s ρ) (t ρ))
  | eq {n} {s t : Ctx M n → M} (hs : Term n s) (ht : Term n t) :
      Pure B n (fun ρ => s ρ = t ρ)
  | and {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ ∧ q ρ)
  | or {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ ∨ q ρ)
  | imp {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ → q ρ)
  | iff {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ ↔ q ρ)
  | neg {n} {p : Ctx M n → Prop} (hp : Pure B n p) :
      Pure B n (fun ρ => ¬ p ρ)
  | ex {n} {p : M → Ctx M n → Prop}
      (hp : Pure B (n+1) (fun ρ => p ρ.1 ρ.2)) :
      Pure B n (fun ρ => ∃ x, p x ρ)
  | all {n} {p : M → Ctx M n → Prop}
      (hp : Pure B (n+1) (fun ρ => p ρ.1 ρ.2)) :
      Pure B n (fun ρ => ∀ x, p x ρ)

namespace Pure
variable {B : Base M} {n : Nat} {a b p : Ctx M n → M}

theorem pair (ha : Term n a) (hb : Term n b) (hp : Term n p) :
    Pure B n (fun ρ => Pair B (a ρ) (b ρ) (p ρ)) := by
  refine Pure.all (p := fun z ρ => B.mem z (p ρ) ↔ z = a ρ ∨ z = b ρ) ?_
  exact Pure.iff (Pure.mem .here (Term.up hp))
    (Pure.or (Pure.eq .here (Term.up ha)) (Pure.eq .here (Term.up hb)))

theorem sub (ha : Term n a) (hb : Term n b) :
    Pure B n (fun ρ => Sub B (a ρ) (b ρ)) := by
  refine Pure.all (p := fun z ρ => B.mem z (a ρ) → B.mem z (b ρ)) ?_
  exact Pure.imp (Pure.mem .here (Term.up ha)) (Pure.mem .here (Term.up hb))

theorem overlap (ha : Term n a) (hb : Term n b) :
    Pure B n (fun ρ => Overlap B (a ρ) (b ρ)) := by
  refine Pure.ex (p := fun z ρ => B.mem z (a ρ) ∧ B.mem z (b ρ)) ?_
  exact Pure.and (Pure.mem .here (Term.up ha)) (Pure.mem .here (Term.up hb))

end Pure

end ZFF
