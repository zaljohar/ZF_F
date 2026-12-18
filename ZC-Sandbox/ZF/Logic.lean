import Std

/-! Basic logical equivalences and natural-indexed valuation updates.
This version has no dependency on Mathlib. -/
theorem not_not {p : Prop} : ¬¬p ↔ p := Classical.not_not
theorem imp_iff_not_or {p q : Prop} : (p → q) ↔ ¬p ∨ q := by
  by_cases h : p <;> simp [h]
theorem or_iff_not_imp_left {p q : Prop} : p ∨ q ↔ (¬p → q) := by
  by_cases h : p <;> simp [h]
theorem or_iff_not_imp_right {p q : Prop} : p ∨ q ↔ (¬q → p) := by
  by_cases h : q <;> simp [h]
theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {x y : α} {a b : β}
    (h : x = y) (k : a = b) : f x a = f y b := by rw [h,k]
namespace Function
variable {M N : Type}
def update (f : Nat → M) (i : Nat) (x : M) (j : Nat) := if j = i then x else f j
theorem update_apply (f : Nat → M) (i : Nat) (x : M) (j : Nat) :
    update f i x j = if j = i then x else f j := rfl
@[simp] theorem update_self (i : Nat) (x : M) (f : Nat → M) :
    update f i x i = x := by simp [update]
@[simp] theorem update_of_ne {j i : Nat} (e : j ≠ i) (x : M) (f : Nat → M) :
    update f i x j = f j := by simp [update,e]
theorem comp_update (g : M → N) (f : Nat → M) (i : Nat) (x : M) :
    g ∘ update f i x = update (g ∘ f) i (g x) := by
  funext j
  by_cases h : j = i <;> simp [h]
end Function

/-! First-order language of sets, with names for the empty set and Kuratowski pair. -/
namespace ZF

structure Str (M : Type) where
  mem : M → M → Prop
  zero : M
  pair : M → M → M

inductive Term where
  | var (i : Nat)
  | zero
  | pair (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a b : Term)
  | imp (p q : Form)
  | ex (i : Nat) (p : Form)
  deriving DecidableEq, Repr

variable {M : Type}

def Term.eval (s : Str M) (v : Nat → M) : Term → M
  | .var i => v i
  | .zero => s.zero
  | .pair a b => s.pair (a.eval s v) (b.eval s v)

def Form.eval (s : Str M) (v : Nat → M) : Form → Prop
  | .bot => False
  | .eq a b => a.eval s v = b.eval s v
  | .mem a b => s.mem (a.eval s v) (b.eval s v)
  | .imp p q => p.eval s v → q.eval s v
  | .ex i p => ∃ x, p.eval s (Function.update v i x)

end ZF
