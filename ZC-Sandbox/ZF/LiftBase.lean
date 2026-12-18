import ZF.Iterate
import ZF.Interpret

/-!
# Singleton normalization data

The height of a normalized variable is an internal number code. The ambient
graph Z is a set of symmetric relations, while r is the intended membership.
The entries of F at each height are total injections, with no surjectivity
requirement. All four conditions are first-order.
-/
namespace ZF.Code.Lift
variable {M : Type} (s : Str M)

def pow (F k x y : M) := s.mem (c s k (c s x y)) F

def Injection (u F k : M) :=
  (∀ x, s.mem x u → ∃ y, s.mem y u ∧ pow s F k x y) ∧
  (∀ x y z, s.mem x u → s.mem y u → s.mem z u → pow s F k x y → pow s F k x z → y = z) ∧
  (∀ x y z, s.mem x u → s.mem y u → s.mem z u → pow s F k x z → pow s F k y z → x = y)

def Level (u r Z F k : M) :=
  Injection s u F k ∧
  (∃ R, s.mem R Z ∧ ∀ x y a b, s.mem x u → s.mem y u → s.mem a u → s.mem b u →
    pow s F (su s k) x a → pow s F k y b →
    (s.mem (c s a b) R ↔ s.mem (c s x y) r)) ∧
  (∃ R, s.mem R Z ∧ ∀ y, s.mem y u →
    (s.mem (c s y y) R ↔ ∃ x, s.mem x u ∧ pow s F k x y)) ∧
  (∀ a, s.mem a u → ∃ d, s.mem d u ∧ ∀ x y, s.mem x u → s.mem y u →
    pow s F k x y → (s.mem (c s x d) r ↔ s.mem (c s y a) r))

def Levels (b u r Z F : M) := ∀ k, (store s b).num k → Level s u r Z F k

end ZF.Code.Lift
