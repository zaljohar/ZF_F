import ZF.RecordList
import ZF.AlphabetBase

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)

def Shade (T x u : M) := ∃ i b Y, Ray.Node s T x i u b Y

def Printed (w a j d : M) :=
  (∀ i x, Graph s d i x → ∃ k, Graph s w k x ∧ Graph s a j (s.pair i k)) ∧
  ∀ i k, Graph s a j (s.pair i k) → ∃ x, Graph s w k x ∧ Graph s d i x

def Chart (N V T E e x t c g l r q a : M) :=
  ∃ A w D, x = s.pair t A ∧ Small s N D ∧ Word s D V w ∧
    (∀ i j x, Graph s w i x → Graph s w j x → i = j) ∧
    (∀ i u, Graph s c i u ↔ ∃ x, Graph s w i x ∧ Shade s T x u) ∧
    (∀ i j x y, Graph s w i x → Graph s w j y →
      (Graph s g i j ↔ Graph s E x y)) ∧
    (∀ i j x y, Graph s w i x → Graph s e j y →
      (Graph s l i j ↔ x = y) ∧ (Graph s r i j ↔ Graph s E x y)) ∧
    (∀ d, s.mem d A → ∃ j, s.mem j q ∧ Printed s w a j d) ∧
    ∀ j, s.mem j q → ∃ d, s.mem d A ∧ Printed s w a j d

def Colors (T V C : M) := ∀ x u, s.mem x V → Shade s T x u → s.mem u C

end ZF.Record
