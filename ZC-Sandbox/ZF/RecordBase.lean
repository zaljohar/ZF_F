import ZF.HomSupport

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)

/-- A word is a partial function on a set of labels. A family of names
uses a common internally finite set of labels and a common internally
finite set of vertices. This also bounds the family by a finite power. -/
def Word (D L e : M) :=
  (∀ z, s.mem z e → InProduct s D L z) ∧
  ∀ i x y, Graph s e i x → Graph s e i y → x = y

def Names (N V A : M) :=
  ∃ D L, Small s N D ∧ Small s V L ∧ ∀ e, s.mem e A → Word s D L e

def Valid (N V I x : M) :=
  ∃ t A, x = s.pair t A ∧ Sub s t I ∧ Names s N V A

def Space (N V I X : M) := ∀ x, s.mem x X ↔ Valid s N V I x

def WordMove (g e d : M) :=
  (∀ i x, Graph s e i x → ∃ y, Graph s g x y ∧ Graph s d i y) ∧
  ∀ i y, Graph s d i y → ∃ x, Graph s g x y ∧ Graph s e i x

def NamesMove (g A B : M) :=
  (∀ e, s.mem e A → ∃ d, s.mem d B ∧ WordMove s g e d) ∧
  ∀ d, s.mem d B → ∃ e, s.mem e A ∧ WordMove s g e d

def Move (g x y : M) :=
  ∃ t A B, x = s.pair t A ∧ y = s.pair t B ∧ NamesMove s g A B

def Maps (V U g : M) :=
  (∀ x, s.mem x V → ∃ y, Graph s g x y) ∧
  (∀ x y, s.mem x V → Graph s g x y → s.mem y U) ∧
  ∀ x y z, s.mem x V → Graph s g x y → Graph s g x z → y = z

end ZF.Record
