import ZF.FinitePalette
import ZF.SkolemCover

/-! The finite descriptions of labelled records. All seven entries are
sets of the ambient model. Labels may be sparse and externally nonstandard. -/
namespace ZF.Alphabet
open Stage Window Codes
variable {M : Type} (s : Str M)

def key (t c g l r q a : M) := s.pair t (s.pair c (s.pair g (s.pair l (s.pair r (s.pair q a)))))

def Diagram (N I C t c g l r q a : M) :=
  Sub s t I ∧
  (KFinite s c ∧ ∀ z, s.mem z c → InProduct s N C z) ∧
  (KFinite s g ∧ ∀ z, s.mem z g → InProduct s N N z) ∧
  (KFinite s l ∧ ∀ z, s.mem z l → InProduct s N N z) ∧
  (KFinite s r ∧ ∀ z, s.mem z r → InProduct s N N z) ∧
  (KFinite s q ∧ Sub s q N) ∧
  (KFinite s a ∧ ∀ z, s.mem z a → ∃ i j k,
    s.mem i N ∧ s.mem j N ∧ s.mem k N ∧ z = s.pair i (s.pair j k))

def Diagrams (N I C x : M) :=
  ∃ t c g l r q a, x = key s t c g l r q a ∧ Diagram s N I C t c g l r q a

def Pack (N I C J F : M) :=
  (∀ x, Diagrams s N I C x → ∃ y, s.mem y J ∧ ∀ z, Graph s F x z ↔ z = y) ∧
  ∀ x x' y, Diagrams s N I C x → Diagrams s N I C x' →
    Graph s F x y → Graph s F x' y → x = x'

end ZF.Alphabet
