import ZF.Selectors

/-!
# Two incidence domains and their comparison

D is the ambient carrier. E is a membership table on this carrier.
All internal quantifiers are relativized to D. An element can simultaneously
be a point and a graph code, with separate obligations in the two roles.
-/
namespace ZF.Inc
open Stage
variable {M : Type} (s : Str M)

/-- Membership in the trace of T on D. -/
def On (D E T x : M) := s.mem x D ∧ Graph s E x T

def Pair (D E x y p : M) :=
  ∀ z, s.mem z D → (Graph s E z p ↔ z = x ∨ z = y)

def Edge (D E R x y : M) :=
  ∃ p, s.mem p D ∧ Graph s E p R ∧ Pair s D E x y p

def Overlap (D E x y : M) :=
  ∃ z, s.mem z D ∧ Graph s E z x ∧ Graph s E z y

/-- The correspondence is only tested on the two indicated domains. -/
def Match (D E S P f x u : M) :=
  On s D E S x ∧ On s D E P u ∧ Graph s f x u

def Tracks (D E S P f R Q : M) :=
  ∀ x u y v, Match s D E S P f x u → Match s D E S P f y v →
    (Edge s D E R x y ↔ Edge s D E Q u v)

def Link (D E S P f : M) :=
  (∀ x, On s D E S x → ∃ u, On s D E P u ∧ Graph s f x u) ∧
  (∀ u, On s D E P u → ∃ x, On s D E S x ∧ Graph s f x u) ∧
  (∀ x u y v, Match s D E S P f x u → Match s D E S P f y v → (x = y ↔ u = v)) ∧
  (∀ R, s.mem R D → ∃ Q, s.mem Q D ∧ Tracks s D E S P f R Q) ∧
  (∀ Q, s.mem Q D → ∃ R, s.mem R D ∧ Tracks s D E S P f R Q)

/-- A unary trace represented by an upper point. Only the displayed
instances in Weak are used, so no predicate variable survives reification. -/
def Collect (D E S P : M) (φ : M → Prop) :=
  ∃ u, On s D E P u ∧ ∀ x, On s D E S x → (Graph s E x u ↔ φ x)

/-- A unary trace on T represented by loops of a graph. -/
def Loops (D E T : M) (φ : M → Prop) :=
  ∃ R, s.mem R D ∧ ∀ x, On s D E T x → (Edge s D E R x x ↔ φ x)

def ReadPair (D E P Q x y : M) :=
  ∃ u, On s D E P u ∧ Edge s D E Q u u ∧ Pair s D E x y u

def ComposeTest (D E S P Q R u : M) :=
  ∃ x y z, On s D E S x ∧ On s D E S y ∧ On s D E S z ∧
    Pair s D E x z u ∧ ReadPair s D E P Q x y ∧ ReadPair s D E P R y z

def RelationTest (D E S R u : M) :=
  ∃ x y, On s D E S x ∧ On s D E S y ∧ Pair s D E x y u ∧ Edge s D E R x y

/-- Four unary traces, three families of loops and one binary graph
suffice for the five principles and extensionality. -/
def Weak (D E S P : M) :=
  (∃ x, On s D E S x) ∧
  (∀ u v, On s D E P u → On s D E P v →
    (∀ x, s.mem x D → (Graph s E x u ↔ Graph s E x v)) → u = v) ∧
  (∀ u, On s D E P u → ∀ x, s.mem x D → Graph s E x u → Graph s E x S) ∧
  (∀ a b, On s D E P a → On s D E P b →
    Collect s D E S P (fun x => ¬Graph s E x a ∨ ¬Graph s E x b)) ∧
  (∀ a, On s D E S a → Collect s D E S P (fun x => x = a)) ∧
  (∀ R, s.mem R D → Collect s D E S P (fun x => Edge s D E R x x)) ∧
  (∀ Q, s.mem Q D → Collect s D E S P (fun x =>
    ∃ u, On s D E P u ∧ Edge s D E Q u u ∧ Graph s E x u)) ∧
  (∀ a, On s D E P a → Loops s D E S (fun x => Graph s E x a)) ∧
  (∀ Q R, s.mem Q D → s.mem R D → Loops s D E P (ComposeTest s D E S P Q R)) ∧
  (∀ R, s.mem R D → Loops s D E P (RelationTest s D E S R)) ∧
  (∃ Q, s.mem Q D ∧ ∀ u v, On s D E P u → On s D E P v →
    (Edge s D E Q u v ↔ Overlap s D E u v))

end ZF.Inc
