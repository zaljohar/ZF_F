import ZF.Interface
import ZF.CodeSep

/-!
# A first-order shift hypothesis

This is the fragment needed for type erasure. Only identity selections
occur here. The free positions have an environment and each existential
binder carries its own level in a second, annotated formula tree. No
uniform type for unrelated bound occurrences is imposed.

The induction clauses quantify over sets in the first-order domain.
The instances used below are supplied by Separation.
-/

namespace ZF.Code
variable {M : Type} (s : Str M) (d : Data M) (e : Sem M)

namespace Shift

structure Typed (M : Type) where
  edge : M → M → M → M → Prop
  pow : M → M → M → Prop
  lab : M → M → M → Prop
  holds : M → M → M → Prop

def read (E F L T : M) : Typed M where
  edge i j x y := s.mem (c s (c s i j) (c s x y)) E
  pow k x y := s.mem (c s k (c s x y)) F
  lab m p q := s.mem (c s m (c s p q)) L
  holds m v q := s.mem (c s m (c s v q)) T

def annEx (k q : M) := c s (three s) (c s k q)

def NumInd : Prop :=
  ∀ X, s.mem (o s) X →
    (∀ i, d.num i → s.mem i X → s.mem (su s i) X) →
    ∀ i, d.num i → s.mem i X

def StratInd : Prop :=
  ∀ X,
    (∀ m, d.env m → s.mem (c s m (o s)) X) →
    (∀ m i j a, d.ap m i a → d.ap m j a → s.mem (c s m (eqF s i j)) X) →
    (∀ m i j a, d.ap m i a → d.ap m j (su s a) → s.mem (c s m (memF s i j)) X) →
    (∀ m p q, d.strat m p → d.strat m q →
      s.mem (c s m p) X → s.mem (c s m q) X → s.mem (c s m (impF s p q)) X) →
    (∀ m p k, d.env m → d.num k → d.strat (put s k m) p →
      s.mem (c s (put s k m) p) X → s.mem (c s m (exF s p)) X) →
    ∀ m p, d.strat m p → s.mem (c s m p) X

variable (t : Typed M)

def Bij (k : M) : Prop :=
  (∀ x, e.obj x → ∃ y, e.obj y ∧ t.pow k x y) ∧
  (∀ y, e.obj y → ∃ x, e.obj x ∧ t.pow k x y) ∧
  (∀ x y z, e.obj x → e.obj y → e.obj z → t.pow k x y → t.pow k x z → y = z) ∧
  (∀ x y z, e.obj x → e.obj y → e.obj z → t.pow k x z → t.pow k y z → x = y)

/-- The graph of f is the slice at 1. The laws are restricted to the common domain. -/
def Powers : Prop :=
  Bij e t (one s) ∧
  (∀ x y, e.obj x → e.obj y → (t.pow (o s) x y ↔ x = y)) ∧
  (∀ k x y, d.num k → e.obj x → e.obj y →
    (t.pow (su s k) x y ↔ ∃ a, e.obj a ∧ t.pow k x a ∧ t.pow (one s) a y))

def Links : Prop :=
  (∀ i j x y a b, d.num i → d.num j → e.obj x → e.obj y → e.obj a → e.obj b →
    t.pow (one s) x a → t.pow (one s) y b →
    (t.edge (su s i) (su s j) a b ↔ t.edge i j x y)) ∧
  (∀ x y z, e.obj x → e.obj y → e.obj z → t.pow (one s) y z →
    (e.rel x y ↔ t.edge (o s) (one s) x z))

def Transform (m v w : M) : Prop :=
  e.val w ∧ ∀ i k x y, d.ap m i k → e.get v i x → e.obj y → t.pow k x y → e.get w i y

def Liftable : Prop :=
  ∀ m v, d.env m → e.val v → ∃ w, Transform d e t m v w

/-- Typed atomic and propositional truth and the existential truth clause.
The annotated tree stores the binder's level at each existential node. -/
def Evaluation : Prop :=
  (∀ m, d.env m → t.lab m (o s) (o s) ∧
    ∀ w, e.val w → ¬ t.holds m w (o s)) ∧
  (∀ m i j k, d.ap m i k → d.ap m j k →
    t.lab m (eqF s i j) (eqF s i j) ∧
    ∀ w x y, e.val w → e.get w i x → e.get w j y →
      (t.holds m w (eqF s i j) ↔ x = y)) ∧
  (∀ m i j k, d.ap m i k → d.ap m j (su s k) →
    t.lab m (memF s i j) (memF s i j) ∧
    ∀ w x y, e.val w → e.get w i x → e.get w j y →
      (t.holds m w (memF s i j) ↔ t.edge k (su s k) x y)) ∧
  (∀ m p q a b, t.lab m p a → t.lab m q b →
    t.lab m (impF s p q) (impF s a b) ∧
    ∀ w, e.val w → (t.holds m w (impF s a b) ↔ (t.holds m w a → t.holds m w b))) ∧
  (∀ m p k a, d.env m → d.num k → t.lab (put s k m) p a →
    t.lab m (exF s p) (annEx s k a) ∧
    ∀ w, e.val w → (t.holds m w (annEx s k a) ↔
      ∃ y u, e.obj y ∧ Push s d e w y u ∧ t.holds (put s k m) u a))

def TypedTheory : Prop :=
  (∀ a b, e.obj a → e.obj b →
    (∀ x, e.obj x → (t.edge (o s) (one s) x a ↔ t.edge (o s) (one s) x b)) → a = b) ∧
  (∀ w m p q i k, e.val w → t.lab m p q → d.ap m i k →
    ∃ b, e.obj b ∧ ∀ x u, e.obj x → Upd d e w i x u →
      (t.edge k (su s k) x b ↔ t.holds m u q))

def Input : Prop :=
  NumInd s d ∧ StratInd s d ∧ Powers s d e t ∧ Links s d e t ∧
  Liftable d e t ∧ Evaluation s d e t ∧ TypedTheory s d e t

end Shift

def Shifted : Prop :=
  ∃ H b u r a t l E F L T, Syntax s (store s b) H ∧
    Assignments s (store s b) (tables s u r a t l) ∧
    Truth s (store s b) (tables s u r a t l) ∧
    Shift.Input s (store s b) (tables s u r a t l) (Shift.read s E F L T)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def shiftSentence : Sentence Shifted := by reify_fo

end ZF.Code
