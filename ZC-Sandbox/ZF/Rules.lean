import ZF.Logic

/-! A finitary first-order presentation of the NF proof predicate.
    Every variable in a rule ranges over sets in the model under consideration.
    A single set of tagged facts can store all judgments. -/
namespace ZF.Code
variable {M : Type} (s : Str M)

def o := s.zero
def c := s.pair
def su (i : M) := c s i (o s)
def one := su s (o s)
def two := su s (one s)
def three := su s (two s)
def four := su s (three s)
def five := su s (four s)
def six := su s (five s)
def seven := su s (six s)
def eight := su s (seven s)
def nine := su s (eight s)
def ten := su s (nine s)

-- Formulas. Falsity is o. A list is o or c head tail.
def eqF (i j : M) := c s (o s) (c s i j)
def memF (i j : M) := c s (one s) (c s i j)
def impF (p q : M) := c s (two s) (c s p q)
def exF (p : M) := c s (three s) p
def negF (p : M) := impF s p (o s)
def allF (p : M) := negF s (exF s (negF s p))
def andF (p q : M) := negF s (impF s p (negF s q))
def iffF (p q : M) := andF s (impF s p q) (impF s q p)
def extF := allF s (allF s (impF s
  (allF s (iffF s (memF s (o s) (two s)) (memF s (o s) (one s))))
  (eqF s (one s) (o s))))
def compF (q : M) := exF s (allF s (iffF s (memF s (o s) (one s)) q))

-- Substitution and type environments. o is the constant zero map.
def put (k m : M) := c s (o s) (c s k m)
def lift (m : M) := c s (one s) m
def inst (i : M) := c s (two s) i
def delt (i : M) := c s (three s) i
def rais := c s (four s) (o s)

structure Data (M : Type) where
  env : M → Prop
  num : M → Prop
  fm : M → Prop
  ctx : M → Prop
  has : M → M → Prop
  sub : M → M → Prop
  ap : M → M → M → Prop
  ren : M → M → M → Prop
  rcs : M → M → M → Prop
  strat : M → M → Prop
  pr : M → M → Prop

def store (d : M) : Data M where
  env a := s.mem (c s (ten s) a) d
  num a := s.mem (c s (o s) a) d
  fm a := s.mem (c s (one s) a) d
  ctx a := s.mem (c s (two s) a) d
  has a b := s.mem (c s (three s) (c s a b)) d
  sub a b := s.mem (c s (four s) (c s a b)) d
  ap a b z := s.mem (c s (five s) (c s a (c s b z))) d
  ren a b z := s.mem (c s (six s) (c s a (c s b z))) d
  rcs a b z := s.mem (c s (seven s) (c s a (c s b z))) d
  strat a b := s.mem (c s (eight s) (c s a b)) d
  pr a b := s.mem (c s (nine s) (c s a b)) d

variable (d : Data M)
def syntaxRules : Prop :=
  d.num (o s) ∧
  (∀ i, d.num i → d.num (su s i)) ∧
  d.fm (o s) ∧
  (∀ i j, d.num i → d.num j → d.fm (eqF s i j)) ∧
  (∀ i j, d.num i → d.num j → d.fm (memF s i j)) ∧
  (∀ p q, d.fm p → d.fm q → d.fm (impF s p q)) ∧
  (∀ p, d.fm p → d.fm (exF s p)) ∧
  d.ctx (o s) ∧
  (∀ p g, d.fm p → d.ctx g → d.ctx (c s p g)) ∧
  (∀ p g, d.fm p → d.ctx g → d.has p (c s p g)) ∧
  (∀ p q g, d.fm q → d.has p g → d.has p (c s q g)) ∧
  (∀ g, d.ctx g → d.sub (o s) g) ∧
  (∀ p g h, d.has p h → d.sub g h → d.sub (c s p g) h)

def envRules : Prop :=
  d.env (o s) ∧
  (∀ k m, d.num k → d.env m → d.env (put s k m)) ∧
  (∀ m, d.env m → d.env (lift s m)) ∧
  (∀ i, d.num i → d.env (inst s i)) ∧
  (∀ i, d.num i → d.env (delt s i)) ∧
  d.env (rais s)

def mapRules : Prop :=
  (∀ i, d.num i → d.ap (o s) i (o s)) ∧
  (∀ k m, d.num k → d.env m → d.ap (put s k m) (o s) k) ∧
  (∀ k m i j, d.num k → d.ap m i j → d.ap (put s k m) (su s i) j) ∧
  (∀ m, d.env m → d.ap (lift s m) (o s) (o s)) ∧
  (∀ m i j, d.ap m i j → d.ap (lift s m) (su s i) (su s j)) ∧
  (∀ i, d.num i → d.ap (inst s i) (o s) i) ∧
  (∀ i j, d.num i → d.num j → d.ap (inst s i) (su s j) j) ∧
  (∀ i, d.num i → d.ap (delt s i) i (o s)) ∧
  (∀ i j, d.num i → d.num j → j ≠ i → d.ap (delt s i) j (su s (su s j))) ∧
  (∀ j, d.num j → d.ap (rais s) j (su s j))

def renameRules : Prop :=
  (∀ m, d.env m → d.ren m (o s) (o s)) ∧
  (∀ m i j a b, d.ap m i a → d.ap m j b → d.ren m (eqF s i j) (eqF s a b)) ∧
  (∀ m i j a b, d.ap m i a → d.ap m j b → d.ren m (memF s i j) (memF s a b)) ∧
  (∀ m p q a b, d.ren m p a → d.ren m q b → d.ren m (impF s p q) (impF s a b)) ∧
  (∀ m p q, d.ren (lift s m) p q → d.ren m (exF s p) (exF s q)) ∧
  (∀ m, d.env m → d.rcs m (o s) (o s)) ∧
  (∀ m p q g h, d.ren m p q → d.rcs m g h → d.rcs m (c s p g) (c s q h)) ∧
  (∀ m, d.env m → d.strat m (o s)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j a → d.strat m (eqF s i j)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j (su s a) → d.strat m (memF s i j)) ∧
  (∀ m p q, d.strat m p → d.strat m q → d.strat m (impF s p q)) ∧
  (∀ m p k, d.num k → d.strat (put s k m) p → d.strat m (exF s p))

def proofRules : Prop :=
  (∀ p g, d.has p g → d.pr g p) ∧
  (∀ g h p, d.sub g h → d.pr g p → d.pr h p) ∧
  (∀ m g h p q, d.pr g p → d.rcs m g h → d.ren m p q → d.pr h q) ∧
  (∀ g p q, d.pr g p → d.pr (c s p g) q → d.pr g q) ∧
  (∀ g p, d.fm p → d.pr g (o s) → d.pr g p) ∧
  (∀ g p, d.pr (c s (negF s p) g) (o s) → d.pr g p) ∧
  (∀ g p q, d.pr (c s p g) q → d.pr g (impF s p q)) ∧
  (∀ g p q, d.pr g (impF s p q) → d.pr g p → d.pr g q) ∧
  (∀ g p i a, d.num i → d.ren (inst s i) p a → d.pr g a → d.pr g (exF s p)) ∧
  (∀ g h p q b, d.pr g (exF s p) → d.rcs (rais s) g h → d.ren (rais s) q b →
    d.pr (c s p h) b → d.pr g q) ∧
  (∀ g i, d.ctx g → d.num i → d.pr g (eqF s i i)) ∧
  (∀ g i j p a b, d.pr g (eqF s i j) → d.ren (inst s i) p a → d.ren (inst s j) p b →
    d.pr g a → d.pr g b) ∧
  (∀ g, d.ctx g → d.pr g (extF s)) ∧
  (∀ g m p i q, d.ctx g → d.num i → d.strat m p → d.ren (delt s i) p q → d.pr g (compF s q))

def Closed : Prop := syntaxRules s d ∧ envRules s d ∧ mapRules s d ∧ renameRules s d ∧ proofRules s d

def ConNF : Prop := ∃ b, Closed s (store s b) ∧ ¬ (store s b).pr (o s) (o s)
end ZF.Code
