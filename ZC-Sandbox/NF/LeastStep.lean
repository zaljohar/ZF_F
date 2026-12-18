import ZF.Rules
/-!
The judgments on the left and right of each Horn rule can be evaluated
in different relations. This lets us restrict *conclusions* to a finite
set without changing what counts as evidence for the premises.

The diagonal of the resulting operator is definitionally the original
closedness condition. No unproved reflection principle is used.
-/
namespace ZF.Code.Finite
variable {M : Type}

def facts (s : Str M) (P : M → Prop) : Data M where
  env a := P (c s (ten s) a)
  num a := P (c s (o s) a)
  fm a := P (c s (one s) a)
  ctx a := P (c s (two s) a)
  has a b := P (c s (three s) (c s a b))
  sub a b := P (c s (four s) (c s a b))
  ap a b z := P (c s (five s) (c s a (c s b z)))
  ren a b z := P (c s (six s) (c s a (c s b z)))
  rcs a b z := P (c s (seven s) (c s a (c s b z)))
  strat a b := P (c s (eight s) (c s a b))
  pr a b := P (c s (nine s) (c s a b))

variable (s : Str M) (d e : Data M)

def syntaxStep : Prop :=
  e.num (o s) ∧
  (∀ i, d.num i → e.num (su s i)) ∧
  e.fm (o s) ∧
  (∀ i j, d.num i → d.num j → e.fm (eqF s i j)) ∧
  (∀ i j, d.num i → d.num j → e.fm (memF s i j)) ∧
  (∀ p q, d.fm p → d.fm q → e.fm (impF s p q)) ∧
  (∀ p, d.fm p → e.fm (exF s p)) ∧
  e.ctx (o s) ∧
  (∀ p g, d.fm p → d.ctx g → e.ctx (c s p g)) ∧
  (∀ p g, d.fm p → d.ctx g → e.has p (c s p g)) ∧
  (∀ p q g, d.fm q → d.has p g → e.has p (c s q g)) ∧
  (∀ g, d.ctx g → e.sub (o s) g) ∧
  (∀ p g h, d.has p h → d.sub g h → e.sub (c s p g) h)

def envStep : Prop :=
  e.env (o s) ∧
  (∀ k m, d.num k → d.env m → e.env (put s k m)) ∧
  (∀ m, d.env m → e.env (lift s m)) ∧
  (∀ i, d.num i → e.env (inst s i)) ∧
  (∀ i, d.num i → e.env (delt s i)) ∧
  e.env (rais s)

def mapStep : Prop :=
  (∀ i, d.num i → e.ap (o s) i (o s)) ∧
  (∀ k m, d.num k → d.env m → e.ap (put s k m) (o s) k) ∧
  (∀ k m i j, d.num k → d.ap m i j → e.ap (put s k m) (su s i) j) ∧
  (∀ m, d.env m → e.ap (lift s m) (o s) (o s)) ∧
  (∀ m i j, d.ap m i j → e.ap (lift s m) (su s i) (su s j)) ∧
  (∀ i, d.num i → e.ap (inst s i) (o s) i) ∧
  (∀ i j, d.num i → d.num j → e.ap (inst s i) (su s j) j) ∧
  (∀ i, d.num i → e.ap (delt s i) i (o s)) ∧
  (∀ i j, d.num i → d.num j → j ≠ i → e.ap (delt s i) j (su s (su s j))) ∧
  (∀ j, d.num j → e.ap (rais s) j (su s j))

def renameStep : Prop :=
  (∀ m, d.env m → e.ren m (o s) (o s)) ∧
  (∀ m i j a b, d.ap m i a → d.ap m j b → e.ren m (eqF s i j) (eqF s a b)) ∧
  (∀ m i j a b, d.ap m i a → d.ap m j b → e.ren m (memF s i j) (memF s a b)) ∧
  (∀ m p q a b, d.ren m p a → d.ren m q b → e.ren m (impF s p q) (impF s a b)) ∧
  (∀ m p q, d.ren (lift s m) p q → e.ren m (exF s p) (exF s q)) ∧
  (∀ m, d.env m → e.rcs m (o s) (o s)) ∧
  (∀ m p q g h, d.ren m p q → d.rcs m g h → e.rcs m (c s p g) (c s q h)) ∧
  (∀ m, d.env m → e.strat m (o s)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j a → e.strat m (eqF s i j)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j (su s a) → e.strat m (memF s i j)) ∧
  (∀ m p q, d.strat m p → d.strat m q → e.strat m (impF s p q)) ∧
  (∀ m p k, d.num k → d.strat (put s k m) p → e.strat m (exF s p))

def proofStep : Prop :=
  (∀ p g, d.has p g → e.pr g p) ∧
  (∀ g h p, d.sub g h → d.pr g p → e.pr h p) ∧
  (∀ m g h p q, d.pr g p → d.rcs m g h → d.ren m p q → e.pr h q) ∧
  (∀ g p q, d.pr g p → d.pr (c s p g) q → e.pr g q) ∧
  (∀ g p, d.fm p → d.pr g (o s) → e.pr g p) ∧
  (∀ g p, d.pr (c s (negF s p) g) (o s) → e.pr g p) ∧
  (∀ g p q, d.pr (c s p g) q → e.pr g (impF s p q)) ∧
  (∀ g p q, d.pr g (impF s p q) → d.pr g p → e.pr g q) ∧
  (∀ g p i a, d.num i → d.ren (inst s i) p a → d.pr g a → e.pr g (exF s p)) ∧
  (∀ g h p q b, d.pr g (exF s p) → d.rcs (rais s) g h → d.ren (rais s) q b → d.pr (c s p h) b → e.pr g q) ∧
  (∀ g i, d.ctx g → d.num i → e.pr g (eqF s i i)) ∧
  (∀ g i j p a b, d.pr g (eqF s i j) → d.ren (inst s i) p a → d.ren (inst s j) p b → d.pr g a → e.pr g b) ∧
  (∀ g, d.ctx g → e.pr g (extF s)) ∧
  (∀ g m p i q, d.ctx g → d.num i → d.strat m p → d.ren (delt s i) p q → e.pr g (compF s q))

def Step : Prop := syntaxStep s d e ∧ envStep s d e ∧ mapStep s d e ∧ renameStep s d e ∧ proofStep s d e


theorem step_self : Step s d d ↔ Closed s d := Iff.rfl

variable {s}
set_option maxHeartbeats 2000000

theorem step_mono {P Q R S : M → Prop} (hi : ∀ x, Q x → P x) (ho : ∀ x, R x → S x)
    (hStep : Step s (facts s P) (facts s R)) : Step s (facts s Q) (facts s S) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact ho _ (hStep.1.1)
  · intro i h0
    exact ho _ (hStep.1.2.1 i (hi _ h0))
  · exact ho _ (hStep.1.2.2.1)
  · intro i j h0 h1
    exact ho _ (hStep.1.2.2.2.1 i j (hi _ h0) (hi _ h1))
  · intro i j h0 h1
    exact ho _ (hStep.1.2.2.2.2.1 i j (hi _ h0) (hi _ h1))
  · intro p q h0 h1
    exact ho _ (hStep.1.2.2.2.2.2.1 p q (hi _ h0) (hi _ h1))
  · intro p h0
    exact ho _ (hStep.1.2.2.2.2.2.2.1 p (hi _ h0))
  · exact ho _ (hStep.1.2.2.2.2.2.2.2.1)
  · intro p g h0 h1
    exact ho _ (hStep.1.2.2.2.2.2.2.2.2.1 p g (hi _ h0) (hi _ h1))
  · intro p g h0 h1
    exact ho _ (hStep.1.2.2.2.2.2.2.2.2.2.1 p g (hi _ h0) (hi _ h1))
  · intro p q g h0 h1
    exact ho _ (hStep.1.2.2.2.2.2.2.2.2.2.2.1 p q g (hi _ h0) (hi _ h1))
  · intro g h0
    exact ho _ (hStep.1.2.2.2.2.2.2.2.2.2.2.2.1 g (hi _ h0))
  · intro p g h h0 h1
    exact ho _ (hStep.1.2.2.2.2.2.2.2.2.2.2.2.2 p g h (hi _ h0) (hi _ h1))
  · exact ho _ (hStep.2.1.1)
  · intro k m h0 h1
    exact ho _ (hStep.2.1.2.1 k m (hi _ h0) (hi _ h1))
  · intro m h0
    exact ho _ (hStep.2.1.2.2.1 m (hi _ h0))
  · intro i h0
    exact ho _ (hStep.2.1.2.2.2.1 i (hi _ h0))
  · intro i h0
    exact ho _ (hStep.2.1.2.2.2.2.1 i (hi _ h0))
  · exact ho _ (hStep.2.1.2.2.2.2.2)
  · intro i h0
    exact ho _ (hStep.2.2.1.1 i (hi _ h0))
  · intro k m h0 h1
    exact ho _ (hStep.2.2.1.2.1 k m (hi _ h0) (hi _ h1))
  · intro k m i j h0 h1
    exact ho _ (hStep.2.2.1.2.2.1 k m i j (hi _ h0) (hi _ h1))
  · intro m h0
    exact ho _ (hStep.2.2.1.2.2.2.1 m (hi _ h0))
  · intro m i j h0
    exact ho _ (hStep.2.2.1.2.2.2.2.1 m i j (hi _ h0))
  · intro i h0
    exact ho _ (hStep.2.2.1.2.2.2.2.2.1 i (hi _ h0))
  · intro i j h0 h1
    exact ho _ (hStep.2.2.1.2.2.2.2.2.2.1 i j (hi _ h0) (hi _ h1))
  · intro i h0
    exact ho _ (hStep.2.2.1.2.2.2.2.2.2.2.1 i (hi _ h0))
  · intro i j h0 h1 h2
    exact ho _ (hStep.2.2.1.2.2.2.2.2.2.2.2.1 i j (hi _ h0) (hi _ h1) h2)
  · intro j h0
    exact ho _ (hStep.2.2.1.2.2.2.2.2.2.2.2.2 j (hi _ h0))
  · intro m h0
    exact ho _ (hStep.2.2.2.1.1 m (hi _ h0))
  · intro m i j a b h0 h1
    exact ho _ (hStep.2.2.2.1.2.1 m i j a b (hi _ h0) (hi _ h1))
  · intro m i j a b h0 h1
    exact ho _ (hStep.2.2.2.1.2.2.1 m i j a b (hi _ h0) (hi _ h1))
  · intro m p q a b h0 h1
    exact ho _ (hStep.2.2.2.1.2.2.2.1 m p q a b (hi _ h0) (hi _ h1))
  · intro m p q h0
    exact ho _ (hStep.2.2.2.1.2.2.2.2.1 m p q (hi _ h0))
  · intro m h0
    exact ho _ (hStep.2.2.2.1.2.2.2.2.2.1 m (hi _ h0))
  · intro m p q g h h0 h1
    exact ho _ (hStep.2.2.2.1.2.2.2.2.2.2.1 m p q g h (hi _ h0) (hi _ h1))
  · intro m h0
    exact ho _ (hStep.2.2.2.1.2.2.2.2.2.2.2.1 m (hi _ h0))
  · intro m i j a h0 h1
    exact ho _ (hStep.2.2.2.1.2.2.2.2.2.2.2.2.1 m i j a (hi _ h0) (hi _ h1))
  · intro m i j a h0 h1
    exact ho _ (hStep.2.2.2.1.2.2.2.2.2.2.2.2.2.1 m i j a (hi _ h0) (hi _ h1))
  · intro m p q h0 h1
    exact ho _ (hStep.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 m p q (hi _ h0) (hi _ h1))
  · intro m p k h0 h1
    exact ho _ (hStep.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2 m p k (hi _ h0) (hi _ h1))
  · intro p g h0
    exact ho _ (hStep.2.2.2.2.1 p g (hi _ h0))
  · intro g h p h0 h1
    exact ho _ (hStep.2.2.2.2.2.1 g h p (hi _ h0) (hi _ h1))
  · intro m g h p q h0 h1 h2
    exact ho _ (hStep.2.2.2.2.2.2.1 m g h p q (hi _ h0) (hi _ h1) (hi _ h2))
  · intro g p q h0 h1
    exact ho _ (hStep.2.2.2.2.2.2.2.1 g p q (hi _ h0) (hi _ h1))
  · intro g p h0 h1
    exact ho _ (hStep.2.2.2.2.2.2.2.2.1 g p (hi _ h0) (hi _ h1))
  · intro g p h0
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.1 g p (hi _ h0))
  · intro g p q h0
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.1 g p q (hi _ h0))
  · intro g p q h0 h1
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.2.1 g p q (hi _ h0) (hi _ h1))
  · intro g p i a h0 h1 h2
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.2.2.1 g p i a (hi _ h0) (hi _ h1) (hi _ h2))
  · intro g h p q b h0 h1 h2 h3
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g h p q b (hi _ h0) (hi _ h1) (hi _ h2) (hi _ h3))
  · intro g i h0 h1
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i (hi _ h0) (hi _ h1))
  · intro g i j p a b h0 h1 h2 h3
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i j p a b (hi _ h0) (hi _ h1) (hi _ h2) (hi _ h3))
  · intro g h0
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (hi _ h0))
  · intro g m p i q h0 h1 h2 h3
    exact ho _ (hStep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g m p i q (hi _ h0) (hi _ h1) (hi _ h2) (hi _ h3))

/-- The set H of all pair trees is an upper bound for the deductive closure.
    Its pair inversion property bounds all arguments of the input facts. -/
theorem closed_all {H : M} (h0 : s.mem (o s) H)
    (hc : ∀ x y, s.mem (c s x y) H ↔ s.mem x H ∧ s.mem y H) :
    Closed s (store s H) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals
    intros
    simp only [store, extF, compF, iffF, andF, allF, negF, eqF, memF, impF, exF,
      rais, delt, inst, lift, put, ten, nine, eight, seven, six, five, four,
      three, two, one, su, hc, h0, true_and, and_true] at *
  all_goals
    grind only

end ZF.Code.Finite
