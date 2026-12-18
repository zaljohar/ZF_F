import ZF.Rules
/-! The hypotheses for internal soundness. These are formulas over the
    object domain. No proof relation occurs in the semantic conditions. -/
namespace ZF.Code
variable {M : Type} (s : Str M)

structure Sem (M : Type) where
  obj : M → Prop
  rel : M → M → Prop
  val : M → Prop
  get : M → M → M → Prop
  sat : M → M → Prop
  ass : M → M → Prop

def tables (u r a t l : M) : Sem M where
  obj x := s.mem x u
  rel x y := s.mem (c s x y) r
  val v := s.mem v a
  get v i x := s.mem (c s i x) v
  sat v p := s.mem (c s v p) t
  ass v g := s.mem (c s v g) l

variable (d : Data M) (e : Sem M)
def Trees (H : M) : Prop :=
  s.mem (o s) H ∧ (∀ a b, s.mem a H → s.mem b H → s.mem (c s a b) H)

def Syntax (H : M) : Prop :=
  Trees s H ∧ syntaxRules s d ∧ envRules s d ∧ mapRules s d ∧
  (∀ i, d.num i → s.mem i H) ∧ (∀ p, d.fm p → s.mem p H) ∧
  (∀ g, d.ctx g → s.mem g H) ∧ (∀ m, d.env m → s.mem m H) ∧
  (∀ i, d.num i → i = o s ∨ ∃ j, d.num j ∧ i = su s j) ∧
  (∀ p g, d.ctx (c s p g) → d.fm p ∧ d.ctx g) ∧
  (∀ p q, d.fm (impF s p q) → d.fm p ∧ d.fm q) ∧
  (∀ i j, d.fm (eqF s i j) → d.num i ∧ d.num j) ∧
  (∀ m, d.env (lift s m) → d.env m) ∧
  (∀ m i j, d.ap m i j → d.env m ∧ d.num i ∧ d.num j) ∧
  (∀ m i j k, d.ap m i j → d.ap m i k → j = k) ∧
  (∀ m i, d.env m → d.num i → ∃ j, d.ap m i j) ∧
  (∀ m p, d.strat m p → d.env m ∧ d.fm p) ∧
  (∀ m, d.env m → d.strat m (o s)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j a → d.strat m (eqF s i j)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j (su s a) → d.strat m (memF s i j)) ∧
  (∀ m p q, d.strat m p → d.strat m q → d.strat m (impF s p q)) ∧
  (∀ m p k, d.num k → d.strat (put s k m) p → d.strat m (exF s p))

def Push (v x w : M) : Prop :=
  e.val w ∧ e.get w (o s) x ∧
    ∀ i y, d.num i → (e.get w (su s i) y ↔ e.get v i y)
def Upd (v i x w : M) : Prop :=
  e.val w ∧ e.get w i x ∧
    ∀ j y, d.num j → j ≠ i → (e.get w j y ↔ e.get v j y)
def Pull (m v w : M) : Prop :=
  e.val w ∧ ∀ i j x, d.ap m i j → (e.get w i x ↔ e.get v j x)

def Assignments : Prop :=
  (∃ v, e.val v) ∧
  (∀ v i, e.val v → d.num i → ∃ x, e.get v i x) ∧
  (∀ v i x, e.val v → d.num i → e.get v i x → e.obj x) ∧
  (∀ v i x y, e.val v → d.num i → e.get v i x → e.get v i y → x = y) ∧
  (∀ v w, e.val v → e.val w → (∀ i x, d.num i → (e.get v i x ↔ e.get w i x)) → v = w) ∧
  (∀ v x, e.val v → e.obj x → ∃ w, Push s d e v x w) ∧
  (∀ m v, d.env m → e.val v → ∃ w, Pull d e m v w)

def Truth : Prop :=
  (∀ v, e.val v → ¬ e.sat v (o s)) ∧
  (∀ v i j x y, e.val v → d.num i → d.num j → e.get v i x → e.get v j y →
    (e.sat v (eqF s i j) ↔ x = y)) ∧
  (∀ v i j x y, e.val v → d.num i → d.num j → e.get v i x → e.get v j y →
    (e.sat v (memF s i j) ↔ e.rel x y)) ∧
  (∀ v p q, e.val v → d.fm p → d.fm q →
    (e.sat v (impF s p q) ↔ (e.sat v p → e.sat v q))) ∧
  (∀ v p, e.val v → d.fm p →
    (e.sat v (exF s p) ↔ ∃ x w, e.obj x ∧ Push s d e v x w ∧ e.sat w p)) ∧
  (∀ v, e.val v → e.ass v (o s)) ∧
  (∀ v p g, e.val v → d.fm p → d.ctx g →
    (e.ass v (c s p g) ↔ e.sat v p ∧ e.ass v g))

def NFconditions : Prop :=
  (∀ x y, e.obj x → e.obj y → (∀ z, e.obj z → (e.rel z x ↔ e.rel z y)) → x = y) ∧
  (∀ v m p i, e.val v → d.strat m p → d.num i →
    ∃ y, e.obj y ∧ ∀ x w, e.obj x → Upd d e v i x w → (e.rel x y ↔ e.sat w p))

def InternalModel : Prop :=
  ∃ H b u r a t l, Syntax s (store s b) H ∧
    Assignments s (store s b) (tables s u r a t l) ∧
    Truth s (store s b) (tables s u r a t l) ∧
    NFconditions (store s b) (tables s u r a t l)

end ZF.Code
