import ZF.Logic

/-!
A checked compilation of first-order formulas with convenient classical connectives
and locally nameless slots to the small language used by the proof calculus.

The two components of each certificate are ordinary data and a correctness proof.
The external predicate does not occur in the syntax passed to the proof calculus.
-/

namespace ZF

structure Sentence (P : {M : Type} → Str M → Prop) where
  form : Form
  correct : ∀ {M : Type} (s : Str M) (v : Nat → M), form.eval s v ↔ P s

structure Predicate (P : {M : Type} → Str M → M → Prop) where
  form : Form
  correct : ∀ {M : Type} (s : Str M) (v : Nat → M), form.eval s v ↔ P s (v 0)

structure Relation (n : Nat) (P : {M : Type} → Str M → (Nat → M) → Prop) where
  form : Form
  correct : ∀ {M : Type} (s : Str M) (v : Nat → M), form.eval s v ↔ P s v

namespace Quote

variable {M : Type}

def push (x : M) (w : Nat → M) : Nat → M
  | 0 => x
  | i+1 => w i

def rename (d : Nat) : Term → Term
  | .zero => .zero
  | .var i => .var (d - 1 - i)
  | .pair a b => .pair (rename d a) (rename d b)

def good (d : Nat) : Term → Bool
  | .zero => true
  | .var i => decide (i < d)
  | .pair a b => good d a && good d b

def Agree (d : Nat) (v w : Nat → M) := ∀ i, i < d → v (d - 1 - i) = w i

theorem liftAgree {d : Nat} {v w : Nat → M} (h : Agree d v w) (x : M) :
    Agree (d + 1) (Function.update v d x) (push x w) := by
  rintro (_|i) hi
  · exact Function.update_self _ _ _
  · have hl : i < d := by omega
    have hn : d - 1 - i ≠ d := by omega
    rw [show d + 1 - 1 - (i+1) = d - 1 - i by omega, Function.update_of_ne hn]
    exact h i hl

theorem term_correct (s : Str M) (v w : Nat → M) (d : Nat) (t : Term)
    (h : Agree d v w) (ok : good d t = true) :
    (rename d t).eval s v = t.eval s w := by
  induction t with
  | zero => rfl
  | var i => exact h i (of_decide_eq_true ok)
  | pair a b ha hb =>
    have hok := Bool.and_eq_true_iff.mp ok
    exact congrArg₂ s.pair (ha hok.1) (hb hok.2)

inductive Tree where
  | bot
  | top
  | eq (a b : Term)
  | mem (a b : Term)
  | imp (a b : Tree)
  | neg (a : Tree)
  | conj (a b : Tree)
  | disj (a b : Tree)
  | iff (a b : Tree)
  | ex (a : Tree)
  | all (a : Tree)

def Tree.ok (d : Nat) : Tree → Bool
  | .bot | .top => true
  | .eq a b | .mem a b => good d a && good d b
  | .neg a => a.ok d
  | .imp a b | .conj a b | .disj a b | .iff a b => a.ok d && b.ok d
  | .ex a | .all a => a.ok (d+1)

def Tree.eval (s : Str M) (w : Nat → M) : Tree → Prop
  | .bot => False
  | .top => True
  | .eq a b => a.eval s w = b.eval s w
  | .mem a b => s.mem (a.eval s w) (b.eval s w)
  | .imp a b => a.eval s w → b.eval s w
  | .neg a => ¬ a.eval s w
  | .conj a b => a.eval s w ∧ b.eval s w
  | .disj a b => a.eval s w ∨ b.eval s w
  | .iff a b => a.eval s w ↔ b.eval s w
  | .ex a => ∃ x, a.eval s (push x w)
  | .all a => ∀ x, a.eval s (push x w)

def fneg (p : Form) : Form := .imp p .bot
def fconj (p q : Form) : Form := fneg (.imp p (fneg q))

def Tree.compile (d : Nat) : Tree → Form
  | .bot => .bot
  | .top => fneg .bot
  | .eq a b => .eq (rename d a) (rename d b)
  | .mem a b => .mem (rename d a) (rename d b)
  | .neg a => fneg (a.compile d)
  | .imp a b => .imp (a.compile d) (b.compile d)
  | .conj a b => fconj (a.compile d) (b.compile d)
  | .disj a b => .imp (fneg (a.compile d)) (b.compile d)
  | .iff a b => fconj (.imp (a.compile d) (b.compile d)) (.imp (b.compile d) (a.compile d))
  | .ex a => .ex d (a.compile (d+1))
  | .all a => fneg (.ex d (fneg (a.compile (d+1))))

theorem eval_neg (s : Str M) (v : Nat → M) (p : Form) :
    (fneg p).eval s v ↔ ¬ p.eval s v := Iff.rfl

theorem eval_conj (s : Str M) (v : Nat → M) (p q : Form) :
    (fconj p q).eval s v ↔ p.eval s v ∧ q.eval s v := by
  simp only [fconj, eval_neg, Form.eval, not_imp, not_not]

theorem Tree.correct (s : Str M) (v w : Nat → M) (d : Nat) (t : Tree)
    (h : Agree d v w) (ok : t.ok d = true) :
    (t.compile d).eval s v ↔ t.eval s w := by
  induction t generalizing d v w with
  | bot => exact Iff.rfl
  | top => simp [compile, eval_neg, Form.eval, eval]
  | eq a b | mem a b =>
    have hok := Bool.and_eq_true_iff.mp ok
    simp only [compile, Form.eval, eval, term_correct s v w d a h hok.1, term_correct s v w d b h hok.2]
  | neg a ha => exact not_congr (ha v w d h ok)
  | imp a b ha hb | conj a b ha hb | disj a b ha hb | iff a b ha hb =>
    have hok := Bool.and_eq_true_iff.mp ok
    simp only [compile, eval_conj, Form.eval, eval_neg, eval, ha v w d h hok.1, hb v w d h hok.2,
      ← Classical.or_iff_not_imp_left, ← iff_iff_implies_and_implies]
  | ex a ha => exact exists_congr fun x => ha _ _ _ (liftAgree h x) ok
  | all a ha =>
    simp only [compile, eval_neg, Form.eval, eval, not_exists, not_not]
    exact forall_congr' fun x => ha _ _ _ (liftAgree h x) ok

def sentence (P : {M : Type} → Str M → Prop) (t : Tree) (h : t.ok 0 = true)
    (e : ∀ {M : Type} (s : Str M) (v : Nat → M), t.eval s v ↔ P s) : Sentence P where
  form := t.compile 0
  correct s v := (t.correct s v v 0 (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) h).trans (e s v)

def predicate (P : {M : Type} → Str M → M → Prop) (t : Tree) (h : t.ok 1 = true)
    (e : ∀ {M : Type} (s : Str M) (v : Nat → M), t.eval s v ↔ P s (v 0)) : Predicate P where
  form := t.compile 1
  correct s v := (t.correct s v v 1 (by rintro (_|i) h'; rfl; omega) h).trans (e s v)

def revEnv (n : Nat) (v : Nat → M) := fun i => v (n - 1 - i)

def relation (n : Nat) (P : {M : Type} → Str M → (Nat → M) → Prop) (t : Tree) (h : t.ok n = true)
    (e : ∀ {M : Type} (s : Str M) (v : Nat → M), t.eval s (revEnv n v) ↔ P s v) : Relation n P where
  form := t.compile n
  correct s v := (t.correct s v (revEnv n v) n (fun _ _ => rfl) h).trans (e s v)

end Quote
end ZF
