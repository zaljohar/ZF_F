import ZF.ProofSound
import ZF.ProofCompact
import ZF.ProofSupport

/-!
Completeness of the finite calculus. We construct a model on the quotient of
ground terms by the equality read off from an assignment to the clauses.
The truth lemma uses the Henkin witness clause in the existential case.
-/

namespace ZF
namespace Henkin

/-- Facts forced by the ground clauses. -/
structure Reading (T : Form → Prop) (p : Form) (b : Atom → Prop) : Prop where
  equiv : Equivalence (fun x y => b (.eq x y))
  pair {x y u v} : b (.eq x u) → b (.eq y v) → b (.eq (.pair x y) (.pair u v))
  mem {x y u v} : b (.eq x u) → b (.eq y v) → b (.mem x y) → b (.mem u v)
  bot (v) : ¬ b (.val .bot v)
  eqv (x y v) : b (.val (.eq x y) v) ↔ b (.eq (inst v x) (inst v y))
  memv (x y v) : b (.val (.mem x y) v) ↔ b (.mem (inst v x) (inst v y))
  imp (q r v) : b (.val (.imp q r) v) ↔ (b (.val q v) → b (.val r v))
  ex (i q v) : b (.val (.ex i q) v) ↔ ∃ x, b (.val q (put v i x))
  premise (q) : T q → ∀ v, b (.val q v)
  deny : ¬ b (.val p start)

variable {T : Form → Prop} {p : Form} {b : Atom → Prop}

theorem read_clauses (h : ∀ c, Rule T p c → ok b c) : Reading T p b := by
  constructor
  · constructor
    · intro x
      simpa [ok,yes] using h _ (.refl x)
    · intro x y hxy
      have a := h _ (.symm x y)
      simpa [ok,yes,hxy] using a
    · intro x y z hxy hyz
      have a := h _ (.trans x y z)
      simpa [ok,yes,hxy,hyz] using a
  · intro x y u v hx hy
    simpa [ok,yes,hx,hy] using h _ (.pair x y u v)
  · intro x y u v hx hy hxy
    simpa [ok,yes,hx,hy,hxy] using h _ (.mem x y u v)
  · intro v
    simpa [ok,yes] using h _ (.bot v)
  · intro x y v
    constructor
    · intro he
      simpa [ok,yes,he] using h _ (.eqL x y v)
    · intro he
      simpa [ok,yes,he] using h _ (.eqR x y v)
  · intro x y v
    constructor
    · intro he
      simpa [ok,yes,he] using h _ (.memL x y v)
    · intro he
      simpa [ok,yes,he] using h _ (.memR x y v)
  · intro q r v
    constructor
    · intro he hq
      simpa [ok,yes,he,hq] using h _ (.impL q r v)
    · intro himp
      by_cases hq : b (.val q v)
      · simpa [ok,yes,himp hq] using h _ (.impR2 q r v)
      · simpa [ok,yes,hq] using h _ (.impR1 q r v)
  · intro i q v
    constructor
    · intro he
      refine ⟨.witness i q v.1 v.2, ?_⟩
      simpa [ok,yes,he] using h _ (.exL i q v)
    · rintro ⟨x,hx⟩
      simpa [ok,yes,hx] using h _ (.exR i q v x)
  · intro q hq v
    simpa [ok,yes] using h _ (.premise q v hq)
  · simpa [ok,yes] using h _ .deny

namespace Reading

variable (r : Reading T p b)

def same : Setoid Ground := ⟨_,r.equiv⟩
abbrev World := Quotient r.same
def name (x : Ground) : r.World := Quotient.mk r.same x

def model : Str r.World where
  zero := r.name .zero
  pair := Quotient.lift₂ (fun x y => r.name (.pair x y)) (by
    intro x y u v hx hy
    exact Quotient.sound (r.pair hx hy))
  mem := Quotient.lift₂ (fun x y => b (.mem x y)) (by
    intro x y u v hx hy
    exact propext ⟨r.mem hx hy,r.mem (r.equiv.symm hx) (r.equiv.symm hy)⟩)

def assignment (v : Args) : Nat → r.World := r.name ∘ read v

theorem update (v : Args) (i : Nat) (x : Ground) :
    r.assignment (put v i x) = Function.update (r.assignment v) i (r.name x) := by
  unfold assignment
  rw [read_put,Function.comp_update]

theorem term (v : Args) (x : Term) :
    x.eval r.model (r.assignment v) = r.name (inst v x) := by
  induction x with
  | var => rfl
  | zero => rfl
  | pair x y ih jh => rw [Term.eval, ih, jh]; rfl

theorem truth (q : Form) (v : Args) :
    q.eval r.model (r.assignment v) ↔ b (.val q v) := by
  induction q generalizing v with
  | bot => exact ⟨False.elim,r.bot v⟩
  | eq x y =>
    rw [Form.eval,r.term,r.term,r.eqv]
    exact ⟨Quotient.exact,fun h => Quotient.sound h⟩
  | mem x y =>
    rw [Form.eval,r.term,r.term,r.memv]
    rfl
  | imp q s ih jh => rw [Form.eval, ih, jh, r.imp]
  | ex i q ih =>
    rw [Form.eval,r.ex]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      refine ⟨x,(ih _).mp ?_⟩
      rw [r.update]
      exact ha
    · rintro ⟨x,hx⟩
      refine ⟨r.name x,?_⟩
      rw [← r.update]
      exact (ih _).mpr hx

end Reading

/-- A finite initial segment suffices for all variables occurring in a tree. -/
def termBound : Term → Nat
  | .zero => 0
  | .var i => i+1
  | .pair x y => max (termBound x) (termBound y)

def formBound : Form → Nat
  | .bot => 0
  | .eq x y | .mem x y => max (termBound x) (termBound y)
  | .imp p q => max (formBound p) (formBound q)
  | .ex _ p => formBound p

variable {M : Type} (s : Str M) (v w : Nat → M)

theorem term_agree (x : Term) (h : ∀ i, i < termBound x → v i = w i) :
    x.eval s v = x.eval s w := by
  induction x with
  | zero => rfl
  | var i => exact h i (Nat.lt_succ_self i)
  | pair x y ih jh =>
    exact congrArg₂ s.pair
      (ih (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (jh (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))

theorem form_agree (q : Form) (h : ∀ i, i < formBound q → v i = w i) :
    q.eval s v ↔ q.eval s w := by
  induction q generalizing v w with
  | bot => rfl
  | eq x y | mem x y =>
    have h₁ := term_agree s v w x (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
    have h₂ := term_agree s v w y (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
    rw [Form.eval, Form.eval, h₁, h₂]
  | imp q t ih jh =>
    exact imp_congr
      (ih _ _ (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (jh _ _ (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))
  | ex i q ih =>
    apply exists_congr
    intro x
    apply ih
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j hj

theorem Reading.theory (r : Reading T p b) (q : Form) (hq : T q) (v : Nat → r.World) :
    q.eval r.model v := by
  let args : Args := ⟨formBound q,fun i => Classical.choose (Quotient.exists_rep (v i.val))⟩
  apply (form_agree r.model (r.assignment args) v q ?_).mp ((r.truth q args).mpr (r.premise q hq args))
  intro i hi
  change r.name (read args i) = v i
  simp only [read,args,hi, ↓reduceDIte]
  exact Classical.choose_spec (Quotient.exists_rep (v i))

end Henkin

/-- Completeness for ordinary first-order structures without any restrictions
on their membership relation. The result is a finite ground refutation tree. -/
theorem complete {T : Form → Prop} {p : Form}
    (h : ∀ (M : Type) [Nonempty M] (s : Str M), (∀ q, T q → ∀ v, q.eval s v) → ∀ v, p.eval s v) :
    Proves T p := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨b,hb⟩ := Henkin.assignment hn
  let r := Henkin.read_clauses hb
  let _ : Nonempty r.World := ⟨r.name .zero⟩
  exact r.deny ((r.truth p _).mp (h r.World r.model r.theory (r.assignment Henkin.start)))

end ZF
