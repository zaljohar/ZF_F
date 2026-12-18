import ZF.Quote

/-!
Syntactic closedness of generated sentences. A scope is the set of allowed
free names. Quantifying over i permits this name within the binder.
-/
namespace ZF

def Term.scoped (allowed : Nat → Prop) : Term → Prop
  | .var i => allowed i
  | .zero => True
  | .pair a b => a.scoped allowed ∧ b.scoped allowed

def Form.scoped (allowed : Nat → Prop) : Form → Prop
  | .bot => True
  | .eq a b | .mem a b => a.scoped allowed ∧ b.scoped allowed
  | .imp p q => p.scoped allowed ∧ q.scoped allowed
  | .ex i p => p.scoped (fun j => j = i ∨ allowed j)

def Form.Closed (p : Form) : Prop := p.scoped (fun _ => False)

theorem Term.eval_agree {M : Type} (s : Str M) (v w : Nat → M) (t : Term)
    (a : Nat → Prop) (h : t.scoped a) (hvw : ∀ i, a i → v i = w i) :
    t.eval s v = t.eval s w := by
  induction t with
  | var i => exact hvw i h
  | zero => rfl
  | pair _ _ ih jh => exact congrArg₂ s.pair (ih h.1) (jh h.2)

theorem Form.eval_agree {M : Type} (s : Str M) (v w : Nat → M) (p : Form)
    (a : Nat → Prop) (h : p.scoped a) (hvw : ∀ i, a i → v i = w i) :
    p.eval s v ↔ p.eval s w := by
  induction p generalizing v w a with
  | bot => rfl
  | eq x y | mem x y =>
    simp only [eval, x.eval_agree s v w a h.1 hvw, y.eval_agree s v w a h.2 hvw]
  | imp _ _ ih jh => exact imp_congr (ih v w a h.1 hvw) (jh v w a h.2 hvw)
  | ex i p ih =>
    apply exists_congr
    intro x
    apply ih _ _ (fun j => j = i ∨ a j) h
    intro j hj
    by_cases e : j = i
    · subst j; simp
    · simp only [Function.update_of_ne e, hvw j (hj.resolve_left e)]

theorem Form.Closed.independent {p : Form} (h : p.Closed)
    {M : Type} (s : Str M) (v w : Nat → M) : p.eval s v ↔ p.eval s w :=
  p.eval_agree s v w (fun _ => False) h (fun _ he => he.elim)

namespace Quote

theorem rename_scoped {d : Nat} {t : Term} (ok : good d t = true)
    {a : Nat → Prop} (ha : ∀ i, i < d → a i) : (rename d t).scoped a := by
  induction t with
  | var i =>
    have h : i < d := of_decide_eq_true ok
    exact ha _ (by omega)
  | zero => exact trivial
  | pair _ _ ih jh =>
    have ht := Bool.and_eq_true_iff.mp ok
    exact ⟨ih ht.1,jh ht.2⟩

private theorem allow_next {d : Nat} {a : Nat → Prop} (ha : ∀ i, i < d → a i) :
    ∀ j, j < d + 1 → j = d ∨ a j := by
  intro j hj
  exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)).imp_right (ha j)

theorem Tree.compile_scoped {d : Nat} {t : Tree} (ok : t.ok d = true)
    {a : Nat → Prop} (ha : ∀ i, i < d → a i) : (t.compile d).scoped a := by
  induction t generalizing d a with
  | bot => exact trivial
  | top => exact ⟨trivial,trivial⟩
  | eq x y | mem x y =>
    have hok := Bool.and_eq_true_iff.mp ok
    exact ⟨rename_scoped hok.1 ha, rename_scoped hok.2 ha⟩
  | neg p ih => exact ⟨ih ok ha, trivial⟩
  | imp p q ih jh | conj p q ih jh | disj p q ih jh | iff p q ih jh =>
    have hok := Bool.and_eq_true_iff.mp ok
    have hp := ih hok.1 ha
    have hq := jh hok.2 ha
    simp only [compile,fneg,fconj,Form.scoped,hp,hq,and_self]
  | ex p ih => exact ih ok (allow_next ha)
  | all p ih => exact ⟨⟨ih ok (allow_next ha), trivial⟩, trivial⟩

theorem sentence_closed (P : {M : Type} → Str M → Prop) (t : Tree) (h : t.ok 0 = true)
    (e : ∀ {M : Type} (s : Str M) (v : Nat → M), t.eval s v ↔ P s) :
    (sentence P t h e).form.Closed :=
  Tree.compile_scoped h (fun _ hi => Nat.not_lt_zero _ hi)

open Lean Meta Elab Tactic

/-- Extract the generic closure proof for a sentence built with reify_fo. -/
elab "check_fo_closed" : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  unless g.isAppOfArity ``Form.Closed 1 do throwError "expected ZF.Form.Closed"
  let pr := g.appArg!
  unless pr.isAppOfArity ``Sentence.form 2 do throwError "expected a projection from a sentence"
  let mut obj := pr.appArg!
  for _ in [:32] do
    if obj.isAppOfArity ``sentence 4 then
      let proof := mkAppN (mkConst ``sentence_closed) obj.getAppArgs
      closeMainGoal `check_fo_closed proof
      return
    let some u ← unfoldDefinition? obj | break
    obj := u.headBeta
  throwError "expected a sentence built by reify_fo"

end Quote
end ZF
