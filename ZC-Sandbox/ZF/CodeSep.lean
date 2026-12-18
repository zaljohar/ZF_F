import ZF.Separate
import ZF.CodeCore
import Lean.Elab.Tactic.ElabTerm

/-!
Automation for ZC Separation with set parameters.
The tactics first compute the finite list of local parameters and a proposed
formula. The kernel checks agreement with the requested predicate, then
applies the actual scheme. 
-/

namespace ZF.CodeQuote
open ZF.Quote
open Function
variable {M : Type} {s : Str M}

theorem byCodeSep (h : CodeModels s) (A : M) (P : M → Prop) (t : Tree) (n : Nat)
    (v : Nat → M) (ok : t.ok n = true)
    (e : ∀ x, t.eval s (revEnv n (update v 0 x)) ↔ P x) :
    ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ P x := by
  obtain ⟨B,hB⟩ := h.sep A (t.compile n) v
  refine ⟨B,fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
  exact (t.correct s _ (revEnv n (update v 0 x)) n (fun _ _ => rfl) ok).trans (e x)

open Lean Meta Elab Tactic

private def build (m s h goal : Expr) (params : List Expr) (b x : Expr) : MetaM Expr := do
  let some hAnd := if goal.isAppOfArity ``And 2 then some goal else none
    | throwError "expected a conjunction with the bounding membership on its left"
  let lhs := hAnd.appFn!.appArg!
  unless lhs.isAppOfArity ``Str.mem 4 do throwError "expected s.mem x A as first conjunct, saw {lhs}"
  let a := lhs.appArg!
  unless ← isDefEq lhs.appFn!.appArg! x do throwError "expected membership of the input variable"
  let rhs := hAnd.appArg!
  let formals : Array Expr := #[x]
  if (formals.push b).any (fun u => a.containsFVar u.fvarId!) then
    throwError "the bounding set must be independent of all bound variables"
  if rhs.containsFVar b.fvarId! then
    throwError "the defining formula cannot refer to its own result"
  let slots := formals.toList ++ params
  let t ← quoteSlots m s rhs slots.reverse
  let n := mkNatLit slots.length
  let p ← mkLambdaFVars formals rhs
  let refl ← mkLambdaFVars formals (mkApp (mkConst ``Iff.refl) rhs)
  let ok ← mkEqRefl (mkConst ``Bool.true)
  let z := mkApp2 (mkConst ``Str.zero) m s
  let mut v := mkLambda `i .default (mkConst ``Nat) z
  for u in slots.reverse do
    let arg := if formals.contains u then z else u
    v := mkApp3 (mkConst ``push) m arg v
  return mkAppN (mkConst ``byCodeSep) #[m,s,h,a,p,t,n,v,ok,refl]

private def elaborateScheme (h target : Expr) : MetaM Expr := do
  let ht ← inferType h
  unless ht.isAppOfArity ``CodeModels 2 do throwError "expected a proof of ZF.CodeModels, saw {ht}"
  let s := ht.appArg!
  let m := ht.appFn!.appArg!
  let mut params := []
  for decl in ← getLCtx do
    if ← isDefEq decl.type m then params := decl.toExpr :: params
  let goal ← whnf target
  unless goal.isAppOfArity ``Exists 2 do throwError "expected a goal beginning with ∃ B"
  withLocalDeclD `B m fun b => do
    let .forallE _ _ bod _ ← whnf (mkApp goal.appArg! b)
      | throwError "expected ∀ x after ∃ B"
    withLocalDeclD `u m fun u => do
      let bic ← whnf (bod.instantiate1 u)
      unless bic.isAppOfArity ``Iff 2 do throwError "expected a biconditional"
      let rhs ← whnf bic.appArg!
      build m s h rhs params b u

elab "code_sep " h:term : tactic => withMainContext do
  let hyp ← Lean.Elab.Tactic.elabTerm h none
  let g ← getMainGoal
  let val ← elaborateScheme hyp (← instantiateMVars (← g.getType))
  closeMainGoal `code_sep val

end ZF.CodeQuote
