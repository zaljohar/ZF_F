import ZF.QuoteBase
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Util

/-!
  The tactic computes a candidate first-order expression from transparent Lean
  definitions. The two proofs accepted by the kernel use reduction and the
  compilation theorem in QuoteBase. A non-first-order relation will fail.
-/

namespace ZF.Quote

open Lean Meta Elab Tactic

private structure Ctx where
  carrier : Expr
  str : Expr
  env : Expr
  n : Nat
  binders : List Expr := []

private def Ctx.field? (ctx : Ctx) (e : Expr) (nm : Name) (idx arity : Nat) : Bool :=
  if e.isAppOfArity nm (2 + arity) then
    e.getAppArgs[1]! == ctx.str
  else
    match e.getAppFn with
    | .proj ``Str i s => i == idx && s == ctx.str && e.getAppNumArgs == arity
    | _ => false

private def Ctx.bound? (ctx : Ctx) (x : Expr) : MetaM (Option Nat) := do
  if x.isFVar then
    return ctx.binders.findIdx? (fun y => x == y)
  if x.isApp && x.appFn! == ctx.env then
    let some i ← getNatValue? x.appArg! | return none
    if i < ctx.n then return some (ctx.binders.length + ctx.n - 1 - i)
    throwError "free slot {i} exceeds the declared arity {ctx.n}"
  return none

private partial def quoteTerm (ctx : Ctx) (t : Expr) : MetaM Expr := do
  if let some i ← ctx.bound? t then
    return mkApp (mkConst ``Term.var) (mkNatLit i)
  let e ← whnf t
  if let some i ← ctx.bound? e then
    return mkApp (mkConst ``Term.var) (mkNatLit i)
  if ctx.field? e ``Str.zero 1 0 then return mkConst ``Term.zero
  if ctx.field? e ``Str.pair 2 2 then
    let a ← quoteTerm ctx e.appFn!.appArg!
    let b ← quoteTerm ctx e.appArg!
    return mkApp2 (mkConst ``Term.pair) a b
  throwError "not a first-order set term: {t}\nHead normal form: {e}"

private partial def quoteProp (ctx : Ctx) (p : Expr) : MetaM Expr := do
  let e ← whnf p
  if e.isConstOf ``False then return mkConst ``Tree.bot
  if e.isConstOf ``True then return mkConst ``Tree.top
  if e.isAppOfArity ``Eq 3 || ctx.field? e ``Str.mem 0 2 then
    let a ← quoteTerm ctx e.appFn!.appArg!
    let b ← quoteTerm ctx e.appArg!
    return mkApp2 (mkConst (if e.isAppOfArity ``Eq 3 then ``Tree.eq else ``Tree.mem)) a b
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    let a ← quoteProp ctx e.appFn!.appArg!
    let b ← quoteProp ctx e.appArg!
    let op := if e.isAppOfArity ``And 2 then ``Tree.conj else if e.isAppOfArity ``Or 2 then ``Tree.disj else ``Tree.iff
    return mkApp2 (mkConst op) a b
  if e.isAppOfArity ``Exists 2 then
    unless ← isDefEq ctx.carrier e.appFn!.appArg! do throwError "quantifier ranges over the wrong domain: {p}"
    return ← withLocalDeclD `x ctx.carrier fun x => do
      let a ← quoteProp {ctx with binders := x :: ctx.binders} (mkApp e.appArg! x)
      return mkApp (mkConst ``Tree.ex) a
  if let .forallE _ dom body _ := e then
    if ← isDefEq ctx.carrier dom then
      return ← withLocalDeclD `x ctx.carrier fun x => do
        let a ← quoteProp {ctx with binders := x :: ctx.binders} (body.instantiate1 x)
        return mkApp (mkConst ``Tree.all) a
    if !body.hasLooseBVars && (← isProp dom) then
      let a ← quoteProp ctx dom
      let b ← quoteProp ctx body
      return mkApp2 (mkConst ``Tree.imp) a b
  throwError "not a first-order proposition: {p}\nHead normal form: {e}"

/-- Reify an expression in a local context. Variables are listed from the
innermost slot out. The caller supplies a kernel-checked interpretation. -/
def quoteSlots (carrier str prop : Expr) (slots : List Expr) : MetaM Expr :=
  quoteProp ⟨carrier,str,mkConst ``False,0,slots⟩ prop

private def reify (goal : Expr) : MetaM Expr := do
  let target ← instantiateMVars goal
  let mode ← if target.isAppOfArity ``Sentence 1 then pure 0
    else if target.isAppOfArity ``Predicate 1 then pure 1
    else if target.isAppOfArity ``Relation 2 then pure 2
    else throwError "reify_fo expects a ZF.Sentence, ZF.Predicate or ZF.Relation"
  let n ← if mode == 2 then do
      let some k ← getNatValue? target.appFn!.appArg! | throwError "expected a numeric arity"
      pure k
    else pure mode
  let p := target.appArg!
  withLocalDecl `M .implicit (mkSort 1) fun m =>
    withLocalDeclD `s (mkApp (mkConst ``Str) m) fun s => do
      let envType ← mkArrow (mkConst ``Nat) m
      withLocalDeclD `v envType fun v => do
        let ctx : Ctx := ⟨m,s,v,n,[]⟩
        let f := mkApp2 p m s
        let prop := match mode with
          | 0 => f
          | 1 => mkApp f (mkApp v (mkNatLit 0))
          | _ => mkApp f v
        let t ← quoteProp ctx prop
        let good ← mkEqRefl (mkConst ``Bool.true)
        let refl ← mkLambdaFVars #[m,s,v] (mkApp (mkConst ``Iff.refl) prop)
        let f' := match mode with
          | 0 => mkConst ``sentence
          | 1 => mkConst ``predicate
          | _ => mkApp (mkConst ``relation) target.appFn!.appArg!
        return mkApp4 f' p t good refl

elab "reify_fo" : tactic => withMainContext do
  let val ← reify (← getMainTarget)
  closeMainGoal `reify_fo val

end ZF.Quote
