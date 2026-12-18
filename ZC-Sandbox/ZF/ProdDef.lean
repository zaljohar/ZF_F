import Lean.Meta.Transform
import ZF.ProdRead

/-! The automation only generates proofs using the operation elimination
and quotation lemmas. -/
namespace ZF.Prod
open Lean Meta Elab Tactic
private def fromQuote (m s p i x body : Expr) : MetaM Expr := do
  let mut params := []
  for decl in ← getLCtx do
    if decl.toExpr != i && decl.toExpr != x && (← isDefEq decl.type m) then
      params := decl.toExpr :: params
  let slots := i :: x :: params
  let t ← Quote.quoteSlots m s body slots.reverse
  let n := mkNatLit slots.length
  let ok ← mkEqRefl (mkConst ``Bool.true)
  let refl ← mkLambdaFVars #[i,x] (mkApp (mkConst ``Iff.refl) body)
  let z := mkApp2 (mkConst ``Str.zero) m s
  let mut v := mkLambda `i .default (mkConst ``Nat) z
  for u in slots.reverse do
    v := mkApp3 (mkConst ``Quote.push) m (if u == i || u == x then z else u) v
  return mkApp8 (mkConst ``Def.ofQuote) m s p t n v ok refl

private def stepDef (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  unless target.isAppOfArity ``Def 3 do throwError "expected Def"
  let m := target.getAppArgs[0]!
  let s := target.getAppArgs[1]!
  let p := target.appArg!
  withLocalDeclD `i m fun i => withLocalDeclD `x m fun x => do
    let b ← Core.betaReduce (mkApp2 p i x)
    let proj? := b.find? fun t => !t.hasLooseBVars && (t.isAppOfArity ``fst 3 || t.isAppOfArity ``snd 3)
    let get? := proj? <|> b.find? fun t => !t.hasLooseBVars &&
      (t.isAppOfArity ``ZF.Prod.get 5 || t.isAppOfArity ``rd 4 ||
       t.isAppOfArity ``fst 3 || t.isAppOfArity ``snd 3)
    if let some w := get? then
      let a := w.getAppArgs
      let z := mkApp2 (mkConst ``Str.zero) m s
      let (n,f,j) := if w.isAppOf ``ZF.Prod.get then (a[2]!,a[3]!,a[4]!)
        else if w.isAppOf ``rd then (mkNatLit 0,a[2]!,a[3]!)
        else if w.isAppOf ``fst then (mkNatLit 1,a[2]!,z)
        else (mkNatLit 2,a[2]!,z)
      let f' ← mkLambdaFVars #[i,x] f
      let j' ← mkLambdaFVars #[i,x] j
      let body ← withLocalDeclD `u m fun u => do
        let r := b.replace fun t => if t == w then some u else none
        mkLambdaFVars #[i,x,u] r
      let [g'] ← g.apply (mkApp6 (mkConst ``Def.step) m s n f' j' body)
        | throwError "failed operation elimination"
      return some g'
    else
      let proof ← fromQuote m s p i x b
      unless ← g.checkedAssign proof do throwError "invalid quote"
      return none

elab "product_def" : tactic => do
  let mut g ← getMainGoal
  repeat
    match ← stepDef g with
    | none => break
    | some g' => g := g'
  replaceMainGoal []

end ZF.Prod
