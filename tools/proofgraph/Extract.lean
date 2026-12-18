import GraphImports
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-!
Adapted from zaljohar/HANSON-PROOF, Berkeley graph at 2acf73eb23790325b2a407e41bb2b721b27c1e83.
GraphImports imports every module in one isolated ZF_F proof environment.
The same inventory identifies project declarations by their source module.
-/

open Lean Elab Command Meta

namespace ProofGraph

private def moduleOf (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some idx => env.header.moduleNames[idx]!
  | none => .anonymous

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

/-- The structural part of Lean's ConstantInfo.getUsedConstantsAsSet, including the
constructor self-reference, augmented by recursor rules as in Routes.lean. -/
private def structural (info : ConstantInfo) : NameSet := Id.run do
  match info with
  | .inductInfo v => return .ofList v.ctors
  | .ctorInfo v => return ({} : NameSet).insert v.name
  | .recInfo v =>
    let mut deps : NameSet := .ofList v.all
    for rule in v.rules do
      deps := deps.insert rule.ctor
      for dep in rule.rhs.getUsedConstants do
        deps := deps.insert dep
    return deps
  | _ => return {}

private def prettyType (type : Expr) : MetaM String := do
  return (← ppExpr type).pretty 120

/-- Explicit proof arguments, in binder order. For example, a binder (p : Prop)
is a parameter, while a binder (h : p) is a hypothesis. -/
private def hypotheses (type : Expr) : MetaM (Array Json) :=
  forallTelescope type fun args _ => do
    let mut out := #[]
    for arg in args do
      let d ← arg.fvarId!.getDecl
      if d.binderInfo.isExplicit && (← isProp d.type) then
        out := out.push <| Json.mkObj [
          ("name", toJson d.userName.eraseMacroScopes.toString),
          ("type", toJson (← prettyType d.type))]
    return out

private def namesJson (names : Array Name) : Json :=
  toJson <| (names.qsort Name.lt).map Name.toString

/-- An imported axiom cache can be incomplete for a member of an inductive
block and for later declarations that reference it. Traverse checked constants
and propagate axioms back to all users, including through cycles. -/
private def rootAxioms (env : Environment) (roots : Array Name) :
    MetaM (Std.HashMap Name (Array Name)) := do
  let kernel := env.checked.get
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  let mut axioms := #[]
  let mut users : Std.HashMap Name (Array Name) := {}
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := kernel.find? name | throwError "Unknown declaration {name}"
    if let .axiomInfo _ := info then axioms := axioms.push name
    for dep in info.getUsedConstantsAsSet do
      users := users.insert dep ((users.getD dep #[]).push name)
      todo := dep :: todo
  let mut result : Std.HashMap Name (Array Name) := {}
  for ax in axioms do
    todo := [ax]
    while let name :: rest := todo do
      todo := rest
      let prev := result.getD name #[]
      if prev.contains ax then continue
      result := result.insert name (prev.push ax)
      for user in users.getD name #[] do todo := user :: todo
  return result

private def emit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let some path ← IO.getEnv "ZFF_GRAPH_ROWS" | throwError "Set ZFF_GRAPH_ROWS"
  let some manifest ← IO.getEnv "ZFF_GRAPH_MODULES" | throwError "Set ZFF_GRAPH_MODULES"
  let modules := NameSet.ofList ((← IO.FS.lines manifest).toList.map String.toName)
  let isProject := modules.contains
  let out ← IO.FS.Handle.mk path .write
  let mut roots := #[]
  for (name, info) in env.constants.toList do
    if isProject (moduleOf env name) && !(info.isUnsafe || info.isPartial) then
      roots := roots.push name
  let rooted ← rootAxioms env roots
  let mut pending := (roots.qsort Name.lt).toList
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := kernel.find? name
      | throwError "Missing checked declaration {name}"
    let typeDeps := info.type.getUsedConstants
    let valueDeps := match info.value? (allowOpaque := true) with
      | some value => value.getUsedConstants
      | none => #[]
    let extraDeps := (structural info).toArray
    for dep in typeDeps ++ valueDeps ++ extraDeps do
      unless seen.contains dep do pending := dep :: pending
    let mod := moduleOf env name
    let project := isProject mod
    let modName := if mod.isAnonymous then "" else mod.toString
    let line := match ← findDeclarationRanges? name with
      | some range => range.selectionRange.pos.line
      | none => 0
    let axs ← if project then Lean.collectAxioms name else pure #[]
    let rootAxs := if project then rooted.getD name #[] else #[]
    let hyps ← if project && info.isTheorem then hypotheses info.type else pure #[]
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("display", toJson (privateToUserName name).toString),
      ("kind", toJson (kind info)),
      ("module", toJson modName),
      ("line", toJson line),
      ("project", toJson project),
      ("typeDeps", namesJson typeDeps),
      ("valueDeps", namesJson valueDeps),
      ("extraDeps", namesJson extraDeps),
      ("axioms", namesJson rootAxs),
      ("cachedAxioms", namesJson axs),
      ("signature", toJson (← prettyType info.type)),
      ("hypotheses", toJson hyps)]
    out.putStrLn row.compress
  out.flush

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do emit

end ProofGraph

