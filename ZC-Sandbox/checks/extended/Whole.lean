import Lean

/-!
Read all declarations owned by the project modules and Semantic, including
private and generated declarations. Check each safe root, even if unused.
The scanner runs externally and is never imported by the proof.
-/
open Lean

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

partial def visitWhole (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  if c.isUnsafe || c.isPartial then
    throw <| IO.userError s!"Reachable unsafe or partial dependency {n}"
  if let .axiomInfo _ := c then
    unless permitted.contains n do throw <| IO.userError s!"Unapproved axiom {n}"
  for d in c.getUsedConstantsAsSet do visitWhole env d
  if let .recInfo info := c then
    for rule in info.rules do
      for d in rule.rhs.getUsedConstantsAsSet do visitWhole env d

def audits : List (Name × List Name) := [
  (`ZF.CheckZC.axiom_inventory, [`ZF.PureZC, `ZF.SetAx.Base, `ZF.SetAx.sep]),
  (`ZF.CheckZC.membership_only, [`ZF.Erase.pure_eval, `ZF.PureModels.transfer]),
  (`ZF.CheckZC.same_horizon, [`ZF.Arena.horizon, `ZF.Arena.Positions]),
  (`ZF.CheckZC.common_images, [`ZF.Code.LinkWitnesses, `ZF.Code.Iter.Permutation, `ZF.Code.Iter.edge]),
  (`ZF.CheckZC.every_coding, [`ZF.Code.exists_admissible, `ZF.Code.Finite.domain_exists, `ZCNF.zc_each_bound]),
  (`ZF.CheckZC.bad_successor, [`ZF.Code.Finite.height_equiv, `ZF.Code.Finite.safe_numeral, `ZCNF.graphDB]),
  (`ZF.CheckZC.finite_denial, [`ZF.Code.refutation_negation, `ZF.Proves.finite_support, `Direct.DB.Derives]),
  (`ZF.CheckZC.exact_conclusion, [`ZCNF.zc_con_nf, `ZF.Code.consistency_pure, `ZF.Code.consistency_closed]),
  (`ZF.CheckZC.all_rounds, [`ZCNF.zc_internal_games, `ZF.Stage.Num, `ZF.Play.Finite]),
  (`ZF.CheckZC.every_internal_tree, [`ZCNF.zc_all_codings, `ZF.Bridge.all_iff, `ZF.Code.exists_admissible]),
  (`ZF.CheckZC.models_and_domains, [`ZCNF.zc_internal_basis, `ZF.Bridge.modelsEverywhere,
    `ZF.Code.Finite.domain_exists, `ZF.Code.Finite.con_iff, `ZF.Code.interpreted_consistency]),
  (`ZF.CheckZC.unconditional_successor, [`ZCNF.zc_safe_all, `ZCNF.zc_every_certificate]),
  (`ZF.CheckZC.no_obstruction, [`ZCNF.zc_nonstandard, `ZCNF.zc_successor, `ZCNF.zc_no_refutation]),
  (`ZF.CheckZC.fixed_uniform, [`ZCNF.zc_all_codings, `ZF.Proves.finite_support])]

def directAudits : List (Name × List Name) := [
  (`ZF.CheckDirect.axiom_inventory, [`ZF.PureZC, `ZF.SetAx.Base, `ZF.SetAx.sep]),
  (`ZF.CheckDirect.membership, [`ZF.Erase.pure_eval, `ZF.PureModels.transfer, `ZF.Code.NFConsistency]),
  (`ZF.CheckDirect.simultaneous, [`ZF.Factor.recordProfiles, `ZF.Record.bothDirections, `ZF.Factor.Adjacent]),
  (`ZF.CheckDirect.common_link, [`ZCNF.zc_internal_games, `ZF.Bridge.fromGames, `ZF.Skolem.hull, `ZF.Inc.Tracks]),
  (`ZF.CheckDirect.bounded_data, [`ZF.Relabel.bounded, `ZF.Skolem.shrinkFinite, `ZCNF.zc_internal_basis,
    `ZF.Code.Finite.least, `ZF.Code.interpreted_consistency]),
  (`ZF.CheckDirect.total_safe_levels, [`ZF.Code.Finite.ranked, `ZF.Code.Finite.coverTrees,
    `ZF.CheckDirect.Level, `ZCNF.zc_every_certificate]),
  (`ZF.CheckDirect.finite_transfer, [`ZCNF.zc_con_nf, `ZF.Code.refutation_transfer,
    `ZF.Proves.finite_support, `Direct.DB.Derives])]

def inspectAudit (env : Environment) (localNames : NameSet) (n : Name) (required : List Name) : IO Unit := do
  unless localNames.contains n do throw <| IO.userError s!"Missing semantic audit {n}"
  let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Expected theorem {n}"
  let (_,deps) ← (visitWhole env n).run {}
  for r in required do
    unless deps.contains r do throw <| IO.userError s!"{n} missing required dependency {r}"
  let axs := permitted.filter fun a => deps.contains a
  let expected := if n == `ZF.CheckZC.axiom_inventory || n == `ZF.CheckDirect.axiom_inventory then [`propext]
                  else if n == `ZF.CheckZC.common_images then [] else permitted
  unless axs == expected do throw <| IO.userError s!"Unexpected axioms {axs} in {n}"
  -- These checks use only the internal argument. Other checks
  -- deliberately compare that argument with the external proof.
  if [`ZF.CheckDirect.axiom_inventory, `ZF.CheckDirect.membership, `ZF.CheckDirect.simultaneous,
      `ZF.CheckDirect.common_link, `ZF.CheckDirect.bounded_data, `ZF.CheckDirect.total_safe_levels,
      `ZF.CheckZC.exact_conclusion, `ZF.CheckZC.all_rounds, `ZF.CheckZC.every_internal_tree,
      `ZF.CheckZC.models_and_domains, `ZF.CheckZC.unconditional_successor,
      `ZF.CheckZC.fixed_uniform].contains n then
    for d in deps do
      if [`Direct, `ZFF, `ZCNF.graphDB, `ZCNF.zc_each_bound].any (·.isPrefixOf d) then
        throw <| IO.userError s!"{n} unexpectedly uses {d}"
  IO.println s!"PASS {n} | visited {deps.toList.length} | axioms {axs}"

/-- Match the project source inventory independently of the import graph. -/
partial def scanFiles (dir : System.FilePath) (base : Name) : IO NameSet := do
  let mut names : NameSet := {}
  for f in ← dir.readDir do
    if f.fileName.startsWith "." || (base.isAnonymous && f.fileName == "checks") then continue
    if ← f.path.isDir then
      names := names ++ (← scanFiles f.path (Name.str base f.fileName))
    else if f.path.extension == some "lean" then
      let some stem := f.path.fileStem | throw <| IO.userError s!"Missing file stem {f.path}"
      let n := Name.str base stem
      if names.contains n then throw <| IO.userError s!"Duplicate source {n}"
      names := names.insert n
  return names

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a directory containing Semantic.olean"
  initSearchPath (← findSysroot)
  searchPathRef.modify (fun p => (System.FilePath.mk dir) :: p)
  let env ← importModules #[{module := `ZCNF}, {module := `Semantic}, {module := `Seven}] {} (trustLevel := 0)
  let sources ← scanFiles "." .anonymous
  unless sources.toList.length == 241 && sources.contains `ZCNF do
    throw <| IO.userError s!"Expected 241 source modules including ZCNF, saw {sources.toList.length}"
  let mut mods : NameSet := {}
  let mut names : NameSet := {}
  let mut seven : NameSet := {}
  let mut semantic : NameSet := {}
  let mut total := 0
  let mut unsafeCount := 0
  let mut partialCount := 0
  let mut thms := 0
  let mut distinctThms : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !sources.contains mod && mod != `Semantic && mod != `Seven then
      unless [`Init, `Std, `Lean].any (·.isPrefixOf mod) do
        throw <| IO.userError s!"Imported module outside the project inventory {mod}"
      continue
    if mods.contains mod then throw <| IO.userError s!"Duplicate module {mod}"
    mods := mods.insert mod
    IO.println s!"Scanning {mod} | declarations {data.constants.size}"
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name} in {mod}"
      let some c := env.find? ci.name | throw <| IO.userError s!"Missing {ci.name} in {mod}"
      unless ci == c do
        throw <| IO.userError s!"Conflicting declaration {ci.name} in {mod}"
      if ci.isUnsafe || ci.isPartial then
        unless mod != `Semantic && mod != `Seven && ((ci.isUnsafe && ci.name.toString.endsWith ".ctorIdx._impl") ||
            (ci.isPartial && ci.name.toString.endsWith "._unsafe_rec")) do
          throw <| IO.userError s!"Unexpected unsafe or partial root {ci.name} in {mod}"
        let some parent := env.find? ci.name.getPrefix
          | throw <| IO.userError s!"No matching safe declaration for {ci.name}"
        if parent.isUnsafe || parent.isPartial then
          throw <| IO.userError s!"Unsafe or partial parent of {ci.name}"
        if ci.isUnsafe then unsafeCount := unsafeCount + 1 else partialCount := partialCount + 1
        IO.println s!"Excluded {mod} {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        continue
      if mod == `Seven then
        seven := seven.insert ci.name
      else if mod == `Semantic then
        semantic := semantic.insert ci.name
      else
        total := total + 1
        if let .thmInfo _ := ci then
          thms := thms + 1
          distinctThms := distinctThms.insert ci.name
        names := names.insert ci.name
  for mod in sources do
    unless mods.contains mod do throw <| IO.userError s!"Missing source module {mod}"
  unless mods.contains `Semantic do throw <| IO.userError "Missing Semantic"
  let count := names.toList.length
  IO.println s!"PASS {sources.toList.length} project source modules plus checks/Semantic.lean"
  IO.println s!"Project safe roots {total} occurrences, {thms} theorem occurrences, {total-count} duplicates, {count} distinct ({distinctThms.toList.length} distinct theorems)"
  IO.println s!"Excluded unsafe {unsafeCount}, partial {partialCount}"
  unless unsafeCount == 11 && partialCount == 67 do
    throw <| IO.userError "Unexpected inventory of excluded implementations"
  let (_,reached) ← (names.toList.forM (visitWhole env)).run {}
  let axs := permitted.filter fun a => reached.contains a
  unless axs == permitted do throw <| IO.userError s!"Unexpected project axioms {axs}"
  IO.println s!"PASS project visited {reached.toList.length}, axioms {axs}"
  let (_,allSemantic) ← (semantic.toList.forM (visitWhole env)).run {}
  IO.println s!"PASS Semantic module {semantic.toList.length} safe roots, {allSemantic.toList.length} visited"
  for (n,required) in audits do inspectAudit env semantic n required
  IO.println s!"PASS all {audits.length} semantic theorem guards"

  unless mods.contains `Seven do throw <| IO.userError "Missing Seven"
  let (_,allSeven) ← (seven.toList.forM (visitWhole env)).run {}
  IO.println s!"PASS Seven module {seven.toList.length} safe roots, {allSeven.toList.length} visited"
  for (n,required) in directAudits do inspectAudit env seven n required
  unless directAudits.length == 7 do throw <| IO.userError "Missing a direct-route audit"
  IO.println s!"PASS all {directAudits.length} direct-route semantic theorem guards"
