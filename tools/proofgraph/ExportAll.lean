import LeanExport.Basic

/-!
Independently enumerate the roots from the imported modules, including private
and generated constants. Passing Name values directly preserves numeric indices.
Compare all references with the official Lean 4.36 export from this second run.
-/

open Lean

def main (args : List String) : IO Unit := do
  let [manifest, path] := args | throw <| IO.userError "Expected paths to modules and roots"
  let modules := (← IO.FS.lines manifest).map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map fun m => { module := m }) {}
    (trustLevel := 0)
  let roots ← IO.FS.Handle.mk path .write
  let mut selected : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    let mut safe : Array Name := #[]
    let mut excluded : Array Name := #[]
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        excluded := excluded.push ci.name
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected project axiom {ci.name}"
      let some c := env.find? ci.name
        | throw <| IO.userError s!"Missing imported declaration {ci.name}"
      unless ci.type == c.type && ci.levelParams == c.levelParams &&
          ci.value? true == c.value? true && ci.isUnsafe == c.isUnsafe &&
          ci.isPartial == c.isPartial do
        throw <| IO.userError s!"Conflicting declaration {ci.name} in {mod}"
      selected := selected.insert ci.name
      safe := safe.push ci.name
    let row := Json.mkObj [("module", toJson mod.toString),
      ("roots", toJson ((safe.qsort Name.lt).map Name.toString)),
      ("excluded", toJson ((excluded.qsort Name.lt).map Name.toString))]
    roots.putStrLn row.compress
  roots.flush
  IO.eprintln s!"Safe project declarations: {selected.toList.length}"
  LeanExport.dumpEnv env (some (selected.toArray.qsort Name.lt).toList)

