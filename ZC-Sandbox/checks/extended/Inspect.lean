import ZCNF
open ZF ZF.Code

/-! Print the actual closed pure formula in prefix notation. Fail on
any free variable, named constant, or pair term. This output is for
inspection and is never used as a premise by the proof modules. -/
def variableIndex (ctx : List Nat) : Term → Except String Nat
  | .var i => if ctx.contains i then pure i else throw s!"Free variable {i}"
  | .pair .. => throw "Unexpected ordered pair"
  | .zero => throw "Unexpected constant"

def tokens (ctx : List Nat) (xs : Array String) : Form → Except String (Array String)
  | .bot => pure (xs.push "false")
  | .eq x y => do
    let i ← variableIndex ctx x
    let j ← variableIndex ctx y
    pure (xs.push s!"eq {i} {j}")
  | .mem x y => do
    let i ← variableIndex ctx x
    let j ← variableIndex ctx y
    pure (xs.push s!"mem {i} {j}")
  | .ex i p => tokens (i :: ctx) (xs.push s!"ex {i}") p
  | .imp p q => do tokens ctx (← tokens ctx (xs.push "imp") p) q

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "Supply an output directory"
  IO.FS.createDirAll dir
  for (n,p) in [("NFConsistency", NFConsistency),
      ("PowerComparison", Factor.PowerComparison), ("Games", Compare.Games),
      ("Strategy", Bridge.Strategy), ("Basis", Bridge.Basis),
      ("AlgebraExistence", Norm.AlgebraExistence), ("BoundedModel", BoundedModel)] do
    match tokens [] #[] p with
    | .error e => throw <| IO.userError e
    | .ok lines => do
      IO.FS.writeFile (System.FilePath.mk dir / (n ++ ".prefix")) (String.intercalate "\n" lines.toList ++ "\n")
      IO.println s!"PASS {n} | {lines.size} formula nodes | only bound variables, equality, membership, false, implication and existence"
