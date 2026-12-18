import Lean
import ZF.Conclusion

/-! Standalone audit. The examples pin the target, the starting axiom scheme,
the two proof predicates, the unbounded game quantifier and the seven
pure closed sentences. The declaration walk below checks the actual inputs
and values of theorems and rejects a detour through external results. -/
namespace ZCAudit
open ZF ZF.Code
example : Proves PureZC NFConsistency := ZCNF.zc_con_nf
example (T : Form → Prop) (p : Form) : Proves T p = Henkin.Closed T p [] := rfl
example : NFConsistency = purify (Compile.existsCoding conSentence.form) := rfl
example (p : Form) : PureZC p ↔ SetAx.Base p ∨ ∃ q, PureForm q ∧ p = SetAx.sep q := by
  constructor
  · rintro (b | ⟨q,hq⟩)
    · exact .inl b
    · exact .inr ⟨q,hq,rfl⟩
  · rintro (b | ⟨q,hq,rfl⟩)
    · exact .base b
    · exact .sep _ hq
example : ¬ PureForm (.mem .zero (.var 0)) := fun h => h.1
example : ¬ Form.Closed (.mem (.var 0) (.var 1)) := fun h => h.1
example : PureForm Factor.PowerComparison ∧ Factor.PowerComparison.Closed := Factor.powerComparison_pure
example : PureForm Compare.Games ∧ Compare.Games.Closed := Compare.games_pure
example : PureForm Bridge.Strategy ∧ Bridge.Strategy.Closed := Bridge.strategy_pure
example : PureForm Bridge.Basis ∧ Bridge.Basis.Closed := Bridge.basis_pure
example : PureForm Norm.AlgebraExistence ∧ Norm.AlgebraExistence.Closed := Norm.algebra_is_sentence
example : PureForm BoundedModel ∧ BoundedModel.Closed := ⟨bounded_pure,bounded_closed⟩
example : PureForm NFConsistency ∧ NFConsistency.Closed := ⟨consistency_pure,consistency_closed⟩

variable {M : Type} (s : Str M) (d : Data M) (e : Sem M)
example : ConNF s = (∃ b, Closed s (store s b) ∧ ¬ (store s b).pr s.zero s.zero) := rfl
example : Closed s d = (syntaxRules s d ∧ envRules s d ∧ mapRules s d ∧
  renameRules s d ∧ proofRules s d) := rfl
example : Compare.AllGames s = (∀ m, Stage.Num s m → ∃ D E S P W, s.mem S D ∧
  s.mem P D ∧ Inc.Weak s D E S P ∧ Play.Finite s D E S P m W) := rfl
example : NFconditions d e = (
  (∀ x y, e.obj x → e.obj y → (∀ z, e.obj z → (e.rel z x ↔ e.rel z y)) → x = y) ∧
  (∀ v m p i, e.val v → d.strat m p → d.num i →
    ∃ y, e.obj y ∧ ∀ x w, e.obj x → Upd d e v i x w → (e.rel x y ↔ e.sat w p))) := rfl
example : proofRules s d = (
  (∀ p g, d.has p g → d.pr g p) ∧
  (∀ g h p, d.sub g h → d.pr g p → d.pr h p) ∧
  (∀ m g h p q, d.pr g p → d.rcs m g h → d.ren m p q → d.pr h q) ∧
  (∀ g p q, d.pr g p → d.pr (c s p g) q → d.pr g q) ∧
  (∀ g p, d.fm p → d.pr g (o s) → d.pr g p) ∧
  (∀ g p, d.pr (c s (negF s p) g) (o s) → d.pr g p) ∧
  (∀ g p q, d.pr (c s p g) q → d.pr g (impF s p q)) ∧
  (∀ g p q, d.pr g (impF s p q) → d.pr g p → d.pr g q) ∧
  (∀ g p i a, d.num i → d.ren (inst s i) p a → d.pr g a → d.pr g (exF s p)) ∧
  (∀ g h p q b, d.pr g (exF s p) → d.rcs (rais s) g h → d.ren (rais s) q b →
    d.pr (c s p h) b → d.pr g q) ∧
  (∀ g i, d.ctx g → d.num i → d.pr g (eqF s i i)) ∧
  (∀ g i j p a b, d.pr g (eqF s i j) → d.ren (inst s i) p a → d.ren (inst s j) p b →
    d.pr g a → d.pr g b) ∧
  (∀ g, d.ctx g → d.pr g (extF s)) ∧
  (∀ g m p i q, d.ctx g → d.num i → d.strat m p → d.ren (delt s i) p q → d.pr g (compF s q))) := rfl
example : renameRules s d = (
  (∀ m, d.env m → d.ren m (o s) (o s)) ∧
  (∀ m i j a b, d.ap m i a → d.ap m j b → d.ren m (eqF s i j) (eqF s a b)) ∧
  (∀ m i j a b, d.ap m i a → d.ap m j b → d.ren m (memF s i j) (memF s a b)) ∧
  (∀ m p q a b, d.ren m p a → d.ren m q b → d.ren m (impF s p q) (impF s a b)) ∧
  (∀ m p q, d.ren (lift s m) p q → d.ren m (exF s p) (exF s q)) ∧
  (∀ m, d.env m → d.rcs m (o s) (o s)) ∧
  (∀ m p q g h, d.ren m p q → d.rcs m g h → d.rcs m (c s p g) (c s q h)) ∧
  (∀ m, d.env m → d.strat m (o s)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j a → d.strat m (eqF s i j)) ∧
  (∀ m i j a, d.ap m i a → d.ap m j (su s a) → d.strat m (memF s i j)) ∧
  (∀ m p q, d.strat m p → d.strat m q → d.strat m (impF s p q)) ∧
  (∀ m p k, d.num k → d.strat (put s k m) p → d.strat m (exF s p))) := rfl
end ZCAudit

open Lean

/-! Reconstruct the dependency graph from declarations loaded at trust level
zero. This is an audit utility only. The proof library does not import it. -/

partial def visit (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  if c.isUnsafe || c.isPartial then
    throw <| IO.userError s!"Unexpected unsafe or partial dependency {n}"
  if let .axiomInfo _ := c then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
  for d in c.getUsedConstantsAsSet do visit env d

def denied (n : Name) : Bool :=
  [`Direct, `ZFF, `SmallNF, `Mathlib, `ZFSet, `ZF.Code.Finite.StandardOmega,
   `ZF.Code.Finite.NoDepth, `ZF.Code.Finite.each_bound, `ZF.Code.Finite.omega_correct,
   `ZF.Code.Finite.nonstandard_gap, `ZCNF.graphDB, `ZCNF.zc_each_bound,
   `ZCNF.zc_omega_models, `ZCNF.zc_fixed_fragment].any (·.isPrefixOf n)

def closureOf (env : Environment) (root : Name) : IO NameSet := do
  let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"Missing theorem {root}"
  let (_,seen) ← (visit env root).run {}
  for n in seen do
    if denied n then throw <| IO.userError s!"Forbidden dependency {n} in {root}"
  return seen

def constructors (env : Environment) (n : Name) (names : List Name) : IO Unit := do
  let some (.inductInfo info) := env.find? n | throw <| IO.userError s!"Expected inductive {n}"
  unless info.ctors == names.map (n ++ ·) do
    throw <| IO.userError s!"Unexpected constructor inventory for {n}: {info.ctors}"
  IO.println s!"PASS inventory {n} ({names.length} constructors)"

/-- These theorems must actually occur below zc_con_nf, including each
of the five constructors in the internal formula induction. -/
def groups : List (String × List Name) := [
  ("ZC and syntactic derivability",
    [`ZF.complete, `ZF.sound, `ZF.pure_iff, `ZF.PureModels.expand, `ZF.Bridge.applyProof,
     `ZCNF.zc_record_comparison, `ZCNF.zc_internal_games, `ZCNF.zc_internal_basis,
     `ZCNF.zc_internal_model, `ZF.Code.zc_finish]),
  ("finite palettes and diagrams",
    [`ZF.Stage.powerChain_exists, `ZF.Stage.finitePalette, `ZF.Alphabet.omegaPair,
     `ZF.Alphabet.chainRich, `ZF.Alphabet.sizedFinsets, `ZF.Alphabet.sizedColors,
     `ZF.Alphabet.pack, `ZF.Record.Chart.change, `ZF.Record.Chart.orbit]),
  ("two directions and supports",
    [`ZF.Record.bothDirections, `ZF.Record.upper_injection, `ZF.Record.Probe.injection,
     `ZF.Record.Probe.recover, `ZF.Hom.extend_auto, `ZF.Hom.cantor, `ZF.Hom.least,
     `ZF.Hom.intersection, `ZF.Hom.Tail.tail_transport, `ZF.Hom.supportedPower]),
  ("arbitrary internal game lengths",
    [`ZF.Bridge.record_comparison, `ZF.Factor.zc_record_games, `ZF.Factor.recordGames,
     `ZF.Factor.recordProfiles, `ZF.Factor.assemblies, `ZF.Factor.weak, `ZF.Compare.allGames,
     `ZF.Compare.comparisons, `ZF.Compare.family, `ZF.Compare.Board.round,
     `ZF.Arena.horizon, `ZF.Window.adjacent]),
  ("internal product and incidence basis",
    [`ZF.Bridge.zc_games_basis, `ZF.Bridge.zc_games_strategy, `ZF.Bridge.fromGames,
     `ZF.Skolem.shrinkFinite, `ZF.Relabel.uniform, `ZF.Relabel.gather, `ZF.Ultra.free,
     `ZF.Prod.passage, `ZF.Prod.Env.strategy, `ZF.Prod.Env.weak, `ZF.Bridge.zc_strategy_basis,
     `ZF.Skolem.basis, `ZF.Skolem.shrinkStrategy, `ZF.Inc.Interpretation.basis]),
  ("basis to model",
    [`ZF.Bridge.zc_basis_model, `ZF.Bridge.zc_basis_algebra, `ZF.Code.Lift.recode,
     `ZF.Code.Lift.levels, `ZF.Code.Lift.level_succ, `ZF.Code.Lift.liftBinary,
     `ZF.Code.Norm.basisToAlgebra, `ZF.Code.Norm.algebra, `ZF.Code.Norm.World.extend,
     `ZF.Code.Norm.Available.project, `ZF.Code.Norm.Available.sectionExists,
     `ZF.Code.Norm.zc_algebra_realization, `ZF.Code.Norm.toRelation]),
  ("internal syntax and comprehension",
    [`ZF.Code.Gen.stratInd, `ZF.Code.Gen.numInd, `ZF.Code.Norm.normalize,
     `ZF.Code.Norm.ev_all, `ZF.Code.Norm.ev_bot, `ZF.Code.Norm.ev_eq, `ZF.Code.Norm.ev_mem,
     `ZF.Code.Norm.ev_imp, `ZF.Code.Norm.ev_ex, `ZF.Code.Norm.charts,
     `ZF.Code.Norm.converted_push, `ZF.Code.Norm.converted_upd, `ZF.Code.canonicalFacts,
     `ZF.Code.makeTruth, `ZF.Code.realize_relation, `ZF.Code.zc_realization,
     `ZF.Code.interpreted_consistency, `ZF.Code.free_consistency, `ZF.Code.zc_soundness])]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ZF.Conclusion}] {} (trustLevel := 0)
  constructors env `ZF.PureZC [`base, `sep]
  constructors env `ZF.SetAx.Base [`ext,`empty,`pair,`union,`power,`inf,`foundation,`choice]
  constructors env `ZF.Henkin.Closed [`leaf,`fork]
  constructors env `ZF.Henkin.Rule [`refl,`symm,`trans,`pair,`mem,`bot,`eqL,`eqR,`memL,`memR,
    `impL,`impR1,`impR2,`exL,`exR,`premise,`deny]
  let root := `ZCNF.zc_con_nf
  let all ← closureOf env root
  let some (.thmInfo top) := env.find? root | throw <| IO.userError "Missing final theorem"
  unless top.type == mkApp2 (mkConst `ZF.Proves) (mkConst `ZF.PureZC) (mkConst `ZF.Code.NFConsistency) do
    throw <| IO.userError "Unexpected statement, additional parameters or premises"
  let mut axioms := #[]
  for n in all do
    if let some (.axiomInfo _) := env.find? n then axioms := axioms.push n
  IO.println s!"PASS {root} | closure size {all.size} | axioms {axioms}"
  let mut checked : NameSet := {}
  for (heading,roots) in groups do
    IO.println heading
    for n in roots do
      unless all.contains n do throw <| IO.userError s!"Required theorem {n} absent from {root}"
      if checked.contains n then throw <| IO.userError s!"Repeated test {n}"
      checked := checked.insert n
      let deps ← closureOf env n
      IO.println s!"PASS {n} | closure size {deps.size}"
  unless checked.size ≥ 52 do throw <| IO.userError "Insufficient dependency coverage"
  IO.println s!"PASS {checked.size} distinct required theorem closures inside {root}"
  for names in [[`ZF.Factor.powerComparison_pure], [`ZF.Compare.games_pure],
      [`ZF.Bridge.strategy_pure], [`ZF.Bridge.basis_pure], [`ZF.Code.Norm.algebra_is_sentence],
      [`ZF.Code.bounded_pure, `ZF.Code.bounded_closed],
      [`ZF.Code.consistency_pure, `ZF.Code.consistency_closed]] do
    for n in names do discard <| closureOf env n
    IO.println s!"PASS pure and closed {names}"
  for n in [`ZCNF.zc_all_codings,`ZCNF.zc_every_certificate,`ZCNF.zc_nonstandard,`ZCNF.zc_single_fragment] do
    let deps ← closureOf env n
    unless deps.contains `ZCNF.zc_internal_basis do throw <| IO.userError s!"Missing basis under {n}"
    IO.println s!"PASS corollary {n} | closure size {deps.size}"
  IO.println "PASS statement, proof rules, full game quantification, seven sentence checks and proof dependency audit"
