import ZF.BridgeGames
import ZF.Skolem
import ZF.LiftRecode
import ZF.NormBasis
import ZF.MatchFits

/-!
# The uniform implication in the pure language

One finite first-order theorem of ZC covers the model's entire domain
of codes. None of the hypotheses is a schema indexed by Lean naturals.
-/
namespace ZF.Bridge
open Stage Compare Code Code.Compile
set_option maxHeartbeats 13000000
set_option maxRecDepth 60000

theorem zc_strategy_basis : Proves PureZC (.imp Strategy Basis) := by
  apply (pure_iff (.imp strategySentence.form basisSentence.form)).mpr
  apply complete
  intro M _ s h v g
  obtain ⟨D,E,S,P,W,_,_,w,k⟩ := (strategySentence.correct s v).mp g
  exact (basisSentence.correct s v).mpr (Skolem.basis h D E S P W w k)

theorem zc_basis_algebra : Proves PureZC (.imp Basis Norm.AlgebraExistence) := by
  apply (pure_iff (.imp basisSentence.form (existsCoding Norm.algebraSentence.form))).mpr
  apply complete
  intro M _ s h v b
  obtain ⟨u,r,w⟩ := (basisSentence.correct s v).mp b
  obtain ⟨H,G,a⟩ := exists_admissible h
  obtain ⟨t,i⟩ := a.interpret
  obtain ⟨r',w'⟩ := Lift.recode h a i w
  exact (existsCoding_iff Norm.algebraSentence v).mpr
    ⟨H,G,t,a,i,Norm.basisToAlgebra (i.core h a) w'⟩

theorem chain {A B C : Form} (ab : Proves PureZC (.imp A B)) (bc : Proves PureZC (.imp B C)) :
    Proves PureZC (.imp A C) := by
  apply complete
  intro M _ s h v g
  exact sound bc M s h v (sound ab M s h v g)

theorem zc_basis_consistency : Proves PureZC (.imp Basis NFConsistency) :=
  chain zc_basis_algebra Norm.zc_algebra_consistency

theorem zc_games_basis : Proves PureZC (.imp Games Basis) :=
  chain zc_games_strategy zc_strategy_basis

theorem zc_games_consistency : Proves PureZC (.imp Games NFConsistency) :=
  chain zc_games_basis zc_basis_consistency

theorem zc_assembly_consistency : Proves PureZC (.imp Assembly NFConsistency) :=
  chain zc_games zc_games_consistency

theorem zc_diagrams_consistency : Proves PureZC (.imp Factor.Typed NFConsistency) :=
  chain Factor.zc_assemblies zc_assembly_consistency

end ZF.Bridge
