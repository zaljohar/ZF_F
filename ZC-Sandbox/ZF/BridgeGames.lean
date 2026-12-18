import ZF.MatchHorizon
import ZF.CollectGames
import ZF.Prod
import ZF.SkolemBoards

/-!
# From internally finite games to a single unrestricted strategy

All the statements below are evaluated in one model, including the
domains of all quantifiers over depths, boards and ultrafilters.
-/
namespace ZF.Bridge
open Stage Compare
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
variable {M : Type} {s : Str M}

theorem fromGames (h : Models s) (g : AllGames s) : Prod.HasStrategy s := by
  obtain ⟨N,oN⟩ := numbers h
  have small : ∀ n, s.mem n N → Relabel.SmallGame s N n := by
    intro n hn
    obtain ⟨D,E,S,P,W,hs,hp,w,f⟩ := g _ ((oN n).mp hn)
    obtain ⟨A,e,V,_,em,sa,pa,weak,fin⟩ := Skolem.shrinkFinite h oN hs hp w f
    exact ⟨A,E,S,P,V,e,sa,pa,weak,fin,em⟩
  obtain ⟨T,t⟩ := (Relabel.uniform h _ oN).2 small
  exact Prod.passage h _ _ oN t

def strategySentence : Sentence Prod.HasStrategy := by reify_fo
theorem strategy_closed : strategySentence.form.Closed := by check_fo_closed
def Strategy := purify strategySentence.form
theorem strategy_pure : PureForm Strategy ∧ Strategy.Closed :=
  ⟨purify_pure _,purify_closed strategy_closed⟩

theorem zc_games_strategy : Proves PureZC (.imp Games Strategy) := by
  apply (pure_iff (.imp gamesSentence.form strategySentence.form)).mpr
  apply complete
  intro M _ s h v g
  exact (strategySentence.correct s v).mpr (fromGames h ((gamesSentence.correct s v).mp g))

def hasBasis (s : Str M) := ∃ u r, Inc.Basis s u r
def basisSentence : Sentence hasBasis := by reify_fo
theorem basis_closed : basisSentence.form.Closed := by check_fo_closed
def Basis := purify basisSentence.form
theorem basis_pure : PureForm Basis ∧ Basis.Closed :=
  ⟨purify_pure _,purify_closed basis_closed⟩

end ZF.Bridge
