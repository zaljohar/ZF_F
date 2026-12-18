import ZF.Arena
import ZF.FiniteGraph

/-!
# A common finite horizon for the graph and the incidence games

For each internal depth the same internal number n both caps the palette
of the locally universal graph and bounds the indices of the incidence
games. The comparison is uniform over families, so the family can depend
on the graph constructed at n. Constructing the supported frames as one
such family remains a separate step.
-/

namespace ZF.Arena
open Stage Window
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {M : Type} (s : Str M)

def Comparison (d n : M) :=
  ∀ P A E, ∃ X O R T g H,
    Positions s d n P A X ∧ (∀ k, Index s n k → s.mem (initial s k) X) ∧
    (∀ x, s.mem x X → ∀ z, Graph s O x z ↔ Observation s E x z) ∧
    (∀ x y, s.mem x X → (PointMove s d P x y ∨ CodeMove s d A x y) → s.mem y X) ∧
    Moves s d P A X R T ∧ Ladder s X O R T d g ∧ Graph s g d H ∧
    ∃ a b c t, s.mem a b ∧ s.mem b c ∧ s.mem c t ∧ s.mem t n ∧
      Same s H (initial s (key s a b c)) (initial s (key s b c t))

def HasHorizon :=
  ∃ N, Omega s N ∧ ∀ d, s.mem d N → ∃ n, s.mem n N ∧
    Ray.WithPalette s N n ∧ Comparison s d n

variable {s}

theorem horizon (h : Models s) : HasHorizon s := by
  obtain ⟨N,hn,pal⟩ := finitePalette h
  refine ⟨N,hn,?_⟩
  intro d hd
  obtain ⟨n,nat,play⟩ := arenaWindow h d ((hn d).mp hd)
  have nn := (hn n).mpr nat
  obtain ⟨f,C,K,hf,hc,hk,irr,sym,up⟩ := pal n nn
  obtain ⟨H,W,T,E,law⟩ := Ray.graph h N C K hn sym
  exact ⟨n,nn,⟨f,C,K,H,W,T,E,hf,hc,hk,sym,irr,up,law⟩,play⟩

def horizonSentence : Sentence HasHorizon := by reify_fo
theorem horizon_closed : horizonSentence.form.Closed := by check_fo_closed

def Horizon := purify horizonSentence.form
theorem horizon_pure : PureForm Horizon ∧ Horizon.Closed :=
  ⟨purify_pure _,purify_closed horizon_closed⟩

theorem pure_horizon : Proves PureZC Horizon := by
  apply (pure_iff horizonSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (horizonSentence.correct s v).mpr (horizon h)

end ZF.Arena
