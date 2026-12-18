import ZF.HomProfiles
import ZF.HomLevels
import ZF.Bridge

/-!
# Reduction of the pure consistency sentence to the record injections

The hypothesis concerns both maps between one supported power above the
upper cut and the next record level. It is uniform over all internal
indices in the model.
-/

namespace ZF.Bridge
open Code Factor
set_option maxHeartbeats 18000000
set_option maxRecDepth 72000

theorem zc_record_consistency : Proves PureZC (.imp PowerComparison NFConsistency) :=
  chain zc_record_games zc_games_consistency

theorem record_comparison
    (inj : ∀ {M : Type} {s : Str M}, Models s → RecordComparison s) :
    Proves PureZC PowerComparison := by
  apply (pure_iff recordComparisonSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (recordComparisonSentence.correct s v).mpr (inj h)

theorem record_consistency
    (inj : ∀ {M : Type} {s : Str M}, Models s → RecordComparison s) :
    Proves PureZC NFConsistency := by
  apply complete
  intro M _ s h v
  exact sound zc_record_consistency M s h v (sound (record_comparison inj) M s h v)

end ZF.Bridge
