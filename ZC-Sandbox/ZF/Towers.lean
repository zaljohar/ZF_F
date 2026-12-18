import ZF.FinitePalette
import ZF.TheoryPure
import ZF.Proof

namespace ZF.Stage

def PowerStatement := purify finitePowerSentence.form
theorem power_pure : PureForm PowerStatement ∧ PowerStatement.Closed :=
  ⟨purify_pure _,purify_closed finitePower_closed⟩
theorem zc_finite_power : Proves PureZC PowerStatement := by
  apply (pure_iff finitePowerSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (finitePowerSentence.correct s v).mpr (finitePower h)

def PaletteStatement := purify finitePaletteSentence.form
theorem palette_pure : PureForm PaletteStatement ∧ PaletteStatement.Closed :=
  ⟨purify_pure _,purify_closed finitePalette_closed⟩
theorem zc_finite_palette : Proves PureZC PaletteStatement := by
  apply (pure_iff finitePaletteSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (finitePaletteSentence.correct s v).mpr (finitePalette h)

end ZF.Stage
