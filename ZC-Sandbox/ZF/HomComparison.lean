import ZF.MatchProfiles
import ZF.HomCantor
import ZF.RecordAction
import ZF.LiftTail

namespace ZF.Factor
open Stage Hom Hom.Tail Window Ray
variable {M : Type} (s : Str M)

/-- The two injections between one supported power above the upper cut
and the next lower record level. -/
def RecordComparison :=
  ∀ N n f C K H W T E a b c d I J V U X A Y B Z D,
    Omega s N → s.mem n N → PowerChain s N n f → Palette s N n f C →
    ColourGraph s N n f K → Symmetric s K → (∀ r, s.mem r C → ¬ Graph s K r r) →
    LocalLaws s N C K H W T E →
    s.mem a b → s.mem b c → s.mem c d → s.mem d n →
    Graph s f a I → Graph s f b J →
    Upper s N n f T b c d V → Lower s N n f T c d U →
    Record.Space s N V I X → Record.Act s W T E X A →
    PowerStep s W T E X A Y B →
    Record.Space s N U J Z → Record.Act s W T E Z D →
    ∃ F G, EquiInj s W T E Y B Z D F ∧ EquiInj s W T E Z D Y B G

end ZF.Factor
