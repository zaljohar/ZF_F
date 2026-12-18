import ZF.ProbePack
import ZF.RecordOptions
import ZF.HomBridge

/-!
# Uniform comparison of the adjacent supported actions

For an arbitrary quadruple of the internal horizon, both injections
are made using the same carrier and alphabet. A single action table
serves every pair of overlapping triples.
-/
namespace ZF.Record
open Stage Hom Ray Window
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
variable {M : Type} {s : Str M}

theorem bothDirections (h : Models s) :
    Factor.RecordComparison s := by
  intro N n f C K H W T E a b c d I J V U X A Y B Z D hn nn pc pal cg _ irr law
    ab bc cd dn fa fb v u sp act pow sz az
  have tab := law.2.1
  have tr := (numGood h ((hn _).mp nn)).1
  have bn := tr _ _ (tr _ _ dn cd) bc
  have iv := Tail.Zone.invariant v tab E
  have iu := Tail.Zone.invariant u tab E
  have ex := Probe.neighbourhood h hn pal law cg bc cd v u
  obtain ⟨P,F,col,pack⟩ := Probe.colors h hn nn pc pal tab ab bn fa fb v
  obtain ⟨O,opt⟩ := options h hn law iv iu.1 sp act col pack
  obtain ⟨R,en⟩ := enums h hn law irr act.1 pow iv (act.covered h sp) ex
  obtain ⟨g,up⟩ := upper_injection en opt pow h tab act.1 iu sz az
  obtain ⟨k,lo⟩ := Probe.injection h hn nn pc pal cg law ab bc cd dn fa fb v u sp act pow sz az
  exact ⟨g,k,up,lo⟩

end ZF.Record
