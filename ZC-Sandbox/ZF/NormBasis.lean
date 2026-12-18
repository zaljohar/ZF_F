import ZF.NormExtend
import ZF.WorldSection
import ZF.LiftAvailable
import ZF.LiftLevels
import ZF.NormBridge

/-!
# Full internal NF comprehension from the finite incidence basis

No tuple decoding function or external finiteness assumption is needed.
The relation algebra consists of predicates tested on every coded world.
Adding a binder is a single extension of each such world.
-/
namespace ZF.Code.Norm
open Inc Lift Shift
variable {M : Type} {s : Str M} {b H u r a Z t l : M}

theorem algebra (z : CodeModels s) (hs : Syntax s (store s b) H)
    (w : Basis s u r) (g : Graphs s u r Z) (full : FullAssignments s b u a) :
    ∃ C, Algebra s b u r a Z C :=
  assemble z w g full (fun _ _ h p => Available.project z hs w full h p)
    (fun _ v i h => Available.sectionExists z hs full w h v i)

theorem nf_of_basis (z : CodeModels s) (hs : Syntax s (store s b) H)
    (ni : NumInd s (store s b)) (si : StratInd s (store s b))
    (w : Basis s u r) (full : FullAssignments s b u a)
    (ht : Truth s (store s b) (tables s u r a t l)) :
    NFconditions (store s b) (tables s u r a t l) := by
  obtain ⟨Z,F,g,hp⟩ := levels z hs ni w
  obtain ⟨C,alg⟩ := algebra z hs w g full
  exact normalize z hs ni si full w.2.1 ht w.2.2.1 hp alg

theorem basisToAlgebra (z : CodeModels s) (w : Basis s u r) : NeedAlgebra s := by
  intro H b hh hb
  obtain ⟨hs,ni,_⟩ := canonicalFacts z hh hb
  obtain ⟨Z,F,g,hp⟩ := levels z hs ni w
  exact ⟨u,r,Z,F,w.2.1,w.2.2.1,hp,fun _ full => algebra z hs w g full⟩

theorem basisToRelation (z : CodeModels s) (w : Basis s u r) : NeedRelation s :=
  toRelation z (basisToAlgebra z w)

end ZF.Code.Norm
