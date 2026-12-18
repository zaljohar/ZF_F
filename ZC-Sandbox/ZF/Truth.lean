import ZF.Recursion
import ZF.TruthEquations
import ZF.QuoteAssignments

namespace ZF.Code
open TreeRec
namespace TruthBuild
variable {M : Type} {s : Str M} {H X A : M}

theorem solve (h : CodeModels s) (hh : Good s H) (hw : Pwr s A X) (b u r : M) :
    ∃ G, solutions s H X b u r A G := by
  let v : Nat → M := fun i => match i with
    | 3 => b
    | 4 => u
    | 5 => r
    | 6 => A
    | _ => X
  exact recursion h hh (X := X) stepQ v
    (fun x G _ => step_total h hw b u r x G)
    (fun _ _ _ _ => rule_base h b u r A _)
    (fun i j y _ _ _ _ _ _ hd _ hj ag => rule_local h hd ag b u r A i j y hj)

theorem solveList (h : CodeModels s) (hh : Good s H) (hw : Pwr s A X) (t : M) :
    ∃ K, contexts s H X t A K := by
  let v : Nat → M := fun i => match i with
    | 3 => t
    | 4 => A
    | _ => X
  exact recursion h hh (X := X) listQ v
    (fun x G _ => ctx_total h hw t x G)
    (fun _ _ _ _ => list_base t A _)
    (fun i j y _ _ _ _ _ _ _ _ hj ag => list_local h ag t A i j y hj)
end TruthBuild

open TruthBuild
variable {M : Type} {s : Str M} {H b u a : M}

/-- A satisfaction and context table in the structure, including when
its set of syntax codes contains externally nonstandard formulas. -/
theorem makeTruth (h : CodeModels s) (hh : Good s H) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (inh : ∃ x, s.mem x u) (r : M) :
    ∃ t l, Truth s (store s b) (tables s u r a t l) := by
  obtain ⟨X,hw⟩ : ∃ X, Pwr s a X := h.power a
  obtain ⟨G,sol⟩ := solve h hh hw b u r
  obtain ⟨t,ht⟩ := flatten h a H X G
  obtain ⟨K,ctx⟩ := solveList h hh hw t
  obtain ⟨l,hl⟩ := flatten h a H X K
  exact ⟨t,l,tabulate h sy (full_assign h sy full inh) sol ht ctx hl⟩
end ZF.Code
