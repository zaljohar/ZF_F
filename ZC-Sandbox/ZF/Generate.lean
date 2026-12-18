import ZF.GenerateData
import ZF.TheoryClosure

/-!
The existential assertion is obtained uniformly in every model of the
first-order axioms. The same coding set H can be used for syntax and
the later set operations on coded pairs.
-/
namespace ZF.Code

variable {M : Type} {s : Str M} (h : CodeModels s)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem generateSyntax {H : M} (t : Trees s H) :
    ∃ b, Syntax s (store s b) H ∧ Shift.NumInd s (store s b) ∧
      Shift.StratInd s (store s b) ∧ FmInd s (store s b) ∧ CtxInd s (store s b) := by
  have hb : ∃ b, ∀ a, s.mem a b ↔ s.mem a H ∧ Fact s (Gen.raw s) a := by code_sep h
  obtain ⟨b,hb⟩ := hb
  have free : Free s := ⟨h.pair_inj,h.pair_ne_zero⟩
  have e := pack free t.1 t.2 (Gen.bounded t) hb
  refine ⟨b,?_⟩
  rw [e]
  exact ⟨Gen.syntax_raw h t,Gen.numInd h t,Gen.stratInd h t,Gen.fmInd h t,Gen.ctxInd h t⟩

theorem makeSyntax : ∃ H b, Syntax s (store s b) H := by
  obtain ⟨H,h0,hc⟩ := h.bound
  obtain ⟨b,hs,_⟩ := generateSyntax h (H := H) ⟨h0,hc⟩
  exact ⟨H,b,hs⟩

end ZF.Code
