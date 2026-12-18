import ZFF.RayMatch
import ZFF.Tails

namespace ZFF
open Ray EF
universe u

/-- A separate graph carrier may be chosen at each finite depth. -/
theorem graph_agreement (n : Nat) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧
    color n (frame a (highCut b c d)) = color n (nextFrame a (highCut b c d)) := by
  obtain ⟨a,b,c,d,ab,bc,cd,eq⟩ := adjacentTriples (finiteColor n)
    (fun i j k => color n (frame i (low j k)))
  obtain ⟨L⟩ := tail_transport a b c d bc cd
  obtain ⟨R⟩ := powerTransport a b (highCut b c d) ab (cut_zero b c d)
  have rr : color n (nextFrame a (highCut b c d)) =
      color n (frame b (fun i => highCut b c d i - 1)) := R.colorEq n
  rw [cut_next bc] at rr
  exact ⟨a,b,c,d,ab,bc,cd,(L.colorEq n).symm.trans (eq.trans rr.symm)⟩

end ZFF
