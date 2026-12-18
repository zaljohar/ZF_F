import ZFF.Game
import ZFF.Hull

namespace ZFF.Strategy
variable {M I : Type} {B : Base M} {S P : M}

/-- The stage and position of a point give a natural number,
using the pairing already available in the language of the hull. -/
theorem hull_code (G : Strategy B S P I) (f : Nat → List M → M) :
    ∃ k : Subtype (G.inside f) → Nat, Function.Injective k := by
  have indexed (x : Subtype (G.inside f)) :
      ∃ ij : Nat × Nat, (G.stages f ij.1).l[ij.2]? = some x.val := by
    obtain ⟨n,hn⟩ := x.property
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hn
    exact ⟨(n,j),hj⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice indexed
  refine ⟨fun x => (Hull.Expr.eq (g x).1 (g x).2).code, ?_⟩
  intro x y e
  obtain ⟨h₁,h₂⟩ := Hull.Expr.eq.inj (Hull.Expr.inj e)
  have i : g x = g y := Prod.ext h₁ h₂
  have h := hg x
  rw [i,hg y] at h
  exact Subtype.ext (Option.some.inj h).symm

end ZFF.Strategy
