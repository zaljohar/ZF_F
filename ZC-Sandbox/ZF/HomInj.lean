import ZF.HomAction

namespace ZF.Hom
open Stage Window Ray Codes
variable {M : Type} (s : Str M)

def EquiInj (W T E X A Y B F : M) :=
  (∀ x, s.mem x X → ∃ y, s.mem y Y ∧ ∀ z, Graph s F x z ↔ z = y) ∧
  (∀ x y z, s.mem x X → s.mem y X → Graph s F x z → Graph s F y z → x = y) ∧
  ∀ g x x' y y', Auto s W T E g → s.mem x X → Graph s F x y →
    Acts s A g x x' → Acts s B g y y' → Graph s F x' y'

variable {s} {W T E X A Y B F x y z : M}

theorem EquiInj.hit (f : EquiInj s W T E X A Y B F) (xx : s.mem x X) :
    ∃ y, s.mem y Y ∧ Graph s F x y := by
  obtain ⟨u,a,b⟩ := f.1 _ xx
  exact ⟨u,a,(b _).mpr rfl⟩

theorem EquiInj.one (f : EquiInj s W T E X A Y B F) (xx : s.mem x X)
    (xy : Graph s F x y) (xz : Graph s F x z) : y = z := by
  obtain ⟨_,_,b⟩ := f.1 _ xx
  exact ((b _).mp xy).trans ((b _).mp xz).symm

theorem EquiInj.mem (f : EquiInj s W T E X A Y B F) (xx : s.mem x X)
    (xy : Graph s F x y) : s.mem y Y := by
  obtain ⟨u,a,b⟩ := f.hit xx
  obtain rfl := f.one xx xy b
  exact a

end ZF.Hom
