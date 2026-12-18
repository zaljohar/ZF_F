import ZF.HomComparison

/-!
# Equivariant bijections preserve the local tests on pairs
-/
namespace ZF.Factor
open Stage Hom Hom.Tail Window Ray Codes Arena
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {M : Type} {s : Str M}
variable {W T E g x x' u u' X A Y B F G : M}

theorem equiMotion (f : EquiInj s W T E X A Y B F) (ax : Action s W T E X A)
    (ay : Action s W T E Y B) (ag : Auto s W T E g)
    (xu : Related s X Y F x u) (xu' : Related s X Y F x' u') :
    Acts s A g x x' ↔ Acts s B g u u' := by
  constructor
  · intro xx'
    obtain ⟨z,_,uz⟩ := ay.hit ag xu.2.1
    have xz := f.2.2 _ _ _ _ _ ag xu.1 xu.2.2 xx' uz
    obtain rfl := f.one xu'.1 xu'.2.2 xz
    exact uz
  · intro uu'
    obtain ⟨z,zx,xz⟩ := ax.hit ag xu.1
    have zu := f.2.2 _ _ _ _ _ ag xu.1 xu.2.2 xz uu'
    obtain rfl := f.2.1 _ _ _ xu'.1 zx xu'.2.2 zu
    exact xz

theorem equiLocal (ax : Action s W T E X A) (ay : Action s W T E Y B)
    (f : EquiInj s W T E X A Y B F) (onto : ∀ u, s.mem u Y → ∃ x, s.mem x X ∧ Graph s F x u) :
    Local s W T E X A Y B := by
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,xu⟩ := f.hit hx
    exact ⟨_,hx,hu,xu⟩
  · intro u hu
    obtain ⟨x,hx,xu⟩ := onto _ hu
    exact ⟨_,hx,hu,xu⟩
  · intro x y u v xu yv
    constructor
    · rintro rfl
      exact f.one xu.1 xu.2.2 yv.2.2
    · rintro rfl
      exact f.2.1 _ _ _ xu.1 yv.1 xu.2.2 yv.2.2
  · intro H sh
    refine ⟨H,sh,?_⟩
    rintro x y z w u v a b xu yv za wb ⟨g,ag,fg,ua,vb⟩
    exact ⟨g,ag,fg,(equiMotion f ax ay ag xu za).mpr ua,(equiMotion f ax ay ag yv wb).mpr vb⟩
  · intro H sh
    refine ⟨H,sh,?_⟩
    rintro x y z w u v a b xu yv za wb ⟨g,ag,fg,xz,yw⟩
    exact ⟨g,ag,fg,(equiMotion f ax ay ag xu za).mp xz,(equiMotion f ax ay ag yv wb).mp yw⟩

theorem mutualLocal (h : Models s) (ax : Action s W T E X A) (ay : Action s W T E Y B)
    (f : EquiInj s W T E X A Y B F) (k : EquiInj s W T E Y B X A G) :
    Local s W T E X A Y B := by
  obtain ⟨J,j,surj⟩ := cantor h ax ay f k
  exact equiLocal ax ay j surj

end ZF.Factor
