import SmallNF.FromLink

/-!
# Normalization by external singletons

The operation on points need not be first-order definable in the auxiliary
structure. What matters is that symmetric graph codes can be transported
and that unary traces can be pulled back. All uses of the definability
schemes below are in the pure language of B, with fixed parameters.
-/

namespace ZFF.Small.NF
variable {M : Type} {B : Base M} {S P : M}
local notation "X" => Link.Point B S

theorem edgePure {n : Nat} {x y : Ctx M n → M} (R : M)
    (hx : Term n x) (hy : Term n y) :
    Pure B n (fun ρ => Edge B R (x ρ) (y ρ)) :=
  .ex (.and (.mem .v0 (.param R)) (.pair (.up hx) (.up hy) .v0))

private theorem flipEdge {R x y : M} (h : Edge B R x y) : Edge B R y x := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,fun t => (e t).trans or_comm⟩

variable (w : Weak B S P) (L : Link B S P)

include w in
private theorem existsSingle (x : X) :
    ∃ y : X, ∀ t, B.mem t (L.f y.val) ↔ t = x.val := by
  obtain ⟨u,hu,mem⟩ := w.sep (fun t => t = x.val) (.eq .v0 (.param _))
  obtain ⟨y,hy,e⟩ := L.onto u hu
  refine ⟨⟨y,hy⟩,?_⟩
  intro t
  change B.mem t (L.f y) ↔ _
  rw [e,mem]
  exact ⟨And.right,fun h => ⟨h.symm ▸ x.property,h⟩⟩

noncomputable def single (x : X) : X := Classical.choose (existsSingle w L x)

theorem single_spec (x : X) (t : M) :
    B.mem t (L.f (single w L x).val) ↔ t = x.val :=
  Classical.choose_spec (existsSingle w L x) t

theorem single_inj : Function.Injective (single w L) := by
  intro x y h
  have m := (single_spec w L x x.val).mpr rfl
  rw [h] at m
  exact Subtype.ext ((single_spec w L y _).mp m)

private theorem pair_single (x : X) : Pair B x.val x.val (L.f (single w L x).val) :=
  fun t => (single_spec w L x t).trans ⟨Or.inl,fun h => h.elim id id⟩

private theorem unique_single (x : X) {u : M} (hu : B.mem u P)
    (hp : Pair B x.val x.val u) : u = L.f (single w L x).val :=
  w.ext _ _ hu (L.range _ (single w L x).property)
    (fun t => (hp t).trans (pair_single w L x t).symm)

private theorem unique_point (x y : X) (hp : Pair B x.val x.val (L.f y.val)) :
    y = single w L x :=
  Subtype.ext (L.inject _ _ y.property (single w L x).property
    (unique_single w L x (L.range _ y.property) hp))

/-- Heights run downwards from a common top level. -/
noncomputable def raise : Nat → X → X
  | 0, x => x
  | k+1, x => single w L (raise k x)

theorem raise_inj (k : Nat) : Function.Injective (raise w L k) := by
  induction k with
  | zero => exact fun _ _ e => e
  | succ k ih => exact fun _ _ e => ih (single_inj w L e)

theorem raise_single (k : Nat) (x : X) :
    raise w L k (single w L x) = raise w L (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (single w L) ih

private def onSingletons (B : Base M) (S R u v : M) : Prop :=
  ∃ x y, B.mem x S ∧ B.mem y S ∧ Pair B x x u ∧ Pair B y y v ∧ Edge B R x y

private theorem onSingletonsPure (R : M) :
    Pure B 2 (fun ρ => onSingletons B S R ρ.2.1 ρ.1) :=
  .ex (.ex (.and (.mem .v1 (.param S)) (.and (.mem .v0 (.param S))
    (.and (.pair .v1 .v1 .v3) (.and (.pair .v0 .v0 .v2) (edgePure R .v1 .v0))))))

/-- A graph can be moved up by a singleton, with no additional edges. -/
theorem liftStep (R : M) :
    ∃ T, ∀ x y : X, Edge B T x.val y.val ↔
      ∃ a b : X, x = single w L a ∧ y = single w L b ∧ Edge B R a.val b.val := by
  obtain ⟨Q,hQ⟩ := w.graphs P (.inr rfl) (onSingletons B S R) (onSingletonsPure R)
  obtain ⟨T,hT⟩ := L.backward Q
  refine ⟨T,?_⟩
  intro x y
  rw [hT _ _ x.property y.property,hQ _ _ (L.range _ x.property) (L.range _ y.property)]
  constructor
  · rintro (⟨a,b,ha,hb,e,f,t⟩|⟨b,a,hb,ha,f,e,t⟩)
    · exact ⟨⟨a,ha⟩,⟨b,hb⟩,unique_point w L _ x e,unique_point w L _ y f,t⟩
    · exact ⟨⟨a,ha⟩,⟨b,hb⟩,unique_point w L _ x e,unique_point w L _ y f,flipEdge t⟩
  · rintro ⟨a,b,rfl,rfl,t⟩
    exact .inl ⟨a.val,b.val,a.property,b.property,pair_single w L a,pair_single w L b,t⟩

theorem liftGraph (k : Nat) (R : M) :
    ∃ T, ∀ x y : X, Edge B T x.val y.val ↔
      ∃ a b : X, x = raise w L k a ∧ y = raise w L k b ∧ Edge B R a.val b.val := by
  induction k with
  | zero =>
    refine ⟨R, fun x y => ⟨fun e => ⟨x,y,rfl,rfl,e⟩,?_⟩⟩
    rintro ⟨a,b,rfl,rfl,t⟩
    exact t
  | succ k ih =>
    obtain ⟨U,hU⟩ := ih
    obtain ⟨T,hT⟩ := liftStep w L U
    refine ⟨T,?_⟩
    intro x y
    rw [hT]
    constructor
    · rintro ⟨u,v,rfl,rfl,e⟩
      obtain ⟨a,b,rfl,rfl,t⟩ := (hU u v).mp e
      exact ⟨a,b,rfl,rfl,t⟩
    · rintro ⟨a,b,rfl,rfl,t⟩
      exact ⟨_,_,rfl,rfl,(hU _ _).mpr ⟨a,b,rfl,rfl,t⟩⟩

/-- Unary domains of normalized variables can be tested by a diagonal. -/
theorem domainGraph (k : Nat) :
    ∃ T, ∀ z : M, (B.mem z S ∧ Edge B T z z) ↔ ∃ x : X, z = (raise w L k x).val := by
  obtain ⟨R,hR⟩ := w.graphs S (.inl rfl) (fun x y => x = y) (.eq .v1 .v0)
  obtain ⟨T,hT⟩ := liftGraph w L k R
  refine ⟨T,?_⟩
  intro z
  constructor
  · rintro ⟨hz,t⟩
    obtain ⟨x,_,e,_,_⟩ := (hT ⟨z,hz⟩ ⟨z,hz⟩).mp t
    exact ⟨x,congrArg Subtype.val e⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(raise w L k x).property, (hT _ _).mpr
      ⟨x,x,rfl,rfl,(hR _ _ x.property x.property).mpr (.inl rfl)⟩⟩

include w in
private theorem overlapGraph :
    ∃ R, ∀ x y : X, Edge B R x.val y.val ↔ Overlap B (L.f x.val) (L.f y.val) := by
  obtain ⟨Q,hQ⟩ := w.graphs P (.inr rfl) (Overlap B) (.overlap .v1 .v0)
  obtain ⟨R,hR⟩ := L.backward Q
  refine ⟨R,?_⟩
  intro x y
  rw [hR _ _ x.property y.property,hQ _ _ (L.range _ x.property) (L.range _ y.property)]
  refine ⟨?_,Or.inl⟩
  rintro (t|⟨z,hz,hy⟩)
  · exact t
  · exact ⟨z,hy,hz⟩

/-- If the right element is raised by k, the left one is raised by k+1. -/
theorem membershipGraph (k : Nat) :
    ∃ T, ∀ x y : X, Edge B T (raise w L (k+1) x).val (raise w L k y).val ↔
      L.interpreted.mem x y := by
  obtain ⟨R,hR⟩ := overlapGraph w L
  obtain ⟨T,hT⟩ := liftGraph w L k R
  refine ⟨T,?_⟩
  intro x y
  rw [← raise_single, hT]
  constructor
  · rintro ⟨a,b,e,f,t⟩
    have ea := raise_inj w L k e
    have eb := raise_inj w L k f
    subst a
    subst b
    obtain ⟨z,hz,hy⟩ := (hR _ _).mp t
    rw [(single_spec w L x z).mp hz] at hy
    exact hy
  · intro h
    exact ⟨_,_,rfl,rfl,(hR _ _).mpr ⟨x.val,(single_spec w L x _).mpr rfl,h⟩⟩

/-- Transporting a unary predicate forward gives its singleton preimage. -/
theorem preimageStep (A : M) :
    ∃ D, B.mem D P ∧ ∀ x : X, B.mem x.val D ↔ B.mem (single w L x).val A := by
  obtain ⟨R,hR⟩ := w.graphs S (.inl rfl) (fun x _ => B.mem x A) (.mem .v1 (.param A))
  obtain ⟨Q,hQ⟩ := L.forward R
  let φ := fun x => ∃ u, B.mem u P ∧ Pair B x x u ∧ Edge B Q u u
  have hp : Pure B 1 (fun ρ => φ ρ.1) :=
    .ex (.and (.mem .v0 (.param P)) (.and (.pair .v1 .v1 .v0) (edgePure Q .v0 .v0)))
  obtain ⟨D,hD,d⟩ := w.sep φ hp
  refine ⟨D,hD,?_⟩
  intro x
  let y := single w L x
  have h : Edge B Q (L.f y.val) (L.f y.val) ↔ B.mem y.val A :=
    (hQ _ _ y.property y.property).trans
      ((hR _ _ y.property y.property).trans ⟨fun e => e.elim id id,Or.inl⟩)
  rw [d,and_iff_right x.property]
  constructor
  · rintro ⟨u,hu,p,t⟩
    rw [unique_single w L x hu p] at t
    exact h.mp t
  · intro t
    exact ⟨_,L.range _ y.property,pair_single w L x,h.mpr t⟩

theorem preimage (k : Nat) (A : M) (ha : B.mem A P) :
    ∃ D, B.mem D P ∧ ∀ x : X, B.mem x.val D ↔ B.mem (raise w L k x).val A := by
  induction k generalizing A with
  | zero => exact ⟨A,ha,fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨C,hC,c⟩ := preimageStep w L A
    obtain ⟨D,hD,d⟩ := ih C hC
    exact ⟨D,hD,fun x => (d x).trans (c _)⟩

end ZFF.Small.NF
