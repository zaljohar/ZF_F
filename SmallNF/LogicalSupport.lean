import SmallNF.Basic
import ZFF.Concrete

/-! Every pure predicate is invariant under the simultaneous action on
its free variables once a finite support for its parameters is fixed. -/

namespace ZFF.Small

private def fixedOften (Q : Ray.G → Prop) : Prop :=
  ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) → Q g

private theorem monoOften {Q R : Ray.G → Prop}
    (s : fixedOften Q) (m : ∀ g, Q g → R g) : fixedOften R := by
  obtain ⟨E,h⟩ := s
  exact ⟨E,fun g hg => m g (h g hg)⟩

private theorem bothOften {Q R : Ray.G → Prop}
    (s : fixedOften Q) (t : fixedOften R) : fixedOften (fun g => Q g ∧ R g) := by
  obtain ⟨E,h⟩ := s
  obtain ⟨D,k⟩ := t
  exact ⟨E ++ D,fun g hg => ⟨h g (fun w hw => hg w (List.mem_append.mpr (.inl hw))),
    k g (fun w hw => hg w (List.mem_append.mpr (.inr hw)))⟩⟩

variable {M : Type} (B : Base M) (f : Ray.G → M → M)
  (hi : ∀ g, Function.Injective (f g)) (ho : ∀ g, Function.Surjective (f g))
  (hm : ∀ g x y, B.mem (f g x) (f g y) ↔ B.mem x y)
  (hs : ∀ x, ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) → f g x = x)

private def moved (g : Ray.G) : ∀ n, Ctx M n → Ctx M n
  | 0, _ => PUnit.unit
  | n+1, ρ => (f g ρ.1, moved g n ρ.2)

include hs in
private theorem term_support {n : Nat} {t : Ctx M n → M} (h : Term n t) :
    fixedOften (fun g => ∀ ρ, t (moved f g n ρ) = f g (t ρ)) := by
  induction h with
  | param a => exact monoOften (Q := fun g => f g a = a) (hs a) fun _ h _ => h.symm
  | here => exact ⟨[], fun _ _ _ => rfl⟩
  | up _ ih => exact monoOften ih fun _ h ρ => h ρ.2

include hi ho hm hs

private theorem pure_support {n : Nat} {φ : Ctx M n → Prop} (h : Pure B n φ) :
    fixedOften (fun g => ∀ ρ, φ (moved f g n ρ) ↔ φ ρ) := by
  induction h with
  | mem u v =>
    refine monoOften (bothOften (term_support f hs u) (term_support f hs v)) ?_
    intro g e ρ
    dsimp only
    rw [e.1 ρ,e.2 ρ]
    exact hm g _ _
  | eq u v =>
    refine monoOften (bothOften (term_support f hs u) (term_support f hs v)) ?_
    intro g e ρ
    dsimp only
    rw [e.1 ρ,e.2 ρ]
    exact ⟨fun h => hi g h,congrArg (f g)⟩
  | and _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => and_congr (e.1 ρ) (e.2 ρ)
  | or _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => or_congr (e.1 ρ) (e.2 ρ)
  | imp _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => imp_congr (e.1 ρ) (e.2 ρ)
  | iff _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => iff_congr (e.1 ρ) (e.2 ρ)
  | neg _ i => exact monoOften i fun _ e ρ => not_congr (e ρ)
  | ex _ i =>
    refine monoOften i ?_
    intro g e ρ
    constructor
    · rintro ⟨y,t⟩
      obtain ⟨x,rfl⟩ := ho g y
      exact ⟨x,(e (x,ρ)).mp t⟩
    · rintro ⟨x,t⟩
      exact ⟨f g x,(e (x,ρ)).mpr t⟩
  | all _ i =>
    refine monoOften i ?_
    intro g e ρ
    constructor
    · exact fun t x => (e (x,ρ)).mp (t (f g x))
    · intro t y
      obtain ⟨x,rfl⟩ := ho g y
      exact (e (x,ρ)).mpr (t x)

theorem pure1 (φ : M → Prop) (hp : Pure B 1 (fun ρ => φ ρ.1)) :
    ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) →
      ∀ x, φ (f g x) ↔ φ x := by
  obtain ⟨E,e⟩ := pure_support B f hi ho hm hs hp
  exact ⟨E,fun g h x => e g h (x,PUnit.unit)⟩

theorem pure2 (φ : M → M → Prop) (hp : Pure B 2 (fun ρ => φ ρ.2.1 ρ.1)) :
    ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) →
      ∀ x y, φ (f g x) (f g y) ↔ φ x y := by
  obtain ⟨E,e⟩ := pure_support B f hi ho hm hs hp
  exact ⟨E,fun g h x y => e g h (y,x,PUnit.unit)⟩

end ZFF.Small
