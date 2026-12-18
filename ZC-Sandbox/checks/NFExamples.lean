import NFSyntax

/-!
Boundary checks for the comprehension scheme. These lemmas depend only on
the first-order definitions, independently of the constructed structure.
-/
namespace ZFF.Small.NF.Examples
variable {A : Type} {E : Base A}

/-- The Russell condition has no stratification. -/
theorem russell_untypable :
    ¬ ∃ τ, (Formula.neg (.mem (0 : Fin 1) 0)).Typed τ := by
  rintro ⟨τ,h⟩
  change τ 0 = τ 0 + 1 at h
  omega

theorem russell_impossible (E : Base A) :
    ¬ ∃ y, ∀ x, E.mem x y ↔ ¬ E.mem x x := by
  rintro ⟨y,h⟩
  have n : ¬ E.mem y y := fun t => (h y).mp t t
  exact n ((h y).mpr n)

/-- Two binders in separate branches may have different levels. -/
theorem different_binder_levels :
    (Formula.and (.ex (.mem 1 0)) (.ex (.mem 0 1)) : Formula 1).Typed (fun _ => 1) :=
  ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩

/-- An arbitrary free parameter can be tested for equality. -/
theorem singleton (h : Comprehension E) (b : A) :
    ∃ y, ∀ x, E.mem x y ↔ x = b := by
  have t : (Formula.eq 0 1 : Formula 2).Typed (fun _ => 0) := rfl
  exact h (.eq 0 1) ⟨_,t⟩ (fun _ => b)

/-- Two nested binders and a parameter express double union. -/
def path : Formula 2 :=
  .ex (.ex (.and (.mem 2 1) (.and (.mem 1 0) (.mem 0 3))))

theorem path_typed : path.Typed (fun i => 3 * i.val) :=
  ⟨1,2,rfl,rfl,rfl⟩

theorem double_union (h : Comprehension E) (b : A) :
    ∃ y, ∀ x, E.mem x y ↔ ∃ u v, E.mem x u ∧ E.mem u v ∧ E.mem v b :=
  h path ⟨_,path_typed⟩ (fun _ => b)

#print axioms russell_untypable
#print axioms russell_impossible
#print axioms different_binder_levels
#print axioms singleton
#print axioms double_union
end ZFF.Small.NF.Examples
