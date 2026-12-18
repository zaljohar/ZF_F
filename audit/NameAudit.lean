import ZFF.Check

/-!
# Size of the full hereditarily symmetric name universe

From the root of the uploaded project, after placing this file next to
the project directory, run

    lake build ZFF.Check
    lake env lean -t 0 ../NameAudit.lean

All size comparisons are external. Here `Type` denotes `Type 0`. The
chosen carrier C of the decisive quotient in ZFF.Realization can be much
smaller than all hereditarily symmetric names. No minimum consistency
strength for ZF_F or NF follows from these size obstructions.
-/
namespace ZFF.Force
variable {P : Type} [Site P] (S : System P)

/-- Cantor's diagonal argument, in the injection formulation. -/
private theorem noPowerInjection {X : Type} (g : (X → Prop) → X) :
    ¬ Function.Injective g := by
  intro hg
  let D := fun x => ∃ A, g A = x ∧ ¬ A x
  have h : ¬ D (g D) := by
    rintro ⟨A,e,n⟩
    have ea := hg e
    subst A
    exact n ⟨D,rfl,n⟩
  exact h ⟨D,rfl,h⟩

/-- Every small type has names that remain distinct at every condition. -/
theorem HS_separated (K : Type) :
    ∃ c : K → S.HS, ∀ i j p, S.bv.eqv (c i) (c j) p → i = j := by
  obtain ⟨c,_,sep,good⟩ := checkLabels S K
  exact ⟨fun i => ⟨c i,good i⟩,sep⟩

/-- Even a code only required to distinguish names that are not forced
equal at p cannot take values in a fixed small type X. -/
theorem HS_no_separating_code (p : P) (X : Type) (f : S.HS → X) :
    ¬ ∀ a b, f a = f b → S.bv.eqv a b p := by
  intro hf
  obtain ⟨c,sep⟩ := HS_separated S (X → Prop)
  exact noPowerInjection (f ∘ c) (fun {a b} h => sep a b p (hf _ _ h))

/-- The full type of hereditarily symmetric names is not small. -/
theorem HS_no_small_bound (X : Type) (f : S.HS → X) : ¬ Function.Injective f := by
  intro hf
  apply HS_no_separating_code S Site.top X f
  intro a b e
  rw [hf e]
  exact S.bv.refl _ _

/-- This is the type of all names modulo equality forced by p. It uses
the constantly true carrier predicate. No truth lemma is assumed here. -/
abbrev FullHSQuotient (p : P) := S.bv.Model p (fun _ => True)

/-- Taking the forced-equality quotient at any condition still leaves a
type into which every small type injects. -/
theorem HS_quotient_embeds (p : P) (K : Type) :
    ∃ j : K → FullHSQuotient S p, Function.Injective j := by
  obtain ⟨c,sep⟩ := HS_separated S K
  refine ⟨fun i => S.bv.mk p (fun _ => True) ⟨c i,trivial⟩, ?_⟩
  intro i j e
  exact sep i j p ((S.bv.eq_mk p (fun _ => True) ⟨c i,trivial⟩ ⟨c j,trivial⟩).mp e)

/-- The size obstruction survives passage to forced-equality classes. -/
theorem HS_quotient_no_small_bound (p : P) (X : Type) (f : FullHSQuotient S p → X) :
    ¬ Function.Injective f := by
  intro hf
  obtain ⟨j,hj⟩ := HS_quotient_embeds S p (X → Prop)
  exact noPowerInjection (f ∘ j) (fun {a b} h => hj (hf h))

#print axioms HS_separated
#print axioms HS_no_separating_code
#print axioms HS_no_small_bound
#print axioms HS_quotient_embeds
#print axioms HS_quotient_no_small_bound
end ZFF.Force
