import NF.Calculus

/-!
Independent checks on the external de Bruijn calculus. The positive cases
construct actual derivations. The two negative checks concern stratification.
Each proof uses the original definitions and proof constructors.
-/
namespace Direct.DB.LogicalTests

open Formula
variable {Γ : List Formula} {p q : Formula}

theorem weakenOne (d : Derives Γ p) : Derives (q :: Γ) p :=
  d.weak (fun _ h => List.mem_cons_of_mem _ h)

/-- To use ∀x p at i, suppose ¬p[i] and introduce ∃x ¬p. -/
theorem allE (i : Nat) (h : Derives Γ p.all) : Derives Γ (p.inst i) := by
  apply Derives.raa
  exact Derives.impE (weakenOne h) (Derives.exI (p := p.neg) i (.hyp List.mem_cons_self))

/-- Slot zero is fresh for all raised hypotheses. -/
theorem allI (h : Derives (Γ.map Formula.raise) p) : Derives Γ p.all := by
  apply Derives.impI
  apply Derives.exE (p := p.neg) (.hyp List.mem_cons_self)
  exact Derives.impE (.hyp List.mem_cons_self) (weakenOne (weakenOne h))

/-- Close any free parameter of an open theorem, one parameter at a time. -/
theorem universalClosure (d : Derives [] p) (i : Nat) :
    Derives [] (p.rename (fun j => if i = j then 0 else j+1)).all := by
  exact allI (Derives.subst (fun j => if i = j then 0 else j+1) d)

theorem nonemptyFOL : Derives [] (.ex (.eq 0 0)) := by
  exact Derives.exI 0 (Derives.refl 0)

/-- The distinguished variable need not occur in the predicate. -/
theorem vacuousComp (i : Nat) : Derives [] (Formula.bot.compAxiom i) :=
  Derives.comp _ _ ⟨fun _ => 0, trivial⟩

theorem forbiddenRussell : ¬ ∃ t, ((Formula.mem 0 0).neg).Strat t := by
  rintro ⟨t,h⟩
  change t 0 = t 0 + 1 ∧ True at h
  exact Nat.succ_ne_self (t 0) h.1.symm

/-- For x at level 1, the bound variables in ∃y (x ∈ y) and ∃z (z ∈ x)
can occupy levels 2 and 0 independently. -/
theorem differentLevels : Derives []
  ((Formula.conj (.ex (.mem 1 0)) (.ex (.mem 0 1))).compAxiom 0) :=
  Derives.comp _ _ ⟨fun _ => 1, ⟨⟨⟨2,rfl⟩,⟨⟨0,rfl⟩,trivial⟩⟩,trivial⟩⟩

def disjunction (p q : Formula) := p.neg.imp q

/-- Start with x ∈ a ∨ x = b, then identify the two free parameters.
The bound comprehension variable remains distinct. -/
theorem parameterMerge :
  Derives [] ((disjunction (.mem 0 1) (.eq 0 1)).compAxiom 0) := by
  have h : Derives [] ((disjunction (.mem 0 1) (.eq 0 2)).compAxiom 0) :=
    Derives.comp _ _ ⟨fun i => if i = 1 then 1 else 0, ⟨⟨rfl,trivial⟩,rfl⟩⟩
  exact Derives.subst (fun _ => 1) h

/-- The merged matrix itself has no single type for its free parameter. -/
theorem mergeNotStrat :
    ¬ ∃ t, (disjunction (.mem 0 1) (.eq 0 1)).Strat t := by
  rintro ⟨t,h⟩
  change (t 1 = t 0 + 1 ∧ True) ∧ t 0 = t 1 at h
  exact Nat.succ_ne_self (t 0) (h.2.trans h.1.1).symm

/-- Double union uses a parameter and two nested existential binders. -/
theorem nestedComp :
    Derives []
    ((Formula.ex (.ex (Formula.conj (.mem 2 1)
        (Formula.conj (.mem 1 0) (.mem 0 3))))).compAxiom 0) :=
  Derives.comp _ _ ⟨fun i => 3 * i,
    ⟨1,2,⟨⟨rfl,⟨⟨⟨rfl,⟨rfl,trivial⟩⟩,trivial⟩,trivial⟩⟩,trivial⟩⟩⟩

/-- The logic permits substitution in an unstratified premise. -/
theorem arbitraryEquality (i j : Nat) :
    Derives [.eq i j, .mem i i] (.mem i j) :=
  Derives.replace (.mem (i+1) 0) (.hyp List.mem_cons_self)
    (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

#print axioms weakenOne
#print axioms allI
#print axioms allE
#print axioms universalClosure
#print axioms nonemptyFOL
#print axioms vacuousComp
#print axioms forbiddenRussell
#print axioms differentLevels
#print axioms parameterMerge
#print axioms mergeNotStrat
#print axioms nestedComp
#print axioms arbitraryEquality
end Direct.DB.LogicalTests
