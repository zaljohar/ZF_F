# Scope of the first-order consistency statement

The six modules reviewed here align with the supplied $\mathsf{ZF}_F$. This review covers the theory and its soundness argument. The separate model construction culminates in `ZFF.model_ZF_F`.

## Checks performed in Lean 4.36.0

From the project root, run

```sh
lake build ZFF.Controls ZFF.Incidence
lake env lean -t 0 checks/SyntaxReview.lean
```

Both commands succeeded. The extra test file checks biconditionals between the de Bruijn syntax and explicit named-variable conditions for the seven fixed ZF axioms, the seven additional axioms, and both axiom schemes. These tests quantify over every world and assignment. They need no model hypothesis. The schemes are tested on arbitrary formulas for correct substitution. The separate constructors of `Axiom` enforce purity.

The tests also derive equality symmetry and replacement of equals in both positions of $F$, including under an existential binder. They check that `ZFF.Con` unfolds to the absence of a derivation of falsity from the empty context. The inspected declarations, including `Derives.sound`, `con_of_model`, and `Comparison.models`, use at most `propext`, `Classical.choice`, and `Quot.sound`.

## Manual comparison with the mathematical specification

- **Language and Axioms.** $S$ is a constant and $F$ a binary relation. Substitution lifts the indices of free variables through each binder. Separation keeps $x$ at position 0. Replacement reads output before input. Its three uses bind $(y,x)$, $(z,x)$, and $(y,x)$ under three, four, and four surrounding binders respectively. The remaining variables are arbitrary parameters. The purity test traverses every connective and quantifier, excluding $F$ while permitting $S$.
- **Theory and Calculus.** Equality is identity. Quantifiers range over the entire carrier. Universal introduction weakens the context, and existential elimination weakens both the context and conclusion to keep the witness fresh. Classical double-negation elimination is available. Choice is absent from the object axioms. The use of classical reasoning in Lean is metatheoretic.
- **Incidence.** Surjectivity ranges over every internal subset of $S$. The comparison map is totalized externally, then restricted to $S$ in the interpreted graph. The comparison hypothesis on graphs is a sufficient construction condition. It permits deriving image sets via loops. The user's union axiom itself asks only for their unions. Composition allows repeated endpoints, and the intersection construction filters nonpairs before taking a preimage. Pure Separation uses internal graph parameters throughout.
- **Controls.** The diagonal, definability, and graph tests are conditional consequences of a model. They rule out an internal representation of $F$ even on the relevant rectangle and show that a specific mixed Separation instance fails. These tests alone cannot establish consistency.

The identification of the English specification with the Lean statements is a manual judgment. The calculus is defined within this project. Separate replay results for the public theorems appear in [verification.txt](checks/verification.txt).
