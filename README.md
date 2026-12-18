# A direct Lean proof of consistency for $\mathsf{ZF}_F$

The public declarations in [ZFF.lean](ZFF.lean) establish both a model and syntactic consistency in Lean 4.36.0. They have no hypotheses.

```lean
ZFF.model_ZF_F : ZFF.HasModel.{1}
ZFF.con_ZF_F : ZFF.Con
ZFF.no_derivation_of_false : ¬ ZFF.FOL.Derives [] ZFF.FOL.Formula.bot
```

Here `HasModel.{1}` quantifies over an ambient type in `Type 1`, a membership relation, a distinguished element $S$ and a binary relation $F$. The definition of `Con` is the last displayed proposition. The object calculus is classical first-order natural deduction with equality. Its derivations are finite inductive objects. The proof obtains consistency by constructing a model and proving soundness.

## Dependency graphs for ZC ⊢ Con(NF) and related proofs

**[Open the interactive proof explorer](https://zaljohar.github.io/ZF_F/#zc/overview)** · [Offline ZIP](https://github.com/zaljohar/ZF_F/archive/refs/heads/gh-pages.zip) · [Data and verification](https://github.com/zaljohar/ZF_F/tree/main/tools/proofgraph)

| Proof | Explore the Lean declarations |
|---|---|
| ZC proof | [ZC ⊢ Con(NF)](https://zaljohar.github.io/ZF_F/#zc/overview) · [Internal games](https://zaljohar.github.io/ZF_F/#games/overview) · [Internal model](https://zaljohar.github.io/ZF_F/#model/overview) |
| Encoding audit | [Numbered syntax](https://zaljohar.github.io/ZF_F/#encoding/overview) · [Admissible codings](https://zaljohar.github.io/ZF_F/#codings/overview) · [Relative consistency](https://zaljohar.github.io/ZF_F/#named/overview) |
| Direct proof | [Consistency](https://zaljohar.github.io/ZF_F/#overview) · [Separation boundary](https://zaljohar.github.io/ZF_F/#boundary/overview) · [Realization of frames](https://zaljohar.github.io/ZF_F/#frames/overview) |
| Graph reduction | [Countable basis](https://zaljohar.github.io/ZF_F/#basis/overview) · [Ultraproduct size](https://zaljohar.github.io/ZF_F/#size/overview) |

The [ZC proof](ZC-Sandbox/) and its [encoding audit](ZC-NF-Encoding-Audit/) are on this branch. The relative consistency theorem has an explicit consistency hypothesis.

Select a node to see its Lean source. Click a numbered arrow to expand the intervening declarations. **Dependencies** shows direct references, **Used by** shows the reverse direction, and **Foundations** traces the selected proof to Lean axioms. Each graph uses its own source revision.

[![ZC proves Con(NF) — dependency graph](https://raw.githubusercontent.com/zaljohar/ZF_F/gh-pages/zc.svg)](https://zaljohar.github.io/ZF_F/#zc/overview)

## The theory

[Theory.lean](ZFF/Theory.lean) defines the semantics. [Language.lean](ZFF/Language.lean), [Axioms.lean](ZFF/Axioms.lean) and [Calculus.lean](ZFF/Calculus.lean) give the syntax, axioms and inference rules. The base is ZF with parameters including $S$. The syntactic purity test excludes every occurrence of $F$ from the formulas used in Separation and Replacement. There is no object axiom of Choice.

The seven additional axioms are D, CD, I, Surj, U, UC and UIRS. In particular $F$ is an external bijection on the members of $S$ onto **every subset of $S$ that exists in the ambient model**. Unordered pairs allow repeated entries. The constant $S$ and all arguments of $F$ live in the same first-order domain.

Two further theorems check the boundary. `model_and_boundary` simultaneously asserts satisfaction of every syntactic axiom under every assignment and failure of Separation for the formula $\neg\exists y\,(F(x,y)\land x\in y)$. The theorem `diagonal_separation_underivable` proves that this instance is underivable. [Controls.lean](ZFF/Controls.lean) also rules out internal set coding of the graph of $F$.

## The construction

The central idea is to preserve **the family of unordered relations** on $S$ and on its internal power set. A bijection of points that transports such relations in both directions suffices. Incidence on loops gives images and preimages of internal sets, and the overlap relation gives UIRS. This reduces the construction of $F$ to a specific comparison of two incidence structures.

| Step | Lean declaration | What is proved |
|---|---|---|
| Encode subsets by graph neighbourhoods | `Ray.powerBijection` | Supported subsets correspond equivariantly to records in a region enlarged by one level. |
| Match finite observations | `graph_agreement` | For each depth a pair of overlapping triples yields equal finite incidence types. |
| Realize both frames in ZF | `Force.realizeFrames` | In one pure model, a set and its internal power set realize exactly the two families of supported relations. |
| Discharge the transfer | `pure_transfer`, `finite_of_copy` | The construction gives a ZF model with the required finite game strategy at every depth. |
| Obtain a single model | `model_of_finite` | An ultraproduct supplies an indefinitely extendible strategy. A hull closed under its replies and pure witnesses supplies the point bijection. |
| Interpret the seven axioms | `Comparison.models` | The resulting external relation has all seven required properties. |
| Pass to syntax | `FOL.Derives.sound`, `con_of_model` | A derivation of falsity would contradict the constructed model. |

Read [GRAPH.md](GRAPH.md) for the finite support argument, [SYMMETRIC.md](SYMMETRIC.md) for the pure realization, and [BRIDGE.md](BRIDGE.md) for the final comparison and the seven axioms. [SYNTAX-AUDIT.md](SYNTAX-AUDIT.md) discusses the correspondence to the stated language.

## Dependencies and scope

The proof shares coloured graphs, back-and-forth, neighbourhood coding, finite supports, equivariant maps and permutation arguments on fibres with the motivating work. All required lemmas are proved in this project. The only other Lean imports are `Init` and `Std`. It uses neither the Boffa–Tupailo nor the TTT consistency theorem. It does not construct a Boffa automorphism of the set universe or a model of tangled type theory. It obtains $F$ by matching points and graph tests in two domains.

This is a theorem in Lean's classical foundations with universes. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. No consistency assumption or pre-existing model of ZF is supplied. There is no claim here that ZF proves its own consistency. The subsequent interpretation of NF is outside this formalization. The source establishes the derivation and its dependencies. Historical priority requires separate assessment.

## Reproduce

Use the pinned full Lean 4.36.0 toolchain. Run these commands from the directory containing this README.

```bash
lake build
lake env lean -t 0 checks/End.lean
lake env lean -t 0 checks/SyntaxReview.lean
```

For the complete recorded checks on Linux with Bash, Python 3 and the verifier executables bundled with the full toolchain, run

```bash
sha256sum -c SHA256SUMS
bash checks/verify.sh
python3 checks/source_audit.py
```

The Bash script copies only source and configuration files to a temporary directory, rebuilds, checks the statements, replays each project module, then exports the public theorems with dependencies. The export is checked by the ordinary and paranoid Lean kernels, Lean4Lean and Nanoda. Both Lean kernel executables print the same success string. The Nanoda configuration permits exactly the three axioms above. If only Lean and its standard kernel checker are installed, `bash checks/verify.sh core` stops after module replay.

The Python check validates the project import graph and recompiles all project modules in dependency order with `lean -t 0` in a separate search path. Its text scan is supplementary. The logs are [verification.txt](checks/verification.txt) and [source-audit.txt](checks/source-audit.txt). The checker counts differ because they group declarations differently.
