# A graph reduction to the extensional finite basis for NF

This is a **standalone research project** for Lean 4.36.0. Keep it separate from the original ZF_F repository. Both projects use the namespace ZFF with different source files.

[Read the metatheoretic analysis](Metatheory-of-ZF-F-and-NF.md) for the interpretation of the bounds, a comparison with TTT and the additional proposal involving Zermelo set theory with Choice. The main statements are in [SmallNF.lean](SmallNF.lean).

## Dependency graphs

**[Open the interactive proof explorer](https://zaljohar.github.io/ZF_F/#basis/overview)** · [Offline ZIP](https://github.com/zaljohar/ZF_F/archive/refs/heads/gh-pages.zip) · [Data and verification](https://github.com/zaljohar/ZF_F/tree/main/tools/proofgraph)

| Proof | Explore the Lean declarations |
|---|---|
| Graph reduction | [Countable basis](https://zaljohar.github.io/ZF_F/#basis/overview) · [Ultraproduct size](https://zaljohar.github.io/ZF_F/#size/overview) |
| Direct proof | [Consistency](https://zaljohar.github.io/ZF_F/#overview) · [Separation boundary](https://zaljohar.github.io/ZF_F/#boundary/overview) · [Realization of frames](https://zaljohar.github.io/ZF_F/#frames/overview) |
| ZC proof | [ZC ⊢ Con(NF)](https://zaljohar.github.io/ZF_F/#zc/overview) · [Internal games](https://zaljohar.github.io/ZF_F/#games/overview) · [Internal model](https://zaljohar.github.io/ZF_F/#model/overview) |
| Encoding audit | [Numbered syntax](https://zaljohar.github.io/ZF_F/#encoding/overview) · [Admissible codings](https://zaljohar.github.io/ZF_F/#codings/overview) · [Relative consistency](https://zaljohar.github.io/ZF_F/#named/overview) |

Select a node to see its Lean source. Click a numbered arrow to expand the intervening declarations. **Dependencies** shows direct references, **Used by** shows the reverse direction, and **Foundations** traces the selected proof to Lean axioms. Each graph uses its own source revision.

[![Countable extensional basis for NF — dependency graph](https://raw.githubusercontent.com/zaljohar/ZF_F/gh-pages/basis.svg)](https://zaljohar.github.io/ZF_F/#basis/overview)

## Results

| Lean declaration | Conclusion |
|---|---|
| `ZFF.Small.factorSize` | The full tagged domain at each game depth has the size of the palette. |
| `ZFF.Small.ultraproductSize` | Its ultraproduct has the size of the power set of the palette. |
| `ZFF.Small.countableBasis` | An extensional model satisfying all five principles admits an injection into the naturals. |
| `ZFF.gameWindow` | A finite horizon depending only on game depth suffices for the adjacent-triple comparison. |
| `ZFF.nat_subset_model_ZF_F` | The whole original model can be recoded on a subset of the naturals. |
| `ZFF.Force.HS_quotient_no_small_bound` | The full name quotient cannot inject into any one small type. |

The first three are the results of the standalone graph reduction. The fourth is an additional combinatorial lemma. The final two concern the full ZF_F proof only. For the precise formulas of the five principles, see [SmallNF/Basic.lean](SmallNF/Basic.lean). The implication to the stratified comprehension scheme uses the separate mathematical theorem in [Al-Johar, arXiv 2009.03185v4](https://arxiv.org/pdf/2009.03185v4). This archive does not formalize a first-order derivation of NF consistency inside ZC or ZFC.

## Checks

Use the full Linux Lean 4.36.0 distribution, with its bin directory on PATH. Run from the directory containing this README.

```bash
bash checks/verify.sh
python3 checks/trust-zero.py
bash audit/check.sh
bash audit/check.sh reference reduced-graph
```

The first command builds an isolated source copy, checks the statements and axiom lists, performs fresh kernel replay, exports the results, and checks the export with the default kernel, paranoid kernel, Lean4Lean and Nanoda. The second command compiles all 40 graph-reduction modules at trust level zero in a new directory and checks the finite-window result. The final two commands verify the original-model audits using separate source copies, first with the uploaded graph and then with the new finite-neighbour graph. The scripts fail on errors. Verification logs are included in [logs](logs).

To reproduce the original full verification with the new graph in a disposable directory, use

```bash
scratch="$(mktemp -d)"
cp -r reference "$scratch/project"
cp ZFF/UniversalGraph.lean "$scratch/project/ZFF/"
bash "$scratch/project/checks/verify.sh" full
```

An optional GitHub workflow is included for running the four commands in a separate repository. The supplied logs were produced locally. No run on GitHub is implied.

## Source layout

- The main Lake project imports only the modules under `SmallNF/`, the reduced `ZFF/` directory and the Lean distribution. It retains the original graph and game machinery with a new homogeneous graph and deletes the full-model realization.
- `reference/` contains unchanged Lean sources, Lake inputs and the files required by the original verification script from the supplied ZF_F snapshot. It is outside the main import graph. The original upload's SHA-256 was `4381375b74667c9c7e88d3fb94ba87a281d3f8f20ec8f83aad5c62d8a9351430`.
- `audit/NameAudit.lean` and `audit/CountableAudit.lean` are compiled against that reference by the audit script. `audit/FiniteWindow.lean` uses the reduced project.
- The TTT archive was consulted for comparison only. No part of that proof or of a Boffa proof is imported.
- `SHA256SUMS` covers the delivered files except the checksum list itself.
