# ZF_F proof explorer

[Direct proof](https://zaljohar.github.io/ZF_F/#overview) · [Graph reduction](https://zaljohar.github.io/ZF_F/#basis/overview) · [ZC ⊢ Con(NF)](https://zaljohar.github.io/ZF_F/#zc/overview) · [Encoding audit](https://zaljohar.github.io/ZF_F/#encoding/overview) · [Offline ZIP](https://github.com/zaljohar/ZF_F/archive/refs/heads/gh-pages.zip)

The explorer follows the [TTT](https://github.com/zaljohar/TTT/tree/main/tools/proofgraph) and [Hanson](https://github.com/zaljohar/HANSON-PROOF/tree/main/tools/proofgraph) graphs. Choose among eleven theorems. Each view opens in the Lean environment where that theorem was proved. The same name can have different definitions on different branches. Search, outgoing references and reverse lookup stay within the selected environment.

## Reading a proof

* Select a node for its Lean type, source, premises and axioms. Double-click for its immediate dependencies. Press **/** to search.
* An arrow runs from a declaration to a dependency. A number gives the length of a shortest chain. Select it to see every reference along that chain. Overviews retain selected milestones and omit arrows implied by other displayed paths. The titles and explanations are editorial.
* **Dependencies** shows direct references in types, proofs or values, and structural rules. **Used by** reverses these references. The graph can contain cycles, for example between inductive types and constructors. A dependency path alone cannot establish mathematical necessity.
* **Foundations** shows shortest paths to Lean axioms. For example, [the ZC foundation graph](https://zaljohar.github.io/ZF_F/#zc/foundation) follows references in Lean. The object theory ZC is encoded inside Lean. The [relative consistency theorem](https://zaljohar.github.io/ZF_F/#named/overview) displays its hypothesis separately.
* Use the download button to save any view as SVG. To work offline, extract the ZIP and open `ZF_F-Proof-Explorer.html`. The Graphviz renderer and proof data are embedded. Following a source link requires internet access.

## Published data

The [snapshot](https://github.com/zaljohar/ZF_F/tree/gh-pages) records the source commits used for each graph. The [machine-readable audit](https://zaljohar.github.io/ZF_F/audit.json) gives the exact roots, checksums and counts. The first column below links to the matching revision. The final column counts distinct ordered pairs, including library dependencies.

| Proof revision | Modules | Project declarations | Project theorems | All declarations | Pairs |
|---|---:|---:|---:|---:|---:|
| [main](https://github.com/zaljohar/ZF_F/tree/cc7a3d4ec5fd688cb4ca1902a67ca55a9124c5aa) | 59 | 2,563 | 1,250 | 4,582 | 60,763 |
| [reduction](https://github.com/zaljohar/ZF_F/tree/1bb55cd095f0ae067c61a2d7a28cc37a1b8486fe) | 40 | 1,738 | 911 | 3,762 | 50,828 |
| [zc-sandbox-audit](https://github.com/zaljohar/ZF_F/tree/71ae61e452b9f88fe1953587085421f0882db81d) | 247 | 6,172 | 3,362 | 17,502 | 282,293 |

The release includes [main](https://zaljohar.github.io/ZF_F/main.ndjson.gz), [reduction](https://zaljohar.github.io/ZF_F/reduction.ndjson.gz) and [ZC](https://zaljohar.github.io/ZF_F/zc.ndjson.gz) declaration records. Each file contains one JSON record per line after decompression. The checksum in the audit applies to the decompressed data. Each overview and foundation diagram is also available as DOT and SVG.

## Rebuilding and checking

The [read-only workflow](../../.github/workflows/proof-graph.yml) checks out all three branches, records the selected revisions and builds a candidate. It runs on relevant changes to main. After changes confined to the other branches, [run it manually from main](https://github.com/zaljohar/ZF_F/actions/workflows/proof-graph.yml).

1. `build_modules.py` verifies the Lean sources against their manifests and checks each inventory against a pinned digest. Each checkout builds at trust level zero in its own temporary directory with Lean 4.36.0. The ZC environment combines ZC-Sandbox and ZC-NF-Encoding-Audit.
2. `Extract.lean` starts with safe, nonpartial project declarations, including private and generated constants. It follows type, proof, value and structural references. `ExportAll.lean` exports the kernel terms separately.
3. `verify_export.py` reconstructs the edges from that export. It compares the roots, kinds, references, closure and project axiom sets. The audit records differences between cached Lean axiom summaries and traversal of full terms under `cachedAxiomDifferences`. The graph uses the traversal results, cross-checked against the export. The workflow replays the export through the default and paranoid kernels. These checks address the formal dependencies. Assessing the mathematical encoding is a separate task.
4. `generate.py` validates the milestones in `main.json`, `reduction.json` and `zc.json` and constructs the source links. `smoke.py` exercises all eleven routes in Chrome, including the live snapshot and offline HTML.

To regenerate the site from a run, extract **ZF_F-graph-evidence** under `evidence/` in the matching workflow checkout. Use Python 3.10 or newer and Graphviz. The browser test also requires Python Playwright and Chrome or Chromium.

```sh
python3 tools/proofgraph/generate.py --data evidence --out site
python3 tools/proofgraph/smoke.py site/ZF_F-Proof-Explorer.html
```

The **ZF_F-proof-explorer** artifact contains the candidate. Publication is a separate step. To publish a reviewed build, replace the generated files at the root of the `gh-pages` branch with that artifact, including `.nojekyll`. Keep the three proof checkouts separate from the generated files.
