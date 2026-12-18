# Does the Lean theorem express ZC ⊢ Con(NF)?

[Read the mathematical audit](ZC-NF-Encoding-Audit.pdf) or see its [LaTeX source](ZC-NF-Encoding-Audit.tex).

The [original theorem](../ZC-Sandbox/ZF/Conclusion.lean) uses Zermelo set theory with Choice, full Separation and Foundation. The audit proves an object-theory equivalence between the original consistency sentence and the absence of an internally enumerated NF refutation. The internal enumeration uses the model’s own natural numbers. The numerical Gödel recoding and the transfer to the version without Foundation are mathematical arguments in the report.

## Files

| Module | Contribution |
| --- | --- |
| [LogicalTests](LogicalTests.lean) | Twelve tests of quantification, substitution, equality and comprehension |
| [NamedTranslation](NamedTranslation.lean) | Every derivation in a named-variable presentation translates to the indexed NF calculus |
| [FiniteWitness](FiniteWitness.lean) | A Boolean verifier accepts a finite proof tree exactly for derivable external sequents |
| [Ranked](Ranked.lean) | Internally finite sets of justified facts with strictly decreasing premise levels |
| [Numbered](Numbered.lean) | Explicit finite enumerations and the object-theory biconditional `zc_numbered_iff` |
| [Endpoint](Endpoint.lean) | Derives exclusion of numbered refutations and the all-codings version from the original results |

Only Endpoint imports the original conclusion. The [clause inventory](clauses.txt) covers all 55 rules. The new proofs share the rule definitions with the original calculus. The separate comparison uses neither the original consistency theorem nor the original trace equivalence.

## Verification

The [encoding audit workflow](../.github/workflows/zc-encoding-audit.yml) runs on pushes to `zc-sandbox-audit`. The [original sandbox workflow](../.github/workflows/zc-sandbox.yml) continues to run separately. The 241 base modules are taken from the sibling [ZC-Sandbox](../ZC-Sandbox) folder and checked against the manifest at [ce3301d](https://github.com/zaljohar/ZF_F/tree/ce3301d7992d606ddf0389af6476f952ca84742f/ZC-Sandbox). No second copy of those modules is needed.

The encoding workflow verifies the pinned Linux toolchain, checks the clause inventory and three deliberately changed rules, and compiles all 247 modules at Lean trust level zero in a fresh temporary directory. It checks the pinned proof export, theorem types, dependencies and allowed axioms. Six checker configurations replay the correct proof. Each must also reject two separate mutations, one in `ZCNF.zc_con_nf` and one in `ZF.Code.Finite.Numbered.zc_numbered_iff`. For nanoDa the expected rejection is the failed definitional equality assertion.

Lake Comparator then rebuilds Endpoint from source in a fresh Bubblewrap sandbox and checks the four [requested statements](checks/comparator.json) in paranoid mode. The [statement template](checks/AuditChallenge.lean.in) deliberately omits their proofs. It is compiled separately after exporting the solution. The template and its compiled files are excluded from the sandboxed solution project.

For local reproduction use Linux with the complete Lean 4.36.0 distribution on PATH, Python 3.10 or later, and a working stock Bubblewrap installation with user namespaces. Run from this directory.

```bash
bash verify.sh
```

The individual phases are `inputs`, `build`, `inspect`, `replay`, `controls` and `compare`. For instance, `bash verify.sh build` regenerates the exports. Local evidence goes to `.evidence/` by default. The workflow retains the rebuilt proof, challenge, logs and checksums in its run artifact for 30 days. The original report describes the earlier local review and identifies its base commit.
