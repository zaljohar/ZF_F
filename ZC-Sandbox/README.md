# Sandboxed verification of the ZC proof

The [theorem](ZF/Conclusion.lean) is `ZCNF.zc_con_nf : ZF.Proves ZF.PureZC ZF.Code.NFConsistency`.

This directory contains the source files and verification workflow. The presence of these files is no evidence of a successful run. Check the job conclusion for the specific commit. The job records the revision, run URL, hashes, logs, and success or failure in a downloadable artifact.

## Run

Use an x86-64 Linux host with the official Lean 4.36.0 release, stock Bubblewrap at /usr/bin/bwrap with user namespaces available, Git, Python 3, Bash and GNU coreutils. The single command is `bash verify.sh`. A new .audit directory retains evidence for the run. GitHub Actions runs the same command on push from the ZC-Sandbox directory using the workflow in the repository root. The workflow needs read access only and does not change host security policies.

## Acceptance criteria

1. Verify every project module and existing audit input against the archived hashes. Rebuild from a fresh directory. Reproduce the two proof exports, the challenge and control, and seven expanded formulas.
2. Require stock Bubblewrap isolation. Use Lake Comparator to compare the nine pinned ZC statements with the regenerated 80-name export, including the extra Lean primitive declarations. Demand six successful kernel checks. Check the altered conclusion, admitted proof and reduced axiom controls.
3. Start a second comparison with the pinned challenge alone. In a fresh project, Lake builds and exports the solution inside its sandbox and must report six successful kernel checks again.
4. Require all 241 modules to compile at trust level zero and replay the imported environment. Repeat the dependency, semantic, whole-project and adversarial checks, including rejection of the same proof corruption by the six checkers. No unsandboxed fallback can satisfy the top-level driver.

The challenge was specified retrospectively. The nine intentionally admitted goals in checks/comparator/Challenge.lean.in are compiled separately. The proof never imports this file. The seven direct-route checks are in [Seven.lean](checks/extended/Seven.lean). The ZFC proof's rank and cardinal estimates are outside this ZC construction.

## Provenance

The input ZC-Audited.zip had SHA-256 `ec7fe150dce2d44c445bb27fdca63cf808caa2c363a197ac6838587ce419cb43`. ARCHIVE.sha256 is the original manifest. This source distribution omits the large generated exports, formulas, and prior logs. The new run regenerates the required files and checks their digests. INPUTS.sha256 covers the files shipped here. The historical scripts retained under checks/ refer in places to the original archive. Use the root verify.sh for this source distribution.
