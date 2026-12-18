#!/usr/bin/env bash
# Rebuild from the sources in a clean temporary directory. No project
# binaries are copied. No external dependencies are downloaded by Lake.
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:-full}"
if [[ "$mode" != full && "$mode" != core ]]; then
  echo "Usage: bash checks/verify.sh [full|core]" >&2
  exit 2
fi
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/project/ZFF" "$scratch/project/checks"
cp lean-toolchain lakefile.toml lake-manifest.json ZFF.lean "$scratch/project/"
cp ZFF/*.lean "$scratch/project/ZFF/"
cp checks/{End.lean,SyntaxReview.lean,nanoda.json} "$scratch/project/checks/"
cd "$scratch/project"
export LEAN_PATH=''
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
echo 'Building from Lean sources'
lake build
echo 'Checking the model and consistency statements'
lake env lean -t 0 checks/End.lean | tee ../end.txt
grep -Fxq "'ZFF.con_ZF_F' depends on axioms: [propext, Classical.choice, Quot.sound]" ../end.txt
grep -Fxq "'ZFF.model_ZF_F' depends on axioms: [propext, Classical.choice, Quot.sound]" ../end.txt
echo 'Checking interpretations and rules'
lake env lean -t 0 checks/SyntaxReview.lean
# ZFF imports every project module, as checked by source_audit.py.
# Replay the complete import closure once, avoiding parallel per-module
# replay and teardown. Keep failures fatal, including native crashes.
echo 'Replaying ZFF and all imports in a fresh Lean kernel'
(
  if [[ "$(uname -s)" == Linux ]]; then
    stack_kib="$(ulimit -Ss)"
    hard_kib="$(ulimit -Hs)"
    if [[ "$stack_kib" != unlimited && "$stack_kib" -lt 65536 ]] &&
       [[ "$hard_kib" == unlimited || "$hard_kib" -ge 65536 ]]; then
      ulimit -Ss 65536
    fi
  fi
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v ZFF
)
echo 'Module replay succeeded'
if [[ "$mode" == core ]]; then
  exit 0
fi
echo 'Exporting the public theorems and their dependencies'
lake env leanexport ZFF -- ZFF.model_ZF_F ZFF.con_ZF_F ZFF.no_derivation_of_false \
  ZFF.model_and_boundary ZFF.diagonal_separation_underivable > ../proof.ndjson
echo 'Replaying the export in the default kernel'
lake env leanchecker --from-export ../proof.ndjson
echo 'Replaying the export in the paranoid kernel'
lake env leanchecker-paranoid --from-export ../proof.ndjson
echo 'Checking the export with Lean4Lean'
lake env lean4lean --import -v ../proof.ndjson > ../lean4lean.log 2>&1 || {
  tail -n 40 ../lean4lean.log >&2
  exit 1
}
grep -Fx 'adding thmDecl ZFF.con_ZF_F' ../lean4lean.log
grep -Fx 'adding thmDecl ZFF.model_ZF_F' ../lean4lean.log
tail -n 1 ../lean4lean.log
echo 'Checking the export with Nanoda under the three-axiom allowlist'
lake env nanoda_bin checks/nanoda.json < ../proof.ndjson
echo 'All verification commands succeeded'
