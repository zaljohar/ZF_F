#!/usr/bin/env bash
set -euo pipefail
[[ "$#" == 0 ]]
export CI=true LEAN_NUM_THREADS=1
unset COMPARATOR_BWRAP LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
ulimit -Ss 65536
ulimit -c 0
out="$PWD/logs/extended"
mkdir -p "$out"
bash checks/sandbox.sh 2>&1 | tee "$out/preflight.log"
sha256sum --quiet -c checks/extended/sources.sha256
sha256sum --quiet -c checks/extended/generated.sha256
check_comparison() {
  local file=$1 kernel
  if grep -Eqi 'Sandbox disabled|not trustworthy|kernel rejected|^bwrap:|^error:' "$file"; then exit 1; fi
  for kernel in 'Lean default' 'Lean paranoid' lean4lean nanoda con-leche con-ron; do
    grep -Fxq "$kernel kernel accepts the solution" "$file"
  done
  grep -Fxq 'Your solution is okay!' "$file"
}
bash checks/comparator/verify.sh "$out/comparator" comparator-proof.ndjson 2>&1 | tee "$out/compare.log"
# The outer transcript includes the required NanoDa error for the negative control.
# Check the six positive replays in the separate log recorded by Comparator.
if grep -Eqi 'Sandbox disabled|not trustworthy' "$out/compare.log"; then exit 1; fi
grep -Fq 'PASS NanoDa rejected Classical.choice when removed from the permitted axioms.' "$out/compare.log"
check_comparison "$out/comparator/combined.log"
echo "PASS sandboxed comparison of the pinned solution export."
fresh=$(mktemp -d)
trap 'rm -rf -- "$fresh"' EXIT
cp -r ./*.lean ZF NF ZFF SmallNF lean-toolchain lakefile.toml lake-manifest.json "$fresh/"
cp checks/comparator/comparator.json "$fresh/"
(
  cd "$fresh"
  [[ ! -e .lake ]]
  lake comparator --config comparator.json --challenge-from-export "$out/comparator/statements.ndjson" --paranoid
) 2>&1 | tee "$out/source.log"
check_comparison "$out/source.log"
grep -Fxq 'Building ZCNF' "$out/source.log"
grep -Fq 'from ZCNF' "$out/source.log"
echo "PASS sandboxed build, export and six kernel replays of ZCNF against nine pinned statements."
