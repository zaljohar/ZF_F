#!/usr/bin/env bash
# Full independent rebuild of the audit in a new directory. Run from a clean unpacking.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
if (( $# > 1 )) || [[ -n "${1:-}" && "$1" != --trusted-local ]]; then
  echo "Usage: bash checks/extended/verify.sh [--trusted-local]" >&2
  exit 2
fi
if [[ -n "${CI:-}" && $# -ne 0 ]]; then echo 'CI requires the sandbox.' >&2; exit 2; fi
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
export LEAN_NUM_THREADS=2
ulimit -Ss 65536
ulimit -c 0
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c checks/extended/sources.sha256
sha256sum --quiet -c checks/extended/generated.sha256
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
(cd "$prefix/bin" && sha256sum -c "$root/checks/tools.sha256")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/project"
cp -r ./*.lean ZF NF ZFF SmallNF lean-toolchain lakefile.toml lake-manifest.json checks "$tmp/project/"
cd "$tmp/project"
mkdir -p logs/extended
lean --version
lake build ZCNF
python3 checks/trust-zero.py
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v ZCNF
mapfile -t names < checks/endpoints.txt
lake env leanexport ZCNF -- "${names[@]}" >final-proof.ndjson
cmp "$root/final-proof.ndjson" final-proof.ndjson
sha256sum --quiet -c checks/extended/sources.sha256
bash checks/comparator/export.sh comparator-proof.ndjson
cmp "$root/comparator-proof.ndjson" comparator-proof.ndjson
cmp -n "$(wc -c <final-proof.ndjson)" final-proof.ndjson comparator-proof.ndjson
lake env lean -t 0 -j1 --run checks/extended/Inspect.lean formulas
sha256sum -c checks/extended/generated.sha256
python3 checks/extended/export.py comparator-proof.ndjson | tee logs/extended/types.log
test "$(grep -c '^Exact exported type' logs/extended/types.log)" -eq 8
bash checks/extended/dependencies.sh
grep -q 'PASS 87 distinct required theorem closures' logs/extended/dependencies.log
lake env lean -t 0 -j1 checks/extended/Seven.lean
bash checks/extended/whole.sh
bash checks/negative.sh | tee logs/extended/invalid.log
cmp "$root/logs/invalid.log" logs/extended/invalid.log
bash checks/extended/controls.sh comparator-proof.ndjson logs/extended/negative
bash checks/comparator/verify.sh logs/extended/comparator comparator-proof.ndjson "$@"
if [[ ${1:-} == --trusted-local ]]; then
  echo 'PASS in trusted-local mode only. The sandbox was disabled.'
else
  echo 'PASS including sandboxed Lake Comparator.'
fi
