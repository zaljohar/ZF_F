#!/usr/bin/env bash
# Run once per checked-out revision. Each build has an isolated Lean search path.
set -euo pipefail
if [[ $# != 3 || ! "$1" =~ ^(main|reduction|zc)$ ]]; then
  echo 'Usage: export.sh {main|reduction|zc} SOURCE_ROOT OUTPUT_DIR' >&2
  exit 2
fi
key=$1
tools=$(cd "$(dirname "$0")" && pwd)
source_root=$(cd "$2" && pwd)
mkdir -p "$3"
out=$(cd "$3" && pwd)
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT PYTHONOPTIMIZE
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 PYTHONDONTWRITEBYTECODE=1
ulimit -Ss 131072
ulimit -c 0
cd "$source_root"
lean --version | tee "$out/toolchain.log"
grep -Fq '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' "$out/toolchain.log"

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
python3 "$tools/build_modules.py" "$key" "$source_root" "$work" "$out" | tee "$out/build.log"
export ZFF_GRAPH_MODULES="$out/modules.txt" ZFF_GRAPH_ROWS="$out/rows.ndjson"
lean -j1 -t 0 "$tools/Extract.lean"
lean -j1 -t 0 --run "$tools/ExportAll.lean" "$ZFF_GRAPH_MODULES" "$out/roots.ndjson" > "$out/safe.ndjson"
python3 "$tools/verify_export.py" --environment "$key" "$out/safe.ndjson" "$out/rows.ndjson" \
  | tee "$out/verification.json"
(cd "$out" && sha256sum rows.ndjson roots.ndjson safe.ndjson | tee graph.sha256)
