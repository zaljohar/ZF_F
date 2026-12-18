#!/usr/bin/env bash
# Run one phase or the complete encoding audit on Linux.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
old="$root/../ZC-Sandbox"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_HOME PYTHONOPTIMIZE COMPARATOR_BWRAP
export LEAN_NUM_THREADS=2 JOBS="${JOBS:-2}"
ulimit -Ss 65536
ulimit -c 0
mkdir -p "${AUDIT_OUT:-.evidence}"
out=$(realpath -e "${AUDIT_OUT:-.evidence}")
export AUDIT_EXPORT="$out/selected.ndjson"
phase=${1:-all}
if [[ "$phase" == all ]]; then
  for step in inputs build inspect replay controls compare; do bash verify.sh "$step"; done
  exit 0
fi
case "$phase" in
  inputs)
    sha256sum --quiet -c INPUTS.sha256
    (cd "$old" && sha256sum --quiet -c INPUTS.sha256)
    cmp lean-toolchain "$old/lean-toolchain"
    prefix=$(lean --print-prefix)
    (cd "$prefix/bin" && sha256sum -c "$old/checks/tools.sha256")
    (cd "$prefix" && sha256sum -c "$old/checks/lake.sha256")
    lean --version
    lake --version
    python3 inventory.py | tee "$out/clauses.txt"
    cmp clauses.txt "$out/clauses.txt"
    cp INPUTS.sha256 checks/exports.sha256 "$out/"
    ;;
  build)
    python3 rebuild.py 2>&1 | tee "$out/build.log"
    (cd "$out" && sha256sum -c "$root/checks/exports.sha256")
    ;;
  inspect)
    python3 inspect_export.py "$AUDIT_EXPORT" | tee "$out/inspection.log"
    ;;
  replay)
    python3 "$old/checks/Replay.py" "$AUDIT_EXPORT" "$out/replay" | tee "$out/replay.log"
    ;;
  controls)
    python3 "$old/checks/Replay.py" "$AUDIT_EXPORT" "$out/main-control" --break-proof | tee "$out/main-control.log"
    python3 BreakComparison.py "$AUDIT_EXPORT" "$out/comparison-control" --break-proof | tee "$out/comparison-control.log"
    python3 checks/controls.py "$out"
    ;;
  compare)
    (cd "$out" && sha256sum -c "$root/checks/exports.sha256")
    bash "$old/checks/sandbox.sh" | tee "$out/sandbox.log"
    tmp=$(mktemp -d)
    trap 'rm -rf -- "$tmp"' EXIT
    bash checks/stage.sh "$tmp"
    (
      cd "$tmp"
      test ! -e .lake
      lake comparator --config "$root/checks/comparator.json" \
        --challenge-from-export "$out/statements.ndjson" --paranoid
    ) 2>&1 | tee "$out/comparator.log"
    if grep -Eqi 'Sandbox disabled|not trustworthy|kernel rejected|^bwrap:|^error:' "$out/comparator.log"; then exit 1; fi
    grep -Fxq 'Building Endpoint' "$out/comparator.log"
    grep -Fq 'from Endpoint' "$out/comparator.log"
    for kernel in 'Lean default' 'Lean paranoid' lean4lean nanoda con-leche con-ron; do
      grep -Fxq "$kernel kernel accepts the solution" "$out/comparator.log"
    done
    grep -Fxq 'Your solution is okay!' "$out/comparator.log"
    sha256sum --quiet -c INPUTS.sha256
    (cd "$out" && sha256sum -c "$root/checks/exports.sha256")
    echo 'PASS sandboxed source comparison of four statements and six kernel replays.'
    ;;
  *) echo "Unknown phase: $phase" >&2; exit 2 ;;
esac
