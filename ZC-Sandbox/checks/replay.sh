#!/usr/bin/env bash
# Replay the common export. Every invoked checker must return success.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -Ss 65536
export LEAN_NUM_THREADS=2
proof="${1:?supply an export path}"
out="${2:?supply a directory for the logs}"
mkdir -p "$out"
case "${3:-base}" in
  base)
    leanchecker --from-export "$proof" > "$out/kernel.log" 2>&1
    echo "Lean replay passed"
    leanchecker-paranoid --from-export "$proof" > "$out/paranoid.log" 2>&1
    echo "Paranoid replay passed"
    nanoda_bin checks/nanoda.json < "$proof" > "$out/nanoda.log" 2>&1
    echo "Nanoda replay passed"
    ;;
  lean4lean)
    lean4lean --import -v "$proof" > "$out/verbose.log" 2>&1
    while read -r n; do grep -Fx "adding thmDecl $n" "$out/verbose.log"; done < checks/endpoints.txt > "$out/lean4lean.log"
    tail -n 1 "$out/verbose.log" >> "$out/lean4lean.log"
    rm "$out/verbose.log"
    echo "Lean4Lean replay passed"
    ;;
  con-leche|con-ron)
    "$3" --verified --jobs=2 "$proof" > "$out/$3.log" 2>&1
    echo "$3 verified mode passed"
    ;;
  *) exit 2 ;;
esac
