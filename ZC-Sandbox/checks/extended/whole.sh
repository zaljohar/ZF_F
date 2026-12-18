#!/usr/bin/env bash
# Run from this project after "lake build ZCNF".
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
out=logs/extended
mkdir -p -- "$out"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
if [[ ! -f "$LEAN_PATH/ZCNF.olean" ]]; then
  echo 'Build the project with lake build ZCNF first.' >&2
  exit 1
fi
work=$(mktemp -d "$out/whole-work.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
# Keep temporary sources outside the inventory of project modules.
dir="$work/.input"
mkdir "$dir"
compileAuditModule() {
  local mod=$1
  lean -t 0 -j1 -R "$dir" -o "$dir/$mod.olean" "$dir/$mod.lean"
}
runWholeAudit() {
  lean -t 0 -j1 --run checks/extended/Whole.lean "$dir"
}
cp checks/extended/Seven.lean "$dir/Seven.lean"
cp checks/Semantic.lean "$dir/Semantic.lean"
{
  lean --version
  compileAuditModule Semantic
  compileAuditModule Seven
} > "$out/whole-build.log" 2>&1
if ! runWholeAudit > "$out/whole.log" 2>&1; then
  tail -n 35 "$out/whole.log" >&2
  exit 1
fi
tail -n 20 "$out/whole.log"
# Only a disposable copy is changed. A test passes only on the expected rejection.
printf '\naxiom hostileControl : False\n' >> "$dir/Semantic.lean"
compileAuditModule Semantic > "$out/whole-hostile-build.log" 2>&1
rc=0
runWholeAudit > "$out/whole-hostile.log" 2>&1 || rc=$?
if [[ $rc != 1 ]] || ! grep -Fq 'Local axiom hostileControl in Semantic' "$out/whole-hostile.log"; then
  tail -n 20 "$out/whole-hostile.log" >&2
  exit 1
fi
echo 'PASS rejected unused local axiom in Semantic (exit 1).' | tee -a "$out/whole-hostile.log"

# Also challenge the project itself with a private, unused axiom.
cp checks/Semantic.lean "$dir/Semantic.lean"
cp ZCNF.lean "$dir/ZCNF.lean"
printf '\nprivate axiom hostileProject : False\n' >> "$dir/ZCNF.lean"
{
  compileAuditModule ZCNF
  LEAN_PATH="$dir:$LEAN_PATH" compileAuditModule Semantic
} > "$out/whole-project-hostile-build.log" 2>&1
rc=0
runWholeAudit > "$out/whole-project-hostile.log" 2>&1 || rc=$?
if [[ $rc != 1 ]] || ! grep -Eq 'Local axiom _private\.ZCNF\.[0-9]+\.hostileProject in ZCNF$' "$out/whole-project-hostile.log"; then
  tail -n 20 "$out/whole-project-hostile.log" >&2
  exit 1
fi
echo 'PASS rejected unused private axiom in ZCNF (exit 1).' | tee -a "$out/whole-project-hostile.log"
