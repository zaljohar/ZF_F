#!/usr/bin/env bash
# Check that tempting invalid inferences are actually rejected by Lean.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/.lake/build/lib/lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
reject() {
  local label="$1" goal="$2" term="$3"
  cat >"$tmp/Invalid.lean" <<END
import ZCNF
open ZF ZF.Code ZF.Code.Finite
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
example : $goal := $term
END
  if lean -t 0 -j1 "$tmp/Invalid.lean" > "$tmp/out" 2>&1; then
    echo "Unexpected acceptance of $label"
    exit 1
  fi
  if ! grep -qi 'type mismatch' "$tmp/out"; then cat "$tmp/out"; exit 1; fi
  echo "Rejected by type mismatch  $label"
}
target='Proves PureZC NFConsistency'
reject 'external consistency as a ZC proof' "$target" 'ZCNF.graphDB'
reject 'external family as a single proof' "$target" 'ZCNF.zc_each_bound'
reject 'one fixed depth as all depths' "$target" 'ZCNF.zc_each_bound 5'
reject 'omega-standard validity as unrestricted provability' "$target" 'ZCNF.zc_omega_models'
reject 'dropping the model premise' "$target" 'zc_soundness'
reject 'dropping the typed link premise' "$target" 'zc_links_to_consistency'
reject 'using an equivalence as its left side' "$target" 'ZCNF.zc_successor_iff'
reject 'inferring the simultaneous shift from a graph comparison' 'Proves PureZC LinkExistence' 'Arena.pure_horizon'
reject 'confusing a frame strategy lemma with realization' 'Proves PureZC Realization' 'Play.zc_strategyBasis'
reject 'reversing the direction of internal soundness' 'Proves PureZC (.imp NFConsistency BoundedModel)' 'zc_soundness'
