#!/usr/bin/env bash
# Run these two additional results against the user's own unmodified project.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
source_dir="${1:-$here/../reference}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cp -r "$source_dir/ZFF" "$source_dir/ZFF.lean" "$source_dir/lean-toolchain" "$source_dir/lakefile.toml" "$source_dir/lake-manifest.json" "$work/"
cp "$here"/{NameAudit,CountableAudit}.lean "$work/"
if [[ "${2:-}" == reduced-graph ]]; then
  cp "$here/../ZFF/UniversalGraph.lean" "$work/ZFF/"
  echo "Using the finite-neighbour version of UniversalGraph"
else
  echo "Using original ZF_F graph"
fi
cd "$work"
export LEAN_PATH=''
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
lake build ZFF
for name in NameAudit CountableAudit; do
  lake env lean -t 0 -o ".lake/build/lib/lean/$name.olean" "$name.lean"
done
cat > AuditBoth.lean <<'LEAN'
import CountableAudit
import NameAudit
#check ZFF.Force.HS_quotient_no_small_bound
#check ZFF.nat_subset_model_ZF_F
#check ZFF.small_model_ZF_F
#check ZFF.con_ZF_F
LEAN
lake env lean -t 0 -o .lake/build/lib/lean/AuditBoth.olean AuditBoth.lean
lake env leanexport AuditBoth -- ZFF.Force.HS_quotient_no_small_bound ZFF.nat_subset_model_ZF_F ZFF.small_model_ZF_F ZFF.con_ZF_F > audit.ndjson
lake env leanchecker --from-export audit.ndjson
lake env leanchecker-paranoid --from-export audit.ndjson
lake env lean4lean --import -v audit.ndjson > lean4lean.log 2>&1 || { tail -40 lean4lean.log >&2; exit 1; }
tail -1 lean4lean.log
sed 's/"pp_declars": .*/"pp_declars": ["ZFF.small_model_ZF_F","ZFF.con_ZF_F"],/' "$here/../checks/nanoda.json" > nanoda.json
lake env nanoda_bin nanoda.json < audit.ndjson
echo 'Full-model size audits passed.'
