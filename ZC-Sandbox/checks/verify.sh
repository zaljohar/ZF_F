#!/usr/bin/env bash
# Verify in a clean temporary project. The bundled logs are left intact.
set -euo pipefail
cd "$(dirname "$0")/.."
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/project"
cp -r ./*.lean ZF NF ZFF SmallNF lean-toolchain lakefile.toml lake-manifest.json checks "$work/project/"
cd "$work/project"
export LEAN_PATH=''
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
ulimit -Ss 65536
mkdir -p out/negative
lean --version
sha256sum --check checks/baseline.sha256
lake build ZCNF
python3 checks/trust-zero.py
lake env lean -t 0 checks/Review.lean | tee out/review.log
lake env lean -t 0 checks/Semantic.lean | tee out/semantic.log
bash checks/negative.sh | tee out/invalid.log
echo 'Source checks passed.'
if [[ "${1:-}" == '--source-only' ]]; then exit 0; fi
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v ZCNF
mapfile -t names < checks/endpoints.txt
lake env leanexport ZCNF -- "${names[@]}" > ../proof.ndjson
sha256sum ../proof.ndjson
python3 checks/export-audit.py ../proof.ndjson
for part in base lean4lean con-leche con-ron; do
    bash checks/replay.sh ../proof.ndjson out "$part"
done
python3 checks/Replay.py ../proof.ndjson out/negative --break-proof
python3 checks/audit.py out
echo 'All listed checks passed for the uniform ZC proof.'
