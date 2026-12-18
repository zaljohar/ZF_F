#!/usr/bin/env bash
# Run inside a fresh copy, before either strict comparison.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE COMPARATOR_BWRAP
export LEAN_NUM_THREADS=2
ulimit -Ss 65536
ulimit -c 0
[[ ! -e .lake ]] || { echo "Need a fresh project directory" >&2; exit 2; }
echo 'd41c5885edd494587d5c9fa97f104beb51c3bbdad064c7a1e834faf652b5a126  ARCHIVE.sha256' | sha256sum -c -
grep -E '  (.*\.lean$|checks/|lean-toolchain$|lakefile.toml$|lake-manifest.json$)' ARCHIVE.sha256 | sha256sum --quiet -c -
grep '  logs/invalid.log$' ARCHIVE.sha256 |sed 's@  logs/invalid.log$@  checks/invalid.expected@' | sha256sum -c -
root=$PWD
prefix=$(lean --print-prefix)
(cd "$prefix" && sha256sum -c "$root/checks/lake.sha256")
(cd "$prefix/bin" && sha256sum -c "$root/checks/tools.sha256")
lean --version
lake --version
mkdir -p logs/extended
lake build ZCNF >logs/extended/build.log 2>&1 || { tail -50 logs/extended/build.log; exit 1; }
tail -1 logs/extended/build.log
if grep -E 'declaration uses .sorry.|^error:|PANIC' logs/extended/build.log; then exit 1; fi
mapfile -t targets < checks/endpoints.txt
lake env leanexport ZCNF -- "${targets[@]}" >final-proof.ndjson
sha256sum --quiet -c checks/extended/sources.sha256
bash checks/comparator/export.sh comparator-proof.ndjson
cmp -n "$(wc -c <final-proof.ndjson)" final-proof.ndjson comparator-proof.ndjson
grep -E '  (final-proof|comparator-proof)\.ndjson$' ARCHIVE.sha256 | sha256sum -c -
sha256sum final-proof.ndjson comparator-proof.ndjson
lake env lean -t 0 -j1 --run checks/extended/Inspect.lean formulas | tee logs/extended/inspect.log
sha256sum -c checks/extended/generated.sha256
echo "PASS regenerated both exports and seven formulas from the audited sources."
