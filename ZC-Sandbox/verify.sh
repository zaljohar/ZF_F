#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ "$#" == 0 ]] || { echo 'No arguments or sandbox overrides accepted.' >&2; exit 2; }
unset COMPARATOR_BWRAP LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_HOME PYTHONOPTIMIZE
export CI=true
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:/usr/bin:/bin:$PATH"
out=$(mktemp -d "$PWD/.audit.XXXXXXXX")
echo "Audit output directory $out"
exec > >(tee "$out/run.log") 2>&1
sha256sum --quiet -c INPUTS.sha256
bash checks/sandbox.sh
mkdir "$out/work"
cp -r ./*.lean ZF NF ZFF SmallNF lean-toolchain lakefile.toml lake-manifest.json checks ARCHIVE.sha256 "$out/work/"
cd "$out/work"
bash checks/prepare.sh
bash checks/strict.sh
bash checks/audits.sh
sha256sum --quiet -c checks/extended/sources.sha256
sha256sum --quiet -c checks/extended/generated.sha256
grep -E '  (.*\.lean$|checks/|lean-toolchain$|lakefile.toml$|lake-manifest.json$)' ARCHIVE.sha256 | sha256sum --quiet -c -
sha256sum final-proof.ndjson comparator-proof.ndjson >../exports.sha256
echo "PASS five locks including sandboxed Lake Comparator, seven direct-route audits and adversarial tests."
