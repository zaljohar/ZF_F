#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/project"
cp -r ZFF SmallNF SmallNF.lean lean-toolchain lakefile.toml lake-manifest.json checks "$work/project/"
cd "$work/project"
export LEAN_PATH=''
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if [[ "$(uname -s)" == Linux ]]; then
  limit="$(ulimit -Ss)"
  hard="$(ulimit -Hs)"
  if [[ "$limit" != unlimited && "$limit" -lt 65536 ]] &&
     [[ "$hard" == unlimited || "$hard" -ge 65536 ]]; then
    ulimit -Ss 65536
  fi
fi
lean --version
lake build SmallNF
lake env lean -t 0 checks/End.lean | tee ../end.txt
names=(ZFF.Small.factorSize ZFF.Small.ultraproductSize ZFF.Small.countableBasis ZFF.Small.basisModel)
for thm in "${names[@]}"; do
  grep -Fxq "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" ../end.txt
done
echo "Fresh kernel replay of imports"
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v SmallNF
echo "Exporting dependencies"
lake env leanexport SmallNF -- "${names[@]}" > ../proof.ndjson
echo "Default kernel"
lake env leanchecker --from-export ../proof.ndjson
echo "Paranoid kernel"
lake env leanchecker-paranoid --from-export ../proof.ndjson
echo "Lean4Lean"
lake env lean4lean --import -v ../proof.ndjson > ../lean4lean.log 2>&1 || {
  tail -n 40 ../lean4lean.log >&2
  exit 1
}
for thm in "${names[@]}"; do grep -Fx "adding thmDecl $thm" ../lean4lean.log; done
tail -n 1 ../lean4lean.log
echo "Nanoda"
lake env nanoda_bin checks/nanoda.json < ../proof.ndjson
echo "All graph-reduction checks passed."
