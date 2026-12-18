#!/usr/bin/env bash
# The fresh sandbox project contains only the 241 original and six audit modules.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
old="$root/../ZC-Sandbox"
dest=$(realpath -e "$1")
test -z "$(ls -A "$dest")"
cp -r "$old"/*.lean "$old"/{NF,ZF,ZFF,SmallNF,lean-toolchain,lakefile.toml,lake-manifest.json} "$dest/"
for mod in LogicalTests FiniteWitness NamedTranslation Ranked Numbered Endpoint; do
  cp "$root/$mod.lean" "$dest/"
  printf '\n[[lean_lib]]\nname = "%s"\n' "$mod" >> "$dest/lakefile.toml"
done
test "$(find "$dest" -name '*.lean' | wc -l)" = 247
