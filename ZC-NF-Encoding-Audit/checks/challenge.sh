#!/usr/bin/env bash
# Compile the reference statements only after the solution export has finished.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lib=$(realpath -e "$1")
out=$(realpath -e "$2")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$here/AuditChallenge.lean.in" "$work/AuditChallenge.lean"
mapfile -t names < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"],sep="\n")' "$here/comparator.json")
test "${#names[@]}" -eq 4
cd "$work"
export LEAN_PATH="$work:$lib"
lean -j1 -o AuditChallenge.olean AuditChallenge.lean
leanexport AuditChallenge -- Quot Quot.mk Quot.lift Quot.ind \
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd \
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam \
  autoParam semiOutParam outParam "${names[@]}" > "$out/statements.ndjson"
