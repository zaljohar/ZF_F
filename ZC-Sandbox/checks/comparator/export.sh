#!/usr/bin/env bash
set -euo pipefail
ulimit -Ss 65536
export LEAN_NUM_THREADS=2
dest="${1:?output path required}"
mapfile -t targets < checks/endpoints.txt
lake env leanexport ZCNF -- "${targets[@]}" Quot Quot.mk Quot.lift Quot.ind \
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd \
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam \
  autoParam semiOutParam outParam > "$dest"
sha256sum "$dest"
