#!/usr/bin/env bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE COMPARATOR_BWRAP
export LEAN_NUM_THREADS=2
ulimit -Ss 65536
ulimit -c 0
out=logs/extended
python3 checks/trust-zero.py >"$out/trust.log" 2>&1 || { tail -40 "$out/trust.log"; exit 1; }
grep -F '241 project modules built from source at trust level zero' "$out/trust.log"
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v ZCNF
python3 checks/extended/export.py comparator-proof.ndjson | tee "$out/types.log"
test "$(grep -c '^Exact exported type' "$out/types.log")" -eq 8
bash checks/extended/dependencies.sh
grep -q 'PASS 87 distinct required theorem closures' "$out/dependencies.log"
lake env lean -t 0 -j1 checks/extended/Seven.lean | tee "$out/seven.log"
bash checks/extended/whole.sh
grep -F 'PASS all 7 direct-route semantic theorem guards' "$out/whole.log"
bash checks/negative.sh | tee "$out/invalid.log"
cmp checks/invalid.expected "$out/invalid.log"
bash checks/extended/controls.sh comparator-proof.ndjson "$out/negative" |tee "$out/negative.log"
grep -F 'Same damaged export SHA-256 6d600454457d47d60a0f7658f1c0d928ca1f7224469ae09bb1a753542399e6b9' "$out/negative.log"
echo "PASS trust-zero, replay, semantic and adversarial checks."
