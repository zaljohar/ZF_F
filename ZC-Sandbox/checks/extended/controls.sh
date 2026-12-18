#!/usr/bin/env bash
set -euo pipefail
ulimit -Ss 65536
ulimit -c 0
export LEAN_NUM_THREADS=1
proof="${1:?path to comparator export required}"
out="${2:?output directory required}"
mkdir -p "$out"
pids=()
for tool in leanchecker leanchecker-paranoid lean4lean nanoda_bin con-ron con-leche; do
    python3 checks/Replay.py "$proof" "$out" --break-proof --names "$tool" >"$out/$tool.log" 2>&1 &
    pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
python3 - "$out" <<'PY'
import pathlib,sys,re
if not __debug__: raise SystemExit("Enable Python assertions")
d=pathlib.Path(sys.argv[1])
tools={n:h for h,n in (row.split() for row in pathlib.Path("checks/tools.sha256").read_text().splitlines())}
digests=set()
for t in ['leanchecker','leanchecker-paranoid','lean4lean','nanoda_bin','con-ron','con-leche']:
    s=(d/(t+'-negative.txt')).read_text()
    assert ('tool_sha256 '+tools[t]+'\n') in s,t
    digests.add(re.search(r'input_sha256 ([0-9a-f]{64})\n',s)[1])
    if t=='nanoda_bin':
        assert s.startswith(t+' exit=101 ') and 'assertion failed: self.def_eq(u, v)' in s,t
    else:
        assert s.startswith(t+' exit=1 ') and 'type mismatch' in s.lower() and 'ZCNF.zc_con_nf' in s,t
    if t!='lean4lean': assert 'PANIC' not in s,t
    print('PASS identified the expected rejection for',t)
assert len(digests)==1
print('Same damaged export SHA-256',digests.pop())
PY
