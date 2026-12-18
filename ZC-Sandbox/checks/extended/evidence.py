"""Check the contents and agreement of the archived logs. No Lean re-execution."""
from pathlib import Path
import hashlib, re, subprocess, os
os.chdir(Path(__file__).resolve().parents[2])
if not __debug__:
    raise SystemExit('Run with Python assertions enabled.')
for name in ['SHA256SUMS', 'checks/extended/sources.sha256', 'checks/extended/generated.sha256']:
    subprocess.run(['sha256sum','--quiet','-c',name],check=True)
def read(name):
    return (Path('logs/extended')/name).read_text()
proof = Path('comparator-proof.ndjson').read_bytes()
original = Path('final-proof.ndjson').read_bytes()
assert proof.startswith(original) and len(proof)-len(original) == 3792
assert hashlib.sha256(original).hexdigest() == '95978e556dbf98a7863b90c763369baf4d8f230a555b4dad477d796b6d26642b'
assert hashlib.sha256(proof).hexdigest() in read('compare.log')
assert len(read('recheck.log').splitlines())==291
print('PASS archived files and the identical proof prefix')
assert read('compare.log').count('kernel accepts the solution')==6
assert 'Your solution is okay!' in read('compare.log')
assert 'WARNING: Sandbox disabled' in read('compare.log')
assert 'Failed to create NETLINK_ROUTE socket' in read('namespace-attempt.log')
assert "Challenge and solution theorem statement do not match: 'ZCNF.zc_con_nf'" in read('comparator/altered-conclusion.log')
assert "Illegal axiom detected: 'sorryAx'" in read('comparator/admitted-proof.log')
assert 'PASS NanoDa rejected Classical.choice' in read('comparator/deny-choice.log')
print('PASS nine-statement Comparator record, trusted-local only. Sandboxed run remains open.')
assert read('types.log').count('Exact exported type of')==8
assert 'PASS 87 distinct required theorem closures' in read('dependencies.log')
assert read('inspect.log').count('only bound variables')==7
assert read('whole.log').count('PASS ZF.CheckDirect.')==7
assert read('whole.log').count('PASS ZF.CheckZC.')==14
assert 'PASS rejected unused local axiom' in read('whole-hostile.log')
assert 'PASS rejected unused private axiom' in read('whole-project-hostile.log')
assert read('invalid.log').count('Rejected by type mismatch')==10
assert read('negative.log').count('PASS identified the expected rejection')==6
bad = {re.search('input_sha256 ([0-9a-f]{64})',f.read_text())[1]
       for f in Path('logs/extended/negative').glob('*-negative.txt')}
assert bad=={'6d600454457d47d60a0f7658f1c0d928ca1f7224469ae09bb1a753542399e6b9'}
print('PASS archived semantic, dependency and adversarial records')
