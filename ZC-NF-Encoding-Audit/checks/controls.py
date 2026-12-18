"""Require a type failure for each intentional mutation, not just a nonzero exit."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
tools = ['leanchecker','leanchecker-paranoid','lean4lean','nanoda_bin','con-leche','con-ron']
cases = {
    'main-control': ('ZCNF.zc_con_nf', 'c5406772fa1a4a530ebb330020974f6220760c679eb3cec2241441b690502676'),
    'comparison-control': ('ZF.Code.Finite.Numbered.zc_numbered_iff', '2b1947c8dd2d501ccb408fe1946011fa9a203a2990183c97d966edd3b25d1866')
}
for directory, (theorem, altered) in cases.items():
    for tool in tools:
        msg = (root / directory / (tool + '-negative.txt')).read_text()
        if 'input_sha256 ' + altered not in msg:
            raise SystemExit('Wrong control input for ' + tool)
        if tool == 'nanoda_bin':
            ok = 'assertion failed: self.def_eq(u, v)' in msg
        else:
            ok = theorem in msg and any(h in msg.lower() for h in ['mismatch','has type','expected to have type'])
        if not ok:
            raise SystemExit('Unexpected rejection for ' + tool + ' in ' + directory)
    print('PASS all six configurations rejected the altered body of', theorem)
