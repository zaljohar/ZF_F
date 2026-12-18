"""Test the real proof and/or an intentional corruption with installed Lean 4.36 checkers."""
import argparse, os, pathlib, subprocess, hashlib, json, tempfile, time, re
if not __debug__: raise SystemExit("Enable Python assertions")
P=pathlib.Path
ap=argparse.ArgumentParser()
ap.add_argument('export',type=P)
ap.add_argument('output',type=P)
ap.add_argument('--names',nargs='+',default=['leanchecker','leanchecker-paranoid','lean4lean','nanoda_bin','con-leche','con-ron'])
ap.add_argument('--break-proof',action='store_true')
a=ap.parse_args()
a.output.mkdir(parents=True,exist_ok=True)
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=a.export.resolve()
sha=digest(source)
tools=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'
print('Original SHA-256',sha,flush=True)
def corrupt(fn):
    # Replace the proof body of the new comparison theorem alone by 0 : Nat.
    # Keep its type and all preceding declarations unchanged.
    target=None
    zero=None
    changed=0
    names={0:""}
    with source.open('rb') as src, fn.open('wb') as out:
        for line in src:
            if zero is None and b'"natVal":"0"' in line:
                zero=json.loads(line)['ie']
            if b'"in":' in line and b'"str":' in line:
                row=json.loads(line)
                if 'str' in row and 'in' in row:
                    key=row['str']
                    names[row["in"]]=(names.get(key['pre'],"?")+"."+key["str"]).lstrip(".")
                    if names[row["in"]]=="ZF.Code.Finite.Numbered.zc_numbered_iff":
                        target=row["in"]
            if target is not None and b'"thm":' in line:
                row=json.loads(line)
                if row.get('thm',{}).get('name')==target:
                    old=row['thm']['value']
                    assert zero is not None and old!=zero
                    row['thm']['value']=zero
                    line=json.dumps(row,separators=(',',':')).encode()+b'\n'
                    changed+=1
                    print('Control replaces ZF.Code.Finite.Numbered.zc_numbered_iff proof by 0 : Nat',old,'->',zero,flush=True)
            out.write(line)
    assert changed==1
with tempfile.TemporaryDirectory() as td:
    work=P(td)
    path=source
    if a.break_proof:
        path=work/'bad.ndjson'
        corrupt(path)
    expected=digest(path)
    test='negative' if a.break_proof else 'positive'
    print('Run',test,'input', expected,flush=True)
    cfg={'export_file_path':str(path),'permitted_axioms':['propext','Quot.sound','Classical.choice'],
         'nat_extension':True,'string_extension':True,'unpermitted_axiom_hard_error':True,'print_success_message':True,'pp_to_stdout':True}
    (work/'config.json').write_text(json.dumps(cfg))
    args={'leanchecker':['--from-export',str(path)],'leanchecker-paranoid':['--from-export',str(path)],
          'lean4lean':['--import',str(path)],'nanoda_bin':[str(work/'config.json')],
          'con-leche':['--verified','--jobs=2',str(path)],'con-ron':['--verified','--jobs=2',str(path)]}
    signatures={'leanchecker':'accepts the solution','leanchecker-paranoid':'accepts the solution','lean4lean':'checked ', 'nanoda_bin':'with no errors','con-leche':'declarations (--verified)','con-ron':'declarations (--verified)'}
    failures=[]
    for name in a.names:
        tool=tools/name
        before=time.monotonic()
        r=subprocess.run([str(tool)]+args[name],capture_output=True,text=True,errors='replace')
        info=r.stdout+r.stderr
        status=f'{name} exit={r.returncode} seconds={time.monotonic()-before:.1f}'
        print(status,info[-280:],flush=True)
        (a.output/f'{name}-{test}.txt').write_text(f'{status}\ntool_sha256 {digest(tool)}\ninput_sha256 {expected}\n{info}')
        assert digest(path)==expected and digest(source)==sha
        if a.break_proof:
            if r.returncode<=0 or signatures[name] in info or not re.search('mismatch|zc_numbered_iff|def_eq|defeq|type error|has type|failed to check|not definitionally equal|expected type',info,re.I): failures.append(name)
        elif r.returncode or signatures[name] not in info: failures.append(name)
    if failures: raise SystemExit('Unexpected result, inspect '+str(failures))
    print('PASS',test,', '.join(a.names))
