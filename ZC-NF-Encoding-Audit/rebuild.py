"""Reverify the pinned source, import closure, and all audit files at Lean trust level zero."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import sys, os, re, hashlib, subprocess, graphlib, shutil, tempfile
root=Path(__file__).resolve().parent
os.chdir(root)
def require(ok, err):
    if not ok: raise SystemExit(err)
version=subprocess.check_output(['lean','--version'],text=True).strip()
print(version,flush=True)
require('4.36.0' in version,'Lean 4.36.0 required')
sha='ce3301d7992d606ddf0389af6476f952ca84742f'
print('Source commit',sha,flush=True)
project = root.parent / 'ZC-Sandbox'
manifest = project / 'checks/extended/sources.sha256'
require(hashlib.sha256(manifest.read_bytes()).hexdigest() ==
        '90968cf8b6375437153d06a3617b4862a608f2cfd246cebc4000d1ec6f690939',
        'unexpected base manifest')
pinned = {}
for line in manifest.read_text().splitlines():
    digest, name = line.split('  ', 1)
    if name.endswith('.lean') and not name.startswith('checks/'):
        pinned[name] = digest
def lean_files(folder):
    return {p.relative_to(folder).as_posix() for p in folder.rglob('*.lean')
            if p.relative_to(folder).parts[0] != 'checks'
            and not any(part.startswith('.') for part in p.relative_to(folder).parts)}
require(len(pinned) == 241 and set(pinned) == lean_files(project), 'source inventory mismatch')
for name,digest in pinned.items():
    require(hashlib.sha256((project/name).read_bytes()).hexdigest() == digest, 'changed '+name)
audits=['LogicalTests','FiniteWitness','NamedTranslation','Ranked','Numbered','Endpoint']
require(lean_files(root) == {m+'.lean' for m in audits}, 'audit inventory mismatch')
modules={p[:-5].replace('/','.'):project/p for p in pinned}
modules.update({m:Path(m+'.lean') for m in audits})
deps={}
for m,p in modules.items():
    txt=p.read_text()
    imports=re.findall(r'^import ([.\w]+)',txt,re.M)
    deps[m]=[x for x in imports if x.split('.')[0] not in ('Lean','Std','Init')]
    if m in audits:
        require(not re.search(r'\b(sorry|admit|unsafe|native_decide|axiom)\b',txt),'review '+m)
def closure(m):
    out=set()
    def visit(a):
        if a not in out:
            out.add(a)
            for x in deps[a]:visit(x)
    visit(m)
    return out
require(closure('ZCNF')==set(modules)-set(audits),'incorrect original import closure')
require(closure('Endpoint')==set(modules),'incorrect audit import closure')
for m in audits[:-1]:
    require(not ({'ZCNF','ZF.Conclusion'} & closure(m)), 'circular import '+m)
    print(m,'imports neither ZCNF nor ZF.Conclusion',flush=True)
print('241 source hashes verified. Building 247 modules with lean -j1 -t 0',flush=True)
with tempfile.TemporaryDirectory() as tmp:
    src=Path(tmp)/'src'
    lib=Path(tmp)/'lib'
    lib.mkdir()
    for m,p in modules.items():
        dst=src/(m.replace('.','/')+'.lean')
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(p,dst)
    env=dict(os.environ,LEAN_PATH=str(lib),LEAN_NUM_THREADS='1')
    def check(m):
        path=m.replace('.','/')
        output=lib/(path+'.olean')
        output.parent.mkdir(exist_ok=True,parents=True)
        p=subprocess.run(['lean','-j1','-t','0','-o',str(output),path+'.lean'],
            cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        require(not p.returncode and 'sorryAx' not in p.stdout and 'error:' not in p.stdout and 'declaration uses `sorry`' not in p.stdout and 'PANIC' not in p.stdout, m+' failed\n'+p.stdout)
        return m,p.stdout
    graph=graphlib.TopologicalSorter(deps)
    graph.prepare()
    finished=set()
    with ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','4'))) as pool:
        todo=set()
        while graph.is_active():
            todo.update(pool.submit(check,m) for m in graph.get_ready())
            done,todo=wait(todo,return_when=FIRST_COMPLETED)
            for f in done:
                m,log=f.result()
                if log: print(log.rstrip())
                finished.add(m)
                graph.done(m)
                print('Checked',m,flush=True)
    require(finished==set(modules),'incomplete build')
    print('PASS. All 241 pinned modules and 6 audit modules compiled at trust level zero.',flush=True)
    if os.environ.get('AUDIT_EXPORT'):
        dest=Path(os.environ['AUDIT_EXPORT']).resolve()
        names=['ZF.Code.Finite.Numbered.zc_numbered_iff','EncodingAudit.zc_numbered','EncodingAudit.zc_all_numbered','EncodingAudit.checked_iff_forced','EncodingAudit.named_checked','EncodingAudit.relative','Direct.DB.FiniteWitness.stratified_iff','Direct.DB.NamedAudit.named_comprehension']
        with dest.open('wb') as f:
            subprocess.run(['leanexport','Endpoint','--',*names],cwd=src,env=env,stdout=f,check=True)
        print('Export',dest.name,dest.stat().st_size,'bytes')
        # The independent statements use only earlier, pinned project modules.
        subprocess.run(['bash',root/'checks/challenge.sh',lib,dest.parent],check=True,env=env)
