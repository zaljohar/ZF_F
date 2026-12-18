"""Build the exact project import closure at Lean trust level 0 in an empty path."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os, re, subprocess, tempfile, pathlib, graphlib

P = pathlib.Path
os.chdir(P(__file__).resolve().parents[1])
modules = {'.'.join(p.with_suffix('').parts):p for p in P('.').rglob('*.lean')
           if p.parts[0] != 'checks' and not any(i.startswith('.') for i in p.parts)}
deps = {}
def scan(name):
    if name in deps or name.split('.')[0] in {'Std','Lean','Init'}:
        return
    text = modules[name].read_text(encoding='utf-8')
    found = re.findall(r'^import ([.\w]+)', text, re.M)
    deps[name] = [m for m in found if m.split('.')[0] not in {'Std','Lean','Init'}]
    for m in deps[name]:
        scan(m)
scan('ZCNF')
if set(modules) != set(deps):
    raise SystemExit(f'Module inventory mismatch: {set(modules)^set(deps)}')
subprocess.run(['lean','--version'],check=True)
sort = graphlib.TopologicalSorter(deps)
sort.prepare()
with tempfile.TemporaryDirectory() as work:
    env = dict(os.environ, LEAN_PATH=work, LEAN_NUM_THREADS='1')
    def build(m):
        p = modules[m]
        out = P(work) / p.with_suffix('.olean')
        out.parent.mkdir(exist_ok=True,parents=True)
        subprocess.run(['lean','-j1','-t','0','-o',out,p],check=True,env=env)
        return m
    finished = set()
    with ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS', '4'))) as pool:
        pending = set()
        while sort.is_active():
            pending.update(pool.submit(build,m) for m in sort.get_ready())
            done,pending = wait(pending,return_when=FIRST_COMPLETED)
            for f in done:
                m = f.result()
                sort.done(m)
                finished.add(m)
                print(f'Checked {modules[m]}',flush=True)
    if set(modules) != finished:
        raise SystemExit(f'Unchecked modules: {set(modules)-finished}')
    print(f'{len(finished)} project modules built from source at trust level zero.',flush=True)
    for f in sorted(P('checks').glob('*.lean')):
        subprocess.run(['lean','-j1','-t','0',f],check=True,env=env)
        print(f'Checked {f}',flush=True)
