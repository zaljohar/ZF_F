"""Build a release's entire module inventory from source in a fresh directory."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

from verify_export import environment


def stage(key, source, work, out):
    # The reduction checkout also contains original-only ZFF modules at the
    # root. Its release manifest identifies exactly the reduced project.
    inputs = ([source / d / 'INPUTS.sha256'
               for d in ('ZC-Sandbox', 'ZC-NF-Encoding-Audit')]
              if key == 'zc' else [source / 'SHA256SUMS'])
    modules, hashes = {}, []
    for manifest in inputs:
        folder = manifest.parent
        if (folder / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.36.0':
            raise ValueError(f'Unexpected toolchain at {folder}')
        for line in manifest.read_text().splitlines():
            digest, rel = line.split('  ', 1)
            if not rel.endswith('.lean') or rel.startswith(('reference/', 'audit/', 'checks/')):
                continue
            if not re.fullmatch(r'(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean', rel):
                raise ValueError(f'Invalid source path {rel}')
            module = rel[:-5].replace('/', '.')
            if module in modules:
                raise ValueError(f'Duplicate module {module}')
            path = folder / rel
            content = path.read_bytes()
            if hashlib.sha256(content).hexdigest() != digest:
                raise ValueError(f'Source hash mismatch for {path}')
            hashes.append(f'{digest}  {path.relative_to(source)}\n')
            dest = work / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(content)
            modules[module] = Path(rel)
    if environment(modules) != key:
        raise ValueError(f'Wrong source inventory for {key}')
    (out / 'sources.sha256').write_text(''.join(sorted(hashes)))
    (out / 'modules.txt').write_text(''.join(f'{m}\n' for m in sorted(modules)))
    # Explicitly import every module, including any outside the endpoint's closure.
    (work / 'GraphImports.lean').write_text(''.join(f'import {m}\n' for m in sorted(modules)))
    modules['GraphImports'] = Path('GraphImports.lean')
    return modules


def build(modules, work):
    # These projects use one plain import per line. This scan schedules jobs.
    # Lean enforces imports against the isolated search path at trust level zero.
    deps = {}
    for module, rel in modules.items():
        imports = re.findall(r'^import ([.\w]+)', (work / rel).read_text(), re.M)
        deps[module] = [m for m in imports if m.split('.')[0] not in {'Lean', 'Init', 'Std'}]
        unknown = set(deps[module]).difference(modules)
        if unknown:
            raise ValueError(f'Unknown imports of {module}: {sorted(unknown)}')

    def compile_module(name):
        rel = modules[name]
        subprocess.run(['lean', '-j1', '-t', '0', '-o', rel.with_suffix('.olean'), rel],
                       cwd=work, check=True)
        print('Checked', name, flush=True)
        return name

    order = TopologicalSorter(deps)
    order.prepare()
    with ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS', '3'))) as pool:
        pending = set()
        while order.is_active():
            pending.update(pool.submit(compile_module, m) for m in order.get_ready())
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for job in done:
                order.done(job.result())


if __name__ == '__main__':
    _, key, source, work, out = sys.argv
    modules = stage(key, Path(source), Path(work), Path(out))
    build(modules, Path(work))
    print(f'Checked all {len(modules) - 1} project modules for {key}.')
