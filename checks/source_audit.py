"""Check the import graph and recompile each module at trust level zero."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
lean = shutil.which("lean")
if not lean:
    raise SystemExit("Lean is required")
subprocess.run([lean, "--version"], check=True)
files = {f.with_suffix("").as_posix().replace("/", "."): f
         for f in [Path("ZFF.lean"), *Path("ZFF").glob("*.lean")]}
order = []
pending = set()
external = set()
total = 0

def visit(name):
    global total
    if name in order:
        return
    if name in pending:
        raise SystemExit(f"Import cycle at {name}")
    if name in ("Init", "Std"):
        external.add(name)
        return
    if name not in files:
        raise SystemExit(f"Unexpected import {name}")
    pending.add(name)
    content = files[name].read_text(encoding="utf-8")
    total += len(content.splitlines())
    # This text scan supplements the export check. It is not a Lean parser.
    if re.search(r'\b(sorry|sorryAx|admit|native_decide|unsafe|implemented_by|run_tac)\b'
                 r'|^\s*axiom\s+\w+\s*[:({\[]', content, flags=re.M):
        raise SystemExit(f"Flagged source in {name}")
    for line in content.splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                visit(dep)
    pending.remove(name)
    order.append(name)

visit("ZFF")
if set(order) != set(files):
    raise SystemExit(f"Unreachable files: {set(files).difference(order)}")
print(f"{len(order)} project modules, {total} source lines", flush=True)
print("Other imports:", ", ".join(sorted(external)), flush=True)
print("Compiling in dependency order with lean -t 0", flush=True)
with TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp)
    for name in order:
        path = files[name]
        out = Path(tmp) / path.with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        subprocess.run([lean, "-t", "0", "-o", out, path], env=env, check=True)
        print("OK", name, flush=True)
    for filename in ("checks/End.lean", "checks/SyntaxReview.lean"):
        subprocess.run([lean, "-t", "0", filename], env=env, check=True)
print("Trust-zero compilation and statement checks passed")
