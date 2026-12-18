"""Compile the actual import closure without cached project modules."""
import os, pathlib, re, subprocess, tempfile

root = pathlib.Path(__file__).resolve().parents[1]
os.chdir(root)
seen = set()
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp)
    def build(mod):
        if mod in seen or mod in {"Std", "Init"}:
            return
        p = pathlib.Path(*mod.split(".")).with_suffix(".lean")
        for m in re.findall(r"^import ([.\w]+)",p.read_text(encoding="utf-8"),re.MULTILINE):
            build(m)
        out = pathlib.Path(tmp) / p.with_suffix(".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run(["lean", "-t", "0", "-o", out, p], check=True, env=env)
        print(f"Checked {p}",flush=True)
        seen.add(mod)
    build("SmallNF")
    assert len(seen) == 1 + sum(len(list(pathlib.Path(x).glob("*.lean"))) for x in ["ZFF","SmallNF"])
    print(f"{len(seen)} project modules compiled from source at trust level zero.", flush=True)
    for p in ["checks/End.lean","audit/FiniteWindow.lean"]:
        subprocess.run(["lean","-t","0",p], check=True,env=env)
