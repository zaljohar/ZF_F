"""Rebuild the reduction and the original ZF_F in separate trust-zero environments."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REF = ROOT / "reference"


def sources(base, *folders):
    return {p.relative_to(base) for folder in folders
            for p in (base / folder).rglob("*.lean")}


def require_same(label, expected, actual):
    if expected != actual:
        missing = sorted(map(str, expected - actual))
        extra = sorted(map(str, actual - expected))
        raise SystemExit(f"{label}: missing {missing}, unexpected {extra}")


def inventories():
    # The release manifest distinguishes the two projects even when their
    # ZFF directories were overlaid in a single checkout.
    manifest = {Path(line.split(maxsplit=1)[1])
                for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
                if line.strip()}
    reduced = {p for p in manifest if p.suffix == ".lean"
               and p.parts[0] in {"ZFF", "SmallNF", "SmallNF.lean"}}
    original = {p.relative_to("reference") for p in manifest if p.suffix == ".lean"
                and p.parts[:2] in {("reference", "ZFF"), ("reference", "ZFF.lean")}}
    require_same("Reference inventory", original, sources(REF, "ZFF") | {Path("ZFF.lean")})

    disk = sources(ROOT, "ZFF", "SmallNF") | {Path("SmallNF.lean")}
    if (ROOT / "ZFF.lean").exists():
        disk.add(Path("ZFF.lean"))
    # Only exact copies of original-only modules may coexist at the root.
    # Each is compiled below against the original project's own dependencies.
    copies = {p for p in (disk - reduced) & original
              if (ROOT / p).read_bytes() == (REF / p).read_bytes()}
    require_same("Reduction inventory", reduced, disk - copies)
    print(f"Verified {len(copies)} duplicate reference sources at the root.", flush=True)
    return reduced, original


def check(base, entry, expected, tests):
    seen = set()
    pending = set()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)

        def build(mod):
            if mod in {"Std", "Init"}:
                return
            p = Path(*mod.split(".")).with_suffix(".lean")
            if p in seen:
                return
            if p not in expected:
                raise SystemExit(f"{entry}: undeclared import {mod}")
            if p in pending:
                raise SystemExit(f"{entry}: cyclic import {mod}")
            pending.add(p)
            for dep in re.findall(r"^import ([.\w]+)", (base / p).read_text(encoding="utf-8"), re.M):
                build(dep)
            pending.remove(p)
            out = Path(tmp) / p.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-t", "0", "-o", out, p], cwd=base, env=env, check=True)
            print(f"Checked {(base / p).relative_to(ROOT)}", flush=True)
            seen.add(p)

        build(entry)
        require_same(f"{entry} import closure", expected, seen)
        print(f"{entry}: {len(seen)} modules compiled from source at trust level zero.", flush=True)
        for p in tests:
            subprocess.run(["lean", "-t", "0", p], cwd=base, env=env, check=True)


if __name__ == "__main__":
    reduction, reference = inventories()
    check(ROOT, "SmallNF", reduction, ["checks/End.lean", "audit/FiniteWindow.lean"])
    check(REF, "ZFF", reference, ["checks/End.lean", "checks/SyntaxReview.lean"])
    print("Trust-zero compilation and statement checks passed.", flush=True)
