"""NanoDa must identify the excluded axiom in the unmodified proof."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

source = Path(sys.argv[1]).resolve(strict=True)
prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
checker = Path(prefix) / "bin" / "nanoda_bin"
config = {
    "export_file_path": str(source),
    "permitted_axioms": ["propext", "Quot.sound"],
    "nat_extension": True,
    "string_extension": True,
    "unpermitted_axiom_hard_error": True,
    "print_success_message": True,
    "pp_to_stdout": True,
}
with tempfile.TemporaryDirectory() as tmp:
    cfg = Path(tmp) / "forbidden.json"
    cfg.write_text(json.dumps(config))
    result = subprocess.run([checker, cfg], capture_output=True, text=True)
diagnostic = result.stdout + result.stderr
print("Input SHA-256", hashlib.sha256(source.read_bytes()).hexdigest())
print("NanoDa exit code", result.returncode)
print(diagnostic.rstrip())
if result.returncode != 1 or 'unpermitted axiom "Classical.choice"' not in diagnostic:
    raise SystemExit("Unexpected NanoDa response to the restricted axiom list")
print("PASS NanoDa rejected Classical.choice when removed from the permitted axioms.")
