#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ -z "${LEAN_PATH:-}" ]; then
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
lean -j2 -DwarningAsError=true -o PropertyQ.olean PropertyQ.lean | tee axioms.log
python3 - <<'PY'
import re
from pathlib import Path
text = Path("axioms.log").read_text()
expected = re.findall(r'^#print axioms (\S+)$', Path('PropertyQ.lean').read_text(), re.M)
checks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
if len(expected) != 26 or sorted(n for n,_ in checks) != sorted(expected):
    raise SystemExit("Unexpected or missing axiom reports")
for name, check in checks:
    if set(s.strip() for s in check.split(",")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Unexpected axioms for " + name + ": " + check)
print("26 axiom reports checked")
PY
