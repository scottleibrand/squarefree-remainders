#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check.py
if [ -z "${LEAN_PATH:-}" ]; then
  LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
paths=$(python3 -c 'import os,sys;print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p and os.path.abspath(p)!=os.getcwd()))' "$LEAN_PATH")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$paths"
lean --version
modules=(Model CertLucas CertBound Gaps Records Capacity Rigidity Witnesses Results)
for m in "${modules[@]}"; do
  echo "Checking $m"
  lean -j2 -DwarningAsError=true -R lean -o "$work/$m.olean" "lean/$m.lean" | tee "$work/$m.log"
done
python3 - "$work" <<'PY'
from pathlib import Path
import re, sys
expected = set('CloseRecords.result18 CloseRecords.result19 CloseRecords.bounds SquareCost.need49 SquareCost.capacity Rigid.rigid SquareCost.table SquareCost.phases'.split())
reports = {}
for p in Path(sys.argv[1]).glob('*.log'):
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", p.read_text()):
        reports[name] = set(axioms.split(', '))
if set(reports) != expected or any(a != {'propext', 'Classical.choice', 'Quot.sound'} for a in reports.values()):
    raise SystemExit(f'Unexpected axiom reports {reports}')
print('Eight axiom checks passed')
PY
if [[ "${1:-}" == --kernel ]]; then
  export LEAN_NUM_THREADS=2
  leanchecker -v "${modules[@]}"
  echo 'Kernel replay passed'
fi
