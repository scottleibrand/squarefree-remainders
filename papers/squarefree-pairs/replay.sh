#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ -z "${LEAN_PATH:-}" ]; then
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o DegreePairs.olean DegreePairs.lean | tee axioms.log
lean -j1 -DwarningAsError=true -o PairQuestion.olean PairQuestion.lean
lean -j1 -DwarningAsError=true -o PairAnswer.olean PairAnswer.lean | tee -a axioms.log
python3 - <<'PY'
from pathlib import Path
import re
text = Path('axioms.log').read_text()
proof = Path('DegreePairs.lean').read_text() + Path('PairAnswer.lean').read_text()
expected = re.findall(r'^#print axioms (\S+)$',proof,re.M)
checks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
if len(expected)!=258 or expected[-1]!='PairQuestion.answer' or sorted(n for n,_ in checks)!=sorted(expected):
    raise SystemExit('Unexpected or missing axiom reports')
for name,check in checks:
    if set(x.strip() for x in check.split(',')) - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Unexpected axioms for '+name+': '+check)
print('All 258 axiom reports checked.')
PY
for option in "$@"; do
  case "$option" in
    --kernel) leanchecker -v DegreePairs; leanchecker -v PairQuestion; leanchecker -v PairAnswer;;
    --all) leanexport PairAnswer -- PairQuestion.answer SquarefreePairs.degree_fixed SquarefreePairs.degree_uniform SquarefreePairs.degree_progressions SquarefreePairs.degree_smooth SquarefreePairs.degree_exponents > pair.ndjson
           python3 kernels.py;;
    *) echo "Usage: bash replay.sh [--kernel] [--all]" >&2; exit 2;;
  esac
done
