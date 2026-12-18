#!/bin/bash
set -eu
cd "$(dirname "$0")"
python3 ../verify.py
python3 audit.py 7
python3 audit.py 14
python3 compare_lists.py
python3 - <<'PY'
from pathlib import Path
p=Path('../evidence')
h=(p/'historical-census.txt').read_text()
for k in (7,14):
    rows=(p/f'census{k}.txt').read_text()
    if len(rows.splitlines())!=4 or rows not in h: raise ValueError(k)
    print(k,'independent census matches historical totals')
PY
python3 construct/check.py
