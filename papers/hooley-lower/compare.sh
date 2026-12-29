#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{audit,independent,primary,reverse,second} && rmdir "$tmp"' EXIT
flags=(-std=c++17 -O3 -Wall -Wextra -Werror)
g++ "${flags[@]}" audit.cpp -o "$tmp/audit"
g++ "${flags[@]}" independent.cpp -o "$tmp/independent"
"$tmp/audit" rows 2>"$tmp/primary" | diff -u grid.txt -
"$tmp/independent" rows 2>"$tmp/reverse" | diff -u independent.txt -
tac "$tmp/reverse" > "$tmp/second"
cmp "$tmp/primary" "$tmp/second"
python3 - "$tmp/primary" <<'PY'
import hashlib, pathlib, sys
b=pathlib.Path(sys.argv[1]).read_bytes()
rows=[tuple(map(int,row.split())) for row in b.splitlines()]
assert [r[0] for r in rows]==list(range(1,32768))
assert sum(r[1] for r in rows)==1123573627609+72475267456
assert sum(r[2] for r in rows)==355803832413+7725671520
print(len(rows),'matched rows, SHA-256',hashlib.sha256(b).hexdigest())
PY
