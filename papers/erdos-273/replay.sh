#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
SRC="$PWD"
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
cd frontier
python3 prepare.py "$SRC"/check.cpp | diff -u claims.txt -
python3 frontier.py | diff -u frontier.txt -
for f in fibers smooth "$SRC"/weighted "$SRC"/check;do "${CXX:-c++}" -O3 -std=c++17 "$f.cpp" -o "$D/${f##*/}";done
grep '^427 ' claims.txt | "$D"/fibers 7 9 2551 1 |diff -u slope9.txt -
grep '^427 ' claims.txt | "$D"/fibers 7 8 2549 1 |diff -u slope8.txt -
python3 smooth.py |diff -u smooth.dat -
"$D"/smooth smooth.dat 80 <claims.txt |diff -u smooth.txt -
"$D"/smooth smooth.dat 80 swap <claims.txt |diff -u smooth.txt -
(cd "$SRC";sha256sum check.cpp weighted.cpp fees.txt;for t in '371 72' '356 20' '365 24' '381 6' '382 2' '390 12' '405 3' '371 80';do "$D"/weighted $t <fees.txt;done) |diff -u weighted-replay.txt -
"$D"/fibers 7 <claims.txt |diff -u independent.txt -
"$D"/check |diff -u original.txt -
grep '^427 ' claims.txt | "$D"/fibers 7 ties > "$D"/seven
grep -E '^(427|35|6|0) ' claims.txt | "$D"/fibers 11 ties > "$D"/eleven
grep -h '^bound' "$D"/eleven "$D"/seven|diff -u ties.txt -
python3 profile.py "$D"/seven "$D"/eleven "$SRC"/check.cpp |diff -u profile.txt -
grep '^427 ' claims.txt| "$D"/fibers 7 16 2551 |diff -u weighted.txt -
echo "Finite checks passed"
cd "$SRC"
python3 escape.py | diff -u escape.csv -
if [[ "${1:-}" == --lean ]]; then
  lake env lean -DwarningAsError=true frontier/Grid.lean | diff -u frontier/Grid.txt -
  echo "Lean checks passed"
fi
