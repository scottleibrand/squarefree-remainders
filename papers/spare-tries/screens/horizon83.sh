#!/usr/bin/env bash
# Repeat the disjoint-group exclusion through 2^83. Only H increases.
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
sed 's/need=L-11/need=L-13/;s/h<=80/h<=83\&\&l<=80/' size_band.cpp >"$d/one.cpp"
sed 's/required=L-35/required=L-37/' size_cross.cpp >"$d/two.cpp"
grep -q 'need=L-13-' "$d/one.cpp"
grep -q 'required=L-37-' "$d/two.cpp"
sed 's/^78 80 /78 83 /' joint_high.txt >"$d/cases"
for alg in one two; do
  g++ -O3 -std=c++17 -Wall -Wextra -Werror "$d/$alg.cpp" -o "$d/$alg"
  "$d/$alg" <"$d/cases" >"$d/$alg.out"
done
diff -u "$d/one.out" "$d/two.out"
python3 - "$d/one.out" <<'PY'
import sys
seen=set()
for row in open(sys.argv[1]):
    a,b=row.split(' : ')
    l,h,*ps=map(int,a.split())
    assert (l,h)==(78,83) and len(set(ps))==len(ps)==7
    assert all(101 <= p <= 229 and all(p % j for j in range(2,16)) for p in ps)
    assert not seen.intersection(ps)
    seen.update(ps)
    left,right,checked,passed=map(int,b.split())
    assert left==78**3 and right==78**4 and 0 < checked <= left*right and passed==0
    print(row,end='')
assert len(seen)==21 and 78-13-24-77//6-77//20-77//21==23
PY
