#!/bin/bash
set -eu
src=${1:-../../search}
g++ -O3 -std=c++17 "$src/a377587_replay.cpp" -o replay
for n in 218243035014578023 2196376850869726373; do
  for k in 14 15 16; do ./replay $((n-1000001)) $((n+1)) "$k"; done
done > rerun.txt
cmp controls.log rerun.txt
for f in anchors pair; do g++ -O3 -std=c++20 "$src/$f.cpp" -o "$f";done
for spec in 'A 43 19' 'B 53 19' 'C 53 43';do
  set -- $spec
  ./anchors "$1" 14 907 "$2" "$3" $((n-1000000)) $((n+2)) 0 1 > "$1.new"
done
./pair $((n-1000000)) $((n+2)) 43 > H.new
for f in A B C H;do
  grep -q "^complete $f " "$f.new"
  test "$(awk '/^found / {print $2}' "$f.new"|sort -u)" = "$n"
done
