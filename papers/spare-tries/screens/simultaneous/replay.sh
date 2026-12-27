#!/usr/bin/env bash
# Run from any directory. Set WORK to store the raw transcripts.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
d=${WORK:-$(mktemp -d)}
mkdir -p "$d"
echo "Logs in $d" >&2
compile() {
    "${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -Werror "$1.cpp" -o "$2"
}
compile planner "$d/planner"
compile audit "$d/audit"
{ "$d/planner"; python3 helpers.py; } >"$d/plan"
"$d/audit" <"$d/plan" | diff -u design.txt -
awk '$1 < 75' "$d/plan" >"$d/subset"
python3 helpers.py "$d"
for kernel in one two;do
    compile "$d/$kernel" "$d/$kernel"
    "$d/$kernel" <"$d/subset" >"$d/$kernel.raw"
done
python3 audit.py "$d/subset" "$d/one.raw" "$d/two.raw" | tee "$d/stats"
diff -u verified.txt "$d/stats"
python3 verify_recovered.py "$d/one.raw" | diff -u verified_recovery.txt -
