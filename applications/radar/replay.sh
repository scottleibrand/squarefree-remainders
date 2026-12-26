#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
if [[ -z "${LEAN_PATH:-}" ]]; then
    lake exe cache get
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
paths=$(python3 -c 'import os,sys;print(":".join(os.path.abspath(p) for p in sys.argv[1].split(":") if p and os.path.abspath(p)!=os.getcwd()))' "$LEAN_PATH")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ./*.lean "$tmp/"
python3 -B -S triangle/verify.py | diff -u triangle/verify.txt -
python3 -B -S review/audit_triangle.py triangle/charges.txt | diff -u review/triangle.txt -
python3 -B -S review/audit_cases.py | diff -u review/cases.txt -
python3 -B -S bit/check.py | diff -u bit/checked.txt -
lean --version | grep 'version 4.35.0'
cp lean-toolchain "$tmp/"
cd "$tmp"
python3 -B -S "$src/generate.py"
cmp Charges.lean "$src/Charges.lean"
echo "Independent integer checks and charge table match."
export LEAN_PATH="$tmp:$paths"
for module in Base Graph Charges Triangle Geometry Attain Code Four Bits Selection Results; do
    echo "$module"
    lean -j2 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
