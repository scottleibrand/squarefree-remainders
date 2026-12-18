#!/bin/bash
# Write new evidence in a fresh directory, leaving archived evidence untouched.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/fresh-XXXXXX")
echo "Writing $out"
case "$1" in
14)
    build/pair > "$out/H14.log"
    bash runlow.sh build/anchors "$out" 14 A0 A1 B C
    ;;
7)
    build/high7 > "$out/H7.log"
    bash runlow.sh build/anchors "$out" 7 A B C
    ;;
*) exit 2;;
esac
build/census "$1" > "$out/census$1.txt"
cmp "$out/census$1.txt" "../evidence/census$1.txt"
python3 audit.py "$1" --folder "$out"
cmp "$out/exclusions$1.csv" "../evidence/exclusions$1.csv"
