#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798848000
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
for i in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$d" hooley.tex > "$d/output" || { tail -60 "$d/output"; exit 1; }
done
if grep -E 'Warning:|Overfull|undefined references' "$d/hooley.log"; then exit 1; fi
cp "$d/hooley.pdf" .
pdfinfo hooley.pdf | grep -E 'Pages:|File size:'
