#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1
cp triples.tex "$out"
(
 cd "$out"
 for pass in 1 2; do
   pdflatex -interaction=nonstopmode -halt-on-error triples.tex > transcript || { tail -n 30 transcript; exit 1; }
 done
 if grep -Ei 'warning|overfull' transcript; then exit 1; fi
)
cp "$out/triples.pdf" triples.pdf
sha256sum triples.pdf
