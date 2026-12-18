#!/bin/bash
set -eu
cd "$(dirname "$0")"
for f in "$@"; do
  echo "$f"
  lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
