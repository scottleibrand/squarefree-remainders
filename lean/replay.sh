#!/bin/bash
set -eu
cd "$(dirname "$0")"
new=$(mktemp -d)
export LEAN_PATH="$new:${LEAN_PATH:-}"
lean --version
for f in Pratt Rare Basic Coverage Small Construct $(cat parts7.txt parts14.txt) Finish Results;do
  echo "$f"
  lean -j1 -DwarningAsError=true -o "$new/$f.olean" "$f.lean"
done
