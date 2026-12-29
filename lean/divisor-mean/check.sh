#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean "$out"/*.olean.* "$out"/*.ir "$out"/*.ir.sig; rmdir "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for name in LogSum Four; do
    lean -j2 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
lean -j2 -DwarningAsError=true --stdin <<'LEAN'
import Four
#print axioms DivisorMean.four_error
#print axioms DivisorMean.four_limit
LEAN
