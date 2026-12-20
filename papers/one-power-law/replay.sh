#!/usr/bin/env bash
# Run inside a clean extraction of OnePowerLaw.zip.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--all" ) ]]; then
    echo "Usage: bash replay.sh [--all]" >&2
    exit 2
fi
root=$PWD
sha256sum --check --quiet SHA256SUMS
if [[ -z "${LEAN_PATH:-}" ]]; then
    lake update
    lake exe cache get
    LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
LEAN_PATH=$(python3 -c 'from os.path import abspath; import sys; print(":".join(abspath(p) for p in sys.argv[1].split(":") if p))' "$LEAN_PATH")
export LEAN_PATH="$root/lean:$LEAN_PATH"
lean --version | grep 'version 4.35.0'
cd lean
while read -r mod; do
    mod=$(printf "%s" "$mod" | tr . /)
    echo "$mod"
    lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done < ../modules
cd "$root"
if [[ $# -eq 1 ]]; then
    python3 audit.py --all check
else
    python3 audit.py
fi
