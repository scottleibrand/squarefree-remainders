#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 prove.py certificates/*.json
if [[ ${1:-} == --integer ]]; then exit 0; fi
if [[ -z "${LEAN_PATH:-}" ]]; then
  lake update
  lake exe cache get
  LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
mkdir -p build/Hughes
export LEAN_PATH="$PWD/build:$(python3 -c 'import sys,os;print(":".join(os.path.abspath(p) for p in sys.argv[1].split(":") if p))' "$LEAN_PATH")"
lean --version | grep 'version 4.35.0'
for stem in Hughes/CertKernel Check Packed; do
  lean -j1 -DwarningAsError=true -o "build/$stem.olean" "$stem.lean"
done
python3 emit.py certificates/*.json
python3 measure_lean.py Fast53 Fast59 Fast61 Fast67 Fast71 Fast73 Fast79 Fast83 Fast89
python3 narrow.py
(cd build && lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Defs.olean Defs.lean)
lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o build/Bridge.olean Bridge.lean | tee build/bridge.txt
cmp build/bridge.txt records/bridge.txt
