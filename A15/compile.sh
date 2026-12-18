#!/bin/bash
set -eu
cd "$(dirname "$0")"
mkdir -p build/obj
export LEAN_PATH="$PWD/build/obj:$PWD/../lean:${LEAN_PATH:-}"
lean --version
python3 - <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,os
def check(name):
    src='pilot/Next.lean' if name=='Next' else f'lean/{name}.lean'
    print(name,flush=True)
    subprocess.run(['lean','-j1','-DwarningAsError=true','-o',f'build/obj/{name}.olean',src],check=True)
modules=Path('lean/modules.txt').read_text().splitlines()
if modules[:2]!=['Next','Extra'] or modules[-1]!='Minimum15':raise ValueError(modules)
check('Next')
check('Extra')
with ThreadPoolExecutor(max_workers=int(os.environ.get('PROOF_JOBS','3'))) as pool:
    list(pool.map(check,modules[2:-1]))
check('Minimum15')
PY
