"""Cross-check our exported theorem with the kernels distributed with Lean 4.35.

Run on the proof you just compiled in a trusted working directory. For untrusted
files, use a disposable sandbox or Lake's own sandboxed check instead.
"""
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

root = Path.cwd()
export = root/'pair.ndjson'
config = root/'nanoda.json'
config.write_text(json.dumps({
    'use_stdin': False, 'export_file_path': str(export),
    'permitted_axioms': ['propext','Classical.choice','Quot.sound'],
    'unpermitted_axiom_hard_error': True, 'num_threads': 2,
    'nat_extension': True, 'string_extension': True}))
checks = {
    'leanchecker': ['--silent','--from-export',str(export)],
    'lean4lean': ['--import',str(export)],
    'nanoda_bin': [str(config)],
    'leanchecker-paranoid': ['--silent','--from-export',str(export)],
    'con-leche': [str(export)], 'con-ron': [str(export)],
}
failed=[]
for name in sys.argv[1:] or list(checks):
    print('Start',name,flush=True)
    start=monotonic()
    with (root/(name+'.log')).open('w') as out:
        result=subprocess.run([name,*checks[name]],stdout=out,stderr=subprocess.STDOUT)
    print(name, 'exit', result.returncode, round(monotonic()-start,1),'seconds', flush=True)
    if result.returncode:
        failed.append(name)
if failed:
    raise SystemExit('Check logs for '+', '.join(failed))
