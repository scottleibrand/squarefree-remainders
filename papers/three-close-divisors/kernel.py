"""Optional independent kernel check after replay. Run in the same Lean environment."""
import json, os, subprocess as sp, sys
from pathlib import Path
import hashlib
targets = ['TripleCount.'+t for t in
    ('threeDivisorRemainder','measuredError','threeDivisorLaw','measuredLimit','positiveTerms','beyondPowers',
    'coefficientRanges','uniformBand','decimalIntervals','Endpoint.expansion','rootUnique','matched','matchedStrict','matchedDelta','jointArithmetic')]
src = Path(sys.argv[1]).resolve()
env = os.environ.copy()
env['LEAN_PATH'] = str(src)+os.pathsep+env['LEAN_PATH']
out = src/'sharp.ndjson'
print(sp.check_output(['lean','--version'],text=True).strip(),flush=True)
with out.open('wb') as f:
    sp.run(['leanexport','ReleaseSharp','--',*targets],cwd=src,env=env,stdout=f,check=True)
with out.open('rb') as f:
    print(json.loads(f.readline())['meta'],flush=True)
    f.seek(0)
    h = hashlib.sha256()
    while b := f.read(2**20):
        h.update(b)
    print(out.stat().st_size, 'bytes, sha256',h.hexdigest(),flush=True)
cfg = src/'sharp.json'
cfg.write_text(json.dumps({'export_file_path':str(out),
    'permitted_axioms':['propext','Classical.choice','Quot.sound'],
    'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,
    'pp_declars':targets,'pp_to_stdout':True,'pp_options':{'proofs':False},
    'print_success_message':True}))
report = sp.check_output(['nanoda_bin',str(cfg)],cwd=src,env=env,text=True)
print(report,flush=True)
if any(name not in report for name in targets) or 'declarations with no errors' not in report:
    raise SystemExit('Incomplete kernel report')
