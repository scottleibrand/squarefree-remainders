"""Build in a fresh directory with only the pinned Lean, Mathlib and official PNT+ sources."""
import concurrent.futures as futures
import hashlib
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
mathlib = '56a005855ea17e0b0958f73ec801ae140b0a1679'
version = sp.check_output(['lean','--version'],text=True).strip()
if 'version 4.35.0,' not in version:
    raise SystemExit(f'Expected Lean 4.35.0, found {version}')
if len(sys.argv) != 3:
    raise SystemExit('Usage: python3 replay.py MATHLIB_CHECKOUT PNT_CHECKOUT')
ml, pnt = (Path(x).resolve() for x in sys.argv[1:])
if sp.check_output(['git','-C',ml,'rev-parse','HEAD'],text=True).strip()!=mathlib:
    raise SystemExit('Wrong Mathlib checkout')
print('Lean 4.35.0, Mathlib '+mathlib,flush=True)
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp)
    sp.run([sys.executable,here/'prepare-pnt.py',pnt,root],check=True)
    for src in sorted((here/'lean').glob('*.lean')):
        (root/src.name).write_bytes(src.read_bytes())
    files={'.'.join(f.relative_to(root).with_suffix('').parts):f for f in root.rglob('*.lean')}
    deps={}
    for name,f in files.items():
        text=f.read_text()
        if re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom)\b',text):
            raise SystemExit('Review proof text of '+name)
        imports=set(re.findall(r'^import ([\w.]+)',text,re.M))
        missing={d for d in imports if not d.startswith(('Mathlib.','Batteries.')) and d not in files}
        if missing: raise SystemExit(f'Unexpected dependencies for {name}: {missing}')
        deps[name]=imports & files.keys()
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(root)]+[str(Path(d).resolve()) for d in
        env['LEAN_PATH'].split(os.pathsep) if d not in ('','.','./')])
    def build(name):
        path=files[name].relative_to(root)
        flags=['-DautoImplicit=false','-DrelaxedAutoImplicit=false'] if name.startswith('PrimeNumberTheoremAnd.') else []
        cmd=['lean','-j2',*flags,'-o',path.with_suffix('.olean'),path]
        job=sp.run(cmd,cwd=root,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if job.returncode or re.search(r'warning:|error[:(]|sorryAx|ofReduceBool',job.stdout):
            raise RuntimeError(name+'\n'+job.stdout)
        for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',job.stdout):
            if set(x.strip() for x in ax.split(','))-{'propext','Classical.choice','choice','Quot.sound'}:
                raise RuntimeError(job.stdout)
        print('checked',name,file=sys.stderr,flush=True)
        return job.stdout.strip()
    jobs={}
    logs={}
    workers=int(os.getenv('JOBS','3'))
    with futures.ThreadPoolExecutor(workers) as pool:
        while len(logs)<len(files):
            for name in sorted(files):
                if len(jobs)<workers and name not in jobs and name not in logs and deps[name]<=logs.keys():
                    jobs[name]=pool.submit(build,name)
            if not jobs: raise SystemExit('Dependency cycle')
            futures.wait(jobs.values(),return_when=futures.FIRST_COMPLETED)
            for name in list(jobs):
                if jobs[name].done():logs[name]=jobs.pop(name).result()
    for name,result in sorted(logs.items()):
        print(hashlib.sha256(files[name].read_bytes()).hexdigest(),name)
        if result:print(result)
    if "'StefPrime.discrete' depends on axioms:" not in logs['StefPNT']:
        raise SystemExit('Missing main axiom report')
    for name in ('upper_verified','fromBallot'):
        if f"'StefPrime.{name}' depends on axioms:" not in logs['StefSharpUpper']:
            raise SystemExit('Missing axiom report for '+name)
    for name in ('ballot_verified','matching_order'):
        if f"'StefPrime.{name}' depends on axioms:" not in logs['StefComplete']:
            raise SystemExit('Missing final axiom report for '+name)
    print('Checked',len(files),'modules. Unconditional theorem: StefPrime.matching_order.')
