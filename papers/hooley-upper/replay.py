"""Rebuild the upper-bound modules on top of a fresh Hooley 1.0.1 build.

Run the original replay.py --build-dir checked first. Pass its extracted
hooley directory to this script. Lean 4.35.0 and absolute Mathlib paths
are required, as in the original replay.
"""
from pathlib import Path
import graphlib
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile


def main():
    here = Path(__file__).resolve().parent
    root = Path(sys.argv[1]).resolve()
    base = root / (sys.argv[2] if len(sys.argv)>2 else 'checked')
    if 'version 4.35.0,' not in subprocess.check_output(['lean','--version'], text=True):
        raise RuntimeError('Lean version mismatch')
    mods = set()
    for row in (root/'lean.sha256').read_text().splitlines():
        want, name = row.split()
        p = base / Path(name).name
        if not p.with_suffix('.olean').is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != want:
            raise RuntimeError(name)
        mods.add(p.stem)
    if len(mods) != 109:
        raise RuntimeError('Expected the 109-module Hooley release')
    src = {p.stem:p for p in (here/'lean').glob('*.lean')}
    hashes = {Path(row.split()[1]).stem:row.split()[0] for row in (here/'lean.sha256').read_text().splitlines()}
    if set(hashes) != set(src) or len(src) != 16:
        raise RuntimeError("Wrong module list")
    graph = graphlib.TopologicalSorter()
    targets = set()
    for name,p in src.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != hashes[name]:
            raise RuntimeError("Digest mismatch for " + name)
        text = p.read_text()
        if name in mods or re.search(r'^\s*(?:unsafe |opaque |axiom )|\b(?:sorry|admit|native_decide)\b',text,re.M):
            raise RuntimeError(name)
        graph.add(name, *(imp for imp in re.findall(r'^import (\w+)',text,re.M) if imp not in mods and imp != 'Mathlib'))
        targets.update(('FourierCap.' if name == 'FourierCap' else 'PeakUpper.')+k for k in re.findall(r'^#print axioms ([\w.]+)',text,re.M))
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,str(base),os.environ.get('LEAN_PATH','')]))
        for name in graph.static_order():
            shutil.copyfile(src[name],Path(tmp)/src[name].name)
            out = subprocess.run(['lean','-j2','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                                 cwd=tmp,env=env,capture_output=True,text=True)
            if out.returncode or out.stderr:
                raise RuntimeError(out.stdout+out.stderr)
            print('Checked',name,flush=True)
            for line in out.stdout.splitlines():
                m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
                if not m or set(m[2].split(', '))-{'propext','Quot.sound','Classical.choice'}:
                    raise RuntimeError(line)
                targets.remove(m[1])
                print(line)
        if "--kernel" in sys.argv and not targets:
            subprocess.run([sys.executable, str(here/"kernel.py"), tmp], env=env, check=True)
    if targets:
        raise RuntimeError(targets)
    print('Passed',len(src),'additional modules')


if __name__ == '__main__':
    main()
