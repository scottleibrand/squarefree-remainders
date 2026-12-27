"""Compile only the transitive local imports, in order, in a fresh directory.
Run under lake env python3 in a mathlib v4.35.0 project. Existing source
directories are never used for generated interface files.
"""
from pathlib import Path
import os, subprocess, sys, tempfile
source = Path(__file__).resolve().parent/'lean'
seen = set()
def collect(name):
    if name in seen:
        return
    path = source/(name+'.lean')
    if not path.is_file():
        return
    for line in path.read_text().splitlines():
        if line.startswith('import '):
            for dep in line.split()[1:]:
                collect(dep)
    seen.add(name)
    order.append(name)
order = []
for target in ['DigitTail','DigitEnvelope','DigitPrice']:
    if not (source/(target+'.lean')).is_file():
        raise ValueError(target)
    collect(target)
log = [f"{len(order)} project files"]
with tempfile.TemporaryDirectory() as d:
    env = dict(os.environ)
    env["LEAN_PATH"] = d + os.pathsep + env["LEAN_PATH"]
    for name in order:
        print(name,flush=True)
        log.append(name)
        output = subprocess.check_output(["lean","-j3","-DwarningAsError=true","-R",str(source),
            "-o",str(Path(d)/(name+".olean")),str(source/(name+".lean"))], env=env, text=True)
        log.extend(output.splitlines())
if log != (source.parent/"Replay.txt").read_text().splitlines():
    raise SystemExit("Replay differs from Replay.txt")
print("All 7 modules and 8 axiom reports match.")
