"""Compile both proof trees in isolation and check every advertised axiom report."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

root = Path(__file__).resolve().parent
source = root / "lean"
modules = (root / "modules").read_text().split()
if len(set(modules)) != len(modules) or set(modules) != {p.stem for p in source.glob("*.lean")}:
    raise SystemExit("Module list does not match sources")
with TemporaryDirectory() as temp:
    env = dict(os.environ)
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([temp] + paths)
    cmd = ["lean", "-j3", "-DwarningAsError=true"]
    for i, name in enumerate(modules, 1):
        print(i, name, flush=True)
        subprocess.run(cmd + ["-o", str(Path(temp) / (name + ".olean")), name + ".lean"],
                       cwd=source, env=env, check=True)
    audit = subprocess.check_output(cmd + ["Audit.lean"], cwd=root, env=env, text=True)
    print(audit, end="")
    if audit != (root / "expected.txt").read_text():
        raise SystemExit("Unexpected axiom report")
