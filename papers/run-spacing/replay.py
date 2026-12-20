"""Run from a pinned mathlib environment with lake env python3 replay.py."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

root = Path(__file__).resolve().parent
modules = ["SpaceRows", "SpaceMass", "SpaceKernel", "SpacePermanent",
           "SpaceSmooth", "SpaceAnswer", "SpaceWeights"]
assert {p.stem for p in root.glob("*.lean")} == set(modules)
expected = (root / "expected.txt").read_text().splitlines()
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
reports = []
with TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + paths))
    for m in modules:
        print(m, flush=True)
        result = subprocess.run(["lean", "-j3", "-DwarningAsError=true", "-o",
                                 str(Path(tmp) / (m + ".olean")), m + ".lean"],
                                cwd=root, env=env, text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        reports.extend(result.stdout.splitlines())
if reports != expected:
    raise SystemExit("Axiom reports differ from expected.txt")
print("All seven reports matched.")
