"""Run an already-emitted Lean file and report process-level measurements."""
from pathlib import Path
import resource
import subprocess
import sys
from time import perf_counter

for name in sys.argv[1:]:
    if not name.isalnum():
        raise ValueError("invalid stem")
    path = Path("build")/(name+".out")
    start = perf_counter()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with path.open("w") as log:
        result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "--tstack=65536",
                                 "-o", name+".olean", name+".lean"], cwd="build",
                                stdout=log, stderr=subprocess.STDOUT)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(name, result.returncode, round(perf_counter()-start,3),
          round(after.ru_utime-before.ru_utime,3), round(after.ru_stime-before.ru_stime,3),
          flush=True)
    data = path.read_text()
    if result.returncode or 'sorryAx' in data or 'depends on axioms' not in data:
        print(data[:1500])
        raise RuntimeError(name)
    print(data.strip()[-300:], flush=True)
