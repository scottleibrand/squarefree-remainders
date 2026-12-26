"""Regenerate the six-line alternative and check every byte against the saved CSV."""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kit", type=Path, default=HERE.parent / "charging")
cli.add_argument("--exe", type=Path)
args = cli.parse_args()
sys.path.insert(0, str(args.kit))
import build
import check

label = "code-7h-six"
check.CASES[label] = 21
check.SHIFTS[label] = (10, 10, 10, 10, 0, 0, -5, -5)
recipe = (256, 2, 10000, 201799, True, 0, 0, 0, 5000, 3000)
with tempfile.TemporaryDirectory() as d:
    folder = Path(d)
    patched = folder / "patched.cpp"
    exe = args.exe or folder / "beam"
    if args.exe is None:
        subprocess.run(
            [
                "patch",
                "-s",
                "-o",
                str(patched),
                str(args.kit / "search.cpp"),
                str(HERE / "phase.patch"),
            ],
            check=True,
        )
        subprocess.run(
            ["c++", "-std=c++17", "-O3", str(patched), "-o", str(exe)], check=True
        )
    result = build.discover(exe.resolve(), label, recipe)
    out = folder / (label + ".csv")
    build.emit(label, result, out)
    assert __debug__ and out.read_bytes() == (HERE / "plans" / out.name).read_bytes()
    print(check.verify(label, out))
