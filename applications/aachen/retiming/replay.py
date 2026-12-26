"""Recreate retiming plans and check every byte against the saved CSVs."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "charging"))
import build
import check

# Family, shift vector, then width, shape, noise, seed, price, pressure, phase.
CASES = {
    "code-7h-six": (
        (10, 10, 10, 10, 0, 0, -5, -5),
        (256, 2, 10000, 201799, 5000, 3000, 1000),
    ),
    "code-7h-five": (
        (10, 10, 0, 10, 0, 0, -5, -5),
        (512, 2, 10000, 224882, 3000, 3000, 2000),
    ),
    "code-7h-paper-three": (
        (0, 0, 10, 0, 0, 0, -10, -10),
        (128, 3, 7500, 412221, 5000, 10000, 1000),
    ),
    "table-7h-paper-five": (
        (10, 10, 0, 10, 0, 0, -10, -10),
        (128, 1, 10000, 591325, 4000, 2000, 2000),
    ),
}


def replay(folder, exe, run):
    if run and exe is None:
        patched = folder / "patched.cpp"
        exe = folder / "beam"
        subprocess.run(
            [
                "patch",
                "-s",
                "-o",
                str(patched),
                str(HERE.parent / "charging/search.cpp"),
                str(HERE / "phase.patch"),
            ],
            check=True,
        )
        subprocess.run(
            ["c++", "-std=c++17", "-O3", str(patched), "-o", str(exe)], check=True
        )
    for label, (delta, details) in CASES.items():
        check.CASES[label] = 21
        check.SHIFTS[label] = delta
        if "paper" in label:
            check.PAPER_ONLY.add(label)
        saved = HERE / "plans" / (label + ".csv")
        print(check.verify(label, saved), flush=True)
        if run:
            width, shape, noise, seed, price, pressure, phase = details
            os.environ["AACHEN_WEIGHT"] = str(phase)
            recipe = (width, shape, noise, seed, True, 0, 0, 0, price, pressure)
            result = build.discover(exe.resolve(), label, recipe)
            out = folder / saved.name
            build.emit(label, result, out)
            check.require(out.read_bytes() == saved.read_bytes(), "changed schedule")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--exe", type=Path)
    cli.add_argument("--verify-only", action="store_true")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as d:
        replay(Path(d), args.exe, not args.verify_only)
