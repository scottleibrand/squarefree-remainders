"""Verify the schedules obtained from the pricing experiments or run the Java check."""

import argparse
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
KIT = HERE.parent / "charging"
sys.path.insert(0, str(KIT))
import check

# Keep a single source for all witness parameters.
from plans import RECIPES

SHIFTS = {name: spec[0] for name, spec in RECIPES.items()}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--java", nargs=2, metavar=("UPSTREAM", "DEPS"))
    args = cli.parse_args()
    for label, shifts in SHIFTS.items():
        filename = HERE / "plans" / (label + ".csv")
        family = label.split("-")[0]
        options = []
        check.CASES[label] = 21
        check.SHIFTS[label] = shifts
        if "paper" in label:
            check.PAPER_ONLY.add(label)
            options.append("--paper-grid")
        lines = check.LINES[family]
        mult = [len(v) for v in check.departures(lines, shifts).values()]
        moved = sum(n for n, d in zip(mult, shifts, strict=True) if d)
        cost = sum(n * abs(d) for n, d in zip(mult, shifts, strict=True))
        print(check.verify(label, filename), flush=True)
        print(
            "shifts",
            *shifts,
            "changed lines",
            8 - shifts.count(0),
            "departures",
            moved,
            "absolute minutes",
            cost,
            flush=True,
        )
        if args.java:
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(KIT / "java.py"),
                    *args.java,
                    "--plan",
                    str(filename),
                    "--family",
                    family,
                    "--hours",
                    "7",
                    "--shifts=" + ",".join(map(str, shifts)),
                    *options,
                ],
                check=True,
            )


if __name__ == "__main__":
    main()
