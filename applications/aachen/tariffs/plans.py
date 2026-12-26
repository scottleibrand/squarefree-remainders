"""Seven-hour charging certificates, using the independent timetable checker."""

import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parent
# Name maps to shifts in generator order, reverse traversal, beam score exponent.
# The five-minute example translates the two-line example, including all duties.
RECIPES = {
    "code-7h-strict4-frontier": ((10, 5, 5, 10, 0, 0, 0, 0), False, 1),
    "table-7h-paper5-fewest": ((10, 10, 5, 10, 0, 0, 0, -10), True, 1),
    "code-7h-paper2-fewest": ((0, 0, 10, 0, 0, 0, 0, -10), True, 1),
    "code-7h-paper2-line-minutes": ((0, 0, 0, 0, 0, 0, -5, -10), True, 1),
    "code-7h-strict4-minutes": ((5, 0, 10, 5, 0, 0, 0, -5), False, 1),
    "code-7h-strict4-fewest": ((10, 10, 10, 10, 0, 0, 0, 0), True, 1),
    "code-7h-radius5-four": ((5, 0, 0, 5, 0, 0, -5, -5), True, 1),
    "code-7h-paper2": ((0, 0, 0, 0, 0, 0, -10, -10), False, 1.2),
    "code-7h-strict4": ((10, 10, 0, 10, 0, 0, 0, -5), True, 0.5),
    "code-7h-radius5": ((5, 5, 5, 5, 5, 5, -5, -5), False, 1.2),
    "table-7h-strict6": ((10, 10, 10, 10, 0, 0, -5, -5), False, 0.5),
    "table-7h-strict8": ((10, 10, 10, 10, 5, -5, -5, -5), False, 0.9),
}


def check_plan(name, path):
    model = runpy.run_path(str(ROOT.parent / "charging" / "check.py"))
    model["CASES"][name] = 21
    model["SHIFTS"][name] = RECIPES[name][0]
    if "-paper" in name:
        model["PAPER_ONLY"].add(name)
    return model["verify"](name, Path(path))


if __name__ == "__main__":
    for name in RECIPES:
        print(check_plan(name, ROOT / "plans" / (name + ".csv")))
