"""Verify all seven-hour line-shift eliminations by exact integer accounting."""

import json
import runpy
from collections import Counter
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = runpy.run_path(str(HERE.parent / "charging" / "check.py"))
GRID = (-10, -5, 0, 5, 10)


def prices(family, q, a, b):
    """Price each shifted line by compulsory virtual work in this window."""
    if not (all(type(x) is int for x in (q, a, b)) and -1 <= q <= 9 and a < b):
        raise ValueError("bad window")
    if q == -1:
        a, b = 7 * a, 7 * b

    def one(s, d):
        r, e, length = 7 * s, 7 * (s + d + 180), 10 * d
        if q != -1:
            r, e, length = (r + q) // 10, (e + q) // 10, d
        return max(0, length - max(0, a - r) - max(0, e - b))

    table = []
    for _, first, last, h, d in MODEL["LINES"][family]:
        table.append(
            {z: sum(one(s + z, d) for s in range(first, last + 1, h)) for z in GRID}
        )
    return table, 21 * (b - a)


def vectors(family):
    """Enforce necessary waits on just three pairs. Other waits can only filter."""
    lines = MODEL["LINES"][family]
    original = {l: (s, h, d) for l, s, _, h, d in lines}
    ids = {l: i for i, (l, *_) in enumerate(lines)}
    arcs = []
    for x, y in [("14", "24"), ("16", "24"), ("24", "14")]:
        s, h, d = original[x]
        u, H, _ = original[y]
        if h % H:
            raise ValueError("variable transfer")
        arcs.append((ids[x], ids[y], (u - s - d) % H, H))
    windows = json.loads((HERE / "windows.json").read_text())[family]
    costs = [prices(family, *w) for w in windows]
    visits = Counter()
    left = {k: [] for k in ("printed rules", "both", "Java")}
    for v in product(GRID, repeat=8):
        waits = [(t + v[j] - v[i]) % h for i, j, t, h in arcs]
        if max(waits) > 15:
            continue
        paper = min(waits) >= 5
        cap = all(abs(2 * z) <= h for z, (_, _, _, h, _) in zip(v, lines, strict=True))
        allowed = {"printed rules": paper, "both": paper and cap, "Java": cap}
        visits.update(name for name, ok in allowed.items() if ok)
        if not (paper or cap):
            continue
        # Stop at the first overload. Values are exact integers throughout.
        for tab, capacity in costs:
            if sum(row[z] for row, z in zip(tab, v, strict=True)) > capacity:
                break
        else:
            for key, yes in allowed.items():
                if yes:
                    left[key].append(v)
    return visits, left


def main():
    directory = HERE.parent / "tariffs" / "check.py"
    excluded = runpy.run_path(str(directory))["certified"]()
    print(
        f"Inputs per timetable {len(GRID) ** 8}. Extra verified exclusions {len(excluded)}."
    )
    for family in ("code", "table"):
        counts, left = vectors(family)
        for name, candidates in left.items():
            after = [v for v in candidates if (family, v) not in excluded]
            hist = Counter(8 - v.count(0) for v in after)
            print(
                f"{family} {name:13} transfers/grid {counts[name]}   windows {len(candidates)}   remaining {len(after)}   max shift 5 {sum(max(map(abs, v)) <= 5 for v in after)}"
            )
            print("  changed lines", dict(sorted(hist.items())))
            if family == "code":
                for v in sorted(after):
                    if 8 - v.count(0) <= (2 if name == "printed rules" else 4):
                        print("  check", *v)
            elif name == "both":
                for v in sorted(after):
                    print("  check", *v)
            if family == "table" and name == "printed rules" and min(hist) != 5:
                raise ValueError("unexpected printed timetable result")


if __name__ == "__main__":
    main()
