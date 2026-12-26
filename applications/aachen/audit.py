"""Cross-check all schedules by contiguous segments, without iterating charge levels."""

import csv
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from overnight.check import jobs

BASE = Path(__file__).resolve().parent
ORDER = ("14", "16", "46", "24", "3A", "3B", "13A", "13B")


def audit(folder, path):
    source, h, *opts = path.stem.split("-")
    H = int(h[:-1]) * 60
    rate = H if folder != "overnight" else 0
    original = jobs("table" if source == "table" else "code")
    names = ORDER[:5] if source == "five" else ORDER
    intended = defaultdict(list)
    for l, s, t in original:
        if l in names:
            intended[l].append((s, t))
    observed = defaultdict(list)
    duties = defaultdict(list)
    with path.open() as stream:
        rows = csv.reader(stream)
        assert next(rows) == [
            "bus",
            "line",
            "departure_min",
            "arrival_min",
            "battery_end_min",
        ]
        for b, l, s, t, v in rows:
            observed[l].append((int(s), int(t)))
            duties[int(b)].append((int(s), int(t), Fraction(v)))
    assert set(observed) == set(names) and set(duties) == set(range(1, len(duties) + 1))
    offsets = []
    for l in names:
        delta = min(observed[l])[0] - min(intended[l])[0]
        assert sorted(observed[l]) == [(s + delta, t + delta) for s, t in intended[l]]
        assert not delta % 5 and abs(delta) <= 10
        if not any(opt.startswith("paper") for opt in opts):
            assert 2 * abs(delta) <= intended[l][1][0] - intended[l][0][0]
        offsets.append(delta)
    assert bool(any(offsets)) == bool(opts)
    # The paper's transfer lines have period 30 or 60 with receiving period 30.
    for x, y in [("14", "24"), ("16", "24"), ("24", "14")]:
        wait = (min(observed[y])[0] - min(observed[x])[1]) % 30
        assert 5 <= wait <= 15
    # For a contiguous segment i..j the deficit at j cannot be smaller
    # than its own net consumption, even if the bus started i completely full.
    # Equality holds for the segment beginning at the most recent full start.
    minimum = H * 180
    gap = 1440
    for trips in duties.values():
        ends = [0]
        for j, (s, t, v) in enumerate(trips):
            if j:
                gap = min(gap, s - trips[j - 1][1])
            ends.append(ends[-1] + t - s)
            deficit = max(
                (180 + rate) * (ends[-1] - ends[i]) - rate * (t - trips[i][0])
                for i in range(j + 1)
            )
            battery = 180 * H - deficit
            assert 0 <= battery <= 180 * H and abs(battery - v * 180) <= Fraction(
                9, 10**9
            )
            minimum = min(minimum, battery)
    assert gap >= 0
    print(
        folder,
        path.stem,
        len(duties),
        "buses",
        sum(map(len, duties.values())),
        "trips",
        "min gap",
        gap,
        "min reserve",
        Fraction(minimum, 180),
        "shifts",
        *offsets,
    )


if __name__ == "__main__":
    assert __debug__
    for folder in ["overnight", "charging", "retiming", "tariffs"]:
        path = (
            Path(sys.argv[1])
            if len(sys.argv) > 1 and folder == "charging"
            else BASE / folder
        )
        plans = sorted((path / "plans").glob("*.csv"))
        assert plans, folder
        for f in plans:
            audit(folder, f)
