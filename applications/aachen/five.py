"""Small independent certificate for the five-line example. Python 3, no dependencies."""
from collections import Counter, defaultdict
from csv import DictReader
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")

# First departure, cutoff, headway and duration in minutes in ScheduleGenerator.
lines = {"14": (371, 1391, 30, 95), "16": (362, 1202, 60, 111),
         "46": (392, 1232, 60, 130), "24": (450, 1260, 30, 60),
         "3A": (337, 1481, 15, 40)}
expected = Counter()
required = []
for line, (first, end, step, d) in lines.items():
    starts = range(first, end + 1, step)
    expected.update((line, s, s + d) for s in starts)
    # For d minutes of driving, a virtual job lasts 2d. Its start lies
    # between s and s+180-d. Minimum overlap is at one of these endpoints.
    def overlap(t):
        return max(0, min(1373, t + 2*d) - max(540, t))
    # The two endpoint overlaps have integer breakpoints. On each unit
    # interval their minimum is concave, as is the sum over the line.
    required.append(min(sum(min(overlap(s+q), overlap(s+q+180-d))
                            for s in starts) for q in range(-30, 31)))
assert sum(required) == 17260 > 20 * (1373-540)

duties = defaultdict(list)
seen = Counter()
with (Path(__file__).parent / "charging/plans/five-3h.csv").open() as f:
    for row in DictReader(f):
        s, t = int(row["departure_min"]), int(row["arrival_min"])
        seen[row["line"], s, t] += 1
        duties[int(row["bus"])].append((s, t, int(row["battery_end_min"])))
assert seen == expected and sum(seen.values()) == 170 and len(duties) == 21
for duty in duties.values():
    available, charge = 0, 180
    for s, t, recorded in sorted(duty):
        assert s >= available
        charge = min(180, charge+s-available) - (t-s)
        assert charge == recorded >= 0
        available = t
print("Line minima", required, "total", sum(required), "capacity of 20 buses", 20*833)
print("170 original trips covered exactly once on 21 feasible buses.")
