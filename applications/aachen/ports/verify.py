"""Check a finite charger extension with exact arithmetic and no solver."""

import csv
import runpy
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "tariffs"
PLANS = runpy.run_path(str(BASE / "plans.py"))
ORIGINAL = runpy.run_path(str(HERE.parent / "charging" / "check.py"))
DAY = 1440 * 7
FULL = 1260


def lower(family):
    # Clock ticks are sevenths of a minute. One driving minute costs three
    # energy units, and one minute at a charger restores seven units.
    lines = ORIGINAL["LINES"][family]
    a, b = 441, 1251
    drive = 0
    parts = []
    for name, s, last, h, d in lines:
        starts = range(s, last + 1, h)
        drive += len(starts) * d

        def inside(z, starts=starts, d=d):
            return sum(max(0, min(t + z + d, b) - max(t + z, a)) for t in starts)

        parts.append(min(map(inside, range(-10, 11))))
    required = 3 * drive
    available = 7 * (7 * (1440 - (b - a)) + 21 * (b - a) - sum(parts))
    if available >= required:
        raise ValueError("Insufficient bound")
    print(
        family,
        "day",
        drive,
        "window",
        parts,
        sum(parts),
        "demand",
        required,
        "seven-port ceiling",
        available,
        "shortfall",
        required - available,
    )


def read_duties(path):
    work = defaultdict(list)
    with path.open(newline="") as f:
        for row in csv.DictReader(f):
            work[int(row["bus"])].append(
                (int(row["departure_min"]), int(row["arrival_min"]))
            )
    return work


def mark(load, start, duration):
    for t in range(start, start + duration):
        load[t % DAY] += 1


def verify(name):
    file = BASE / "plans" / (name + ".csv")
    PLANS["check_plan"](name, file)
    work = read_duties(file)
    sessions = {}
    with (HERE / "sessions" / file.name).open(newline="") as f:
        reader = csv.DictReader(f)
        if reader.fieldnames != ["bus", "after_trip", "start_tick", "duration_ticks"]:
            raise ValueError("session schema")
        for row in reader:
            key = int(row["bus"]), int(row["after_trip"])
            q = int(row["duration_ticks"])
            if key in sessions or q <= 0:
                raise ValueError("duplicate or empty session")
            sessions[key] = (int(row["start_tick"]), q)
    immediate = [0] * DAY
    scheduled = [0] * DAY
    count = len(sessions)
    shortest = min(q for start, q in sessions.values())
    for bus, sequence in work.items():
        charge = eager = FULL
        for j, (s, t) in enumerate(sequence, 1):
            charge -= 3 * (t - s)
            eager -= 3 * (t - s)
            if min(charge, eager) < 0:
                raise ValueError("battery depleted")
            a = t * 7
            b = sequence[j][0] * 7 if j < len(sequence) else sequence[0][0] * 7 + DAY
            start, duration = sessions.pop((bus, j), (a, 0))
            if not a <= start <= start + duration <= b:
                raise ValueError("charging outside layover")
            charge += duration
            if charge > FULL:
                raise ValueError("overcharge")
            mark(scheduled, start, duration)
            gain = min(FULL - eager, b - a)
            mark(immediate, a, gain)
            eager += gain
        if charge != FULL or eager != FULL:
            raise ValueError("cannot restart full on next day")
    if sessions or max(scheduled) > 8 or sum(scheduled) != sum(immediate):
        raise ValueError("unexpected session or load")
    print(
        name,
        "scheduled",
        max(scheduled),
        "immediate",
        max(immediate),
        "sessions",
        count,
        "shortest ticks",
        shortest,
    )


if __name__ == "__main__":
    lower("code")
    lower("table")
    for name in PLANS["RECIPES"]:
        verify(name)
