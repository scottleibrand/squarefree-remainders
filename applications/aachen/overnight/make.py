"""Build battery-only bus assignments for the Aachen timetable."""

import csv
import random
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
KINDS = (130, 111, 95, 60, 40, 37, 30, 24)
PATTERNS = {
    # Number of buses and multiplicities of each duration in KINDS.
    "code": [
        (15, "00000410"),
        (1, "00001211"),
        (16, "00013000"),
        (9, "00100021"),
        (1, "00100102"),
        (13, "00102000"),
        (12, "00110001"),
        (15, "01000110"),
        (13, "10000002"),
        (2, "10001000"),
    ],
    "table": [
        (8, "00000410"),
        (1, "00002004"),
        (15, "00002201"),
        (9, "00013000"),
        (13, "00100021"),
        (1, "00100102"),
        (2, "00102000"),
        (19, "00110001"),
        (15, "01000110"),
        (15, "10001000"),
    ],
}


def timetable(source, shift=0):
    table = source == "table"
    specs = [
        ("14", 371, 30, 95, 35),
        ("16", 362, 60, 111, 15),
        ("46", 392, 60, 130, 15),
        ("24", 450, 30, 60, 28),
        ("3A", (327 if table else 337) + shift, 15, 40, 78 if table else 77),
        ("3B", 300, 15, 37, 78),
        ("13A", 421, 15, 24, 51 if table else 50),
        ("13B", 417, 15, 30, 49),
    ]
    return sorted(
        (s + i * h, s + i * h + d, l) for l, s, h, d, n in specs for i in range(n)
    )


def longest(trips, count):
    # Earliest departure first, break ties by arrival then by line.
    buses = [[] for _ in range(count)]
    totals = [0] * count
    for trip in trips:
        a, b, _ = trip
        i = min(
            (i for i, route in enumerate(buses) if not route or route[-1][1] <= a),
            key=totals.__getitem__,
        )
        totals[i] += b - a
        buses[i].append(trip)
    return buses


def templates(source, trips, limit):
    left = Counter(b - a for a, b, _ in trips)
    if limit == 180:
        slots = []
        for n, counts in PATTERNS[source]:
            for i in range(n):
                route = []
                for d, c in zip(KINDS, counts, strict=True):
                    add = min(left[d], int(c))
                    route.extend([d] * add)
                    left[d] -= add
                slots.append(route)
        assert not +left
        return slots
    assert limit == 420
    slots = [[] for _ in range(42)]
    for d in KINDS:
        for k in range(left[d]):
            min(slots, key=sum).append(d)
    # Improve energy balance by exchanging one trip on a heavy and light bus.
    while sum(route := max(slots, key=sum)) > limit:
        x, y, i = min(
            (max(sum(route) - x + y, sum(r) + x - y), x, y, i)
            for i, r in enumerate(slots)
            if r != route
            for x in route
            for y in r
        )[1:]
        other = slots[i]
        old = sum(route)
        route.remove(x)
        other.remove(y)
        route.append(y)
        other.append(x)
        assert max(sum(route), sum(other)) < old
    return slots


def populate(trips, slots, seed=42):
    # Resolve remaining overlaps by exchanges only within one line.
    rng = random.Random(seed)
    groups = {d: [t for t in trips if t[1] - t[0] == d] for d in KINDS}
    for g in groups.values():
        rng.shuffle(g)
    buses = [[groups[d].pop() for d in row] for row in slots]

    def conflicts(bus):
        return sum(
            a[0] < b[1] and b[0] < a[1] for j, b in enumerate(bus) for a in bus[:j]
        )

    for r in range(4000):
        c = [conflicts(g) for g in buses]
        if not sum(c):
            return [sorted(g) for g in buses], r
        i = rng.choice([k for k, x in enumerate(c) if x])
        p = buses[i]
        a, b = rng.choice(
            [
                (a, b)
                for j, b in enumerate(p)
                for a in p[:j]
                if a[0] < b[1] and b[0] < a[1]
            ]
        )
        u = rng.choice([a, b])
        j = p.index(u)
        choices = []
        for k, q in enumerate(buses):
            if i == k:
                continue
            for h, v in enumerate(q):
                if u[2] != v[2]:
                    continue
                p[j], q[h] = v, u
                choices.append(
                    (conflicts(p) + conflicts(q) - c[i] - c[k], rng.random(), k, h)
                )
                p[j], q[h] = u, v
        delta, _, k, h = min(choices)
        if delta <= 0 or rng.random() < 0.05:
            p[j], buses[k][h] = buses[k][h], p[j]
    raise RuntimeError("No schedule found")


def run(folder):
    folder.mkdir(exist_ok=True, parents=True)
    for source in ("code", "table"):
        for h, shift in [(3, 0), (7, 0), (16, 0)] + (
            [(16, -5)] if source == "table" else []
        ):
            trips = timetable(source, shift)
            if h < 16:
                slots = templates(source, trips, 60 * h)
                buses, r = populate(trips, slots)
            else:
                buses = longest(trips, 19 + (source == "table" and shift == 0))
                r = 0
            totals = [sum(b - a for a, b, _ in g) for g in buses]
            assert max(totals) <= 60 * h
            out = folder / (f"{source}-{h}h" + ("-early" if shift else "") + ".csv")
            with out.open("w") as f:
                w = csv.writer(f, lineterminator="\n")
                w.writerow(
                    ("bus", "line", "departure_min", "arrival_min", "battery_end_min")
                )
                for i, g in enumerate(buses, 1):
                    available = h * 60
                    for a, b, l in g:
                        available -= b - a
                        w.writerow((i, l, a, b, available))
            print(
                out.name,
                "trips",
                len(trips),
                "minutes",
                sum(totals),
                "buses",
                len(buses),
                "max",
                max(totals),
                "conflict rounds",
                r,
            )


if __name__ == "__main__":
    run(HERE / "plans")
