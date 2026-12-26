"""Verify the plans and matching lower bounds. No optimizer or external packages."""

import csv
from collections import Counter, defaultdict
from pathlib import Path

BASE = Path(__file__).resolve().parent
# Code first departure, departure cutoff, headway, round trip. Times are HHMM.
SPECS = {
    "3A": (537, 2441, 15, 40),
    "3B": (500, 2415, 15, 37),
    "13A": (701, 1929, 15, 24),
    "13B": (657, 1857, 15, 30),
    "14": (611, 2311, 30, 95),
    "16": (602, 2002, 60, 111),
    "24": (730, 2100, 30, 60),
    "46": (632, 2032, 60, 130),
}
TABLE = {**SPECS, "3A": (527, 2442, 15, 40), "13A": (701, 1931, 15, 24)}
PRICE = {24: 8, 30: 12, 37: 15, 40: 16, 60: 24, 95: 40, 111: 45, 130: 56}


def minutes(hhmm):
    h, m = divmod(hhmm, 100)
    assert 0 <= m < 60
    return 60 * h + m


def jobs(source, early=False):
    assert source in ("code", "table")
    specs = TABLE if source == "table" else SPECS
    trips = []
    for l, (first, stop, h, d) in specs.items():
        shift = -5 if l == "3A" and early else 0
        for s in range(minutes(first), minutes(stop) + 1, h):
            trips.append((l, s + shift, s + d + shift))
    assert len(trips) == (347 if source == "code" else 349)
    return trips


def max_price(prices, cap):
    best = [0]
    for t in range(1, cap + 1):
        best.append(max([0] + [p + best[t - d] for d, p in prices.items() if d <= t]))
    return best


def phase_bound(spec):
    # For any ±30 min shifts, use a line 16 departure nominally 10:02.
    # At the actual instant s, start the 15-min window at the next (or simultaneous)
    # line 14 departure u. All lines must have reached periodic steady operation.
    s = minutes(1002)
    assert (s - minutes(spec["16"][0])) % 60 == 0
    for first, stop, h, d in spec.values():
        assert minutes(first) + 30 + d <= s - 30
        assert s + 30 + 30 + 15 <= minutes(stop) - 30
    fixed = sum(d // h for first, stop, h, d in spec.values())
    extra = {l: d % h for l, (first, stop, h, d) in spec.items()}
    assert fixed == 15 and extra["16"] >= 30 + 15
    # 16 lasts throughout the window, 14 supplies its initial 5 min.
    # Every 15-min line supplies its entire residual once in any 15 min.
    assert spec["14"][2] == 30 and extra["14"] == 5
    surplus = 15 + 5 + sum(d % h for _, _, h, d in spec.values() if h == 15)
    assert surplus == 46
    return fixed + (surplus + 14) // 15


def verify(rows, trips, cap):
    buses = defaultdict(list)
    for b, l, s, t, stored in rows:
        buses[int(b)].append((l, int(s), int(t), int(stored)))
    assert set(buses) == set(range(1, len(buses) + 1))
    actual = Counter((l, s, t) for group in buses.values() for l, s, t, e in group)
    assert actual == Counter(trips)
    min_gap = 1440
    reserve = cap
    for g in buses.values():
        for i, (_, s, t, stored) in enumerate(g):
            assert s < t
            if i:
                min_gap = min(min_gap, s - g[i - 1][2])
            energy = cap - sum(b - a for _, a, b, _ in g[: i + 1])
            assert energy == stored
            reserve = min(reserve, energy)
    assert reserve >= 0 and min_gap >= 0
    return len(buses), min_gap, reserve


def check():
    small = max_price({d: p for d, p in PRICE.items() if d <= 60}, 180)
    assert [small[x] for x in (50, 69, 85, 180)] == [16, 27, 32, 72]
    assert max_price(PRICE, 180)[180] == 72
    for src, spec in (("code", SPECS), ("table", TABLE)):
        assert phase_bound(spec) == 19
        trips = jobs(src)
        total = sum(t - s for _, s, t in trips)
        price = sum(PRICE[t - s] for _, s, t in trips)
        print(src, len(trips), "trips", total, "minutes", price, "points")
        for hrs, early in [(3, False), (7, False), (16, False)] + (
            [(16, True)] if src == "table" else []
        ):
            name = f"{src}-{hrs}h" + ("-early" if early else "") + ".csv"
            with (BASE / "plans" / name).open() as f:
                reader = csv.reader(f)
                assert next(reader) == [
                    "bus",
                    "line",
                    "departure_min",
                    "arrival_min",
                    "battery_end_min",
                ]
                rows = list(reader)
            target = jobs(src, early)
            count, gap, reserve = verify(rows, target, hrs * 60)
            # One instant suffices to prove the extra bus for the printed variant.
            simultaneous = sum(s <= 512 < t for _, s, t in target)
            lower = {
                3: (price + 71) // 72,
                7: (total + 419) // 420,
                16: max(phase_bound(spec), simultaneous),
            }[hrs]
            assert count == lower
            print(
                name,
                count,
                "buses, bound",
                lower,
                "min gap",
                gap,
                "min remaining",
                reserve,
            )
            for bad in (
                rows[:-1],
                rows + rows[:1],
                [[*rows[0][:-1], "9999"]] + rows[1:],
            ):
                try:
                    verify(bad, target, hrs * 60)
                except AssertionError:
                    continue
                raise AssertionError("Accepted a corrupted schedule")
    print("21 malformed schedules rejected")


if __name__ == "__main__":
    assert __debug__
    check()
