"""Independent integer verifier for the opportunity-charging certificates."""

import csv
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Line, first departure, last departure cutoff, headway, duration in minutes.
# Taken from ScheduleGenerator.roundtrips_Aachen. The final generated departure
# can be earlier than the cutoff because starts advance by a whole headway.
CODE = [
    ("14", 371, 1391, 30, 95),
    ("16", 362, 1202, 60, 111),
    ("46", 392, 1232, 60, 130),
    ("24", 450, 1260, 30, 60),
    ("3A", 337, 1481, 15, 40),
    ("3B", 300, 1455, 15, 37),
    ("13A", 421, 1169, 15, 24),
    ("13B", 417, 1137, 15, 30),
]
TABLE = CODE.copy()
TABLE[4] = ("3A", 327, 1482, 15, 40)
TABLE[6] = ("13A", 421, 1171, 15, 24)
LINES = {"code": CODE, "table": TABLE, "five": CODE[:5]}
WINDOW = {"five": (540, 1373), 180: (511, 1337), 420: (465, 1366)}
SHIFTS = {
    "table-7h-paper": (10, 10, 10, 10, 0, 0, -10, -10),
    "code-7h-shift": (10, 10, 10, 10, -5, 0, -5, -5),
}
CASES = {
    "five-3h": 21,
    "code-3h": 31,
    "table-3h": 31,
    "code-7h": 22,
    "table-7h": 22,
    "code-7h-shift": 21,
    "table-7h-paper": 21,
    "code-16h": 19,
    "table-16h": 20,
}
PAPER_ONLY = {"table-7h-paper"}


def require(test, why):
    if not test:
        raise ValueError(why)


def departures(lines, shifts):
    return {
        name: [(s + z, s + z + d) for s in range(first, last + 1, h)]
        for (name, first, last, h, d), z in zip(lines, shifts, strict=True)
    }


def transfers(lines, service):
    """Test actual transfer eligibility in the Java operational window."""
    start = max(first for _, first, _, _, _ in lines)
    end = min(last - h for _, _, last, h, _ in lines)
    original = departures(lines, [0] * len(lines))

    def waits(sched, x, y):
        return [
            min((t - b for t, _ in sched[y] if t >= b), default=10**6)
            for a, b in sched[x]
            if a >= start and b <= end
        ]

    pairs = arrivals = 0
    for x in original:
        for y in original:
            if x != y and max(waits(original, x, y)) <= 15:
                moved = waits(service, x, y)
                require(bool(moved) and max(moved) <= 15, f"{x} to {y}")
                pairs += 1
                arrivals += len(moved)

    for x, y in [("14", "24"), ("16", "24"), ("24", "14")]:
        moved = waits(service, x, y)
        require(
            bool(moved) and 5 <= min(moved) <= max(moved) <= 15, f"paper {x} to {y}"
        )
    return pairs, arrivals


def bound(lines, B, a, b, radius):
    # Units are 1/D minute. All possible slope changes in a per-line price
    # occur at integer shifts for equal rates. For unequal rates, take the
    # minimum over reduced rational shifts, including all possible breakpoints.
    from math import gcd

    D = B // gcd(B, 180)
    H = 180 // gcd(B, 180)
    span = D * (b - a)
    prices = []
    for _, lo, hi, h, d in lines:

        def line_price(z, d=d, lo=lo, hi=hi, h=h):
            return sum(
                max(
                    0,
                    min(
                        (D + H) * d,
                        span,
                        (s - a) * D + z + (D + H) * d,
                        (b - s) * D - z - (B - d) * H,
                    ),
                )
                for s in range(lo, hi + 1, h)
            )

        # These windows span every full release-to-deadline distance. Rising and
        # falling ramps are separated by a plateau. Their endpoints are ticks.
        require(span >= D * (d + 180), "short window")
        prices.append(min(line_price(z) for z in range(-radius * D, radius * D + 1)))
    return prices, span, (sum(prices) + span - 1) // span


def verify(label, file):
    family = label.split("-")[0]
    lines = LINES[family]
    B = 60 * int(label.split("-")[1].removesuffix("h"))
    shifts = SHIFTS.get(label, [0] * len(lines))
    for z, (_, _, _, h, _) in zip(shifts, lines, strict=True):
        require(z % 5 == 0 and abs(z) <= 10, "paper grid")
        require(label in PAPER_ONLY or abs(2 * z) <= h, "half-headway")
    byline = departures(lines, shifts)
    expected = {(name, s, t) for name, tr in byline.items() for s, t in tr}
    pairs, arrivals = transfers(lines, byline)
    buses = defaultdict(list)
    count = len(expected)
    require(count == {"code": 347, "table": 349, "five": 170}[family], "input count")
    with file.open(newline="") as stream:
        reader = csv.DictReader(stream)
        require(
            reader.fieldnames
            == ["bus", "line", "departure_min", "arrival_min", "battery_end_min"],
            "schema",
        )
        for row in reader:
            bus = int(row["bus"])
            name, s, t = row["line"], int(row["departure_min"]), int(row["arrival_min"])
            require((name, s, t) in expected, f"unknown or duplicate {name} {s} {t}")
            expected.remove((name, s, t))
            buses[bus].append((s, t, Fraction(row["battery_end_min"])))
    require(not expected, "unserved trip")
    require(set(buses) == set(range(1, CASES[label] + 1)), "fleet mismatch")

    min_charge = B * 180
    min_gap = 1440
    overnight = 1440 * B
    for rows in buses.values():
        e = None
        charge = B * 180
        for s, t, printed in rows:
            if e is not None:
                require(s >= e, "overlap or unordered bus")
                min_gap = min(min_gap, s - e)
                charge = min(B * 180, charge + (s - e) * B)
            charge -= 180 * (t - s)
            require(charge >= 0, "depleted")
            require(
                abs(printed - Fraction(charge, 180)) <= Fraction(1, 10**10),
                "wrong charge",
            )
            e = t
            min_charge = min(min_charge, charge)
        overnight = min(overnight, (rows[0][0] + 1440 - e) * B + charge - 180 * B)
    require(overnight >= 0, "same bus cannot restart full at modeled recharge rate")
    peak = max(
        sum(s <= x < t for tr in byline.values() for s, t in tr)
        for row in byline.values()
        for x, _ in row
    )
    lo = peak
    if B < 960:
        a, b = WINDOW["five" if family == "five" else B]
        lo = max(lo, bound(lines, B, a, b, 30 if label in SHIFTS else 0)[2])
    require(lo == len(buses), "fixed timetable lacks matching bound")
    start = min(tr[0][0] for tr in byline.values())
    end = max(tr[-1][1] for tr in byline.values())
    return (
        f"{label}  {count} trips, {lo} buses, span [{start},{end}), transfers {pairs}/{arrivals}, "
        f"min wait {min_gap}, min charge {Fraction(min_charge, 180)}, overnight slack {Fraction(overnight, B)}"
    )


def main():
    for family, B in [
        ("five", 180),
        ("code", 180),
        ("table", 180),
        ("code", 420),
        ("table", 420),
    ]:
        a, b = WINDOW["five" if family == "five" else B]
        for radius in [0, 30]:
            prices, span, lo = bound(LINES[family], B, a, b, radius)
            print(
                f"{family} {B}min ±{radius} [{a},{b}] {prices}  {sum(prices)}/{span} -> {lo}"
            )
            require(
                lo
                == {("five", 180): 21, ("code", 180): 31, ("table", 180): 31}.get(
                    (family, B), 21 if radius else 22
                ),
                "unexpected bound",
            )
    for label in CASES:
        print(verify(label, HERE / "plans" / (label + ".csv")))


if __name__ == "__main__":
    main()
