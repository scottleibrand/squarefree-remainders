"""Negative and model checks. No external dependencies or solver."""

import itertools
import random
import tempfile
from math import gcd
from pathlib import Path

from check import HERE, LINES, bound, departures, require, verify


def corruption_tests():
    label = "code-3h"
    lines = (HERE / "plans" / (label + ".csv")).read_text().splitlines()
    modified = lines[1].split(",")
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "bad.csv"
        change = modified.copy()
        change[2] = str(int(change[2]) + 1)
        for variant, reason in [
            (lines[:-1], "unserved"),
            (lines + [lines[1]], "duplicate"),
            ([lines[0], ",".join(change)] + lines[2:], "unknown"),
            ([lines[0], ",".join(modified[:4] + ["-1"])] + lines[2:], "charge"),
            ([lines[0], lines[2], lines[1]] + lines[3:], "overlap"),
        ]:
            path.write_text("\n".join(variant) + "\n")
            try:
                verify(label, path)
            except ValueError as err:
                require(reason in str(err), str(err))
            else:
                raise AssertionError(f"accepted {reason}")
    print("Five corruptions rejected.")


def feasible(ts, B):
    last = 0
    charge = 180 * B
    for s, d in ts:
        require(s >= last, "constructed overlapping chain")
        charge = min(180 * B, charge + (s - last) * B) - 180 * d
        if charge < 0:
            return False
        last = s + d
    return True


def exercise():
    rng = random.Random(20261226)
    yes = no = 0
    for B in (180, 420, 960):
        D, H = B // gcd(B, 180), 180 // gcd(B, 180)
        for _ in range(2000):
            ts = []
            tick = 0
            for _ in range(rng.randrange(2, 25)):
                start = tick + rng.randrange(0, 101)
                d = rng.choice([24, 30, 37, 40, 60, 95, 111, 130])
                ts.append((start, d))
                tick = start + d
            full = 0
            virtual = True
            for s, d in ts:
                full = max(D * s, full) + (D + H) * d
                virtual &= full <= D * (s + d + 180)
            actual = feasible(ts, B)
            reverse = feasible([(tick - s - d, d) for s, d in reversed(ts)], B)
            require(actual == virtual == reverse, "virtual time or reflection mismatch")
            if not actual:
                no += 1
                continue
            yes += 1
            a = rng.randrange(tick)
            b = a + rng.randrange(311, 1201)
            # Each trip is its own line. At fixed shifts the grouping is irrelevant.
            rows = [(str(i), s, s, 1, d) for i, (s, d) in enumerate(ts)]
            prices, width, _ = bound(rows, B, a, b, 0)
            require(sum(prices) <= width, "price overclaim")
    print(
        f"Physical, virtual and reversed tests agree, {yes} feasible, {no} infeasible."
    )


def physical_controls():
    # A simple count of actual driving inside [a,b]. Available energy on
    # each vehicle is at most B initially plus B/180 times idle duration.
    for key, lines in LINES.items():
        trips = [
            row
            for service in departures(lines, [0] * len(lines)).values()
            for row in service
        ]
        delta = [0] * 1601
        for s, t in trips:
            delta[s] += 1
            delta[t] -= 1
        active = list(itertools.accumulate(delta))
        drive = [0] + list(itertools.accumulate(active))
        for B in [180] if key == "five" else [180, 420]:
            lo = 0
            for a, change in enumerate(delta):
                if change <= 0:
                    continue
                for b in range(a + 1, len(delta)):
                    if delta[b] >= 0:
                        continue
                    energy = (drive[b] - drive[a]) * (B + 180)
                    budget = B * (b - a + 180)
                    lo = max(lo, (energy + budget - 1) // budget)
            print(
                f"{key} {B}min simultaneous lower bound {max(active)}, physical energy window {lo}"
            )


if __name__ == "__main__":
    corruption_tests()
    exercise()
    physical_controls()
