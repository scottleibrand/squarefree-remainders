"""Recreate the two short price tables in the five-line necessity proof."""

from itertools import product

from screen import GRID, prices


def possible(d):
    # Wait bounds for 14 → 24, 16 → 24 and 24 → 14.
    u, v, w = d
    return all(5 <= value % 30 <= 15 for value in (14 + w - u, 7 + w - v, 11 + u - w))


def check():
    if not __debug__:
        raise ValueError("Enable Python assertions")
    groups = [d for d in product(GRID, repeat=3) if possible(d)]
    assert set(groups) == {
        (a, b, a) for a, b in product(GRID, repeat=2) if a - b in (0, 5)
    }
    candidates = [
        (a, b, h, c, i, j, k, l)
        for a, b, c in groups
        for h, i, j, k, l in product(GRID, repeat=5)
        if (a, b, h, c, i, j, k, l).count(0) >= 4
    ]
    assert len(candidates) == 3229
    print("Candidates at most four changed lines", len(candidates))
    for q, a, b in [(3, 327, 960), (6, 327, 963)]:
        costs, cap = prices("table", q, a, b)
        base = sum(row[0] for row in costs)
        relief = [{z: row[0] - row[z] for z in GRID} for row in costs]
        print(
            "Phase",
            q,
            "window",
            a,
            b,
            "capacity",
            cap,
            "baseline",
            base,
            "need",
            base - cap,
        )
        for ident, row in zip(
            ("14", "16", "46", "24", "3A", "3B", "13A", "13B"), relief, strict=True
        ):
            print(ident, *(row[z] for z in GRID))
        vals = [
            (sum(row[z] for row, z in zip(relief, v, strict=True)), v)
            for v in candidates
        ]
        print("Best savings", max(val for val, _ in vals))
        candidates = [v for val, v in vals if val >= base - cap]
        print("Left", candidates)
        if q == 3:
            assert candidates == [(10, 10, 0, 10, 0, 0, 0, -10)]
    assert not candidates


if __name__ == "__main__":
    check()
