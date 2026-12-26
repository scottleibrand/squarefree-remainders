"""Derive separate lower bounds on each measure of timetable disruption."""

import csv
import runpy

from screen import HERE, MODEL, vectors


def measures(family, v):
    lines = MODEL["LINES"][family]
    n = [len(times) for times in MODEL["departures"](lines, v).values()]
    return (
        sum(t != 0 for t in v),
        max(map(abs, v)),
        sum(map(abs, v)),
        sum(k for t, k in zip(v, n, strict=True) if t),
        sum(abs(t) * k for t, k in zip(v, n, strict=True)),
    )


def observed(family):
    lines = MODEL["LINES"][family]
    for root in (HERE, HERE.parent / "charging", HERE.parent / "tariffs"):
        for path in sorted((root / "plans").glob(family + "-7h*.csv")):
            with path.open() as stream:
                data = list(csv.DictReader(stream))
            if len({row["bus"] for row in data}) != 21:
                continue
            v = tuple(
                min(int(row["departure_min"]) for row in data if row["line"] == name)
                - s
                for name, s, *_ in lines
            )
            yield v, path.relative_to(HERE.parent)


def main():
    excluded = runpy.run_path(str(HERE.parent / "tariffs" / "check.py"))["certified"]()
    for family in ("code", "table"):
        _, left = vectors(family)
        for name, rows in left.items():
            for five in (False, True):
                if five and name == "printed rules":
                    continue
                vs = {
                    v
                    for v in rows
                    if (family, v) not in excluded
                    and (not five or max(map(abs, v)) <= 5)
                }
                print(family, name, "radius", 5 if five else 10, "candidates", len(vs))
                if not vs:
                    continue
                plans = {v: path for v, path in observed(family) if v in vs}
                for idx, col in enumerate(
                    [
                        "lines",
                        "max_minutes",
                        "line_minutes",
                        "departures",
                        "departure_minutes",
                    ]
                ):

                    def cost(v, j=idx, inp=family):
                        return measures(inp, v)[j]

                    lo = min(map(cost, vs))
                    v = min(plans, key=lambda w: (cost(w), sum(map(abs, w)), w))
                    hi = cost(v)
                    print(f"  {col:18} {lo:4} to {hi:4}   {plans[v]}")
                    assert lo <= hi
                # All admissible plans belong to the relaxed set. A verified witness
                # for every minimal pair proves the exact two-objective frontier.
                pairs = sorted({measures(family, t)[3:] for t in vs})
                best = 10**6
                witness = {measures(family, t)[3:]: p for t, p in plans.items()}
                for k, m in pairs:
                    if m >= best:
                        continue
                    best = m
                    print("  frontier", k, m, witness.get((k, m), "unresolved"))
                    if not five:
                        assert (k, m) in witness


if __name__ == "__main__":
    assert __debug__
    main()
