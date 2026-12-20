"""Reproduce rational bounds for limiting success rates among ODD inputs.

With no arguments, build the C++ histogram routine and print bounds.csv.
All rounding is outward. See AtomRoundQuestion and AtomRound for the
theorem giving the upper bound. No finite-X assertion is made.
"""
from argparse import ArgumentParser
import csv
from fractions import Fraction as F
from math import prod
from pathlib import Path
import subprocess
import sys
from exact import check_histogram, graph_histogram, square_data

PI_UP = F("3.14159265358979323847")
Q = 10**14
LEVELS = tuple(map(F, ("1/2", "2/3", "7/10", "18/25", "37/50", "3/4", "19/25",
                       "77/100", "39/50", "79/100", "4/5", "81/100", "41/50",
                       "5/6", "17/20", "43/50", "7/8", "9/10", "47/50", "19/20",
                       "49/50", "99/100", "999/1000")))


def ceil_ratio(x, y):
    return -((-x) // y)


def percentage(a, b, *, up, places=6):
    scale = 10**places
    n = ceil_ratio(a*100*scale, b) if up else a*100*scale//b
    return f"{n//scale}.{n%scale:0{places}d}"


def compute(data, result, levels=LEVELS):
    check_histogram(data, result)
    T, h, _ = result
    keep = prod(F(m-1, m) for _, m in data)
    loss = 1 - 8 / PI_UP**2 / keep
    assert 0 < loss < 1
    M = sum(h.values())
    # Divide every score and threshold by common positive powers
    # only after comparing their exact integer cross-products.
    bins = sorted(h.items())
    for z in levels:
        a = z.numerator*T
        b = z.denominator
        c = Q * loss.numerator * b
        d = loss.denominator
        low = high = 0
        for s, m in bins:
            gap = s*b - a
            if gap <= 0:
                low += m
                high += Q*m
            else:
                high += min(Q, ceil_ratio(c*s, d*gap))*m
        assert 0 <= Q*low <= high <= Q*M
        yield [str(z), low, M, high, Q*M, percentage(low, M, up=False),
               percentage(high, Q*M, up=True)]


def main():
    parser = ArgumentParser()
    parser.add_argument("--cutoffs", type=int, nargs="+", default=[13,23,31,37])
    parser.add_argument("--python", action="store_true",
                        help="use the Python graph algorithm without C++ (suggest D <= 31)")
    parser.add_argument("--out", type=Path, default=Path("build/bounds.csv"))
    args = parser.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["D", "threshold", "lower_numerator", "lower_denominator",
                      "upper_numerator", "upper_denominator", "lower_percent", "upper_percent"])
        if not args.python:
            from bench import build
            from verify import cpp
            build()
        for D in args.cutoffs:
            data = square_data(D)
            result = graph_histogram(data) if args.python else cpp("graph", D)
            if not args.python and D <= 31:
                assert result == graph_histogram(data)
            for row in compute(data, result):
                out.writerow([D] + row)
                print(D, row[0], row[-2], row[-1], file=sys.stderr, flush=True)
            f.flush()


if __name__ == "__main__":
    main()
