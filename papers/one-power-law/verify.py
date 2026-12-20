"""Independent checks for the exact finite distribution algorithms.

Run from the one-power-law folder. --large includes cutoff 37.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
from math import lcm, prod
from pathlib import Path
from random import Random
import subprocess
from bench import build
from exact import (check_histogram, digits, graph_histogram, partitions,
                   primes, square_data, translation_histogram)


def direct(D):
    """Enumerate every input and every exponent, using raw powers mod p².

    One bit vector per input residue records its hits in the entire
    period. There is no intersection or compatibility calculation.
    """
    T = lcm(*(d for d, _ in square_data(D)))
    moduli = [p*p for p in primes(D)]
    hits = {}
    for m in moduli:
        vec = [0]*m
        for e in range(1, T+1):
            vec[pow(2, e, m)] |= 1 << (e-1)
        hits[m] = vec
    h = Counter()
    for n in range(prod(moduli)):
        mask = 0
        for m in moduli:
            mask |= hits[m][n % m]
        h[T-mask.bit_count()] += 1
    return T, h


def arbitrary(data):
    T = lcm(*(d for d, _ in data))
    terms = []
    for d, m in data:
        r = ((1 << T) - 1) // ((1 << d) - 1)
        v = [(r << j, 1) for j in range(d)]
        if d < m:
            v.append((0, m-d))
        terms.append(v)
    h = Counter()
    for t in product(*terms):
        mask, count = 0, 1
        for bits, c in t:
            mask |= bits
            count *= c
        h[T-mask.bit_count()] += count
    return T, h


def cpp(algo, D):
    path = Path("build") / (algo + "-" + str(D))
    with path.open("wb") as f:
        cmd = subprocess.run(["build/" + algo, str(D)], stdout=f, stderr=subprocess.PIPE, check=True)
    states = int(cmd.stderr.split()[1])
    with path.open("rb") as f:
        T, M = map(int, next(f).split())
        h = dict(tuple(map(int, line.split())) for line in f)
    assert M == sum(h.values())
    print(algo, D, T, M, states, len(h), sha256(path.read_bytes()).hexdigest(), flush=True)
    return T, h, states


def main():
    arg = ArgumentParser()
    arg.add_argument("--large", action="store_true")
    args = arg.parse_args()
    build()
    rng = Random(8415)
    cases = [[], [(1,1)], [(2,2),(2,2)], [(4,8)]*4, [(6,8),(9,9),(12,18)]]
    for _ in range(200):
        ds = [rng.randrange(1, 9) for _ in range(rng.randrange(1, 6))]
        cases.append([(d, d+rng.randrange(5)) for d in ds])
    for data in cases:
        g = graph_histogram(data)
        check_histogram(data, g)
        assert arbitrary(data) == g[:2] == translation_histogram(data)[:2]
    print("General cases", len(cases), flush=True)
    for D in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if D == 37 and not args.large:
            continue
        data = square_data(D)
        g = cpp("graph", D)
        check_histogram(data, g)
        if D <= 31:
            assert g == graph_histogram(data)
            assert g[:2] == cpp("orbit", D)[:2]
        if D <= 23:
            assert g[:2] == translation_histogram(data)[:2]
        if D <= 11:
            assert g[:2] == direct(D)
            print("All original residues and powers verified at", D, flush=True)
        # Independent check of the total multiplicities per digit.
        for p, s in digits(data):
            assert sum(partitions(p, s, len(data)).values()) == p**s.bit_count()
    print("All comparisons and moment identities passed", flush=True)


if __name__ == "__main__":
    main()
