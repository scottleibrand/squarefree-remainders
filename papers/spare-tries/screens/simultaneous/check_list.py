"""Recheck the published list independently of the search programs. Requires SymPy."""
from collections import Counter
from pathlib import Path
from sympy import mobius, primerange

assert __debug__
here = Path(__file__).resolve().parent
primes = list(primerange(3, 230))
seen = set()
first = Counter()
maximum = 0
for line in (here / 'recovered.txt').read_text().splitlines():
    a, b, e = map(int, line.split())
    n = (a << 64) + b
    assert 0 <= b < 2**64 and 2**64 < n < 2**66 and n % 2 and n not in seen
    seen.add(n)
    hits = {p: {i for i in range(1, 65) if (n - 2**i) % (p*p) == 0} for p in primes}
    assert sum(bool(hits[p]) for p in primes if p > 97) >= 9
    maximum = max(maximum, len(set.union(*hits.values())))
    assert 1 <= e <= 16 and mobius(n - 2**e)
    first[next(i for i in range(1, e + 1) if mobius(n - 2**i))] += 1
assert len(seen) == 596 and maximum == 27
print('Independent squarefree checks', len(seen))
for i in sorted(first):
    print('first success', i, first[i])
