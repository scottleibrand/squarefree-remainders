"""Exact tests of the change of conductor on restriction in Local-windows.md.

Use conditional averages on residue classes instead of complex exponentials.
This is a regression test for the proof identity, not a proof by enumeration.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from random import Random


@lru_cache(None)
def divs(n):
    return tuple(i for i in range(1,n+1) if n%i == 0)


@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divs(n)[:-1])


@lru_cache(None)
def cost(n):
    if n == 1:
        return 0
    p = divs(n)[1]
    return (p-1).bit_length() + cost(n//p)


def mean_by(x,d):
    return tuple(F(sum(x[i::d]),len(x)//d) for i in range(d))


def spectra(x):
    result = {}
    for d in divs(len(x)):
        c = list(mean_by(x,d))
        for j in divs(d)[:-1]:
            for i in range(d):
                c[i] -= result[j][i%j]
        result[d] = c
    return result


def check(period,seed):
    rng = Random(seed)
    f = tuple(rng.randrange(-3,4) for i in range(period))
    # An arbitrary multiplier sees cancellation even for signed functions.
    r = [rng.randrange(-5,6) for i in range(2*cost(period)+1)]
    spectrum = spectra(f)
    direct = [sum(r[cost(d)]*a[i%d] for d,a in spectrum.items()) for i in range(period)]
    count = 0
    for q in divs(period):
        n = period // q
        for a in range(q):
            out = [F(0)]*n
            for u in divs(q):
                bound = max(d for d in divs(period) if u%gcd(d,q) == 0)
                avg = mean_by(f,bound)
                g = tuple(avg[(a+q*j)%bound] for j in range(n))
                for s,c in spectra(g).items():
                    weight = sum(mu(h)*r[cost(s)+cost(h*u)] for h in divs(q//u))
                    for j in range(n):
                        out[j] += c[j%s]*weight
            assert out == direct[a::q]
            count += n
    return count


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    cases = [1,2,4,8,9,12,18,27,30,32,36,42,45,60,72,84,90,105,120,144,168,180,210,216,360]
    total = sum(check(d,101+d) for d in cases)
    print(len(cases),'periods and',total,'exact comparisons passed')


if __name__ == '__main__':
    main()
