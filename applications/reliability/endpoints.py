"""Certify an integer range from reported joint counts. Python 3.10+."""
from itertools import combinations


def certificate(n, counts):
    """Keys are bit masks. 0 gives the row count. None means inconclusive."""
    if type(n) is not int or n < 1:
        raise ValueError("positive number of components required")
    full = (1 << n) - 1
    if 0 not in counts or any(type(k) is not int or not 0 <= k < full or
                              type(v) is not int or v < 0 for k, v in counts.items()):
        raise ValueError("use proper masks, nonnegative counts and a population")
    m = min(counts.values())
    coeff = {full: (0, 1)}
    # A strict superset has larger numeric mask.
    for s in sorted(counts, reverse=True):
        a, b = counts[s], 0
        for t, (u, v) in coeff.items():
            if t & s == s:
                a -= u
                b -= v
        if min(a, a + b*m) < 0:
            return None
        coeff[s] = a, b

    def witness(q):
        if type(q) is not int or not 0 <= q <= m:
            raise ValueError("outside the certified integer range")
        return {k: a+b*q for k, (a, b) in coeff.items() if a+b*q}

    return m, witness


def check(counts, w):
    assert all(type(v) is int and v >= 0 for v in w.values())
    assert all(sum(v for t, v in w.items() if t & s == s) == c for s, c in counts.items())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    for single, pair, triple in [(10000, 100, None), (10000, 100, 1), (32000, 1024, None)]:
        c = {0: 1000000, **{1 << i: single for i in range(32)}}
        c.update({(1 << i) | (1 << j): pair for i, j in combinations(range(32), 2)})
        if triple:
            c[7] = triple
        m, make = certificate(32, c)
        assert m == (triple or pair)
        # Check both ends and a midpoint against all original counts.
        for q in {0, m//2, m}:
            w = make(q)
            check(c, w)
            assert w.get((1 << 32)-1, 0) == q
        print(single, pair, triple, "certified 0 to", m)
    # No singletons. Overlapping pairs 01 and 12.
    c = {0: 20, 3: 7, 6: 4}
    m, make = certificate(3, c)
    assert m == 4
    for q in range(m+1):
        check(c, make(q))
        assert make(q).get(7, 0) == q
    print("Overlapping pairs without singletons verified 0 to 4")
    c = {0: 10, 1: 5, 2: 5, 4: 5}
    assert certificate(3, c) is None
    for q in range(6):
        check(c, {7: q, 3: 5-q, 4: 5-q, 0: q})
    print("Verified inconclusive case with feasible witnesses")
