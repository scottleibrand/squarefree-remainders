"""Exact distribution of the fraction escaping one random class per modulus.

Each (d, m) has d equally likely active phases, each of weight 1, and
one inactive option of weight m-d. The total weight is the product of
the m's. No Monte Carlo or floating-point arithmetic is used here.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, lcm, prod


def primes(n):
    return [p for p in range(3, n + 1, 2)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def order(p):
    m = p * p
    a = 1
    for d in range(1, m):
        a = 2 * a % m
        if a == 1:
            return d
    raise ValueError("invalid modulus")


def square_data(n):
    return [(order(p), p * p) for p in primes(n)]


def indices(s):
    while s:
        i = s.bit_length() - 1
        yield i
        s ^= 1 << i


def prepare(data):
    if any(not 0 < d <= m for d, m in data):
        raise ValueError("expect 1 <= d <= m")
    n = len(data)
    periods = [1] * (1 << n)
    for i, (d, _) in enumerate(data):
        for s in range(1 << i):
            periods[s | (1 << i)] = lcm(periods[s], d)
    T = periods[-1]
    weights = [(-1 if s.bit_count() & 1 else 1) * (T // t)
               for s, t in enumerate(periods)]
    return T, periods, weights


def translation_histogram(data):
    """Reference using a common translation of all active phases.

    At each extension, translations by multiples of the old common
    period identify the d/g choices in each residue mod g=gcd(T_old,d).
    The compatible subsets are maintained explicitly.
    """
    T, periods, w = prepare(data)
    out = Counter()
    leaves = 0

    def walk(i, phases, active, compatible, count):
        nonlocal leaves
        if i == len(data):
            leaves += 1
            out[sum(w[s] for s in compatible)] += count
            return
        d, m = data[i]
        if m > d:
            walk(i+1, phases + (None,), active, compatible, count * (m-d))
        g = gcd(periods[active], d)
        bit = 1 << i
        old = [(j, gcd(d, data[j][0])) for j in indices(active)]
        for a in range(g):
            bad = sum(1 << j for j, q in old if (a - phases[j]) % q)
            new = [s | bit for s in compatible if not s & bad]
            walk(i+1, phases + (a,), active | bit, compatible + new, count * (d//g))

    walk(0, (), 0, [0], 1)
    return T, out, leaves


def digits(data):
    # All prime-power levels, including those appearing in only one period.
    levels = {}
    for i, (d, _) in enumerate(data):
        p = 2
        while d > 1:
            if p * p > d:
                p = d
            q = 1
            while d % p == 0:
                d //= p
                q *= p
                levels[p, q] = levels.get((p, q), 0) | (1 << i)
            p += 1
    return [(p, s) for (p, _), s in levels.items()]


def partitions(p, mask, n):
    """Count unequal-digit graphs with p choices at each vertex.

    A partition into j nonempty unlabelled blocks has (p)_j labellings.
    Edge {i,j} with i<j occupies bit j*n+i.
    """
    nodes = list(reversed(list(indices(mask))))
    table = {}

    def assign(k, blocks, seen, bad, ways):
        if k == len(nodes):
            table[bad] = ways
            return
        i = nodes[k]
        bit, shift = 1 << i, i*n
        for j, block in enumerate(blocks):
            blocks[j] |= bit
            assign(k+1, blocks, seen | bit, bad | ((seen ^ block) << shift), ways)
            blocks[j] = block
        if len(blocks) < p:
            assign(k+1, blocks + [bit], seen | bit, bad | (seen << shift),
                   ways * (p-len(blocks)))

    assign(0, [], 0, 0, 1)
    assert sum(table.values()) == p ** len(nodes)
    return table


def merge(left, right):
    table = {}
    for a, x in left.items():
        for b, y in right.items():
            h = a | b
            table[h] = table.get(h, 0) + x*y
    return table


def graph_histogram(data):
    """Compress by the graph of incompatible exponent congruences.

    Each independent digit contributes its graph of unequal pairs.
    Their union decides the generalized CRT for every intersection.
    """
    n = len(data)
    T, _, weights = prepare(data)
    levels = digits(data)
    parts = lru_cache(None)(partitions)
    out = Counter()
    states = 0
    for active in range(1 << n):
        coeff = 1
        for i, (d, m) in enumerate(data):
            if not active & (1 << i):
                coeff *= m-d
        if not coeff:
            continue
        tables = []
        for p, s in levels:
            sub = active & s
            if sub.bit_count() >= 2:
                tables.append(parts(p, sub, n))
            elif sub:
                coeff *= p
        tables.sort(key=len)
        graphs = {0: 1}
        for table in tables:
            graphs = merge(graphs, table)
        states += len(graphs)
        rows = [(i*n, 1 << i) for i in reversed(list(indices(active)))]
        for bad, mult in graphs.items():
            # Inclusion-exclusion over all compatible subsets.
            terms = [0]
            score = T
            for shift, bit in rows:
                line = bad >> shift
                for j in range(len(terms)):
                    s = terms[j]
                    if not (s & line):
                        ext = s | bit
                        terms.append(ext)
                        score += weights[ext]
            out[score] += coeff * mult
    assert sum(out.values()) == prod(m for _, m in data)
    return T, out, states


def check_histogram(data, result):
    T, h, _ = result
    assert T == lcm(*(d for d, m in data))
    assert min(h) >= 0 and max(h) <= T and min(h.values()) > 0
    assert sum(h.values()) == prod(m for d, m in data)
    # All phases inactive iff every exponent survives.
    assert h[T] == prod(m-d for d, m in data)
    # First moment by fixing a single exponent.
    assert sum(s*c for s, c in h.items()) == T*prod(m-1 for _, m in data)
    # Second moment by pairs of exponents with a given difference.
    # At modulus i there are m-2+1[d_i divides difference] choices.
    _, periods, _ = prepare(data)
    assert sum(s*s*c for s, c in h.items()) == T*sum(
        (T // period)*prod(m-2 for i, (_, m) in enumerate(data) if not mask & (1 << i))
        for mask, period in enumerate(periods))
