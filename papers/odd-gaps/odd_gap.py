"""Sharp escape length for odd periods. Integer-only numerical checks.

Use python3 -B odd_gap.py. This checks the finite inequalities
and examples in Odd.md. The reductions are in the accompanying proof.
"""
from functools import lru_cache
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("enable assertions")


def limit(r):
    return 3**(r//2) * (1+r%2)


def primes(n):
    return [p for p in range(3, n+1, 2)
            if all(p%d for d in range(3, isqrt(p)+1, 2))]


@lru_cache(None)
def counts(n, prefix):
    """Lower and upper on any interval for distinct prime groups."""
    if n == 0 or not prefix:
        return n, n
    earlier, (p, k) = prefix[:-1], prefix[-1]
    q, b = divmod(n, p)
    oldlo, oldhi = counts(n, earlier)
    lo, hi = counts(q, earlier)
    lo1, hi1 = counts(q+1, earlier)
    lo = min(lo, lo1)
    # At most b slices have an extra position.
    def cost(h):
        return h*hi + min(h, b)*max(0, hi1-hi)
    return (max(oldlo-cost(k), (p-k)*lo),
            min(oldhi-k*lo, cost(p-k)))


def last_three(n, prefix):
    """Exact lower bound for a few short branches within 3,5,7."""
    return min(sum(all(i%p not in a for (p, _), a in zip(prefix, residues))
                   for i in range(n))
               for residues in product(*(combinations(range(p), k)
                                         for p, k in prefix)))


def little(r):
    n = limit(r)
    pp = primes(23)
    done = []
    def search(i, left, prefix):
        p = pp[i]
        low = counts(n, prefix)[0]
        high = counts((n+p-1)//p, prefix)[1]
        if low > high*left:
            return 1
        if (p == 11 or not left) and r in (4, 7):
            better = last_three(n, prefix)
            if better > high*left:
                done.append((tuple(k for _, k in prefix), better, high*left))
                return 1
        assert i+1 < len(pp) and left, (r, prefix, left)
        # Include even the empty group. All remaining primes are >= p.
        return sum(search(i+1, left-k, prefix+(((p, k),) if k else ()))
                   for k in range(min(p-1, left)+1))
    leaves = search(0, r, ())
    return leaves, done


def medium(r):
    """Map remaining budget to an upper bound on normalized error."""
    n = limit(r)
    frontier = {r: 1}
    for p in primes(67):
        move = {}
        for t, e in frontier.items():
            if n*(p-t) > p*e*(1+t):
                continue
            for k in range(min(p-1, t)+1):
                error = min(p*e, (p*e*(1+k)+p-k-1)//(p-k))
                move[t-k] = max(move.get(t-k, 0), error)
        if not move:
            return p
        frontier = move
    raise AssertionError((r, frontier))


def large():
    # For k>=8 the common majorant 2*k+1 grows slower than (4/3)^k.
    assert 17*3**8 <= 2*4**8 and 3*19 <= 4*17
    for k in range(8):
        assert (2*k+1)*3**k <= 3*4**k
        assert 23*(1+k)*3**k <= (23-k)*2*4**k
    # Tail price (1+t)^2 (3/4)^t never exceeds 9.
    assert all((1+t)**2*3**t <= 9*4**t for t in range(9))
    assert 3*10**2 <= 4*9**2
    # A six-integer step costs at most two new primes, gain larger.
    assert 3**3 * 3**6 > 2**2 * 4**6
    for r in range(65, 71):
        h = sum(p >= 23 for p in primes(r))
        assert limit(r)*3**r > 9*3**7*2**h*4**r


def witness(r):
    rows = [(3**(j+1), a*3**j) for j in range(r//2) for a in (1, 2)]
    if r%2:
        rows.append((3**(r//2+1), 3**(r//2)))
    return rows


if __name__ == "__main__":
    print("small range, leaves and direct checks (counts, minimum left, maximum later hits)")
    for r in range(1, 19):
        print(r, *little(r))
    print("middle range, last prime needed for each r from 19 to 64")
    print(*(medium(r) for r in range(19, 65)))
    large()
    print("tail inequalities verified from 65 onwards, step six")
    for r in range(21):
        rows = witness(r)
        assert len(rows) == r
        assert all(a%d != 0 and (limit(r)-a)%d != 0 for d, a in rows)
        assert all(any((i-a)%d == 0 for d, a in rows) for i in range(1, limit(r)))
    print("sharp examples through 20, including the endpoints")
