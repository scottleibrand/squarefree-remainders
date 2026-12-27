"""Direct check of both lower bounds using only witnesses.txt and Python 3.10+."""

from itertools import combinations, product
from math import isqrt
from pathlib import Path


def prime_squares():
    limit = 2**17
    sieve = bytearray(b"\1") * limit
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            for i in range(p * p, limit, p):
                sieve[i] = 0
    return [p * p for p in range(11, limit) if sieve[p]]


def checks():
    squares = prime_squares()

    def success(x):
        for q in squares:
            if q > x:
                break
            if x % q == 0:
                return False
        return True

    data = Path(__file__).with_name("witnesses.txt").read_text()
    detailed = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    seven = detailed[:6] + (None,)
    shared, joint = [], {}
    full = (1 << 31) - 1
    for line in data.strip().splitlines():
        n = int(line)
        assert 3 <= n < 2**34 and n % 2
        phase = (n // 2) % 11025
        remainders = [
            n - 2**e
            for e in range(1, n.bit_length())
            if all((n - 2**e) % q for q in (9, 25, 49))
        ]
        assert len(remainders) >= 3
        assert not any(success(x) for x in remainders[:2])
        a, b = [
            next((p for p in detailed if x % (p * p) == 0), None)
            for x in remainders[:2]
        ]
        possible = sum(1 << j for j, x in enumerate(remainders[2:]) if success(x))
        assert possible
        if phase == 494:
            joint[a, b] = joint.get((a, b), full) & possible
        else:
            shared.append((phase, seven.index(a), seven.index(b), possible))
    # Every shared alphabet of size <= 4 restricts to one of these encoders.
    for code in product(range(4), repeat=7):
        available = {}
        for phase, a, b, v in shared:
            key = phase, code[a], code[b]
            available[key] = available.get(key, full) & v
            if not available[key]:
                break
        else:
            raise AssertionError(code)
    # Even if the joint sender has the phase, every two-output decoder
    # misses an entire label pair at phase 494. This covers singletons too.
    for i, j in combinations(range(31), 2):
        assert any(not (v & ((1 << i) | (1 << j))) for v in joint.values())
    print(len(shared), "shared witnesses reject 16384 encoders")
    print(len(joint), "joint label pairs reject 465 menus at phase 494")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    checks()
