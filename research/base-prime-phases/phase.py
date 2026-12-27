#!/usr/bin/env python3
"""Local prime-square schedules and exact retention checks; standard library only."""
from dataclasses import dataclass
from math import gcd, isqrt
from time import perf_counter


def primes_through(limit):
    return [p for p in range(2, limit + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def factor(n):
    """Trial division for test fixtures only; production input is already factored."""
    assert n > 0
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


@dataclass(frozen=True)
class Row:
    p: int
    modulus: int
    size: int
    generator: int
    logs: tuple
    log2: int
    divisor: int
    period: int
    inverse: int

    @classmethod
    def build(cls, p):
        assert p > 2 and primes_through(p)[-1] == p
        m = p * (p - 1)
        mod = p * p
        # Odd prime-square unit groups are cyclic. Find a generator by
        # explicit enumeration, then build the table independently of inputs.
        for g in range(2, mod):
            if g % p == 0:
                continue
            x, logs = 1, [-1] * mod
            for j in range(m):
                if logs[x] != -1:
                    break
                logs[x] = j
                x = (x * g) % mod
            else:
                assert x == 1
                a = logs[2]
                d = gcd(a, m)
                period = m // d
                return cls(p, mod, m, g, tuple(logs), a, d, period,
                           pow(a // d, -1, period))
        raise AssertionError("no primitive root")

    def from_factors(self, factors):
        """Return the full unit log, or None for nonunits, without forming n."""
        if factors.get(self.p, 0):
            return None
        return sum(e * self.logs[q % self.modulus]
                   for q, e in factors.items() if e) % self.size

    def from_integer(self, n):
        v = self.logs[n % self.modulus]
        return None if v < 0 else v

    def phase(self, log):
        """All hits have exponent e == phase (mod period); None means no hit."""
        if log is None or log % self.divisor:
            return None
        return (log // self.divisor * self.inverse) % self.period

    def multiply(self, log, q, exponent=1):
        """Update cached state for multiplication by q**exponent."""
        assert exponent >= 0
        if exponent == 0:
            return log
        v = self.logs[q % self.modulus]
        return None if log is None or v < 0 else (log + exponent * v) % self.size

    def mask(self, log, count, first=1):
        a = self.phase(log)
        if a is None:
            return 0
        offset = (a - first) % self.period
        return sum(1 << j for j in range(offset, count, self.period))

    def state_count(self, multipliers=()):
        """Minimal states for exact labeled schedules after allowed products."""
        d = gcd(self.size, self.log2)
        for q in multipliers:
            v = self.logs[q % self.modulus]
            if v >= 0:  # nonunit multiplier sends every state to inactive
                d = gcd(d, v)
        return self.size // d + 1


def direct_phases(p):
    """Independent baseline: enumerate the orbit of 2, not primitive-root logs."""
    mod = p * p
    orbit, v = {}, 1
    while v not in orbit:
        orbit[v] = len(orbit)
        v = (2 * v) % mod
    assert v == 1
    return orbit


def subgroup(p, multipliers):
    """Enumerate the units reachable by finite products of allowed multipliers."""
    mod = p * p
    unit = [q % mod for q in multipliers if q % p]
    seen, pending = {1}, [1]
    for x in pending:
        for q in unit:
            y = x * q % mod
            if y not in seen:
                seen.add(y)
                pending.append(y)
    return pending


def verify_retention(rows):
    checks = 0
    for row in rows:
        p, mod = row.p, row.modulus
        orbit = direct_phases(p)
        for allowed in [(), (2,), (3,), (5,), (2, 3), (3, 5), (2, 3, 5, p)]:
            reachable = subgroup(p, allowed)
            signatures = set()
            for n in range(mod):
                # Full response for all future products and all exponent phases.
                signatures.add(tuple(orbit.get(n * h % mod) for h in reachable))
            assert len(signatures) == row.state_count(allowed), (p, allowed)
            checks += 1
    return checks


def verify_additive_retention(rows):
    for row in rows:
        mod = row.modulus
        # Repeatedly subtracting 2 visits every residue modulo an odd square.
        # At each step ask if one more subtraction of 2 would hit this prime.
        signatures = {tuple(int((n - 2*j - 2) % mod == 0)
                            for j in range(mod)) for n in range(mod)}
        assert len(signatures) == mod
    return len(rows)


def verify():
    rows = [Row.build(p) for p in primes_through(97) if p != 2]
    direct = {r.p: direct_phases(r.p) for r in rows}
    phase_checks = update_checks = candidate_checks = 0
    for n in range(3, 8192, 2):
        f = factor(n)
        count = n.bit_length() - 1
        blocked = 0
        for row in rows:
            log = row.from_factors(f)
            assert log == row.from_integer(n)
            assert row.phase(log) == direct[row.p].get(n % row.modulus)
            got = row.mask(log, 64)
            want = sum(1 << j for j in range(64)
                       if (n - pow(2, j + 1, row.modulus)) % row.modulus == 0)
            assert got == want, (n, row.p)
            phase_checks += 1
            blocked |= got
            for q in (3, 5, 7, 11, row.p):
                assert row.multiply(log, q, 2) == row.from_integer(n * q * q)
                update_checks += 1
        for e in range(1, count + 1):
            remainder = n - (1 << e)
            actual = any(remainder % (p * p) == 0
                         for p in primes_through(isqrt(remainder)))
            assert bool(blocked & (1 << (e - 1))) == actual
            candidate_checks += 1
    retained = verify_retention([r for r in rows if r.p <= 19])
    print(f"prime rows: {len(rows)}")
    print(f"factored-input/64-position mask checks: {phase_checks}")
    print(f"incremental multiplication checks: {update_checks}")
    print(f"legal candidate squarefree checks: {candidate_checks}")
    print(f"exhaustive minimal-state checks: {retained}")
    print(f"exhaustive additive-state checks: {verify_additive_retention([r for r in rows if r.p <= 19])}")
    print("p  period  static_states  allow_x3  allow_x3_x5")
    for r in rows[:10]:
        print(r.p, r.period, r.state_count(), r.state_count((3,)),
              r.state_count((3, 5)))
    r = Row.build(7)
    assert r.phase(r.from_integer(3)) is None
    assert r.phase(r.from_integer(5)) is None
    a = r.phase(r.multiply(r.from_integer(3), 3))
    b = r.phase(r.multiply(r.from_integer(5), 3))
    assert a is not None and b is not None and a != b
    print(f"mod 49: 3 and 5 both inactive; after x3 their phases are {a}, {b}")


def benchmark():
    """Small local operation benchmark, excluding table and initial-state costs."""
    rows = [Row.build(p) for p in primes_through(97) if p != 2]
    samples = [(n, factor(n)) for n in range(3, 8192, 2)]
    start = perf_counter()
    a = sum(r.phase(r.from_factors(f)) or 0 for n, f in samples for r in rows)
    t1 = perf_counter() - start
    orbits = {r.p: direct_phases(r.p) for r in rows}
    start = perf_counter()
    b = sum(orbits[r.p].get(n % r.modulus, 0) for n, f in samples for r in rows)
    t2 = perf_counter() - start
    assert a == b
    print(f"single-shot factored log fold: {t1:.4f}s, integer lookup: {t2:.4f}s")
    # Growing factored product. Both algorithms keep restricted local state;
    # compare modular multiplication against additive log update, not big ints.
    steps = [3, 5, 7, 11, 101, 103, 107, 109] * 512
    start = perf_counter()
    logs = [r.from_integer(1) for r in rows]
    c = 0
    for q in steps:
        for i, r in enumerate(rows):
            logs[i] = r.multiply(logs[i], q)
            c += r.phase(logs[i]) or 0
    t3 = perf_counter() - start
    start = perf_counter()
    residues = [1] * len(rows)
    orbits = [direct_phases(r.p) for r in rows]
    d = 0
    for q in steps:
        for i, r in enumerate(rows):
            residues[i] = residues[i] * q % r.modulus
            d += orbits[i].get(residues[i], 0)
    t4 = perf_counter() - start
    assert c == d
    print(f"incremental log update/phase: {t3:.4f}s, residue update/phase: {t4:.4f}s")


if __name__ == "__main__":
    import sys
    verify()
    if "--bench" in sys.argv:
        benchmark()
