"""Independent checks on the argument printed in pairs.tex. Python 3 + SymPy."""
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path
import re
from zipfile import ZipFile
import sympy as sp

HERE = Path(__file__).resolve().parent


def same(lhs, rhs):
    assert sp.expand(lhs - rhs) == 0, sp.factor(lhs - rhs)


def pole_calculation():
    x, y, z, a, b, m = sp.symbols("x y z a b m")

    def clear(t):
        return sum(sign*prod((z-u)**2 for j, u in enumerate(t) if j != i)
                   for i, sign in enumerate([1, 1, -1, -1]))

    same(clear([-a, a, -b, b]),
         2*(a*a-b*b)*(3*z**4-(a*a+b*b)*z*z-a*a*b*b))
    P = (-z**5+3*y*z**4+(2-4*x)*z**3+(2-4*x)*y*z**2
         +(12*x**2-4*x-4*y**2-1)*z-4*x**2*y-4*x*y+4*y**3+3*y)
    s = 2*x - y**2 - 1
    t = [-1+2*a, -1-2*a, 1+2*b, 1-2*b]
    sub = {x: a*a+b*b, y: a*a-b*b}
    same(clear(t), 8*P.subs(sub))
    same(prod(l-r for l in t[:2] for r in t[2:]), -16*s.subs(sub))
    A = (-(81*x+126)*m**2+(108*x**3+558*x**2-118*x-54)*m
         -x*(2*x-1)*(6*x+1)*(42*x-1))
    B = (189*m**2-(504*x**2+72*x-118)*m
         +288*x**4+144*x**3-180*x**2+16*x+1)
    polys = [sp.Poly(p*z**i, z) for p, n in ((P, 3), (P.diff(z), 4))
             for i in range(n)]
    for k, expected in ((1, A), (0, y*B)):
        mat = sp.Matrix([[p.nth(j) for j in [7, 6, 5, 4, 3, 2, k]] for p in polys])
        same(mat.det(method="domain-ge"), 512*s**2*expected.subs(m, y*y))
    same(sp.resultant(A, B, m), -2592*(x-1)**3*(2*x-1)**2*(18*x-13)
         *(18*x**2-3*x-7)*(27*x**2-18*x-1))
    for at, expect in ((1, 1), (sp.Rational(1, 2), 0),
                       (sp.Rational(13, 18), sp.Rational(128, 243))):
        g = sp.Poly(sp.gcd(A.subs(x, at), B.subs(x, at)), m, domain=sp.QQ)
        same(g.sqf_part().monic().as_expr(), m-expect)
    print("Poles, two signed minors, resultant and three rational specializations agree.")


def height():
    a, b = sp.symbols("a b")
    n, d = (a*a-9*b*b)**2, 4*a*b*(a*a+3*a*b+9*b*b)
    same((36*b*b*a+8*b*a*a+4*a**3)*n +
         (-81*b**3+9*b*b*a+15*b*a*a-2*a**3)*d, 4*a**7)
    same((4*a*a*b+8*a*b*b+36*b**3)*n +
         (-a**3+a*a*b+15*a*b*b-18*b**3)*d, 2916*b**7)
    same(n+d-a**4-b**4, 4*a*b*(a-b)**2+2*a*a*b*b+32*a*b**3+80*b**4)
    assert 25**3 <= 17496 < 26**3
    for a, b in product(range(1, 26), repeat=2):
        t = a*b*(a*a+3*a*b+9*b*b)
        assert (isqrt(t)**2 == t) == (a == 3*b)
    print("Both Bézout identities, height inequality and all 625 endpoint fractions agree.")


def arithmetic():
    # One complete joint period of the prime-square tests for 2, 3 and 5.
    ps = [2, 3, 5]
    period = prod(p*p for p in ps)
    good = [all(n % (p*p) for p in ps) for n in range(period)]
    for m in range(1, period+1):
        main = prod(Fraction(p*p-2+(m % (p*p) == 0), p*p) for p in ps)
        for sign in [1, -1]:
            count = sum(g and good[(m+sign*n) % period] for n, g in enumerate(good))
            assert count == main*period
    # Compare two independent enumerations for every admissible prefix at X=160.
    X = 160
    free = [n for n in range(1, X+1) if all(n % (d*d) for d in range(2, isqrt(n)+1))]
    pairs = list(product(free, repeat=2))
    def blank(n, m):
        return all(n % (p*p) != 0 and (n-m) % (p*p) != 0 for p in sp.primerange(2, 14))
    total = 0
    for m in range(1, X+1):
        for count, shift, equation in ((m-1, 0, lambda a, b: a+b),
                                        (X-m, m, lambda a, b: b-a)):
            left = sorted(a for a, b in pairs if equation(a, b) == m)
            direct = 0
            for length in range(count+1):
                if length:
                    direct += int(blank(length+shift, m))
                assert direct == sum(a <= length for a in left)
                total += 1
    print(f"Both signs agree for {period} local products and {total} admissible prefixes.")


def references():
    with ZipFile(HERE/"UniformCounts.zip") as arc:
        names = set(arc.read("UniformCounts/modules").decode().split())
        names.update(arc.read("UniformCounts/Audit.lean").decode().split())
    refs = re.findall(r"\\code\{([^{}]+)\}", (HERE/"pairs.tex").read_text())
    assert len(refs) > 40
    for name in refs:
        assert name.replace("\\_", "_") in names, name
    print(f"All {len(refs)} code references occur in the module list or audit.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    pole_calculation()
    height()
    arithmetic()
    references()
