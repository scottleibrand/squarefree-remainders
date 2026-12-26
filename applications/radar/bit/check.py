"""Count every five-interior subset by direct translation. No dependencies."""
from itertools import combinations
from math import comb

P = 23
k = 145
A = 48
M = 3*A + 10*k
r = 2*A + 3*k
assert M == 3*r + 1
gapped = [*range(A),
          *(x for x in range(A, M-2*A) if x % 10 in {2, 6, 8}),
          *range(M-2*A, M-A)]
sparse_tx = [0, *range(1, 46, 2), A]
span = M-r
dense_tx = [0, *range(r-10, r+1), *range(span-r, span-r+12), span]


def count(T, R, q):
    assert len(T) == P+2 and len(R) == r
    assert T == sorted(set(T)) and R == sorted(set(R))
    assert T[0] == R[0] == 0 and T[-1]+R[-1] == M-1
    target = (1 << M) - 1
    bits = sum(1 << x for x in R)
    forced = bits | (bits << T[-1])
    shifts = [bits << t for t in T[1:-1]]
    valid = 0
    for choices in combinations(shifts, q-2):
        union = forced
        for y in choices:
            union |= y
        valid += union == target
    print('q', q, 'tested', comb(P, q-2), 'valid', valid,
          'fixed bits', valid.bit_length()-1)
    return valid


assert __debug__
print('M', M, 'transmitters', P+2, 'receivers', r)
N = comb(P, 5)
limit = max(N-comb(i,5)-comb(P-i,5) for i in range(P+1))
print('Unit-spaced receivers')
assert count(dense_tx, list(range(r)), 7) == limit == 32395 < 2**15
assert count(dense_tx, list(range(r)), 8) >= 2**15
print('Gapped receivers')
miss = 4*comb(9,5)+comb(10,5)-3*comb(5,5)
assert count(sparse_tx, gapped, 7) == N-miss == 32896 >= 2**15
assert comb(P,4) < 2**15 and comb(P-1,4) < limit
