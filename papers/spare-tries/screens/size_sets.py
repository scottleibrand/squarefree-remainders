"""Choose prime subsets. The verifier checks all coverage, independently of greedy choices."""
from math import isqrt,prod
from itertools import combinations
from collections import Counter

def primes(a,b):
    return [p for p in range(a,b+1) if all(p%i for i in range(2,isqrt(p)+1))]

def blocks():
    ps=primes(101,229)
    return ps[::2],ps[1::2]

def greedy(group,h,k):
    keys=list(combinations(group,h))
    baskets=[list(combinations(t,k)) for t in keys]
    counts=Counter(t for b in baskets for t in b)
    while baskets:
        pick=max(counts,key=lambda x:(counts[x],prod(x),x))
        assert counts[pick]
        yield pick
        keep=[]
        for b in baskets:
            if pick in b:counts.subtract(b)
            else:keep.append(b)
        baskets=keep

def plan():
    # Test 1..lo for all 2^lo < n < 2^hi.
    for lo,hi,k in [(64,66,6),(66,69,6),(69,72,6),(72,75,7),(75,78,7),(78,80,7)]:
        h=lo-11-24-sum((lo-1)//d for d in [6,20,21])
        for group,r in zip(blocks(),[h//2+1,(h+1)//2]):
            for t in greedy(group,r,k):
                yield lo,hi,*t

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for row in plan():print(*row)
