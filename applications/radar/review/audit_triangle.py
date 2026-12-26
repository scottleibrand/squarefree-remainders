"""Audit by coordinate multisets, with no generator or permutation expansion."""
from itertools import product,combinations
from pathlib import Path
import sys

allowed=[w for w in product((0,1),repeat=5) if any(w[:2]) or sum(w[2:])>=2]
pairs=list(combinations(range(5),2))


def bits(w):
    return tuple((w>>i)&1 for i in range(5))


def orbit(i,j,x,y):
    def encode(a,b,u,v):
        return tuple(sorted((k<2,k==a,k==b,u[k],v[k]) for k in range(5)))
    return min(encode(i,j,x,y),encode(j,i,y,x))


def symmetric(pre=()):
    i=len(pre)
    if i==5:
        yield pre
        return
    for w in allowed:
        if w[:i]==tuple(old[i] for old in pre):
            yield from symmetric(pre+(w,))


def audit(path):
    with open(path,encoding='ascii') as f:
        K=int(next(f))
        charges={}
        for line in f:
            i,j,x,y,c=map(int,line.split())
            key=orbit(i,j,bits(x),bits(y))
            assert key not in charges
            charges[key]=c
    assert K==384 and len(charges)==177
    lookup={(i,j,x,y):charges.get(orbit(i,j,x,y),0)
            for i,j in pairs for x in allowed for y in allowed}
    print('nonzero',sum(c!=0 for c in lookup.values()),'allowed row count',len(allowed))
    for diag in [None,0,1]:
        count=tight=0
        minimum=10**9
        iterator=(symmetric() if diag is None else product(*[[w for w in allowed if w[i]==diag] for i in range(5)]))
        for A in iterator:
            if diag is None:
                slack=K*(3*sum(map(sum,A))-25)-sum(lookup[i,j,A[i],A[j]] for i,j in pairs)
            else:
                slack=sum(lookup[i,j,A[j],A[i]] for i,j in pairs)
            assert slack>=0,(diag,A,slack)
            count+=1
            tight+=slack==0
            minimum=min(minimum,slack)
        print('symmetric' if diag is None else f'diagonal {diag}',count,'tight',tight,'least slack',minimum)


if __name__=='__main__':
    assert __debug__
    audit(sys.argv[1])
