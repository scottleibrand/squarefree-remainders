"""Worst-case survival through all prime coordinates, for a bounded number of extra primes."""
from math import gcd
from check_cycles import read_parts
import numpy as np
import sys

S=10**12
def ceildiv(a,b):
    return (a+b-1)//b

def largest(L):
    a=[0]*(L+1)
    for p in range(2,L+1):
        if not a[p]:
            for j in range(p,L+1,p): a[j]=p
    return a

def bits(L):
    phi=list(range(L+1))
    for p in range(2,L+1):
        if phi[p]==p:
            for i in range(p,L+1,p):
                phi[i]-=phi[i]//p
    # Exact floor of log2 of the primitive part via division by all earlier parts.
    vals=[1]*(L+1)
    whole=[(1<<i)-1 for i in range(L+1)]
    for i in range(2,L+1):
        vals[i]=whole[i]
        for j in range(2*i,L+1,i):
            whole[j],rem=divmod(whole[j],vals[i])
            assert not rem
        assert abs(vals[i].bit_length()-1-phi[i])<=2
    return [x.bit_length()-1 for x in vals]

def wheels():
    # Only relative agreement modulo pairwise gcds matters up to translation.
    # Brute-force phases too, to avoid relying on this reduction.
    divs=[z for z in range(1,421) if 420%z==0]
    seen=set()
    for b in range(20):
        for c in range(21):
            free=[i for i in range(420) if i%6!=0 and i%20!=b and i%21!=c]
            v=tuple(max(np.bincount(np.array(free)%z))*z for z in divs)
            if v not in seen:
                seen.add(v)
                yield tuple(map(int,v)),dict(zip(divs,map(int,v)))

def period(p):
    t=2
    for i in range(1,p):
        if t==1:
            assert pow(2,p-1,p*p)!=1
            return p*i
        t=2*t%p
    raise ArithmeticError(p)

def menus(N,b,highest,bb,blocked,base,minimum=1229):
    L=len(bb)-1
    groups={r:([],[]) for r in range(2,N+4) if highest[r]==r}
    def wt(d):
        return ceildiv(S*base[gcd(420,d)],420*d)
    for r,(fixed,_) in groups.items():
        if r>7 and r not in [1093,3511]:
            fixed.append(wt(period(r)))
        if r==13:
            fixed.extend([wt(364),wt(1755)])
    for d in range(minimum,L+1):
        r=highest[d]
        if r not in groups or d in blocked:continue
        cap=bb[d]//(2*b)
        if cap:
            groups[r][1].extend([wt(d)]*cap)
    tail=ceildiv(S,L+1)
    for r,(fixed,opt) in groups.items():
        opt=sorted((w for w in opt if w>tail),reverse=True)[:N]
        yield r,fixed,opt+[tail]*(N-len(opt))

def step(f,r,fixed,opt):
    # For each prior budget i and h in this layer, update i+h.
    # Clip at f[i]/r. Allow any number of unsplit long periods.
    N=len(opt)
    out=np.full(N+1,S,dtype=np.int64)
    x=np.array(opt,dtype=np.int64)
    prefix=np.cumsum(np.r_[np.int64(0),x])
    stop=N+1
    for i,g in enumerate(f):
        if i>=stop:break
        if g==0:
            out[i:]=0
            break
        cut=int(np.searchsorted(-x,-g//r,side='right'))
        # equal values can be placed on either side
        t=r*int(g)-sum(min(int(g),r*v) for v in fixed)
        m=stop-i
        j=min(m,cut+1)
        target=out[i:stop]
        np.minimum(target[:j],(t-np.arange(j)*g)//r,out=target[:j])
        if j<m:
            np.minimum(target[j:],(t-cut*g)//r+prefix[cut]-prefix[j:m],out=target[j:])
        if out[stop-1]<=0:
            stop=int(np.searchsorted(-out[:stop],0))
    out[stop:]=0
    return out
