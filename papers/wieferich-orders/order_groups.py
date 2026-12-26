"""Necessary order diversity and repeated orders for any finite exponent cover."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, gcd
from pathlib import Path
import json
import sys
from cooperation import bits, largest, period, read_parts, wheels
from sympy import primerange, n_order

TAIL=F(1,192)+F(4,945)
L=5000
def profiles():
    # Independent enumeration of maximum surviving populations.
    divs=[g for g in range(1,421) if 420%g==0]
    seen=set()
    for b in range(20):
        for c in range(21):
            live=[i for i in range(420) if i%6 and i%20!=b and i%21!=c]
            seen.add(tuple(g*max(Counter(i%g for i in live).values()) for g in divs))
    assert len(seen)==4 and seen=={v for v,_ in wheels()}
    return [dict(zip(divs,v)) for v in sorted(seen)]

def known():
    for p in primerange(11,4097):
        d={1093:364,3511:1755}.get(p) or period(p)
        assert d==n_order(2,p*p)
        yield d

def price(A,d):
    return F(A[gcd(420,d)],420*d)

def unrestricted(w,ordinary):
    ratios=[]
    for A in w:
        R=A[1]
        mx=max(F(A[g]*(q-1),q) for g in A if g>1
               for q in [next(p for p in [2,3,5,7] if g%p==0)])
        assert mx<=R
        ratio=1-(TAIL+sum(price(A,d) for d in ordinary))*420/R
        print('holes',R,'max noncoprime',mx,'residual ppm >=',int(ratio*10**6))
        ratios.append(ratio)
    print('bits, minimum distinct orders',[(b,ceil(2*b*min(ratios))) for b in (23,52,64)])

def menu(b,blocked,known_periods):
    from cassidy.capacities import digests
    case={52:'a',64:'b'}[b]
    data=Path('cassidy/'+case+'.json').read_bytes()
    assert sha256(data).hexdigest()==digests[case]
    cap=json.loads(data)
    bb=bits(L)
    peak=largest(L)
    groups=defaultdict(list)
    for p,d in zip(primerange(11,4097),known_periods):
        groups[13 if p in (1093,3511) else p].append((d,None))
    for d in range(1229,L+1):
        if d in blocked:continue
        c=cap[d] if d<=2200 else bb[d]//(2*b)
        if c: groups[peak[d] if peak[d]>7 else 1].append((d,c))
    for r in sorted(groups):
        assert all(d%r==0 for d,_ in groups[r])
        yield r,groups[r]

def envelope(A,groups,z,k,y,S):
    assert z>=F(1,L+1) and y>=0
    h=S*A[1]//420
    Z,Y=z*S,y*S
    assert Z.denominator==Y.denominator==1
    Z,Y=int(Z),int(Y)
    for r,rows in groups:
        clip=(h+r-1)//r
        loss=0
        for d,c in rows:
            w=min(clip,ceil(S*price(A,d)))
            if c is None:
                loss+=w
            else:
                v=max(0,w-Z)
                loss+=max(min(k,c)*v,c*v-Y)
        h-=loss
        if h<=0:return F(0)
    return F(h-ceil(S*TAIL),S)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    w=profiles()
    known_periods=list(known())
    unrestricted(w,known_periods)
    if len(sys.argv)==1:sys.exit()
    skip={d for d,_ in read_parts(sys.argv[1],1650,True)}
    assert set(range(2,1229))<=skip and len(skip)==1532
    skip.add(1666)
    print('b k z_ppm y_ppm h_trillionths min_N_if_none then min_M at N <= boundary(1385_or_1439) 1500 1800')
    for b in (52,64):
        groups=list(menu(b,skip,known_periods))
        for k,x,u in [(0,200,3000 if b==52 else 2500),(1,325,2000 if b==52 else 1600),
                      (1,250,3000),(2,375,1600 if b==52 else 1200)]:
            z,y=F(x,10**6),F(u,10**6)
            h,h2=[min(envelope(A,groups,z,k,y,S) for A in w) for S in (10**12,10**18)]
            assert 0<h<=h2<h+F(1,10**7)
            print(b,k,x,u,int(h*10**12),ceil(h/z),
                  *(max(0,ceil((h-z*N)/y)) for N in ((1385 if b==52 else 1439),1500,1800)))
