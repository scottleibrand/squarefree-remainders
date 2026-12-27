"""Check the endpoint multiplicity table using price data and marginal losses.
Shares input capacities, phase representatives and arithmetic reduction with hall_prices.py.
"""
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path
import sys
from sympy import primerange
from wheel_prices import witnesses
from supply_check import orders
from partial_slots import reduced

def period(p):
    d=p-1
    from sympy import factorint
    for q in factorint(p-1):
        while d%q==0 and pow(2,d//q,p)==1:
            d//=q
    return d if pow(2,d,p*p)==1 else d*p

def minimum(total, items):
    if total<=0:return 0
    for count,amount in enumerate(sorted(items,reverse=True),1):
        total-=amount
        if total<=0:return count
    raise ValueError("insufficient mass")

def measure(b,n,weights,prices,rows):
    x=prices[0]
    primes=list(primerange(17,n+4))
    assert len(prices)==len(primes)+1 and prices==sorted(prices,reverse=True)
    assert prices[-1]*10001>=420*max(weights.values())
    price=dict(zip(primes,prices[1:]))
    table={}
    for g in range(1,421):
        if 420%g:continue
        mass=Counter()
        for i,w in weights.items():mass[i%g]+=w
        table[g]=g*max(mass.values())
    def val(d):return -(-table[gcd(d,420)]//d)
    fixed=n*x+sum(val(period(p)) for p in (11,13,1093,3511))-sum(weights.values())
    profit=defaultdict(list)
    for d,r,m in rows:
        if r>n+3 or not m:continue
        v=max(0,val(d)-price.get(r,x))
        if r<17:fixed+=m*v
        elif v:profit[r].append((m,v))
    base={q:(0 if q==1093 else val(period(q)))-(x-price[q])*(q-2) for q in primes}
    def layer(q,k):
        return max(0,base[q]+sum(min(k,m)*v for m,v in profit[q]))
    full={q:layer(q,10**6) for q in primes}
    room=fixed+sum(full.values())
    if room<0:return None
    required=[q for q in primes if full[q]>room]
    slots=[(m,v) for q in required for m,v in profit[q]]
    need=sum(m*v for m,v in slots)-room
    count=minimum(need,(v for m,v in slots for _ in range(m)))
    repeat=minimum(need-sum(v for m,v in slots),((m-1)*v for m,v in slots))
    bound=0
    for k in range(9,14):
        shortfall=-fixed-sum(layer(q,k) for q in primes)
        restores=[min(full[q]-layer(q,k),(m-k)*v) for q in primes for m,v in profit[q] if m>k]
        bound=max(bound,minimum(shortfall,restores))
    return count,repeat,bound

if not __debug__:raise RuntimeError("Enable assertions")
lines=iter(Path('hall_prices.txt').read_text().splitlines())
for b,n,expected in [(52,1601,(603,58,28)),(64,1661,(840,93,23))]:
    caps=reduced(sys.argv[1],b)
    rows=[(d,r,min(m,caps[d])) for d,r,m in orders(sys.argv[1],b)]
    values=[]
    for holes in witnesses(b):
        bits,size,*prices=map(int,next(lines).split())
        w=list(map(int,next(lines).split()))
        assert bits==b and size==len(w)==len(holes) and min(w)>=0
        ans=measure(b,n,dict(zip(holes,w)),prices,rows)
        if ans:values.append(ans)
    result=tuple(map(min,zip(*values)))
    print(b,n,*result,flush=True)
    assert result==expected
assert not list(lines)
