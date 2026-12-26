"""Exact lower bounds for the fraction avoiding all 11-smooth classes."""
import re, math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
source = Path(__file__).with_name('check.cpp').read_text()
starts = {int(i):list(map(int,v.split(','))) for i,v in
          re.findall(r'^\{(\d+),\{([0-9,]+)\}\}',source,re.M)}
gaps = {int(i):int(n) for i,n in re.findall(r'^\{(\d+), \{(\d+),',source,re.M)}
assert len(starts)==19
P = (2,3,5,7,11)
def smooth(i,m):
    if i==len(P):
        yield m
        return
    while m<=10**11:
        yield from smooth(i+1,m)
        m*=P[i]

# Sum 1/m over all even 11-smooth m, including 2.
rest = math.prod(F(p,p-1) for p in P[1:])
groups = Counter()
for m in smooth(0,2):
    rest-=F(1,m)
    if 55440%m==0: continue
    # Necessary tests only. Any false positive makes the bound weaker.
    if pow(2,m,m+1)!=1: continue
    if any((m+1)%i==0 for i in range(2,min(1000,math.isqrt(m+1))+1)): continue
    groups[math.gcd(m,720)]+=F(1,m)
assert rest>0

print('S,unconditional_ppm,conditional_ppm')
for s,phases in sorted(starts.items()):
    live=[x for x in range(720) if all(x%m!=a for m,a in zip((4,6,10,12,16,18),phases))]
    price=rest
    for d,v in groups.items():
        price+=v*d*max(Counter(x%d for x in live).values())/720
    def ppm(n):
        return (F(n,55440)-price)*10**6//1
    inc={356:20,365:24,371:72,381:6,382:2,390:12,405:3}
    print(s,ppm(gaps[s]),ppm(gaps[s]+inc[s]) if s in inc else '',sep=',')
