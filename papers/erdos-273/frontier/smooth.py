"""Upper weights for even 11-smooth moduli outside 55440, scaled by 10^12."""
from collections import Counter
from fractions import Fraction as F
from math import prod,gcd,isqrt,ceil
P=(2,3,5,7,11)
def generate(n,k):
    if k==len(P):
        yield n
    else:
        while n<=10**11:
            yield from generate(n,k+1)
            n*=P[k]
tail=prod(F(p,p-1) for p in P[1:])
W=Counter()
for m in generate(2,0):
    tail-=F(1,m)
    if 55440%m==0 or pow(2,m,m+1)!=1:continue
    if any((m+1)%d==0 for d in range(2,min(1000,isqrt(m+1))+1)):continue
    d=gcd(m,720)
    W[d]+=F(d,m*720)
assert tail>0
print(ceil(10**12*tail))
for d in sorted(W):print(d,ceil(10**12*W[d]))
