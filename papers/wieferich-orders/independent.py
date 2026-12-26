"""Recompute phase, order and fee bounds with exact fractions. Needs verified capacity JSON and Cunningham data."""
from sympy import primerange, n_order, divisors, factorint
from math import gcd, ceil, prod
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
from check_cycles import read_parts
import json,sys
if not __debug__:raise RuntimeError
# Verify the small alternative prime-search input directly.
assert [p for p in primerange(3,2**23) if pow(2,p-1,p*p)==1]==[1093,3511]
wheel={}
for a in range(20):
 for b in range(21):
  free=set(range(420))-set(range(0,420,6))-set(range(a,420,20))-set(range(b,420,21))
  profile=tuple((g,max(Counter(i%g for i in free).values())*g) for g in divisors(420))
  wheel[profile]=dict(profile)
assert len(wheel)==4
fixed=[(p,int(n_order(2,p*p))) for p in primerange(11,4097)]
T=F(1,192)+F(4,945)
def w(A,d):return F(A[gcd(d,420)],420*d)
def remainder(A):
 R=A[1]
 for g in A:
  if g>1:
   q=min(factorint(g))
   assert A[g]*(q-1)<=R*q
 return 1-(T+sum(w(A,d) for _,d in fixed))*420/R
rho=min(map(remainder,wheel.values()))
assert [ceil(2*b*rho) for b in [23,52,64]]==[43,96,118]
print('prime scan through 2^23 and distinct-order bounds 43, 96, 118 passed')
if len(sys.argv)==1:sys.exit()
skip={d for d,_ in read_parts(sys.argv[1],1650,True)}|{1666}
assert len(skip)==1533 and not set(range(2,1229))-skip
# A second cyclotomic calculation by Moebius inversion.
def phi2(d):
 divs=[1]
 for p in factorint(d):divs += [-v*p for v in divs]
 def f(i):return 2**(d//abs(i))-1
 a,b=divmod(prod(f(i) for i in divs if i>0),prod(f(i) for i in divs if i<0))
 assert not b
 return a
orders={d:(max(factorint(d)),phi2(d).bit_length()-1) for d in range(1229,5001) if d not in skip}
for bits,key in [(52,'a'),(64,'b')]:
 caps=json.loads(Path('cassidy/'+key+'.json').read_text())
 groups=defaultdict(list)
 for p,d in fixed:
  groups[max(factorint(d))].append((d,None))
 for d,(q,log) in orders.items():
  c=caps[d] if d<=2200 else log//(2*bits)
  if c:groups[q if q>7 else 1].append((d,c))
 def gap(A,z,y,k):
  h=F(A[1],420)
  for q in sorted(groups):
   assert q==1 or q>7
   loss=0
   for d,c in groups[q]:
    assert d%q==0 and (q==1 or max(factorint(d))==q)
    t=min(w(A,d),h/q)
    # Enumerate all possible multiplicities instead of using endpoint algebra.
    loss+=t if c is None else max(n*(t-z)-y*(n>k) for n in range(c+1))
   h-=loss
   assert h>0
  return h-T
 for row in Path('order_groups.txt').read_text().splitlines()[6:]:
  b,k,x,u,lower,*claimed=map(int,row.split())
  if b!=bits:continue
  z,y=F(x,10**6),F(u,10**6)
  assert z>=F(1,5001)
  h=min(gap(A,z,y,k) for A in wheel.values())
  assert h>=F(lower,10**12)
  result=[ceil(h/z)]+[max(0,ceil((h-n*z)/y)) for n in [(1385 if b==52 else 1439),1500,1800]]
  print(bits,k,x,u,result,flush=True)
  assert result==claimed
