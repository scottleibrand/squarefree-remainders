"""Audit the projections recorded at equality and produce outside charges."""
from prepare import *
from fractions import Fraction
from collections import defaultdict
args=sys.argv[1:]
if not __debug__:raise RuntimeError
def profiles(src):
    return {tuple(map(int,line.split()[2:])) for line in Path(src).read_text().splitlines()
            if line.startswith('profile 427 ')}
u,v=map(profiles,args[:2])
assert u==v and len(u)==58237
assert all(min(x)>=0 and sum(x)==7804 and x[1]==0 for x in u)
print('identical projections',len(u))
for f in (lambda x:x[5],lambda x:sum(x[1::2])):
    print('range', min(map(f,u)),max(map(f,u)))
assert {x[5] for x in u}=={2551,2552}
am=read(args[2])[427][1]
for addr in (734,53):
    am[L]=addr
    h=gaps(am)
    counts=[sum(x%6==j for x in h) for j in range(6)]
    assert len(h)==7804 and counts[5]==(2551 if addr==53 else 2552)
    assert any(sorted(x[::2])==sorted(counts[::2]) and list(x[1::2])==counts[1::2] for x in u)
    print('phase at 55440',addr,'counts',counts)
print('gcd with 720, weight per unit reciprocal')
for d in range(2,721,2):
    if 720%d:continue
    bins=[0]*d
    for x in range(720):
        if all(x%m!=am[m] for m in [4,6,10,12,16,18]):
            bins[x%d]+=16+(x%6==5)
    rate=Fraction(max(bins)*d,720)
    assert rate<=16+(d%18==0)
    print(d,rate)
