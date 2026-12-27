"""Fixed nonnegative witnesses. Verify phase coverage independently of their design."""
from pathlib import Path
from math import gcd
from collections import Counter
SCALE=10000

def witnesses(b):
    seen=set()
    for line in Path(__file__).with_name('wheel_prices.txt').read_text().splitlines():
        bits,y,z,*v=map(int,line.split())
        if bits!=b:continue
        holes=[x for x in range(420) if x%6 and x%20!=y and x%21!=z]
        assert len(v)==len(holes) and min(v)>=0 and max(v)==SCALE
        # x -> u*x+t fixes 0 mod 6 and permutes every divisor's classes.
        orbit={((u*y+t)%20,(u*z+t)%21) for u in range(420) if gcd(u,420)==1
               for t in range(0,420,6)}
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        yield dict(zip(holes,v))
    assert len(seen)==420

def priced(b):
    for witness in witnesses(b):
        base={}
        for k in range(1,421):
            if 420%k:continue
            sums=Counter()
            for x,w in witness.items():sums[x%k]+=w
            base[k]=k*max(sums.values())
        yield len(witness),base
