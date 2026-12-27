"""Use the real union of the three short periods. One row per required subset."""
from collections import Counter
from math import perm
from pathlib import Path
import sys

bands=[(64,66,12),(66,69,14),(69,72,16),(72,75,19),(75,78,21)]
def plan():
    for L,H,m in bands:
        # Want >=14 misses. A violation has at least L-m-13 distinct hits through 97.
        target=L-m-13
        def classes(p):
            return {a:{i for i in range(1,L+1) if pow(2,i,p*p)==a} for a in range(p*p)}
        counts=Counter(len(a|b|c) for a in classes(3).values() for b in classes(5).values() for c in classes(7).values())
        for h,c in sorted(counts.items()):
            s=h+21-target
            if s<0:continue
            assert s<=1
            K=6 if L<=69 else 7
            for skip in (range(K+1) if s else [-1]):
                yield (L,H,target,K,s,skip),(c,c*perm(L-h,3),perm(L,K-3))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    jobs=dict(plan())
    if len(sys.argv)==1:
        for row in jobs:print(*row)
    else:
        total=0
        for line in Path(sys.argv[1]).read_text().splitlines():
            row=list(map(int,line.split()))
            assert len(row)==12
            a,b,c=jobs.pop(tuple(row[:6]))
            assert row[6:9]==[a,b,c] and row[9]>=row[10]>=0 and row[11]==0
            total+=row[10]
        assert not jobs
        print('All bands and phase classes covered. In-band joins',total)
        from size_sets import primes
        teams=[list(map(int,line.split())) for line in Path('joint_high.txt').read_text().splitlines()]
        allowed=primes(101,229)
        assert len(allowed)==25 and len(teams)==3
        seen=set()
        results=Path('joint_high_results.txt').read_text().splitlines()
        assert len(results)==3
        for team,row in zip(teams,results):
            L,H,*ps=team
            assert (L,H)==(78,80) and len(ps)==7
            for p in ps:
                assert p in allowed and p not in seen
                seen.add(p)
            label,stats=row.split(' : ')
            assert list(map(int,label.split()))==team
            left,right,joins,passed=map(int,stats.split())
            assert left==78**3 and right==78**4 and joins>0 and passed==0
        print('Final band covered by three disjoint teams.')
