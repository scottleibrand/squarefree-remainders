"""Emit the same 10,000-order menus as the earlier Cassidy join, without singleton data."""
from cooperation import S, bits, largest, menus, read_parts, wheels
from cassidy.capacities import digests
from pathlib import Path
from hashlib import sha256
import json,sys

def emit(N,source):
    peak=largest(10000)
    v=bits(10000)
    blocked={d for d,_ in read_parts(source,1650,True) if d>1228}
    assert len(blocked)==305
    for case,b in [('a',52),('b',64)]:
        data=Path('cassidy/'+case+'.json').read_bytes()
        assert sha256(data).hexdigest()==digests[case]
        c=json.loads(data)
        if '--tight' in sys.argv:
            c[2044]=min(c[2044],5)
            c[2190]=min(c[2190],2)
        v[:len(c)]=[2*b*x for x in c]
        # For all applicable r, audit the short-distance premise of shortCap.
        for r in range(17,98):
            if peak[r]!=r:continue
            counts=[0]*(r+1)
            for t in range(1,r+1):
                d=r*t
                if d<1229 or d in blocked or peak[d]!=r:continue
                for delta in range(t,r+1,t):counts[delta]+=v[d]//(2*b)
            assert all(2*b*counts[k]<=(r+1)*(k-1) for k in range(1,r+1))
        for _,base in wheels():
            a=list(menus(N,b,peak,v,blocked,base))
            print(N,b,S,S*base[1]//420)
            print(*sorted((w for r,_,opt in a if r<=7 for w in opt),reverse=True)[:N])
            for r,fixed,opt in a:
                if r<=7:continue
                print(r,len(fixed),*fixed,*opt)
            print(0)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    emit(1600,sys.argv[1])
