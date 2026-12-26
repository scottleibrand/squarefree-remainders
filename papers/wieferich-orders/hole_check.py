"""Final-layer exclusion at fixed budgets. Reuse only the earlier gap recurrence."""
from verify_cooperation import bases, bit_count, S, L, up, step, factorint, primerange, n_order
from check_cycles import read_parts
from cassidy.capacities import digests
from pathlib import Path
from hashlib import sha256
from math import gcd
import numpy as np
import json,sys

def audit(N,b,base,orders):
    weights={r:[] for r in primerange(2,N+4)}
    def w(d):return up(S*base[gcd(420,d)],420*d)
    for d,r,c in orders:
        if r in weights:weights[r].extend([w(d)]*c)
    tail=up(S,L+1)
    low=sorted([x for r in (2,3,5,7) for x in weights[r]]+[tail]*N,reverse=True)[:N]
    f=np.maximum(0,S*base[1]//420-np.cumsum([0]+low))
    assert f[-1]>0
    used={}
    edges=[]
    cutoffs=(b+1,b+8,b+16,2*b)
    for r in weights:
        if r<=7:continue
        if 17<=r<=97:
            for delta in range(1,r+1):
                slots=sum(c for d,q,c in orders if q==r and r*delta%d==0)
                assert 2*b*slots<=(r+1)*(delta-1)
        fixed=[] if r==1093 else [w(int(n_order(2,r*r)))]
        if r==13:fixed+=[w(364),w(1755)]
        opt=sorted(weights[r]+[tail]*N,reverse=True)[:N]
        holes=f[::-1]
        h=np.arange(N+1,dtype=np.int64)
        prefix=np.cumsum([0]+opt)
        clipped=np.minimum(h,np.searchsorted(-np.array(opt)*r,-holes,side='right'))
        gain=clipped*holes+r*(prefix[h]-prefix[clipped])
        for cost in fixed:gain+=np.minimum(holes,r*cost)
        for j in np.where((h+len(fixed)>=r)&(gain>=holes*r))[0].tolist():
            g=int(holes[j])
            for m in range(2,11):
                bonus=int(17<=r<=97)
                rhs=min(r*S*(m**3-m),(r+bonus)*S*(m**3-m)
                        -6*g*bonus*(r+1)*sum(range(m)))
                if 12*b*g*(m*(r-len(fixed))-j)>rhs:
                    used[m]=used.get(m,0)+1
                    break
            else:
                # Directly enumerate proposed counts of small primes, using
                # the unsimplified two-set formula from allHoles.
                assert r>13 and g>0 and j<=N
                def necessary(d):
                    for small in range(j+1):
                        if all(12*(b+d)*g*m*r <= 12*b*g*(j+m*len(fixed)) +
                               12*d*g*(j-small+m*(len(fixed)+small)) +
                               r*S*(m**3-m) for m in range(2,21)):
                            return small
                    raise ArithmeticError
                edges.append((r,j,g,*(necessary(B-b) for B in cutoffs)))
        f=step(f,r,fixed,opt)
    print('b',b,'initial',base[1],'tested',N,'first sufficient m',used,flush=True)
    if '--tight' in sys.argv:
        assert not edges,edges
        return
    if edges:
        assert N in (1384,1438)
        assert base[1]==310 and {e[0] for e in edges}=={73}
        counts=tuple(map(min,list(zip(*edges))[3:]))
        print('surviving tests',len(edges),'r=73, h range',min(e[1] for e in edges),max(e[1] for e in edges),
              'cutoffs',cutoffs,'required',counts,flush=True)
        assert counts=={52:(0,16,25,34),64:(0,23,28,34)}[b]
    else:assert base[1]!=310 or N in (1383,1437)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    blocked={d for d,_ in read_parts(sys.argv[1],1650,True) if d>1228}
    assert len(blocked)==305
    peak={d:max(factorint(d)) for d in range(1229,L+1)}
    v={d:bit_count(d) for d in range(2201,L+1)}
    for b,case,N in [(52,'a',1383),(64,'b',1437)]:
        raw=Path('cassidy/'+case+'.json').read_bytes()
        assert sha256(raw).hexdigest()==digests[case]
        cap=json.loads(raw)
        if '--tight' in sys.argv:
            cap[2044]=min(cap[2044],5)
            cap[2190]=min(cap[2190],2)
        rows=[(d,r,cap[d] if d<=2200 else v[d]//(2*b)) for d,r in peak.items() if d not in blocked]
        for base in bases():
            if '--tight' not in sys.argv:audit(N,b,base,rows)
            audit(N+1,b,base,rows)
