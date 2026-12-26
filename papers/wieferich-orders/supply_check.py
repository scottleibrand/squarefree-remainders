"""Independent layer recurrence for the extended factor audit.
Save the lower gaps just before each possible last layer for follow-up tests.
"""
from verify_cooperation import bases, bit_count, S, L, up, step, factorint, primerange, n_order
from check_cycles import read_parts
from cassidy.capacities import digests
from pathlib import Path
from hashlib import sha256
from math import gcd
import numpy as np
import json,sys

N=1660
def orders(path,b):
    blocked={d for d,_ in read_parts(path,6000,True) if d>1228}
    assert len(blocked)==1180
    case={52:'a',64:'b'}[b]
    raw=Path('cassidy/'+case+'.json').read_bytes()
    assert sha256(raw).hexdigest()==digests[case]
    cap=json.loads(raw)
    return [(d,max(factorint(d)),cap[d] if d<=2200 else bit_count(d)//(2*b))
            for d in range(1229,L+1) if d not in blocked]

def groups(base,rows):
    weights={r:[] for r in primerange(2,N+4)}
    def w(d):return up(S*base[gcd(420,d)],420*d)
    for d,r,c in rows:
        if r in weights:weights[r].extend([(w(d),d//r)]*c)
    tail=up(S,L+1)
    low=sorted([x[0] for r in (2,3,5,7) for x in weights[r]]+[tail]*N,reverse=True)[:N]
    yield np.maximum(0,S*base[1]//420-np.cumsum([0]+low))
    for r in weights:
        if r<=7:continue
        fixed=[] if r==1093 else [w(int(n_order(2,r*r)))]
        if r==13:fixed+=[w(364),w(1755)]
        opt=sorted(weights[r]+[(tail,0)]*(N+1),reverse=True)[:N+1]
        yield r,fixed,opt

def replay(b,base,rows,folder):
    layers=groups(base,rows)
    f=next(layers)
    assert f[-1]>0
    goal={52:1518,64:1596}[b]
    edges=[]
    gaps=[]
    for r,fixed,pairs in layers:
        gaps.append(f)
        if 17<=r<=97:
            for k in range(1,r+1):
                assert 2*b*sum(c for d,q,c in rows if q==r and r*k%d==0)<=(r+1)*(k-1)
        opt=[w for w,_ in pairs[:N]]
        prefix=np.cumsum([0]+opt)
        for budget in (goal-1,goal):
            g=f[budget::-1]
            h=np.arange(budget+1,dtype=np.int64)
            clipped=np.minimum(h,np.searchsorted(-np.array(opt)*r,-g,side='right'))
            gain=clipped*g+r*(prefix[h]-prefix[clipped])
            for cost in fixed:gain+=np.minimum(g,r*cost)
            for j in np.where((h+len(fixed)>=r)&(gain>=g*r))[0].tolist():
                G=int(g[j])
                for m in range(2,11):
                    rhs=r*S*(m**3-m)
                    if 17<=r<=97:
                        rhs=min(rhs,(r+1)*(S*(m**3-m)-6*G*sum(range(m))))
                    if 12*b*G*(m*(r-len(fixed))-j)>rhs:break
                else:
                    assert budget==goal
                    edges.append((r,j,G))
        f=step(f,r,fixed,opt)
    assert bool(edges)==(base[1]==310)
    print('b',b,'initial',base[1],'excluded through',goal-1,'next',edges,flush=True)
    if folder:np.save(Path(folder)/f'gap-{b}-{base[1]}',np.array(gaps))

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for b in (52,64):
        rows=orders(sys.argv[1],b)
        for base in bases():
            replay(b,base,rows,sys.argv[2] if len(sys.argv)>2 else None)
