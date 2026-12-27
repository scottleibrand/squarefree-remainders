"""Bound each row using the partners demanded by every hole it hits."""
from supply_check import S, up, orders, bases, groups
from math import gcd,lcm
from sympy import totient,n_order,divisors
from functools import cache

@cache
def cap(r,M,b):
    return sum(((r-1)*int(totient(t))+2)//(2*b) for t in divisors(M) if r*t>1228 and t%r)

from pathlib import Path
import sys,numpy as np

def top(items,h):
    total=0
    for w,k in sorted(items,reverse=True):
        n=min(k,h)
        total+=w*n
        h-=n
        if not h:return total
    assert False

def partner(r,h,g,c,base):
    R=r-1
    def weight(t):return up(S*base[gcd(r*t,420)],420*t)
    tail=up(S*r,10001)
    w={t:weight(t) for t in c}
    for step in range(1):
        v=w.copy()
        for t in c:
            if t%r==0 or w[t]<=tail:continue
            for a in (2,0,1,4):
                scores=[(4*up(S,lcm(t,u))+a*w[u],k) for u,k in c.items()]
                scores.append((4*up(S,t*(10000//(t*r)+1))+a*tail,h))
                x=top(scores,h)-a*R*g
                v[t]=min(v[t],max(0,up(x,4*R)))
        w=v
        total=top([(w[t],k) for t,k in c.items()]+[(tail,h)],h)
        if total<R*g:return step+1
    return 0

def run(b,rows,n,base,folder,screen=None):
    gaps=np.load(Path(folder)/f'gap-{b}-{base[1]}.npy')
    layers=groups(base,rows);next(layers)
    count=[0]*5
    for (r,fixed,opt),f in zip(layers,gaps,strict=True):
        g=f[n::-1]
        h=np.arange(n+1,dtype=np.int64)
        w=np.array([r*x for x,t in opt],dtype=np.int64)
        pref=np.cumsum(np.r_[0,w])
        idx=np.minimum(h,np.searchsorted(-w,-g,side='right'))
        gain=idx*g+(pref[h]-pref[idx])+sum(np.minimum(g,r*x) for x in fixed)
        for j in np.where((h+len(fixed)>=r)&(gain>=g*r))[0].tolist():
            G=int(g[j])
            if any(12*b*G*(m*(r-len(fixed))-j)>r*S*(m**3-m) for m in range(2,11)):continue
            assert r>13
            assert G>0
            singles=2*(r-1)-j
            if singles>0 and S//G<=500 and not any(2*b*singles<=(r-1)*M and
                 cap(r,M,b)>=singles and (j>=r or M%int(n_order(2,r))==0) and
                 420*M*G<=S*base[gcd(420,M)] for M in range(1,S//G+1)):
                count[4]+=1
                continue
            c={d//r:k for d,q,k in rows if q==r and k}
            result=partner(r,j,G,c,base)
            if not result and screen and screen(r,j,G):continue
            count[result]+=1
            if not result:print("open",b,n,r,j,G,flush=True)
    print(b,base[1],n,count,flush=True)
    return count[0]

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for b,n in [(52,int(sys.argv[3])),(64,int(sys.argv[4]))]:
        rows=orders(sys.argv[1],b)
        for base in bases():
            assert run(b,rows,n,base,sys.argv[2])==0
