"""Second replay using Möbius capacities, direct wheel sums and a vector recurrence."""
from supply_check import (orders, n_order, primerange, S, up, step, bases, N)
from partners import cap, top
from wheel_prices import SCALE, witnesses
from math import gcd, lcm
import numpy as np
import sys

def compatible(r,b,h,g,plain):
    need=2*(r-1)-h
    if need<=0 or S//g>500:return True
    for M in range(1,S//g+1):
        if h<r and M%int(n_order(2,r)):continue
        if g*M*420<=S*plain[gcd(M,420)] and cap(r,M,b)>=need:return True
    return False

def reject(r,h,g,menu,wt):
    tail=r*up(S,10001)
    credits={t:r*wt(r*t) for t in menu}
    required=(r-1)*g
    for _ in range(5):
        reduced=credits.copy()
        for t in menu:
            if t%r==0:continue
            for a in (4,2,1,0):
                scores=[(4*min(up(S,lcm(t,u)),credits[u])+a*credits[u],k)
                        for u,k in menu.items()]
                long=up(S,t*(10000//(r*t)+1))
                scores.append((4*min(tail,long)+a*tail,h))
                bound=up(max(0,top(scores,h)-a*required),4*(r-1))
                reduced[t]=min(reduced[t],bound)
        if top([(reduced[t],k) for t,k in menu.items()]+[(tail,h)],h)<required:return True
        if credits==reduced:break
        credits=reduced
    return False

def replay(b,rows,wheel,plain):
    n={52:1600,64:1660}[b]
    prices=[wheel.get(x,0) for x in range(420)]
    mx={z:max(sum(prices[i::z]) for i in range(z)) for z in plain}
    def wt(d):
        z=gcd(d,420)
        return up(S*mx[z],SCALE*lcm(420,d))
    menus={r:{} for r in primerange(2,N+4)}
    for d,p,k in rows:
        if k and p in menus:menus[p][d//p]=k
    def slots(ps):
        items=[wt(p*t) for p in ps for t,c in menus[p].items() for _ in range(c)]
        return sorted(items+[up(S,10001)]*n,reverse=True)[:n]
    f=np.maximum(0,S*sum(prices)//(420*SCALE)-np.cumsum([0]+slots([2,3,5,7])))
    assert f[-1]>0
    single=joint=0
    h=np.arange(n+1)
    for r in menus:
        if r<=7:continue
        fixed=[] if r==1093 else [wt(int(n_order(2,r*r)))]
        if r==13:fixed.extend(map(wt,[364,1755]))
        x=slots([r])
        g=f[::-1]
        clipped=np.minimum(h,np.searchsorted(-np.array(x)*r,-g,side='right'))
        pref=np.cumsum([0]+x)
        gain=clipped*g+r*(pref[h]-pref[clipped])+sum(np.minimum(g,r*v) for v in fixed)
        for j in np.flatnonzero((h+len(fixed)>=r)&(gain>=g*r)).tolist():
            G=int(g[j])
            assert G>0 and r>13
            if not compatible(r,b,j,G,plain):
                single+=1
                continue
            assert reject(r,j,G,menus[r],wt),(b,len(wheel),r,j,G)
            joint+=1
        f=step(f,r,fixed,x)
        assert np.all(f[1:]<=f[:-1])
    print(b,len(wheel),n,joint,single,0,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    lookup={p[1]:p for p in bases()}
    assert len(lookup)==4
    for b in (52,64):
        rows=orders(sys.argv[1],b)
        for wheel in witnesses(b):replay(b,rows,wheel,lookup[len(wheel)])
