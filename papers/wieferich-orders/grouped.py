"""Identify disjoint groups that cannot all achieve their individual coverage bounds."""
from itertools import combinations
from math import lcm
from supply_check import S, up, orders, groups, bases
import sys
import numpy as np
from sympy import n_order
from pathlib import Path

def charge(g,r,h,opt,slack):
    # Outside the first h slots every scaled credit is at most z.
    z=r*opt[h][0]
    candidates={}
    for w,t in opt[:h]:
        if not t or t%r==0 or r*w<=z:continue
        if t not in candidates:candidates[t]=[r*w,0]
        candidates[t][1]+=1
    remaining=r-1
    loss=0
    witness=[]
    while remaining:
        tt=[t for t in candidates if candidates[t][1]][:10]
        best=(0,(),0,0)
        for k in range(2,min(len(tt),6)+1):
            for a in combinations(tt,k):
                cnt=min(min(candidates[t][1] for t in a),remaining)
                off=min(candidates[t][0] for t in a)-z
                if off*cnt<=best[0]:continue
                overlap=sum(up(S,lcm(t,u)) for t,u in combinations(a,2))
                v=min(off,sum(candidates[t][0] for t in a)-g-overlap)
                if v*cnt>best[0]:best=(v*cnt,a,cnt,v)
        gain,a,cnt,v=best
        if not gain:break
        loss+=gain
        remaining-=cnt
        for t in a:candidates[t][1]-=cnt
        witness.append((a,cnt,v))
        if loss>slack:break
    return loss,witness

def final_test(b,base,rows,folder,cap,only73=False):
    gaps=np.load(Path(folder)/f'gap-{b}-{base[1]}.npy')
    layers=groups(base,rows);next(layers)
    kept=[]; proofs=[]
    for (r,fixed,opt),f in zip(layers,gaps,strict=True):
        if only73 and r!=73:continue
        assert f[0]>=f[cap] and (f[:-1]>=f[1:]).all()
        g=f[cap::-1]
        h=np.arange(cap+1,dtype=np.int64)
        w=np.array([r*x for x,t in opt],dtype=np.int64)
        pref=np.cumsum(np.r_[0,w])
        idx=np.minimum(h,np.searchsorted(-w,-g,side='right'))
        fixed_gain=sum((np.minimum(g,r*x) for x in fixed),np.zeros_like(g))
        gain=idx*g+(pref[h]-pref[idx])+fixed_gain
        for j in np.where((h+len(fixed)>=r)&(gain>=g*r))[0].tolist():
            G=int(g[j])
            for m in range(2,11):
                rhs=r*S*(m**3-m)
                if 17<=r<=97:
                    rhs=min(rhs,(r+1)*(S*(m**3-m)-6*G*sum(range(m))))
                if 12*b*G*(m*(r-len(fixed))-j)>rhs:break
            else:
                # Use *unclipped* paid credits, so a group's cost is monotone
                # in the true gap. There is at most one free row here.
                assert len(fixed)<=1
                if j==r-1 and G>0:
                    # All r rows are singletons, including the ordinary one.
                    t=int(n_order(2,r))
                    if (S//G)//t*t<2*b:
                        proofs.append((r,j,G,-1,[]))
                        continue
                slack=int(pref[j]+fixed_gain[j]-r*G)
                loss,witness=charge(G,r,j,opt,slack)
                if loss<=slack:kept.append((r,j,G,slack-loss))
                else:proofs.append((r,j,G,slack,witness))
    return kept,proofs
def demand(b,base,rows,kept,log):
    layers=groups(base,rows)
    next(layers)
    r,fixed,opt=next(t for t in layers if t[0]==73)
    for t,need in {52:{19:11,21:5,23:10,25:8,27:9,29:13,31:15,33:8,35:11},
                   64:{19:9,21:5,23:9,25:9,27:8,29:11,31:12,33:9,35:9,37:5}}[b].items():
        restricted=sorted([e for e in opt if e[1]!=t]+[e for e in opt if e[1]==t][:need-1],reverse=True)
        for _,h,g,_ in kept:
            assert len(restricted)>h and len(fixed)==1
            slack=sum(r*w for w,x in restricted[:h])+g-r*g
            loss,groupsUsed=(0,[]) if slack<0 else charge(g,r,h,restricted,slack)
            assert loss>slack
            print(b,base[1],t,r,h,g,len(groupsUsed),file=log)
            for a,cnt,v in groupsUsed:
                print(cnt,len(a),*a,file=log)
        print("top 73",b,"order",73*t,"requires",need,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with open(sys.argv[3],"w") as log:
        for b in (52,64):
            rows=orders(sys.argv[1],b)
            for base in bases():
                for only in (False,True):
                    bound={(52,False):1525,(52,True):1532,(64,False):1606,(64,True):1615}[b,only]
                    kept,proofs=final_test(b,base,rows,sys.argv[2],bound-1,only)
                    assert not kept,(b,base[1],bound-1,kept)
                    nxt,excluded=final_test(b,base,rows,sys.argv[2],bound,only)
                    print(b,base[1],"73" if only else "all",bound-1,len(proofs),
                          "excluded, next",[(r,j) for r,j,_,_ in nxt],flush=True)
                    for r,j,g,slack,groupsUsed in proofs:
                        print(b,base[1],int(only),r,j,g,len(groupsUsed),file=log)
                        for a,cnt,v in groupsUsed:
                            print(cnt,len(a),*a,file=log)
                    if only:
                        for r,j,g,slack,groupsUsed in excluded:
                            print(b,base[1],2,r,j,g,len(groupsUsed),file=log)
                            for a,cnt,v in groupsUsed:
                                print(cnt,len(a),*a,file=log)
                        if nxt:demand(b,base,rows,nxt,log)
