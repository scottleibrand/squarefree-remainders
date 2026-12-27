"""Exact upper-tail price test for covers at the two new thresholds.
No solver, floating point, DP or partner pass is used here.
"""
from wheel_prices import witnesses
from supply_check import orders,up
from sympy import primerange,n_order,divisors
from math import gcd
from pathlib import Path
import sys

def least(amount,credits):
    if amount<=0:return 0
    for i,v in enumerate(sorted(credits,reverse=True),1):
        amount-=v
        if amount<=0:return i
    raise AssertionError('insufficient credits')

def verify(b,n,rows,wh,lines,wide=False):
    Q=list(primerange(17,n+4))
    bits,profile,x,*a=map(int,next(lines).split())
    w=list(map(int,next(lines).split()))
    assert bits==b and profile==len(wh)==len(w) and min(w)>=0
    assert len(a)==len(Q) and x>=a[0] and a==sorted(a,reverse=True)
    assert a[-1]*10001>=420*max(w)
    values=dict(zip(wh,w))
    tab=[values.get(i,0) for i in range(420)]
    Z={k:k*max(sum(tab[j::k]) for j in range(k)) for k in divisors(420)}
    def credit(d):return up(Z[gcd(d,420)],d)
    if wide:
        Q=list(primerange(17,2004))
        a.extend([a[-1]]*(len(Q)-len(a)))
    price=dict(zip(Q,a))
    # Always allow the two known Wieferich rows and ordinary 11,13.
    budget=n*x+sum(credit(d) for d in (110,156,364,1755))
    extras={q:[] for q in Q}
    for d,r,c in rows:
        if not c or r>Q[-1]:continue
        bonus=credit(d)-price.get(r,x)
        if bonus<=0:continue
        if r<=13:budget+=c*bonus
        else:extras[r].append((d,c,bonus))
    score={}
    for q in Q:
        free=0 if q==1093 else credit(int(n_order(2,q*q)))
        score[q]=free+sum(c*t for _,c,t in extras[q])-(q-2)*(x-price[q])
    slack=budget+sum(max(0,z) for z in score.values())-sum(w)
    if wide:
        limits={}
        for j in range(1,14):
            lost=0
            gains=[]
            for q in Q:
                bonus=[(c-j)*t for _,c,t in extras[q] if c>j]
                # Compare allowing all bonuses with limiting every period
                # to j suppliers. Each exception restores at most its bonus.
                loss=min(max(0,score[q]),sum(bonus))
                lost+=loss
                gains.extend(min(loss,u) for u in bonus)
            for m in sorted({n,1700,1750,1800,1850,1900,2000}):
                avail=slack+(m-n)*x
                if avail>=0:limits[m,j+1]=least(lost-avail,gains)
        return limits
    print('bits',b,'N',n,'profile',profile,'slack',slack)
    if slack<0:return set(),set(),{}
    assert budget<sum(w)  # at least one high coordinate must be used
    last={q for q in Q if slack+score[q]>=sum(max(0,score[t]) for t in Q if t>=q)}
    forced={q for q in Q if score[q]>slack}
    print('last',*sorted(last))
    print('forced',*sorted(forced))
    # Spend the same slack only once across all the mandatory peaks.
    all_v=[item for q in forced for item in extras[q]]
    target=sum(c*t for _,c,t in all_v)-slack
    print('pooled short rows',least(target,[t for _,c,t in all_v for _ in range(c)]))
    for j in (1,2,3,4,5,6,7,8,9,10,11,12):
        remaining=target-sum(min(c,j)*t for _,c,t in all_v)
        m=least(remaining,[(c-j)*t for _,c,t in all_v if c>j])
        if m: print('at least',j+1,'suppliers on each of',m,'short periods')
    counts={}
    for q in sorted(forced):
        v=extras[q]
        # A missing bonus in a forced group uses up slack. Permit that
        # whole slack separately for each group. Their orders are disjoint.
        target=sum(c*t for _,c,t in v)-slack
        rows_needed=least(target,[t for _,c,t in v for _ in range(c)])
        repeat_needed=least(target-sum(t for _,_,t in v),[(c-1)*t for _,c,t in v])
        counts[q]=(rows_needed,repeat_needed)
        if q in (73,79) and rows_needed:
            print('eligible bonus periods',q,*[d for d,_,_ in v])
    return last,forced,counts

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    assert sys.argv[2:] in ([],["--partial"],["--range"])
    lines=iter(Path(__file__).with_suffix('.txt').read_text().splitlines())
    for b,n in ((52,1601),(64,1661)):
        rows=orders(sys.argv[1],b)
        if sys.argv[2:]:
            from partial_slots import reduced
            caps=reduced(sys.argv[1],b)
            new=[(d,r,min(k,caps[d])) for d,r,k in rows]
            print('tightened entries through 10000',sum(t!=u for t,u in zip(rows,new)))
            rows=new
        if sys.argv[2:]==['--range']:
            tests=[verify(b,n,rows,wh,lines,True) for wh in witnesses(b)]
            for m in sorted({n,1700,1750,1800,1850,1900,2000}):
                print('bits',b,'budget',m,'min periods with 2,3,5,10 suppliers',
                      *[min(max(t[m,i] for i in range(j,15)) for t in tests if (m,j) in t) for j in (2,3,5,10)])
            continue
        results=[verify(b,n,rows,wh,lines) for wh in witnesses(b)]
        choices=[(q,c) for last,q,c in results if last]
        assert choices
        mandatory=set.intersection(*(q for q,c in choices))
        print('combined last',*sorted(set.union(*(last for last,q,c in results))))
        print('combined mandatory',*sorted(mandatory))
        for q in sorted(mandatory):
            low=[min(c[q][i] for _,c in choices) for i in (0,1)]
            print('peak',q,'paid short rows',low[0],'repeated short periods',low[1])
    assert next(lines,None) is None
