"""Necessary conditions allowing any re-use and rearrangement inside the divisor family."""
from math import prod, ceil
from fractions import Fraction as F
from sympy import divisors, isprime, n_order
from check_cycles import read_parts
import sys,csv

def family(s):
    with open('cooperation'+s+'.csv') as f:
        return sorted({int(d) for _,t,_,q in csv.reader(f) for d in divisors(17*int(t)*int(q))})
def assess(D,cap):
    ordinary=[(p,int(n_order(2,p*p))) for p in D if p>2 and isprime(p) and p not in [1093,3511]]
    known=ordinary+[(1093,364),(3511,1755)]
    fixed=[d for p,d in known if d in D]
    gap=1-sum(F(1,d) for d in fixed)
    slots=[(d,cap[d]) for d in D if cap[d]]
    mass=sum(F(n,d) for d,n in slots)
    print('ordinary and known',fixed,'eligible orders',len(slots),'max coverage millionths',ceil((1-gap+mass)*10**6))
    if mass<gap:return
    def fill(a,budget):
        count=0
        for value,n in sorted(a,reverse=True):
            if n*value>=budget:return count+ceil(budget/value)
            count+=n
            budget-=n*value
        raise AssertionError
    print('min primes',fill([(F(1,d),n) for d,n in slots],gap),
          'min distinct orders',fill([(F(n,d),1) for d,n in slots],gap))
    for k in [1,4,8,12,16,20,24,32,40,50,60,80,100]:
        need=gap-sum(F(min(k-1,n),d) for d,n in slots)
        if need<=0:break
        print('at least',k,'simultaneous squares each on at least',
              fill([(F(n-k+1,d),1) for d,n in slots if n>=k],need),'orders')
    print('forced peak',next(k for k in range(1,1+max(n for d,n in slots))
        if sum(F(min(k,n),d) for d,n in slots)>=gap))

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    audit={int(d) for d,_ in read_parts(sys.argv[1],1650,True)}
    assert len(audit)==1532
    for s in ('23','64','_long'):
        D=family(s)
        for b in (52,64):
            # Combine the prior audit, 1666, and (only in B) the 7225 cap.
            # Compute exact primitive bit lengths for each remaining order.
            parts={1:1}
            cap={}
            for d in D:
                if d>1:
                    parts[d],rem=divmod((1<<d)-1,prod(parts[j] for j in divisors(d) if j<d))
                    assert rem==0
                cap[d]=0 if d==1 or d in audit or d==1666 else (parts[d].bit_length()-1)//(2*b)
                if d==7225 and b==64:cap[d]=min(cap[d],41)
            print('family',s,'divisors',len(D),'cutoff bits',b)
            assess(D,cap)
