"""Small, inspectable replacement for the original permutation search.
Run python3 match.py 12 1 to require failures 0..12, attaching 3 to e = 1.
A second residue can be specified for 5, then one for 7. Large cases are costly.
"""
import sys,math
from itertools import combinations,permutations
from bisect import bisect_right
from sympy import primerange

def combine(a,m,b,r):
    return a+m*((b-a)*pow(m,-1,r)%r)
def candidates(end,residues):
    slots=set(range(end+1))
    ps=list(primerange(2,300))
    fixed=[0,*residues]
    a,m=0,1
    for q,i in zip(ps,fixed):
        if not 0<=i<=end:raise ValueError(i)
        t=pow(2,i,q*q)
        a=combine(a,m,t,q*q);m*=q*q
        slots={j for j in slots if pow(2,j,q*q)!=t}
    slots=sorted(slots)
    n=len(slots)
    primes=ps[len(fixed):len(fixed)+n]
    if n<2:raise ValueError('Use a longer window')
    split=n//2
    L=m*math.prod(p*p for p in primes[:split])
    R=math.prod(p*p for p in primes[split:])
    inv=pow(L,-1,R)
    def terms(qs,mod):
        return [[(mod//(q*q))*pow(mod//(q*q),-1,q*q)*pow(2,i,q*q)%mod for i in range(end+1)] for q in qs]
    l=terms(primes[:split],L)
    r=terms(primes[split:],R)
    fixed_part=(L//m)*pow(L//m,-1,m)*a%L
    for subset in combinations(slots,split):
        others=set(slots)-set(subset)
        left={}
        for perm in permutations(subset):
            x=(fixed_part+sum(t[i] for t,i in zip(l,perm)))%L
            pos=x*inv%R
            left[pos]=min(x,left.get(pos,L))
        keys=sorted(left)
        for perm in permutations(others):
            y=sum(t[i] for t,i in zip(r,perm))*inv%R
            key=keys[bisect_right(keys,y)-1]
            result=left[key]+L*((y-key)%R)
            if result>2**end:yield result
def run(end,residues):
    n=min(candidates(end,residues))
    if not all(any((n-2**e)%(p*p)==0 for p in primerange(2,300)) for e in range(end+1)):raise ValueError(n)
    print(end,residues,n)
if __name__=='__main__':run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
