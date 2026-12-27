"""Produce exact witnesses and certified-style input data for the two projections.

Standard library.  Python checks are independent of the hypotheses about
smaller inputs.  See README.md for the external coverage assumptions.
"""
from counts import periodic
import ast
import csv
import json
from itertools import product
from math import prod
from pathlib import Path

here = Path(__file__).resolve().parent
assert __debug__

def prime(p):
    return p > 1 and all(p % i for i in range(2,int(p**.5)+1))

primes = [p for p in range(3,2000,2) if prime(p)]
assert len(primes) > 257 and primes[23:25] == [97,101] and primes[48:50] == [229,233]
small = {3:6,5:20,7:21,11:110,13:156,17:136,23:253,31:155}
for p,d in small.items():
    assert pow(2,d,p*p)==1 and all(pow(2,j,p*p)!=1 for j in range(1,d))
# Other possible repeaters through 257 are excluded by ShiftCertificates.checked256.
assert all(len({pow(2,j,p*p) for j in range(1,258)})==257 for p in primes if p not in small)
P = primes[3:]
old = ast.literal_eval(next(r.value for r in ast.parse((here/'history.py').read_text()).body
        if isinstance(r,ast.Assign) and r.targets[0].id=='POS'))
anchors = old + [5570800711667488571843]*2 + [223017588458225161538135083,
    458131698095400953288132771] + [175505202649835772426956792677]*2 + [
    3556228673342869624667526270771157483]*2
rows = [(64,66,38,12),(66,69,38,14),(69,72,39,16),(72,75,39,19),
        (75,78,40,21),(78,83,42,22)]
assert all(l-t-m==14 for l,h,t,m in rows)

# Index bits run from zero, exponent names from one.
def mask(a,k,d):
    return sum(1<<i for i in range(a,k,d))

periods = list(small.values())
triple = [(x|y|z,(a,b,c)) for (a,x),(b,y),(c,z) in product(*[
    list(enumerate(mask(i,257,d) for i in range(d))) for d in periods[:3]])]

def design(k):
    avail=(1<<k)-1
    val,U,seed=max(((U&avail).bit_count(),U&avail,r) for U,r in triple)
    # Bound the saving from repeated hits by the best union minus three.
    # The first three primes can always be installed using singleton holes.
    lower = k + 3 - val - sum((k-1)//d for d in periods[3:])
    if k<=2:
        lower = k
    if k < len(anchors):
        return anchors[k],lower
    places = {p:i+1 for p,i in zip([3,5,7],seed)}
    for p in P:
        if U==avail:break
        d = small.get(p,257)
        i = ((avail ^ U) & -(avail ^ U)).bit_length()-1
        mark = mask(i,k,d)
        if d<k:
            _,mark,i=max(((mask(j,k,d)&~U).bit_count(),mask(j,k,d),j)
                          for j in range(d))
        places[p]=i+1
        U |= mark
    assert U==avail and len(places)>=lower
    # Odd CRT solutions, including one chosen power for each prime square.
    mods = [p*p for p in places]
    D = 2*prod(mods)
    weights = [(D//m)*pow(D//m,-1,m) for m in mods]
    start = list(places.values())
    # Redistribute singleton assignments. Verify the final number directly.
    fixed=[];free=[]
    for j,(p,i) in enumerate(places.items()):
        if p in small:fixed.append(j)
        else:free.append(j)
    base = D//2+sum(weights[j]*pow(2,start[j],mods[j]) for j in fixed)
    ans=2*D+2**k
    for off in range(min(16,max(1,len(free)))):
        x = (base+sum(weights[j]*pow(2,start[u],mods[j])
             for j,u in zip(free,free[off:]+free[:off])))%D
        ans=min(ans,2**k+1+(x-2**k-1)%D)
    return ans,lower

def certify(k,n):
    assert n%2 and n>2**k
    hits={}
    for p in primes:
        m=p*p
        t=n%m
        v=2
        for e in range(1,k+1):
            if v==t:hits.setdefault(e,p)
            v=v*2%m
        if len(hits)==k:break
    assert len(hits)==k,(k,n,set(range(1,k+1))-hits.keys())
    ps=[hits[e] for e in range(1,k+1)]
    assert all(prime(p) and (n-2**e)%(p*p)==0 for e,p in enumerate(ps,1))
    return ps

def main():
    designs = [design(k) for k in range(1,258)]
    # A smaller witness at any later index is valid at this index too.
    U = [0]+[min(x for x,_ in designs[k:]) for k in range(257)]
    need = [0]+[max(v for _,v in designs[:k]) for k in range(1,258)]
    assert U[1:24]==anchors[1:] and need[64:67]==[49,49,50] and need[83]>=63
    with (here/'surface.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['k','min_spare','max_spare','min_distinct','example','square_roots_in_order'])
        data=[]
        counts=[[]]
        actual=[[0,0,0]]
        for k,n in enumerate(U[1:],1):
            ps=certify(k,n)
            assert len(set(ps))>=need[k]
            hi=n.bit_length()-1-k
            lo=hi if k<=15 else max(0,64-k)
            assert 0<=lo<=hi and (k==1 or lo>=data[-1][0]-1)
            allowed=[(d,s) for d,s in periodic(k) if d>=need[k]]
            assert allowed[0][0]>=need[k] and len(set(ps)) in dict(allowed),(k,len(set(ps)),allowed)
            counts.append(allowed)
            known=[len(set(ps)),len(set(p for p in ps if p>97)),len(set(p for p in ps if p>229))]
            actual.append(known)
            data.append([lo,hi,need[k]])
            out.writerow([k,lo,hi,need[k],n,' '.join(map(str,ps))])
    payload = {'series':[[0,0,0]]+data,'screens':rows,'counts':counts,'actual':actual,'tight':[[64,66,9,37],[66,69,11,66],[69,72,13,69],[72,75,16,72]],'examples':[str(n) for n in U]}
    (here/'explorer'/'data.js').write_text('const RECORDS='+json.dumps(payload,separators=(',',':'))+';\n')
    print('All 257 examples checked by direct division.')
    for k in [1,15,16,21,22,23,24,30,40,50,60,64,65,66,72,78,80,82,83,90,110,128,192,257]:
        print(k,*data[k-1])
if __name__=='__main__':main()
