"""Independent order-capacity check. Run in a scratch directory. Needs python-flint."""
from flint import fmpz
from math import gcd, isqrt, lcm, prod
from hashlib import sha256
import json

P, N = 10**7, 2200
cutoffs = {'a': 67 * 10**14, 'b': 2**64}
digests = {'a':'b06890d7801e5399ceea59126a70b99f4b6151ee58bd8b3716b482cc9796052d',
           'b':'99184076b2f7f2e956793cc28a4a9d854473b3f1e3b6f59299ffc81d66d0dcd2'}

def stripped():
    # Remove all small factors in bulk, without calculating orders of small primes.
    v = [(1<<i)-1 for i in range(N+1)]
    for i in range(2,N+1):
        for j in range(2*i,N+1,i):
            v[j],rem=divmod(v[j],v[i])
            assert not rem
    small = int(fmpz.primorial_ui(P).gcd(fmpz(prod(v[1:]))))
    for i in range(2,N+1):
        while (c:=gcd(v[i],small))>1:
            v[i]//=c
    return v

def compartments(t,n):
    if t%8!=4:
        return (n,)
    h=t//4
    a=gcd(n,2**h+1+2**((h+1)//2))
    b=n//a
    assert gcd(a,b)==1
    return a,b

# Filter a flat interval of candidate indices with periodic bit strings.
# No CRT enumeration or floating point, and no need for the test modulo 64.
mods=[p for p in range(3,200,2) if all(p%i for i in range(2,isqrt(p)+1))]
qr={p:{i*i%p for i in range(1,p)} for p in mods}
def screen(t,n,bound):
    H=lcm(t,2)
    stop=(bound-1)//H+1
    filters=[]
    for p in mods:
        assert n%p
        if H%p==0:
            if n%p not in qr[p]:return
            continue
        word=sum(1<<i for i in range(p) if n*(1+i*H)%p in qr[p])
        filters.append((word,p))
    size=1<<19
    # Create repeated binary strings by doubling then shift by the offset.
    masks=[]
    for bits,p in filters:
        w=p
        while w<size+p:
            bits |= bits<<w
            w*=2
        masks.append((bits,p))
    for start in range(0,stop,size):
        active=(1<<min(size,stop-start))-1
        for bits,p in masks:
            active &= bits>>(start%p)
            if not active:break
        while active:
            j=start+active.bit_length()-1
            d=1+j*H
            assert n%d or isqrt(n//d)**2!=n//d,(t,d)
            active ^= 1<<(j-start)

def compute(v,B):
    caps=[0]*(N+1)
    count=0
    for t in range(2,N+1):
        for n in compartments(t,v[t]):
            square=isqrt(n)**2==n
            remain=n
            k=0
            while remain>=B*B*(1 if square else P+1):
                k+=1
                remain//=B*B
            if k and not square and remain<=2*10**11:
                screen(t,n,remain)
                count+=1
                k-=1
            caps[t]+=k
    return caps,count

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    v=stripped()
    for case,B in cutoffs.items():
        caps,count=compute(v,B)
        data=(json.dumps(caps,separators=(',',':'))+'\n').encode()
        digest=sha256(data).hexdigest()
        print(case,B,'sum',sum(caps),'screens',count,digest,flush=True)
        assert digests[case]==digest
        with open(case+'.json','wb') as f:f.write(data)
