"""Independent dyadic enclosure for the ordered quadrant. No floating point."""
from fractions import Fraction as Q
from functools import lru_cache

N=512
m=32
end=45
@lru_cache(None)
def L(x):
    # floor N log2(1+(x/m)^2), with no mantissa truncation
    return ((x*x+m*m)**N).bit_length()-1-10*N

# dyadic upper ceilings from integer comparisons
def root(k):
    x=1 << (30*N+k)
    a,b=1<<30,1<<31
    while a+1<b:
        c=(a+b)//2
        if c**N>=x:b=c
        else:a=c
    return b
R=[root(k) for k in range(N)]
grid=[0]
while grid[-1]<m<<end:
    x=grid[-1]
    grid.append(x+(1<<max(0,x.bit_length()-6)))
bins=list(zip(grid,grid[1:]))
# Linear forms in u and v=t-u. Each weight is -648 times
# the corresponding cosine coefficient after product expansion.
terms=[(-168,1,1),(-168,1,0),(24,2,2),(24,2,0),
       (-49,2,1),(-49,0,1),(-1,4,2),(-1,0,2),
       (7,3,2),(7,1,2),(7,3,1),(7,-1,1)]
def bound(a,b,c,d):
    s=0
    for w,i,j in terms:
        if w<0:s+=w*L(i*a+j*c)
        else:s+=w*(1+L(max(abs(i*a+j*c),abs(i*b+j*d),abs(i*a+j*d),abs(i*b+j*c))))
    e,k=divmod(min(0,-((-s)//324)),N)
    assert e>=-256
    return (R[k]*(b-a)*(d-c))<<(256+e)
S=sum(bound(a,b,c,d) for a,b in bins for c,d in bins)
T=Q(S, m*m*2**286)
# outside the square implies t>2^45
tail=Q(139,100)*(Q(9,2)*(9+Q(735,1000))/2**10-Q(24,2**15))
cap=12*(T+tail)/Q(314159,100000)**4
print(len(bins)**2,T,tail,cap,sep='\n')
print('upper millionths',-(-cap*10**6//1))
assert cap<Q(271,100)
