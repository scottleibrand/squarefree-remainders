"""Count different smallest square witnesses, retaining holes in the set of counts."""
from itertools import product
from math import prod

def periodic(k):
    periods=(6,20,21)
    extra=sum((k-1)//d for d in (110,156,136,253,155))
    def rows(d):
        yield 0
        for b in range(d):
            yield sum(1<<i for i in range(b,k,d))
    result={}
    for x,y,z in product(*(rows(d) for d in periods)):
        used=int(x!=0)+int(y&~x!=0)+int(z&~(x|y)!=0)
        total=k-(x|y|z).bit_count()+used
        for d in range(max(used,total-extra),total+1):
            result[d]=min(3-used,result.get(d,3))
    return sorted(result.items())

def direct():
    # Direct modular test on all odd representatives. Work one position
    # at a time. This computation does not use the orders or any alignment.
    book=[{} for _ in range(258)]
    for n in range(1,2*9*25*49,2):
        a=n%9;b=n%25;c=n%49
        u=v=w=1
        used=unexplained=0
        for j in range(1,258):
            u=u*2%9;v=v*2%25;w=w*2%49
            if u==a:used|=1
            elif v==b:used|=2
            elif w==c:used|=4
            else:unexplained+=1
            d=unexplained+used.bit_count()
            s=3-used.bit_count()
            if s<book[j].get(d,4):book[j][d]=s
    return book

def run():
    raw=direct()
    print('Independent check on 11,025 odd residues, all 257 lengths')
    for k in range(1,258):
        extra=sum((k-1)//d for d in (110,156,136,253,155))
        check={}
        for d,s in raw[k].items():
            for v in range(max(3-s,d-extra),d+1):
                check[v]=min(s,check.get(v,4))
        assert check==dict(periodic(k))
        if k in (16,32,45,64,80,83,89,110,128,192,257):
            print('k',k,'extra allowance',extra,'counts',*sorted(check))
    assert sorted(raw[64])==[49,50,51,52,53,54,55,59,60,61,62,64]
if __name__=='__main__':
    assert __debug__
    run()
