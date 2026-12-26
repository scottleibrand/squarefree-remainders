"""Exact direct checks for the two triangle inequalities, using Python integers."""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

I=range(5)
pairs=list(combinations(I,2))

def valid(w):
    return bool((w&3) or (w>>2).bit_count()>=2)

def table():
    rows = Path(__file__).with_name("charges.txt").read_text().splitlines()
    D=int(rows[0])
    assert D>0
    C={(i,j,x,y):0 for i,j in pairs for x in range(32) for y in range(32)}
    for line in rows[1:]:
        i,j,x,y,value=map(int,line.split())
        assert i<j and valid(x) and valid(y)
        assert (x>>j&1)==(y>>i&1)
        for u in permutations((0,1)):
            for v in permutations((2,3,4)):
                p=u+v
                def move(w):
                    return sum((1<<p[k]) for k in I if w>>k&1)
                a,b,c,d=p[i],p[j],move(x),move(y)
                key=(a,b,c,d) if a<b else (b,a,d,c)
                assert C[key] in (0,value)
                C[key]=value
    print("scale",D,"records",len(rows)-1,"nonzero labelled charges",sum(bool(v) for v in C.values()))
    return D,C

def forward(D,C):
    n=tight=0
    positions=list(combinations_with_replacement(I,2))
    for mask in range(1<<len(positions)):
        F=[0]*5
        for k,(i,j) in enumerate(positions):
            if mask>>k&1:
                F[i]|=1<<j
                F[j]|=1<<i
        if not all(valid(x) for x in F):
            continue
        value=sum(C[i,j,F[i],F[j]] for i,j in pairs)
        target=D*(3*sum(x.bit_count() for x in F)-25)
        assert value<=target, (F,value,target)
        n+=1
        tight+=value==target
    print("forward",n,"of",1<<len(positions),"tight",tight)

def reverse(C):
    for bit in (0,1):
        n=tight=0
        possible=[[w for w in range(32) if valid(w) and (w>>i&1)==bit] for i in I]
        for V in product(*possible):
            value=sum(C[i,j,V[j],V[i]] for i,j in pairs)
            assert value>=0, (V,value)
            n+=1
            tight+=value==0
        print("reverse diagonal",bit,"cases",n,"tight",tight)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    D,C=table()
    forward(D,C)
    reverse(C)
