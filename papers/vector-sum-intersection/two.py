"""Finite checks only. See README for the dimension-free argument."""
from itertools import product

def witnesses(q):
    for i in range(1,q):
        yield (i,q-i,0,0),(q-i,i,0,0)
    for a,b in [(0,q),(q,0)]:
        for c,d in [(0,q),(q,0)]:
            yield (a,b,c,d),(b,a,d,c)

def hits(x,y,q): return any(i+j>q for i,j in zip(x,y))

def check(q):
    w=list(witnesses(q))
    assert len(w)==q+3
    for i,(x,y) in enumerate(w):
        assert max(sum(v>0 for v in z) for z in [x,y])<=2
        for j,(_,z) in enumerate(w):
            assert hits(x,z,q)==(i!=j)

# Exhaust small orientation subsystems. Each noncentral row has
# at most two external coordinates, so two middle rows need at most four.
# Use the restricted alphabet 0..q and two external slots: exhaustive for
# all mutually crossing families with at least two middle rows, since
# those rows must use each other's sole outside slots in opposite order.
def orientation(q):
    def encode(z):
        return tuple(0 if a<0 else a for a in z),tuple(0 if a<0 else q-a for a in z)
    types={}
    for a,b in ([(0,q)]+[(0,i) for i in range(1,q)]+[(i,q) for i in range(1,q)]):
        for c,d in product(range(-1,q+1),repeat=2):
            w=encode((a,b,c,d))
            if all(sum(i>0 for i in z)<=2 for z in w):
                types[w]=('L' if b<q else 'R' if a else 'M')
    def linked(w,z):return hits(w[0],z[1],q) and hits(z[0],w[1],q)
    def visit(prefix,cand):
        assert len(prefix)<=3
        if len(prefix)==3: assert sorted(types[v] for v in prefix)==['L','M','R']
        while cand:
            v=cand.pop()
            visit(prefix+[v],[w for w in cand if linked(v,w)])
    visit([],list(types))

for q in range(2,101):check(q)
for q in range(2,9):orientation(q)
print("q+3 construction checked q=2..100. Orientation check with two external slots passed q=2..8.")
