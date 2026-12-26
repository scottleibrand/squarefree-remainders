"""Extract only claims and witnesses, then check them by direct enumeration."""
from pathlib import Path
from math import gcd, isqrt
from hashlib import sha256
from collections import Counter
import re, sys
def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))
L=55440
mods=[m for m in range(4,L+1) if L%m==0 and prime(m+1)]
assert len(mods)==43
def read(path):
    src=Path(path).read_bytes()
    assert sha256(src).hexdigest()=='63fc50512a0f66bcd9fd3e9294743bcbe51beddd08f42ba7192508169ea8eb48'
    data={}
    for key,n,arr in re.findall(r'^{(\d+), {(\d+), {([^}]+)',src.decode(),re.M):
        a=list(map(int,arr.split(',')))
        assert len(a)==len(mods) and all(0<=r<m for m,r in zip(mods,a))
        data[int(key)]=(int(n),dict(zip(mods,a)))
    assert len(data)==22
    return data
def gaps(am):
    hit=bytearray(L)
    for m,a in am.items():
        hit[a::m]=b'1'*(L//m)
    return [i for i,t in enumerate(hit) if not t]
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    data=read(sys.argv[1])
    for key in [-1,-2]+sorted(data):
        n,am=data[{-1:427,-2:429}.get(key,key)]
        left=gaps(am)
        assert len(left)==n
        first=[4,6,10,12,16,18]
        a=[am[m] for m in first]
        graph=[(m,d) for m in first for d in first if m<d and (am[m]-am[d])%gcd(m,d)==0]
        if key==-1:assert graph==[(4,10),(10,16)]
        if key==-2:assert graph!=[(4,10),(10,16)]
        if key in [0,6,35]:
            assert a==[1,1,0,3,2,5] and am[36]==11 and am[72]==key
            assert am[40]%8!=2 and all(am[m]%2==0 for m in [22,28,30,40,42,60])
        elif key>=0:assert sum(sum(i%m==am[m] for m in first)==1 for i in range(720))==key
        print(key,n,*a)
