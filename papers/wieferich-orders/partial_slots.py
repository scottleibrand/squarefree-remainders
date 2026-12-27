"""For each period check the largest possible square count after removing
small coprime components. The displayed numbers are only suggestions.
"""
from check_cycles import records
from math import gcd
import re

def reduced(path,b):
    raw=records(path)
    B={52:67*10**14,64:2**64}[b]
    L=10000
    parts=[(1<<i)-1 for i in range(L+1)]
    caps={}
    for d in range(2,L+1):
        for i in range(2*d,L+1,d):
            parts[i],rem=divmod(parts[i],parts[d])
            assert not rem
        if d<1229:continue
        value=parts[d]
        for line in raw.get(d,{}).values():
            line=re.sub(r'\([^)]*\)','',line).replace('*','')
            for word in re.split(r'[. ]+',line):
                if not word.isdecimal():continue
                u=int(word)
                if 1<u<B*B and value%u==0 and gcd(u,value//u)==1:
                    value//=u
        n=0
        while value>=B*B:
            value//=B*B;n+=1
        caps[d]=n
    return caps
