"""Independently verify the 596 successes, and find the latest first success."""
from collections import Counter
from pathlib import Path
import sys
from sympy import mobius
assert __debug__
here=Path(__file__).resolve().parent
def main(log):
    high={(int(fields[2])<<64)+int(fields[3]) for fields in map(str.split,open(log)) if fields[0]=='active' and fields[1]=='64'}
    seen=set()
    first=Counter()
    for row in (here/'recovered.txt').read_text().splitlines():
        a,b,e=map(int,row.split())
        n=(a<<64)+b
        assert n in high-seen and 1<=e<=16
        seen.add(n)
        assert mobius(n-(1<<e))!=0
        h=next(i for i in range(1,e+1) if mobius(n-(1<<i)))
        first[h]+=1
    assert high==seen and len(high)==596
    print('Independent squarefree checks',len(high))
    for i in sorted(first):print('first success',i,first[i])
if __name__=='__main__':main(sys.argv[1])
