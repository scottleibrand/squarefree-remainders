"""Verify the complete subset design, then audit job counts and outcomes."""
from itertools import combinations
from math import prod
from pathlib import Path
from collections import Counter
import sys

bands=[64,66,69,72,75,78,80]

def audit(file):
    cases={}
    for line in Path(file).read_text().splitlines():
        row,data=line.split(' : ')
        lo,hi,*ps=map(int,row.split())
        left,right,trials,pas=map(int,data.split())
        assert ps==sorted(set(ps)) and len(ps) in (6,7)
        assert left==lo**3 and right==lo**(len(ps)-3)
        assert 0<=trials<=left*right and pas==0
        assert prod(p*p for p in ps)>=2**(hi-1)
        key=(lo,hi,tuple(ps))
        assert key not in cases
        cases[key]=trials
    return cases

def check(cases):
    def primerange(a,b):return (p for p in range(a,b) if all(p%i for i in range(2,p)))
    P=list(primerange(101,230))
    assert len(P)==25 and len(list(primerange(3,101)))==24
    # The only CRT assumption in this check is that every tested set
    # consists of different primes. Check single hits by direct residues.
    for p in P:assert len({pow(2,j,p*p) for j in range(1,81)})==80
    used=set()
    for lo,hi in zip(bands,bands[1:]):
        selected={ps for a,b,ps in cases if (a,b)==(lo,hi)}
        cap=0
        for group in (P[::2],P[1::2]):
            masks=[sum(1<<group.index(p) for p in t) for t in selected if set(t)<=set(group)]
            used.update((lo,hi,t) for t in selected if set(t)<=set(group))
            cap+=max(m.bit_count() for m in range(1<<len(group))
                     if all(m&t!=t for t in masks))
        need=lo-24-sum((lo-1)//d for d in [6,20,21])-11
        assert cap<need
        vals=[cases[lo,hi,t] for t in selected]
        print(lo,hi,'jobs',len(vals),'max active',need-1,'design cap',cap,
              'placements',sum(lo**len(t) for t in selected),'in band',sum(vals))
    assert used==set(cases)
    print('total jobs',len(cases),'placements',sum(l**len(t) for l,h,t in cases),
          'in band',sum(cases.values()),'passing',0)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    cases=audit(sys.argv[1])
    for f in sys.argv[2:]:assert audit(f)==cases
    check(cases)
