"""Read two raw transcripts and validate their arithmetic and agreement."""
from collections import defaultdict
from math import prod
from pathlib import Path
import sys
from helpers import bands,need
assert __debug__
primes=[p for p in range(3,230,2) if all(p%v for v in range(2,p))]
assert len(primes)==49 and primes[23:25]==[97,101]
params={l:(h,t,k) for l,h,t,k in bands}

def read(schedule, src):
    jobs={}
    pending=[]
    with open(src) as f:
        for line in f:
            if line.startswith('active '):
                l,hi,lo,total=map(int,line.split()[1:])
                assert 0<=lo<2**64 and hi>0
                pending.append((l,hi*2**64+lo,total))
                continue
            key,num=line.split(' : ')
            l,h,*ps=map(int,key.split())
            upper,t,k=params[l]
            assert h==upper and len(ps)==len(set(ps))==k and ps==sorted(ps)
            assert set(ps)<=set(primes[24:])
            assert key in schedule and key not in jobs
            a=2*prod(p*p for p in ps[:3])
            b=prod(p*p for p in ps[3:])
            assert a<2**62 and b<2**63 and 2**h<a*b<2**113
            left,right,trials,passed=map(int,num.split())
            assert left==l**3 and right==l**(k-3)
            assert len(pending)<=trials<=l**k and passed==0
            assert all(x[0]==l for x in pending)
            assert len({x[1] for x in pending})==len(pending)
            jobs[key]=(trials,tuple(sorted(pending)))
            pending=[]
    assert not pending and jobs.keys()==schedule
    return jobs

def main(plan,output,second=None):
    lines=Path(plan).read_text().splitlines()
    schedule=set(lines)
    assert len(schedule)==len(lines)>0
    logs=read(schedule,output)
    if second: assert logs==read(schedule,second)
    masks=defaultdict(dict)
    totals=defaultdict(lambda:[0]*3)
    samples={}
    for key,(trials,items) in logs.items():
        l,h,*ps=map(int,key.split())
        _,t,k=params[l]
        totals[l][0]+=1
        totals[l][1]+=trials
        totals[l][2]+=len(items)
        for _,n,total in items:
            assert n%2 and 2**l<n<2**h
            if n not in samples:
                used={p:set() for p in primes}
                for i in range(1,l+1):
                    a=n-2**i
                    for p in primes:
                        if a%(p*p)==0:used[p].add(i)
                small=set().union(*(used[p] for p in primes[:24]))
                middle={p for p in primes[24:] if used[p]}
                assert all(len(used[p])<=1 for p in middle)
                assert len(small)<=t and len(middle)>=need(l,t)
                union=small.union(*(used[p] for p in middle))
                samples[n]=(len(union),middle)
            u,m=samples[n]
            assert set(ps)<=m and u==total and u<=l-18
            masks[l][n]=(len(m),u)
    print('L H tests representatives occurrences distinct max_active max_covered')
    for l,h,t,k in bands:
        if l not in totals:continue
        d=masks[l]
        maxima=[max((v[i] for v in d.values()),default=0) for i in [0,1]]
        print(l,h,*totals[l],len(d),*maxima)
    print('Maxima apply only to the active branch. Zeroes mark an empty branch.')
    print('Total representatives with multiplicity',sum(v[1] for v in totals.values()))
    print('Distinct active inputs',len(samples))
if __name__=='__main__':main(*sys.argv[1:])
