"""Rebuild the length-16 search in a fixed family of eight small square divisors.
By default replay just the assignments of the five recorded examples. Shards
enumerate all assignments in the family when a full search is desired.
"""
import argparse,csv,itertools
from pathlib import Path
from sympy import primerange
from match import combine
PRIMES=list(primerange(31,4001))
MEDIUM=[p for p in PRIMES if p<=89]
def search(at,slots,limit):
    residue,period=combine(1,4,2**at,9),36
    for p,i in zip([5,7,11,13,17,19,23,29],slots):
        residue=combine(residue,period,2**i,p*p)
        period*=p*p
    remaining=[i for i in range(1,17) if (i-at)%6 and i not in slots]
    size=max(0,(limit-residue)//period+1)
    marks=bytearray(size)
    for p in MEDIUM:
        m=p*p; inv=pow(period,-1,m)
        for i in remaining:
            for j in range((2**i-residue)*inv%m,size,m):
                marks[j]+=1
    for j,score in enumerate(marks):
        if score<len(remaining)-2:continue
        n=residue+j*period
        if n>65536 and all(any((n-2**i)%(p*p)==0 for p in PRIMES) for i in remaining):
            yield n
def recorded():
    for row in csv.DictReader(Path(__file__).with_name('examples.csv').open()):
        if int(row['first_success'])!=17 or int(row['n'])>=10**23:continue
        n=int(row['n']);qs=list(map(int,row['square_divisors_bases_from_zero'].split()))
        slots=[qs.index(p) for p in [5,7,11,13,17,19,23,29]]
        at=qs.index(3)
        if n not in search(at,slots,10**23):raise ValueError(n)
        print('recovered',n,at,*slots)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--anchor',type=int,choices=range(1,5))
    p.add_argument('--index',type=int,default=0)
    p.add_argument('--parts',type=int,default=1)
    p.add_argument('--limit',type=int,default=10**23)
    a=p.parse_args()
    if a.anchor is None:recorded()
    else:
        if not 0<=a.index<a.parts:raise ValueError('shard')
        exps=[i for i in range(1,17) if (i-a.anchor)%6]
        for slots in itertools.islice(itertools.permutations(exps,8),a.index,None,a.parts):
            for n in search(a.anchor,slots,a.limit):print(n,slots,flush=True)
