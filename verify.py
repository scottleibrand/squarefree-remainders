"""Fast arithmetic check, independent of search completeness."""
from math import prod
import csv
from pathlib import Path
ROOT=Path(__file__).resolve().parent
N,P,T=218243035014578023,118108586701384927,2196376850869726373
examples=[
(N,1,[7,3,73,19,11,53,41,3,23,97,5,251,17,3],[5,11,13,244451,1248655207]),
(N,0,[],[2,3,37,67,821,7727,2312909]),
(P,0,[61,5,7,233,3,11,41,13,17,29,3,19],[3,23,1711718647846099]),
(189954151,0,[5,11,29,31,3,47],[3,63318029]),
(T,0,[2,11,13,3,7,19,47,17,887,3,37,5,29,23,31,3],[7,53,5078077,1165825811])]
def need(ok,msg):
    if not ok: raise ValueError(msg)
def prime(n):
    # Sorenson and Webster, Strong pseudoprimes to twelve prime bases.
    need(0<n<2**64,n)
    if n==1:return False
    u=n-1
    while u%2==0:u//=2
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        if a>=n:break
        d=u
        x=pow(a,d,n)
        if x==1:continue
        while x!=n-1:
            d*=2
            if d>=n-1:return False
            x=x*x%n
    return True
def success(n,e,f):
    need(len(set(f))==len(f) and all(map(prime,f)) and prod(f)==n-2**e,(n,e,f))
def main():
    for n,a,qs,f in examples:
        for e,q in enumerate(qs,a):
            need(prime(q) and n>2**e and (n-2**e)%(q*q)==0,(n,e,q))
        success(n,a+len(qs),f)
    for n in (P,189954151): need(prime(n) and n%36==7,n)
    print('Endpoint certificates passed.')
    for k,b,count,comps in [(14,N,377,0),(7,P,2870,2415)]:
        path=ROOT/'evidence'/f'exclusions{k}.csv'
        if not path.exists():
            print('Exclusions absent',k)
            continue
        seen=set()
        composite=0
        for row in csv.DictReader(path.open()):
            n,d=int(row['n']),int(row['divisor'])
            need(n not in seen and n<b and (n>16384 and n%2 if k==14 else n>2048 and n%36==7),n)
            seen.add(n)
            if d:
                need(k==7 and 1<d<n and n%d==0,n)
                composite+=1
            else:
                e=int(row['exponent'])
                need(1<=e<=14 if k==14 else 0<=e<=11 and prime(n),n)
                success(n,e,list(map(int,row['factors'].split())))
        need((len(seen),composite)==(count,comps),k)
        print('Verified exclusions',k,len(seen),composite,'composites')
if __name__=='__main__':main()
