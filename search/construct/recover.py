"""Restore visible long examples from the transcript and recompute the factors."""
from pathlib import Path
import csv
from sympy import factorint, primerange, isprime
from math import prod
data=[
(2538017120002184237,14),
(1360675580689536562921,15),
(9649379596376963858053,17),
(26065096505364063025433,17),
(40268952562937411016281,17),
(69745347826230911880161,17),
(78645454834875830097289,17),
(52080404577848054699038409,17),
(7930923433346968741514397161,18),
(1076548228694715265327196767649,20),
(16982456792016751005745155764330977,22),
(74057635047510720752933495922790443577,24),
(2303838812206009080123516637725733904077,25),
(21311746693818362960324043373038163395929,26)]
def main():
    small=list(primerange(2,4001))
    with Path(__file__).with_name('examples.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['n','first_success','square_divisors_bases_from_zero','prime_factors_at_success'])
        for n,k in data:
            bases=[next(p for p in small if (n-2**i)%(p*p)==0) for i in range(k)]
            fs=sorted(map(int,factorint(n-2**k)))
            if prod(fs)!=n-2**k or not all(isprime(p) for p in fs):raise ValueError(n)
            w.writerow([n,k,' '.join(map(str,bases)),' '.join(map(str,fs))])
            print(k,n,flush=True)
if __name__=='__main__':main()
