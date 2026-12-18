"""Generate proof terms. The kernel checks all factorization and primality claims."""
from pathlib import Path
from sympy import factorint, isprime
import sys,csv
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify import examples,N,P,T,ROOT
import os
os.chdir(Path(__file__).resolve().parent)
def proof(ps):
    return '⟨'+', '.join([f'pr{p}' for p in ps]+['trivial'])+'⟩' if ps else 'trivial'
class File:
    def __init__(self,name,imports='Pratt'):
        self.out=Path(name+'.lean').open('w')
        self.ns='Sieve.'+name
        self.seen=set()
        self.write(f'import {imports}\nnamespace {self.ns}\nopen Sieve.Pratt\nset_option maxRecDepth 50000\nset_option maxHeartbeats 10000000')
    def write(self,s):
        print(s,file=self.out)
    def prime(self,p):
        if p in self.seen:return
        assert isprime(p)
        self.seen.add(p)
        head=f'theorem pr{p} : Nat.Prime {p} := '
        if p<10000:
            self.write(head+'by norm_num')
            return
        f=factorint(p-1)
        qs=sorted(int(q) for q,k in f.items() for _ in range(k))
        for q in set(qs):self.prime(q)
        a=next(a for a in range(2,p) if all(pow(a,(p-1)//q,p)!=1 for q in f))
        self.write(head+f'\n  lucas {a} {qs} (by decide +kernel) (by decide +kernel)\n    {proof(qs)} (by decide +kernel) (by decide +kernel)')
    def success(self,n,e,ps):
        for p in ps:self.prime(p)
        return f'success {ps} {proof(ps)} (by decide +kernel)'
    def close(self):
        self.write('end '+self.ns)
        self.out.close()
def endpoints():
    f=File('Rare')
    for (n,a,qs,ps),name in zip(examples,['positive15','zero','prime12','first6','odd16']):
        for q in qs:f.prime(q)
        if n in (P,189954151):
            f.prime(n)
            f.write(f'theorem primeAt{n} : Nat.Prime {n} ∧ {n} % 36 = 7 := ⟨pr{n}, by decide⟩')
        e=a+len(qs)
        sf=f.success(n,e,ps)
        f.write(f'theorem {name} : Squarefree ({n} - 2^{e}) :=\n  {sf}')
        if qs:
            f.write(f'theorem {name}Bad (i : ℕ) (lo : {a} ≤ i) (hi : i < {e}) : ¬ Squarefree ({n} - 2^i) := by')
            f.write('  intro h\n  have hs := Nat.squarefree_iff_prime_squarefree.mp h\n  have cases : '+' ∨ '.join('i = '+str(k) for k in range(a,e))+' := by omega')
            f.write('  rcases cases with '+' | '.join(['rfl']*len(qs)))
            for q in qs:f.write(f'  · exact hs {q} pr{q} (by decide +kernel)')
    f.close()
if __name__=='__main__':endpoints()
