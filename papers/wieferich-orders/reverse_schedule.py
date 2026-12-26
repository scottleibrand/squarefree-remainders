"""Can one prime square supply each leaf? Checks both proper and exact periods."""
from csv import reader
from math import prod, gcd
from pathlib import Path
from hashlib import sha256
from sympy import divisors
import sys, ctypes as C
import flint
from check_cycles import read_parts

def primecheck(ps):
    assert C.sizeof(C.c_long)==8
    from flint_library import library
    lib=C.CDLL(str(library()))
    ptr=C.POINTER(C.c_long)
    for name,args,ret in [('fmpz_init',[ptr],None),('fmpz_set_str',[ptr,C.c_char_p,C.c_int],C.c_int),
                          ('aprcl_is_prime',[ptr],C.c_int),('fmpz_clear',[ptr],None)]:
        f=getattr(lib,name)
        f.argtypes=args
        f.restype=ret
    x=C.c_long()
    lib.fmpz_init(C.byref(x))
    try:
        for p in ps:
            assert flint.fmpz(p).is_prime()
            if p>=2**64:
                assert lib.fmpz_set_str(C.byref(x),str(p).encode(),10)==0
                assert lib.aprcl_is_prime(C.byref(x))==1
    finally:
        lib.fmpz_clear(C.byref(x))

def leaves(path,d):
    progressions=[]
    with open(path) as f:
        for i,t,j,q in reader(f):
            i,t,j,q=map(int,(i,t,j,q))
            if 17*t*q==d:
                progressions.extend(i+17*(j+t*k) for k in range(q))
    assert all(0<=x<d for x in progressions)
    assert len(set(progressions))==len(progressions)
    print(path,'period',d,'distinct addresses',len(progressions),sorted(progressions))
    return len(progressions)

def main():
    if not __debug__:raise RuntimeError
    table=dict(read_parts(sys.argv[1],1666,True))
    def factors(d):
        return [p for k in divisors(d) if 1<k<=1666 for p in table[k]]
    small=factors(1666)
    old=factors(7225)+[6936001]
    primecheck(set(small+old))
    assert len(small)==len(set(small))==21 and prod(small)==2**1666-1
    assert len(old)==len(set(old))==17
    for name,ps in [('1666',small),('7225 removed',old)]:
        print(name, 'prime factors',sorted(ps))
    for case,expected in [('23',14),('64',4)]:
        assert leaves('cooperation'+case+'.csv',1666)==expected
    assert leaves('cooperation_long.csv',7225)==42
    n,rem=divmod(2**7225-1,prod(old))
    assert rem==0 and gcd(n,prod(old))==1
    assert gcd(n,2**1445-1)==gcd(n,2**425-1)==1
    assert n%14450==1 and gcd(n,7225)==1
    h=n>>(128*42)
    print('N bit length',n.bit_length(),'quotient limit',h,'indices',1+(h-1)//14450)
    assert h==2659564794426
    # Directly test a full quotient, not just the squarefree kernel.
    sys.path.insert(0,'cassidy')
    from capacities import screen
    screen(7225,n,h)
    print('No quotient. Under the reported 2^64 scan, at most 41 primes supply period 7225.')
    # Convenient input for the second, independent verifier.
    with open('reverse_input.txt','w') as out:
        print(n,h,file=out)
    print('input sha256',sha256(Path('reverse_input.txt').read_bytes()).hexdigest())

if __name__=='__main__':main()
