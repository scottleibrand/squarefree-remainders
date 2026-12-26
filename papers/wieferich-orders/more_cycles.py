"""Optional extra rows. Run check_cycles.py --prove separately for d <= 1228."""
import sys
from multiprocessing import Pool
from flint import fmpz
from collections import Counter
from check_cycles import read_parts

def test(p):
    return fmpz(p).is_prime()

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    rows=dict(read_parts(sys.argv[1],limit=1650,skip_incomplete=True))
    old={p for d,row in rows.items() if d<=1228 for p in row}
    new={d:row for d,row in rows.items() if d>1228}
    more=sorted({p for row in new.values() for p in row}-old,reverse=True)
    print(len(new),"extra rows,",len(more),"extra primes",flush=True)
    assert all(max(Counter(row).values())==1 for row in new.values())
    with Pool(3) as pool:
        for i,ok in enumerate(pool.imap_unordered(test,more),1):
            assert ok
            if i%250==0:
                print(i,"checked",flush=True)
    print("Completed extra rows via FLINT is_prime")
