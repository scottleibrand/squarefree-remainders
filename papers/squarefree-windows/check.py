"""Independent finite enumeration and Lean witness generation (Python 3.10+)."""
from math import isqrt
from pathlib import Path
from itertools import product
import sys

def primes():
    return [n for n in range(3,300,2) if all(n%d for d in range(2,isqrt(n)+1))]

def masks(h,q):
    return [sum(1<<i for i in range(1,h+1) if pow(2,i,q)==x) for x in range(q)]

def build(h):
    # Every joint phase is available by CRT. Charge one prime per nonempty mask.
    choices=product(*(set(masks(h,q)) for q in (9,25,49)))
    def saving(c):
        return (c[0]|c[1]|c[2]).bit_count()-sum(bool(x) for x in c)
    c=max(choices,key=lambda c:(saving(c),c))
    unused=iter(primes()[3:])
    ps=[next((p for p,m in zip((3,5,7),c) if (m>>i)&1),0) or next(unused)
        for i in range(1,h+1)]
    n,mod=1,2
    for j,p in enumerate(ps,1):
        if mod%p:
            n+=mod*((2**j-n)*pow(mod,-1,p*p)%(p*p))
            mod*=p*p
    n+=mod
    assert n>2**h and n%2 and len(set(ps))==h-saving(c)
    assert all((n-2**i)%(p*p)==0 for i,p in enumerate(ps,1))
    return n,ps

def witness(h,n,ps):
    s=', '.join(map(str,sorted(set(ps))))
    return f"""
theorem example{h} : Possible {h} {len(set(ps))} := by
  refine ⟨{n}, {{{s}}}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel
"""

def generate():
    text="""import Model

-- Concrete CRT witnesses from check.py. Lean checks each integer directly.
namespace SquareCost
open ShiftGap Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def Possible (k c : ℕ) := ∃ (n : ℕ) (s : Finset ℕ), 2^k < n ∧ Odd n ∧
  s.card = c ∧ (∀ p ∈ s, Allowed p) ∧ covers s n k
"""
    for h in range(60,67):
        n,ps=build(h)
        print(h,len(set(ps)))
        text+=witness(h,n,ps)
    return text+'\nend SquareCost\n'

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Please run with assertions enabled.')
    for k,n in [(18,223017588458225161538135083),(19,458131698095400953288132771)]:
        assert n%2 and 2**k<n<515708506729544668942859993
        ps=[next(p for p in range(3,1000,2) if (n-2**i)%(p*p)==0) for i in range(1,k+1)]
        assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in ps)
        print(k,n,ps)
    f=Path(__file__).parent/'lean/Witnesses.lean'
    content=generate()
    if sys.argv[1:]==['--write']:
        f.write_text(content)
    else:
        assert f.read_text()==content
