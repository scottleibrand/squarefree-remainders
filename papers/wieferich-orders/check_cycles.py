"""Audit primitive parts of the Cunningham base-two tables. No primality test is delegated to the tables."""
from pathlib import Path
from math import prod, gcd
from collections import Counter
import hashlib, re, sys

def records(source):
    raw = Path(source).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "5a917968983744c9eaba595a553b4867952e06ee1ad78eb5dc30c8cb3d278670"
    out = {}
    for line in raw.decode('latin1').splitlines():
        if line.startswith('    Table '):
            name = line.split()[1]
            if name == '3-':
                break
            continue
        if not line.strip() or 'Prime Factors' in line:
            continue
        key = line[:6].strip()
        if key == ".":
            out[d][part] += "."
        elif key:
            if key != 'M':
                idx = int(key.rstrip('L'))
            d = idx if name == '2-' else 2*idx
            part = key[-1] if key[-1] in 'LM' else ''
            assert part not in out.setdefault(d,{}), (d,key,line)
            out[d][part] = ''
        out[d][part] += line[6:].strip().replace('\\','')
    return out

def read_parts(source, limit=1228, skip_incomplete=False):
    table=records(source)
    primitive = {1:1}
    for d in range(2,limit+1):
        whole=(1<<d)-1
        small=prod(primitive[j] for j in range(1,d) if d%j==0)
        primitive[d],rem=divmod(whole,small)
        assert rem==0
        if skip_incomplete and (d not in table or any("C" in row for row in table[d].values())):
            continue
        parts=table[d]
        assert set(parts) in ({''},{'L','M'})
        primes=[]
        for side,data in parts.items():
            if side:
                m=d//4
                assert d%8==4
                raw=2**m+1+(-1 if side=='L' else 1)*2**((m+1)//2)
                v=gcd(primitive[d],raw)
            else:
                v=primitive[d]
            data=re.sub(r'\([^)]*\)','',data).replace('*','').strip('. ')
            tokens=re.split(r'[. ]+',data)
            local=[]
            for token in tokens:
                if token.startswith('P'):
                    p,r=divmod(v,prod(local))
                    assert not r and len(str(p))==int(token[1:]),(d,side,token,str(p),data)
                else:
                    p=int(token)
                local.append(p)
            assert prod(local)==v,(d,side,data,v)
            primes.extend(local)
        assert prod(primes)==primitive[d]
        yield d,primes

def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    allrows=dict(read_parts(sys.argv[1]))
    pool=set()
    repeated=[]
    for d,ps in allrows.items():
        pool.update(ps)
        repeated += [(d,p,a) for p,a in Counter(ps).items() if a>1]
    print("Rows",len(allrows),"distinct prime candidates",len(pool),"repeated within rows",repeated,flush=True)
    assert repeated==[(364,1093,2)]
    if '--prove' in sys.argv:
        from flint import fmpz
        test=lambda p: fmpz(p).is_prime()
    else:
        from sympy import isprime
        test=isprime
    for i,p in enumerate(sorted(pool),1):
        assert test(p),p
        if i%200==0:
            print(i,"checked through",len(str(p)),"digits",flush=True)
    print('Completed',len(pool),'FLINT is_prime' if '--prove' in sys.argv else 'SymPy screen only')
if __name__=='__main__':
    main()
