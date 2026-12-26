"""Reprice the dual certificates with exact rational arithmetic."""
import base64, csv, json, sys, zlib, re
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(Path(sys.argv.pop(2)).resolve()/'case339'))
import roots as r

def prices(row,cert):
    offset=1-row['a6']
    r.U=[x for x in range(144) if all((x-offset)%m != row['a'+str(m)] for m in r.rows.HEAD)]
    r.X=r.Check(r.U,r.g)
    r.Z=tuple(i for i,n in enumerate(r.X.ms) if n)
    assert 4 not in r.Z
    r.pairs.clear()
    r.price.cache_clear()
    scale=10**8
    fixed={10:3*((row['a10']+offset)%2)}
    base=r.verify(cert,fixed)
    assert base < 0 and r.S==10**16
    print(row['once'],int(-base*scale))
    scores={m:[0]*6 for m in r.X.labels if 55440%m==0 and m!=10}
    norm=0
    for (tag,*args),v in cert:
        if tag!='p':continue
        z,i,j,k,p,t,order=args
        values,_=r.price(z,i,j,k,p,t,tuple(order))
        norm+=v
        for m,fees in scores.items():
            fees[z if m%3==0 else 3*(z//3)]+=v*values[m]
    for m,fees in sorted(scores.items()):
        costs=[(max(fees)-x)*scale//(norm*r.S) for x in fees]
        print(m,*costs)
    print(0)
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
tests=json.loads(zlib.decompress(base64.b64decode((here/'tests.b64').read_bytes())))
starts={i:list(map(int,v.split(','))) for i,v in
        re.findall(r'^\{(\d+),\{([0-9,]+)\}\}',(here/'check.cpp').read_text(),re.M)}
for row in csv.DictReader(open('cases.csv')):
    s=row['once']
    if s in tests:
        data={k:int(v) for k,v in row.items()}
        assert starts[s]==[data['a'+str(m)] for m in (4,6,10,12,16,18)]
        prices(data,tests.pop(s))
assert not tests
