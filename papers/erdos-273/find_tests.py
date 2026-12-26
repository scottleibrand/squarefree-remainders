"""Optional floating-point search. Only prices.py and weighted.cpp certify."""
import csv, json, math, re, sys
from pathlib import Path
here = Path(__file__).resolve().parent
sys.path.insert(0,str(Path(sys.argv.pop(2)).resolve()))
out = Path(sys.argv.pop(2)).resolve()
out.mkdir(exist_ok=True)
import screen as a

def placement(s):
    mods = [m for m in range(4,55441) if 55440%m==0
            and all((m+1)%i for i in range(2,math.isqrt(m+1)+1))]
    raw = re.search(r'^\{'+str(s)+r', \{\d+, \{([^}]+)',(here/'check.cpp').read_text(),re.M)
    v = list(map(int,raw[1].split(',')))
    assert len(mods)==len(v)==43
    p = dict(zip(mods,v))
    return {m:3*((x+1-p[6])%2)+((x+1-p[6])%3 if m%3==0 else 0)
            for m,x in p.items() if m not in a.rows.HEAD}

def run(row):
    s = row['once']
    t = a.Root(row)
    f = placement(s)
    if s==405:
        for m in (240,336,420,660,1320,3696,4620,9240,18480,55440):
            del f[m]
    t.fix(f)
    # Restrict the multipliers to low-price and shape rows supported by roots.verify.
    t.highsep = lambda:0
    v = t.solve(20 if s==405 else 7)
    print(s,v,flush=True)
    if v<=0:
        return
    cert = []
    for k,w in zip(t.keys,t.dual):
        if k[0] not in ('p','H') or w<1e-10:
            continue
        if k[0]=='H':
            w*=min(t.mu[i] for i,_ in t.X.forms[k[2]])
        cert.append((k,round(w*10**13)))
    (out/f'{s}.json').write_text(json.dumps(cert,default=int))

for row in csv.DictReader(open('cases.csv')):
    if row['once']!='383' and (len(sys.argv)==1 or row['once'] in sys.argv[1:]):
        run({k:int(v) for k,v in row.items()})
