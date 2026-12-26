"""Read the five terminal cases from the prior output, with their recalculated
gap bounds. Compare three ways to delete the corresponding order slots."""
from cooperation import S, wheels, bits, largest, ceildiv
from check_cycles import read_parts
from cassidy.capacities import digests
from hashlib import sha256
from pathlib import Path
from math import gcd
import json,sys
# Gap in units of 10^-12 before adding the last group. See supply replay.
cases={52:{208:83961832877,209:84421436167,210:84881039457},
       64:{233:87018635985,234:87456311056}}

def verify(path):
    actual=[tuple(map(int,l.split())) for l in Path("supply_old.txt").read_text().splitlines()]
    assert {(b,h):g for b,r,h,g,_,_ in actual if r==73}=={(b,h):g for b,c in cases.items() for h,g in c.items()}
    core=next(w for _,w in wheels() if w[1]==310)
    def w(d):return 73*ceildiv(S*core[gcd(d,420)],420*d)
    skip={d for d,_ in read_parts(path,1650,True)}
    peak=largest(10000)
    prim=bits(10000)
    for b,tests in cases.items():
        case='a' if b==52 else 'b'
        blob=Path('cassidy/'+case+'.json').read_bytes()
        assert sha256(blob).hexdigest()==digests[case]
        cap=json.loads(blob)
        slots=[]
        for d in range(73,10001,73):
            if d in skip or peak[d]!=73:continue
            c=cap[d] if d<=2200 else prim[d]//(2*b)
            slots.extend([(w(d),d,k) for k in range(c)])
        slots+= [(73*ceildiv(S,10001),0,k) for k in range(300)]
        slots.sort(reverse=True)
        for h,g in tests.items():
            def gap(limit):
                offered=[min(g,v) for v,d,k in slots if d not in limit or k<limit[d]]
                assert len(offered)>=h
                return 73*g-min(g,w(73*9))-sum(offered[:h])
            need=next(i for i in range(h+1) if gap({1752:i})<=0)
            before,one,two=gap({}),gap({1752:0}),gap({2044:5,2190:2})
            assert (b,73,h,g,before,w(73*9)//73) in actual
            assert before<=0 and need>=3 and min(one,two)>0
            print(b,h,'need1752',need,'raw',before,'without1752',one,'twoCaps',two)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    verify(sys.argv[1])
