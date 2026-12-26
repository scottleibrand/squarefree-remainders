"""Run with paths to expanded/note-25 and Afwallah's patterns/priorities."""
import csv, sys, re, math
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
here = Path(__file__).resolve().parent
sys.path.insert(0, str(Path(sys.argv.pop(2)).resolve()))
import screen as a

L = 55440
gaps = {int(i): int(n) for i,n in re.findall(r'^\{(\d+), \{(\d+),', (here/'check.cpp').read_text(), re.M)}

def add_grid(t, row):
    s = row["once"]
    parity = (row["a10"] + 1-row["a6"]) % 2
    # Translation by multiples of 144 lets us pick the 5-address zero.
    live = [x for x in range(720) if x%144 in t.U and not (x%2==parity and x%5==0)]
    weights = defaultdict(float)
    for z in t.Za:
        v,_ = t.lowbase(z,0,0,0)
        for k,c in v.items():
            if k >= t.ys[0][t.ps[0]]:
                weights[k] += c
    costs = F(0)
    for m, options in t.lv.items():
        if isinstance(m,int):
            if L%m==0:
                continue
            d = math.gcd(m,720)
            counts = Counter(x%d for x in live)
            fees = {z:F(d*max((n for r,n in counts.items() if (3*(r%2)+(r%3 if d%3==0 else 0))==z),default=0),720*m) for z in options}
        else:
            fees = {z:a.rem[m] for z in options}
        costs += max(fees.values())
        for z,k in options.items():
            weights[k] = float(fees[z])*t.units
    weights[t.gap] = len(t.Za)
    demand = t.units*gaps[s]/L
    t.con('grid',weights,lower=demand)
    return float(F(gaps[s],L)-costs)

if __name__=='__main__':
    print('S,baseline,combined,grid_slack,high_min')
    for r in csv.DictReader(open('cases.csv')):
        r={k:int(v) for k,v in r.items()}
        if r['once']==383 or (len(sys.argv)>1 and str(r['once']) not in sys.argv[1:]):continue
        t=a.Root(r)
        v=t.solve(14)
        h=add_grid(t,r)
        w=t.primal()
        print(r['once'],round(v,6),round(w,6),round(t.sol.row_value[-1]-t.units*gaps[r['once']]/L,6),round(h,9),sep=',',flush=True)
