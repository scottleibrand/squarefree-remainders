if not __debug__: raise RuntimeError("run with assertions enabled")
import json, collections, itertools
rows=[set(x.split(',')) for x in open('groceries.csv').read().splitlines()]
milk='whole milk'
freq=collections.Counter(x for r in rows for x in r)
top=sorted(freq,key=lambda x:(-freq[x],x))[:32]
def summary(rs):
    totals=collections.Counter()
    triple=collections.Counter()
    for r in rs:
        assert r
        totals.update(itertools.combinations(sorted(r),2))
        triple.update(itertools.combinations(sorted(r.intersection(top)),3))
    return collections.Counter(x for r in rs for x in r),totals,triple
def passes(rs):
    t=collections.Counter()
    m=collections.Counter()
    for r in rs:
        a=list(itertools.combinations(sorted((r-{milk}).intersection(top)),3))
        t.update(a)
        if milk in r:m.update(a)
    return sum(v>=34 for v in t.values()),[k for k,v in t.items() if v>=34 and 5*m[k]>=4*v]
s=summary(rows)
print(len(rows),len(freq),passes(rows))
seen=set()
for line in open('milk-witnesses.jsonl'):
    x=json.loads(line)
    ids=set(x['moved'])
    rs=[r^{milk} if i in ids else r for i,r in enumerate(rows)]
    assert summary(rs)==s
    hits=sum({milk,'other vegetables','domestic eggs','curd'}<=r for r in rs)
    assert hits==x['q']
    seen.add(hits)
    if hits in (17,27,28,34):print(hits,len(ids),passes(rs))
assert seen==set(range(17,35))
print('All 18 complete recounts matched')
short=json.load(open("milk-more.txt"))
ids=set(short["moved"])
assert len(ids)==38 and all(0<=i<len(rows) for i in ids)
rs=[r^{milk} if i in ids else r for i,r in enumerate(rows)]
assert summary(rs)==s and passes(rs)==(324,[])
assert sum({milk,'other vegetables','domestic eggs','curd'}<=r for r in rs)==27
print("Separate 38-toggle example matched. No eligible rule passes.")
