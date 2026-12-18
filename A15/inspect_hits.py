"""Look for witnesses during the run. Does not establish minimality."""
from audit import *
from sympy import factorint
cache=Path('build/factors.csv')
seen={}
if cache.exists():
    for s in cache.read_text().splitlines():
        n,e,*fs=map(int,s.split());seen[n]=(e,fs)
raw=set()
for p in Path('logs').glob('*.log'):
    raw.update(int(s.split()[1]) for s in p.read_text().splitlines() if s.startswith('found '))
with cache.open('a') as f:
    for n in sorted(raw-set(seen)):
        e,fs=seen[n]=classify(n)
        print(n,e,*fs,file=f,flush=True)
print(len(raw),'unique. Through 14:',sum(seen[n][0] in [0,15] for n in raw))
for n in sorted(raw):
    e,fs=seen[n]
    if not e:print('Failure through 15',n,fs)
