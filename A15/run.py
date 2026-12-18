from pathlib import Path
import subprocess as sp, sys,os
os.chdir(Path(__file__).resolve().parent)
N,T=218243035014578023,2196376850869726373
a=N+2
parts={'A':24,'B':12,'C':12,'H':32}
def cut(j):return a+2*((T-a)//2*j//parts['H'])
def args(c,j):
    if c=='H':return ['build/pair',cut(j),cut(j+1),40000]
    return ['build/anchors',c,14,40000,450,65,a,T,j,parts[c]]
def path(c,j):return Path('logs')/f'{c}{j:02}.log'
def run(c,j):
    p=path(c,j)
    if p.exists():return
    t=p.with_suffix('.partial')
    with t.open('x') as f: sp.run(list(map(str,args(c,j))),stdout=f,check=True)
    if not t.read_text().splitlines()[-1].startswith('complete '+c+' '):raise ValueError(t)
    t.rename(p)
    print(p,flush=True)
if __name__=='__main__':
    for c in sys.argv[1]:
        for j in range(parts[c]):run(c,j)
