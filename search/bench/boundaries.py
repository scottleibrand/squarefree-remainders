from pathlib import Path
from sympy import factorint
import random,subprocess
here=Path(__file__).resolve().parent.parent/'build'
def reference(a,b,k):
    return [n for n in range(a+1,b,2) if
        all(any(e>=2 for e in factorint(n-2**i).values()) for i in range(1,k+1))]
def run(name,a,b,k):
    s=subprocess.check_output([here/name,str(a),str(b),str(k)],text=True).splitlines()
    actual=[int(row.split()[1]) for row in s[:-1]]
    if s[-1]!=f'range {a} {b} exponents {k} odd_checked {(b-a)//2} hits {len(actual)}':raise ValueError(s[-1])
    return actual
def check(a,b,k,v):
    for name in ('bands','portable','sanitized'):
        if run(name,a,b,k)!=v:raise ValueError((a,b,k,v,name))
def main():
    random.seed(267)
    examples=[(11,23373845739407),(12,60690478781437),(13,9579717479644589),
              (14,218243035014578023),(15,2196376850869726373),
              (14,934335152568617017)]
    tests=0;hits=0
    for k,n in examples:
        for a,b in [(n-1,n+1),(n-65,n+1),(n-3,n+7),(n+1,n+21),(n-25,n-1)]:
            v=reference(a,b,k)
            check(a,b,k,v)
            tests+=1;hits+=len(v)
    for k,n in examples[:3]:
        for d in (-1,0,1):
            a=n-1-2*((1<<20)+d);b=n+259
            v=run('kerr',a,b,k)
            if n not in v:raise ValueError((k,n,v))
            check(a,b,k,v)
            tests+=1;hits+=len(v)
    for k in range(11,17):
        for j in range(4):
            a=1<<k if j==0 else random.randrange(1<<k,1<<28,2)
            b=a+random.randrange(2,1<<21,2)
            v=run('kerr',a,b,k)
            check(a,b,k,v)
            tests+=1;hits+=len(v)
    print('matched ranges',tests,'total hits including repeats',hits,'versions 3')
if __name__=='__main__':main()
