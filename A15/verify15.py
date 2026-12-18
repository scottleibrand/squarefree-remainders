"""Standard-library arithmetic verification of the new checklist and Lean inputs."""
from pathlib import Path
import ast,csv,sys,re
from collections import Counter
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent))
from verify import N,T,need,success,prime,main as old
def check():
    entries=[];hits=[];by=Counter()
    with (base/'candidates.csv').open() as f:
        prev=N
        for row in csv.DictReader(f):
            n=int(row['n']);e=int(row['success_or_zero'])
            need(prev<n<T and n%2 and 0<=e<=15,row)
            prev=n
            ps=list(map(int,row['factors_or_square_bases'].split()))
            if e:
                success(n,e,ps)
                if not hits:entries.append(n)
            else:
                need(len(ps)==15 and all(prime(p) and (n-2**i)%(p*p)==0 for i,p in enumerate(ps,1)),n)
                hits.append(n)
            by[e]+=1
    u=min(hits+[T])
    text=(base/'lean/Minimum15.lean').read_text()
    need(f'abbrev upper15 : ℕ := {u}\n' in text,u)
    parts=re.search('def cleared15 : List ℕ := (.*)',text)[1].split(' ++ ')
    ns=[]
    for i,s in enumerate(parts):
        need(s==f'Check15b{i}.entries',s)
        block=(base/f'lean/Check15b{i}.lean').read_text()
        ns.extend(ast.literal_eval(re.search('def entries : List ℕ := (.*)',block)[1]))
    need(ns==entries,'Lean list mismatch')
    print('Verified',len(ns),'additional exclusions before',u,'and',sum(by.values()),'rows in total.')
    return u,by
if __name__=='__main__':
    old()
    check()
