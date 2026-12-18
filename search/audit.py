"""Recheck the entire log. Derive a checklist and compare the historical census."""
from pathlib import Path
import sys,csv,math,argparse
from sympy import factorint
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base))
from verify import prime,N,P,need,success
hist=(base/'evidence/historical-census.txt').read_text()
def small(k,folder):
    n0,end,z,x,y,slots,target,counts,rows=(16385,N+2,40000,450,65,list(range(1,15)),N,[6,97,1531],378) if k==14 else (2049,P+1,22000,350,55,[0,1,2,3,5,6,7,8,9,11],P,[63,661,11557],2871)
    summary=hist.split('\n'+str(k)+'\n')[1].splitlines()
    found={}
    for branch,want,printed in zip('ABC',summary[1:4],counts):
        tot=[0]*5
        written=0
        splits=2 if k==14 and branch=='A' else 1
        for r in range(splits):
            path=folder/(f'{branch}{k}'+(f'-{r}' if splits!=1 else '')+'.log')
            lines=path.read_text().splitlines()
            need(lines[0]==f'run {branch} {len(slots)} {z} {x} {y} {n0} {end} {r} {splits}',path)
            last=lines[-1].split()
            need(last[:2]==['complete',branch],path)
            c=0
            for line in lines[1:-1]:
                if line.startswith('working '):continue
                words=line.split()
                need(words[0]=='found',line)
                n,*w=map(int,words[1:])
                need(n0<=n<end and (n%2==1 if k==14 else n%36==7),line)
                need(len(w)==len(slots) and w.count(0)<=1,line)
                for i,q in zip(slots,w):
                    need(not q or (q<=z and prime(q) and (n-2**i)%(q*q)==0),line)
                missing=tuple(i for i,q in zip(slots,w) if q==0)
                if n in found:need(found[n]==missing,n)
                found[n]=missing;c+=1
            written+=c
            need(c==int(last[last.index('emitted')+1]),path)
            for j,key in enumerate('sets calls periods origins positions'.split()):
                if j==0 and r:continue
                tot[j]=(tot[j]+int(last[last.index(key)+1]))%2**64
        need([int(t) for t in want.split()[1:]]==tot,(branch,want,tot))
        need(written==printed,(branch,written,printed))
        print(k,branch,*tot,'printed',written,'matched')
    need(len(found)==rows and target in found,(len(found),target))
    excluded=[]
    for n,missing in sorted(found.items()):
        if k==7 and not prime(n):
            d=int(next(iter(factorint(n))))
            need(1<d<n and n%d==0,n)
            excluded.append([n,d,'',''])
        elif n==target:
            need(not missing,n)
        else:
            need(len(missing)==1,n)
            i=missing[0]
            fs=list(map(int,factorint(n-2**i)))
            success(n,i,fs)
            excluded.append([n,0,i,' '.join(map(str,sorted(fs)))])
    path=folder/f'exclusions{k}.csv'
    import io
    tmp=io.StringIO()
    w=csv.writer(tmp,lineterminator='\n')
    w.writerow(['n','divisor','exponent','factors']);w.writerows(excluded)
    if path.exists():need(path.read_text()==tmp.getvalue(),'existing CSV mismatch')
    else:path.write_text(tmp.getvalue())
    print(k,len(excluded),'exclusions, endpoint',target)
def high(k,folder):
    if k==14:
        a,b,z,m,step=16385,N+2,40000,0,2**46
        stop=b//2; pairs=46658301
    else:
        a,b,z,m,step=2049,P+1,22000,(2049+28)//36,2**41
        stop=(b+28)//36; pairs=2548033
    total,events,moment=map(int,hist.split('\n'+str(k)+'\nH ')[1].splitlines()[0].split())
    lines=(folder/f'H{k}.log').read_text().splitlines()
    need(lines[0]==f'run H{k} {a} {b} {z} primes {total}',lines[0])
    prior=0
    for line in lines[1:-1]:
        r=line.split()
        need(m<stop and r[0]=='H',line)
        m=min(m+step,stop)
        need(int(r[1])==m and int(r[2])>=prior and int(r[5])==0,line)
        prior=int(r[2])
    need(m==stop and list(map(int,r[2:6]))==[events,moment,pairs,0],(m,r))
    need(lines[-1]==f'complete H {events} {moment} {pairs} 0',lines[-1])
    print(k,lines[-1],'matched')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('k',type=int,choices=[7,14])
    p.add_argument('--folder',type=Path,default=base/'evidence')
    p.add_argument('--low-only',action='store_true')
    p.add_argument('--high-only',action='store_true')
    a=p.parse_args()
    need(not(a.low_only and a.high_only),'empty audit')
    if not a.high_only:small(a.k,a.folder)
    if not a.low_only:high(a.k,a.folder)
