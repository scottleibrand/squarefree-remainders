"""Check the complete search or explicitly report partial status. Use Python 3.10+."""
from run import N,T,a,parts,path,cut,args
import sys,math,csv,io
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path('..').resolve()))
from verify import need,prime,success
from sympy import factorint
mask=(1<<64)-1
def read_census():
    rows=[s.split() for s in Path('census.txt').read_text().splitlines()]
    need(len(rows)==35,'census length')
    high=[]
    for j,row in enumerate(rows[:32]):
        need(row[:2]==['H',str(j)],row)
        p,e,h=map(int,row[2:])
        need(p>(high[-1][0] if j else 0) and e>0,row)
        high.append((p,e,h))
    low={}
    for c,row in zip('ABC',rows[32:]):
        need(row[:1]==[c] and len(row)==6,row)
        low[c]=list(map(int,row[1:]))
    return low,high

def read_high(lines,j,expected,found):
    start,end=cut(j),cut(j+1)
    need(lines[0]==f'run H14 {start} {end} 40000 primes {expected[0]}',lines[0])
    at=start//2-8192
    n=events=pairs=0
    last=None
    for line in lines[1:-1]:
        s=line.split()
        if s[0]=='found':
            v,=map(int,s[1:])
            need(start<=v<end and v%2 and at<=v//2<at+2**46,line)
            found.setdefault(v,set()).add('H')
            n+=1
            continue
        need(s[0]=='H' and len(s)==7 and at<end//2,line)
        at=min(at+2**46,end//2)
        x,e,h,p,count=map(int,s[1:6])
        need(x==at and count==n and e>=events and p>=pairs,line)
        last=(e,h,p,n);events=e;pairs=p
    need(at==end//2 and last and last[:2]==expected[1:],(j,at,last,expected))
    need(lines[-1]=='complete H '+' '.join(map(str,last)),lines[-1])
    return last

def read_low(lines,c,j,expected,found):
    need(lines[0]=='run '+' '.join(map(str,args(c,j)[1:])),lines[0])
    nrows=0
    for line in lines[1:-1]:
        if line.startswith('working '+c+' '):continue
        s=line.split()
        need(s[0]=='found' and len(s)==16,line)
        n,*w=map(int,s[1:])
        need(a<=n<T and n%2 and w.count(0)<=1,line)
        for i,p in enumerate(w,1):
            need(not p or (p<=40000 and prime(p) and (n-2**i)%(p*p)==0),line)
        found.setdefault(n,set()).add(c)
        nrows+=1
    t=lines[-1].split()
    need(t[:3]==['complete',c,'4201'] and t[3::2]=='sets calls periods origins positions tested emitted seconds'.split(),lines[-1])
    fields=list(map(int,t[4:-1:2]))
    sets=expected[0]
    need(fields[0]==sets and fields[-1]==nrows,lines[-1])
    need(fields[1]==math.perm(14,'ABC'.index(c)+2)*len(range(j,sets,parts[c])),lines[-1])
    return fields

def classify(n):
    squares=[]
    for i in range(1,16):
        f=factorint(n-2**i)
        p=next((int(q) for q,e in f.items() if e>1),None)
        if p is None:
            ps=sorted(map(int,f))
            success(n,i,ps)
            return i,ps
        need(prime(p) and (n-2**i)%(p*p)==0,(n,i,p))
        squares.append(p)
    return 0,squares

def scan(partial=False):
    low,high=read_census()
    found={};done=0
    need(cut(0)==a and cut(32)==T,'interval')
    for c,k in parts.items():
        rows=[]
        for j in range(k):
            p=path(c,j)
            if partial and not p.exists():continue
            lines=p.read_text().splitlines()
            rows.append(read_high(lines,j,high[j],found) if c=='H' else read_low(lines,c,j,low[c],found))
            done+=1
        if not rows:continue
        total=[sum(v)&mask for v in zip(*rows)]
        if c!='H':
            total[0]=rows[0][0]
            if len(rows)==k:need(total[:5]==low[c],(total,low[c]))
        print(c,len(rows),'of',k,total,flush=True)
    print('Complete shards',done,'unique candidates',len(found),flush=True)
    if partial:print('PARTIAL. No minimum claim.');return
    need(done==sum(parts.values()),done)
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['n','routes','success_or_zero','factors_or_square_bases'])
    hits=[];counts=Counter()
    for n in sorted(found):
        e,f=classify(n);counts[e]+=1
        if not e:hits.append(n)
        w.writerow([n,''.join(sorted(found[n])),e,' '.join(map(str,f))])
    p=Path('candidates.csv')
    if p.exists():need(p.read_text()==out.getvalue(),'existing results disagree')
    else:p.write_text(out.getvalue())
    print('First successes or zero',sorted(counts.items()))
    print('Failures before T',hits)
    print('Computed a(15)',min(hits+[T]))
if __name__=='__main__':
    need(sys.argv[1:] in ([],['--partial']),'usage: python3 audit.py [--partial]')
    scan(len(sys.argv)>1)
