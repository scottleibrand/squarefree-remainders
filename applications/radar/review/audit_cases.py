"""Independent integer checks. Dynamic induced-edge counts use no saved layouts."""
from collections import Counter,defaultdict
from itertools import combinations
from fractions import Fraction as F
from math import floor


def extrema(M,r):
    best=defaultdict(int)
    masks=0
    for t in range(3,M-r+1):
        length=M-t
        for middle in combinations(range(1,length-1),r-2):
            R=sum(1<<x for x in (0,*middle,length-1))
            endpoints=R | (R<<t)
            G=[0]*(t-1)
            for x,y in combinations(range(t-1),2):
                if (endpoints | (R<<(x+1)) | (R<<(y+1))) == (1<<M)-1:
                    G[x] |= 1<<y
            # Each edge count is the induced count on the previous set
            # plus the degree of the newly inserted smallest transmitter.
            dp=[0]*(1<<(t-1))
            for s in range(1,len(dp)):
                i=(s&-s).bit_length()-1
                a=s-(1<<i)
                cnt=dp[s]=dp[a]+(a&G[i]).bit_count()
                m=s.bit_count()
                if cnt>best[m]:
                    best[m]=cnt
                masks+=m>=2
    return best,masks


def formula(m,D):
    h=min(m,2*D)
    delta=max(0,h-D)
    return h*h//4 - delta*(delta-1)//2


def covers(T,R,M,q):
    return sum(len({t+r for t in S for r in R})==M for S in combinations(T,q))


def rounded(n,r,M):
    xs=[F(i*(M-r),n-1) for i in range(n)]
    offsets={(-x)%1 for x in xs}
    return {tuple(floor(u+x) for x in xs) for u in offsets}


def mate_bounds(n,r,M):
    m=n-2
    d=4*r-M
    return [sum(min(m-a+i,d+1-i) for i in range(min(a,d+1))) for a in range(1,min(m,r)+1)]


def check():
    tested=layouts=0
    for M in range(3,19):
        for r in range(2,M):
            if not (3*r<M<=4*r):
                continue
            best,cnt=extrema(M,r)
            layouts+=cnt
            for m in range(2,M-r):
                assert best[m]==formula(m,4*r-M+1)
                tested+=1
    print('physical layouts incl zero-count candidates',layouts,'verified tuples',tested)
    for T,r,M in [((0,5,6,7,8,11,12,13,14,19),8,27),
                  ((0,*range(6,22),27),13,40),
                  ((0,5,6,8,9,10,14),6,20),
                  ((0,2,3,4,5,6,8),4,12)]:
        n=len(T)
        assert n+r-1<=M<=4*r
        R=range(r)
        k=covers(T,R,M,4)
        if M>3*r:assert k==formula(n-2,4*r-M+1)
        print('n,r,M',n,r,M,'last cover bounds',mate_bounds(n,r,M))
        print('q4,q5', k, covers(T,R,M,5),'rounded hist',
              sorted(Counter(covers(A,R,M,4) for A in rounded(n,r,M)).items()))
    allsets=[]
    for t in range(6,9):
        for tx in combinations(range(1,t),5):
            for rx in combinations(range(1,11-t),2):
                tset=(0,*tx,t)
                rset=(0,*rx,11-t)
                allsets.append(tuple(covers(tset,rset,12,q) for q in range(3,8)))
    print('M=12 candidates',len(allsets),'optima q=3..7',tuple(map(max,zip(*allsets))))


if __name__=='__main__':
    assert __debug__
    check()
