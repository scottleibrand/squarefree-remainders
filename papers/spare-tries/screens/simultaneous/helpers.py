"""Build two independent searches from the earlier CRT enumeration kernels."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
bands=[
 (64,66,38,6),(66,69,38,6),(69,72,39,6),(72,75,39,6),
 (75,78,40,6),(78,83,42,7),(83,89,44,7)]
def need(l,t):
    return l-17-t

def later():
    sys.path.insert(0,str(root))
    from size_sets import greedy,blocks
    for l,h,t,k in bands[1:]:
        if l==83:
            # Permute labels on the last design to balance the number of
            # representatives in each interval. audit.cpp checks the result.
            for key in [(109,149,157,179,181,191,229),(107,113,131,163,193,223,229),
                        (109,149,157,179,181,191,223),(137,139,151,167,173,197,227),
                        (101,103,127,197,199,211,227),(137,139,151,167,173,199,211)]:
                print(l,h,*key)
            continue
        r=need(l,t)
        for g,b in zip(blocks(),[r//2+1,(r+1)//2]):
            for s in greedy(g,b,k):
                print(l,h,*s)

def kernels(out):
    one=(root/'size_band.cpp').read_text()
    two=(root/'size_cross.cpp').read_text()
    # The two verifiers count distinct covered positions by different methods.
    row=''.join('case %d: return %d; '%(L,need(L,t)) for L,H,t,K in bands)
    a='\nint target(int l){switch(l){ '+row+'default: abort(); }}\n'
    one=one.replace('struct Entry',a+'struct Entry').replace('[7][80]','[7][90]').replace('h<=80','h<=89')
    two=two.replace('struct Cell',a+'struct Cell').replace('[7][80]','[7][90]')
    one=one.replace('need=L-11-24-(L-1)/6-(L-1)/20-(L-1)/21-int(ps.size());','need=target(L)-int(ps.size());')
    two=two.replace('required=L-35-(L-1)/6-(L-1)/20-(L-1)/21-K;','required=target(L)-K;')
    one=one.replace('pass++;\n        W n=2*x+1;', '''W n=2*x+1;
        W blocked=0;
        for(int p=3;p<=229;p+=2)if(prime(p)){
            unsigned m=p*p, v=2, z=n%m;
            for(int j=0;j<L;++j){
                if(v==z)blocked|=W(1)<<j;
                v=(2*v)%m;
            }
        }
        int count=__builtin_popcountll(U(blocked))+__builtin_popcountll(U(blocked>>64));
        cout<<"active "<<L<<" "<<U(n>>64)<<" "<<U(n)<<" "<<count<<'\\n';
        if(count<=L-18)return;
        pass++;''')
    two=two.replace('if(left<=0)passed++;','''if(left<=0){
                int count=0;
                for(int j=1;j<=L;++j){
                    W m=n-(W(1)<<j);
                    for(unsigned s=3;s<=229;s+=2){
                        if(m%(s*s)==0){++count;break;}
                    }
                }
                cout<<"active "<<L<<" "<<U(n>>64)<<" "<<U(n)<<" "<<count<<'\\n';
                if(count>L-18)passed++;
            }''')
    assert 'need=target(L)' in one and 'required=target(L)' in two
    assert 'active "' in one and 'active "' in two
    # The progression decomposition needs the right modulus below 2^63.
    # All products and endpoints are checked by integer inequalities in audit.py.
    for fn,txt in [('one',one),('two',two)]:
        (out/(fn+'.cpp')).write_text(txt)

if __name__=='__main__':
    if len(sys.argv)>1:kernels(Path(sys.argv[1]))
    else:later()
