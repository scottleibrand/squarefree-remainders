"""Move both known endpoints through all four branches on small intervals."""
import subprocess,sys
from pathlib import Path
bin_dir=Path(sys.argv[1]).resolve()
def recover(n,route,program,*args):
    lines=subprocess.check_output([bin_dir/program,*map(str,args)],text=True).splitlines()
    got={int(row.split()[1]) for row in lines if row.startswith('found ')}
    if got!={n} or not lines[-1].startswith('complete '+route):
        raise ValueError((route,n,got))
    print('recovered',n,route,program,*args,flush=True)
N,P=218243035014578023,118108586701384927
recover(N,'H','pair',N,N+2,47)
recover(P,'H','high7',P-7200,P+1,47)
for c,x,y in [('A',43,19),('B',251,13),('C',251,43)]:
    recover(N,c,'anchors',c,14,263,x,y,N,N+2,0,1)
    recover(P,c,'anchors',c,7,263,x,y,P,P+1,0,1)
