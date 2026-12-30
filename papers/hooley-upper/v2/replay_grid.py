from fractions import Fraction as F
from pathlib import Path
import re,subprocess
axis=re.findall(r'\(\((-?\d+):ℝ\)/(\d+),(\d+)\*t\)',Path('lean/Pair.lean').read_text())
assert len(axis)==15
data=[(i**512).bit_length()-1 for i in range(8192,16385)]
for a,b,i in axis:
 for c,d,j in axis:
  for k in [int(j),-int(j)]:
   data.extend([int(i)+k,int(i),-(int(a)*int(c)*10**9//(int(b)*int(d)))])
out=subprocess.check_output(['./replay'],input=' '.join(map(str,data)),text=True)
v=0
for line in out.splitlines():
 k,t,b=map(int,line.split())
 q,r=divmod(-k,512)
 root=int(2**(24+r/512))
 goal=2**(24*512+r)
 root+=root**512<goal
 assert (root-1)**512<goal<=root**512
 v+=((t*2**64+b)*root)<<(q+256)
total=F(v,192**2*2**280)
print(total)
assert total==F(883981780943121071106995023,87042659012253300578844672)
