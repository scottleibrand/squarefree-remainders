from fractions import Fraction as F
from pathlib import Path
import re,subprocess
line=next(l for l in Path('lean/Major.lean').read_text().splitlines() if l.startswith('theorem expansion'))
d=int(line.split(' / ')[1].split()[0])
c=list(map(int,re.findall(r'\((-?\d+)\)\*cos',line)))
assert len(c)==15 and sum(c)==d
N=512
data=[(i**N).bit_length()-1 for i in range(8192,16385)]
for i,a in enumerate(c):
 for j,b in enumerate(c):
  if i+j:
   for sign in (-1,1):
    data.extend((i+sign*j,i,-(a*b*10**9//(d*d))))
raw=subprocess.check_output(['./independent'],input=' '.join(map(str,data)),text=True)
roots=[]
for j in range(N):
 lo,hi=0,2**25
 while hi-lo>1:
  mid=(hi+lo)//2
  if mid**N >= 1<<(24*N+j):hi=mid
  else:lo=mid
 roots.append(hi)
total=area=0
for row in raw.splitlines():
 k,top,bottom=map(int,row.split())
 v=(top<<64)+bottom
 area+=v
 e,j=divmod(-k,N)
 total+=v*roots[j]<<(256+e)
assert area==(192<<45)**2
sq=F(total,192**2<<280)
cap=12*(sq+F(9,100))/F(314159,100000)**4
print('boxes', (46*192)**2,'square',sq,'cap',cap,'millionths up',-(-sq*10**6//1),-(-cap*10**6//1))
assert sq < F(10155731,1000000)
assert cap < F(1133,1000)*(1+F(19314,100000)*(F(1262,1000)**2-1))
