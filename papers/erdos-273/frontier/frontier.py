"""Attainment checks for the two supporting lines. No search or upstream input."""
from prepare import mods,gaps

v=[0,1,0,3,2,5,11,14,5,9,6,35,2,23,8,21,22,58,29,33,35,149,14,198,311,10,177,318,389,158,317,342,694,377,273,1222,1391,443,2314,2238,7702,3622,36731]
u=v.copy()
u[27],u[39]=38,1931
if not __debug__:raise RuntimeError
w=[0,1,0,3,2,5,1,2,11,21,22,5,54,5,8,9,6,10,17,33,11,77,6,38,35,154,33,18,41,54,107,14,46,29,45,134,65,398,202,74,374,494,53]
for a,pair in zip([w,v,u],[(7804,2551),(7806,2533),(7807,2525)]):
    assert len(mods)==len(a) and all(0<=x<m for x,m in zip(a,mods))
    live=gaps(dict(zip(mods,a)))
    G,H=len(live),sum(x%6==5 for x in live)
    assert (G,H)==pair
    print(G,H,8*G+H,9*G+H)
