"""Small independent consistency checks on sign and content arguments."""
from math import gcd
from itertools import product
# Li Song's two-triangle step. This is not a four-distance point.
z,x,y=44,35,12
r,s,rr,ss=9,1,3,3
assert gcd(x,y,z)==1 and x*x+y*y==37**2 and (z-x)**2+y*y==15**2
assert r*s==rr*ss==(y//4)**2
assert 4*r-s==x and 4*rr-ss==z-x and 4*r-s!=4*rr-ss
print('Two-triangle counterexample verified: the two differences are 35 and 9.')
# Finite consistency checks only. The two general proofs use valuations.
for e in range(1,26):
    for v in range(0,81):
        g2=min(2*v,e)
        if g2%2:continue
        if v>=e:assert e%2==0
        if v>0:assert g2>0
for x,y in product(range(16),repeat=2):
    if (x*x+y*y)%2:
        if (2*x*y)%8==4:assert (x*x+y*y)%8==5
        assert ((x+y)**2+(x-y)**2)==2*(x*x+y*y)
print('Lift orientation and common-content checks passed.')
