"""Exact finite checks for the all-depth ray class construction."""
from math import prod, gcd
from sympy import primerange
assert 43**2-2==1847
assert all(1847%d!=0 for d in range(2,44))
assert 1847%16==7 and (9*pow(7,-1,16))%16==15
assert 15 not in {t*t%16 for t in range(16)}
M=prod(primerange(3,1601))
mstar=1+M*(2*pow(M,-1,8)%8)
assert mstar%M==1 and mstar%8==3
for k in range(3,50):
    q=12*2**k*M
    y=12*2**(k-1)*M
    assert gcd(q,1847*(mstar*mstar-2*y*y))==1
    # Multiply by the inverse of 43+sqrt(2) mod q.
    x0=(43*mstar-2*y)*pow(1847,-1,q)%q
    y0=(43*y-mstar)*pow(1847,-1,q)%q
    m=43*x0+2*y0
    n,r=divmod(x0+43*y0,12)
    assert r==0 and (m-mstar)%q==0 and (n-2**(k-1)*M)%(2**k*M)==0
    assert (x0*x0-2*y0*y0)%16==15
    assert (m*m-288*n*n)%16==9
    assert n*(161*n-2*m)%(2**(k+1))==2**k
print("Prime constant and square obstruction checked. Unit classes and valuations checked for k=3,...,49.")
print("Existence in each sector uses Mitsui's theorem, not a finite computation.")
