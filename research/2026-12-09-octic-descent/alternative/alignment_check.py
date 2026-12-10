"""Check the two shared-leg triangles used in the audit of Theorem 3.1."""
from math import gcd
r, s, rp, sp = 4, 9, 36, 1
leg = 24
x, remaining = 4*r-s, 4*rp-sp
side = x + remaining
assert gcd(gcd(x,leg),side) == 1
assert r*s == rp*sp == (leg//4)**2
assert 4*(r+rp)-(s+sp) == side
assert x*x+leg*leg == 25**2 and remaining**2+leg**2 == 145**2
assert x != remaining
print("shared leg 24; horizontal legs 7 and 143; hypotenuses 25 and 145")
print("side 150; sum identity holds; the two horizontal legs differ")
