"""Symbolic identities for the canonical double cover. Requires SymPy."""
import itertools
from sympy import I, Poly, Rational, expand, factor, gcd, resultant, simplify, sqrt, symbols

s, t, lam, x = symbols("s t lam x")
f = lambda z: z**4 - 6*z**2 + 1
A = (1 + s*s)*(1 + t*t)
z0, z1, z2, z3 = s*t+1, s*t-1, s+t, s-t
S = z0*z0+z3*z3
H = z0*z0-z3*z3
J = z1*z1-z2*z2
assert expand(S - z1*z1-z2*z2) == 0
assert expand(4*lam**4-4*S*lam**2+H**2+J**2-((2*lam**2-A)**2+f(s)*f(t))) == 0
assert expand(S-A) == 0
assert gcd(Poly(f(s),s),Poly(f(s).diff(s),s)).degree() == 0
assert resultant(f(s), s*s+1, s) == 64
roots = [a+b*sqrt(2) for a,b in itertools.product((-1,1),repeat=2)]
assert len(set(roots)) == 4 and all(expand(f(z))==0 for z in roots)
points = set()
for sr,tr in itertools.product(roots,repeat=2):
    ar=(1+sr**2)*(1+tr**2)
    for sign in (-1,1):
        L=sign*sqrt(ar/2)
        # Inverse of the squared-distance equations on the L != 0 chart.
        d0,d1,d2 = (z.subs({s:sr,t:tr}) for z in (z0,z1,z2))
        X=simplify((1+(d0**2-d1**2)/L**2)/2)
        Y=simplify((1+(d0**2-d2**2)/L**2)/2)
        assert (X,Y) in {(0,0),(1,0),(0,1),(1,1)}
        points.add((sr,tr,sign))
assert len(points)==32
# Translation by T=(1,0) on y^2=x^3-x.
x_plus_T=1+2/(x-1)
assert factor((x_plus_T+I)*(x-1)-(1+I)*(x-I)) == 0
print("Canonical Segre identity and norm translation identity verified.")
print("f has four distinct roots; resultant(f(s),1+s^2)=64.")
print("All 32 fixed smooth lifts quotient to affine corner nodes.")
