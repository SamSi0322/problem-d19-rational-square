"""Exact identities for the four-corner content and the conic pencil."""
from itertools import combinations
from math import gcd, prod
from sympy import cancel, discriminant, factor, resultant, symbols

s, t = symbols("s t")
q = 1-t*s**2
x = (1-t*s)/q
y = s*x
assert cancel(x*(x-1) - t*y*(y-1)) == 0
f = [1+s**2, 1+t**2*s**2, t**2*(s-1)**2+(1-t*s)**2,
     (1-t*s)**2+(s-1)**2]
for (a,b), scale, fi in zip([(0,0), (1,1), (1,0), (0,1)],
                            [x, (s-1)/q, s/q, 1/q], f):
    assert cancel((x-a)**2+(y-b)**2 - scale**2*fi) == 0

Ds = [-4, -4*t**2, -4*t**2*(t-1)**2, -4*(t-1)**2]
for fi, expected in zip(f,Ds):
    assert factor(discriminant(fi,s)-expected) == 0
R, S = 5*t**2-2*t+1, t**2-2*t+5
rs = [(t-1)**2*(t+1)**2,(t+1)**2*R,(t+1)**2*S,
      t**4*(t+1)**2*S,(t+1)**2*R,(t-1)**6*(t+1)**2]
for pair, expected in zip(combinations(range(4),2), rs):
    i, j = pair
    assert factor(resultant(f[i],f[j],s)-expected) == 0
print("Four distance identities; four discriminants; six pairwise resultants: PASS")

count = 0
for L in range(1,14):
    for X in range(-18,19):
        for Y in range(-18,19):
            U, V = X*(X-L), Y*(Y-L)
            if not U*V or gcd(gcd(X,Y),L) != 1:
                continue
            G = gcd(U,V)
            corners = [gcd(X-i*L,Y-j*L) for i in (0,1) for j in (0,1)]
            assert G == prod(corners)
            assert all(gcd(u,v) == 1 for u,v in combinations(corners,2))
            count += 1
print(f"Primitive homogeneous triples checking full corner-product identity: {count}")
