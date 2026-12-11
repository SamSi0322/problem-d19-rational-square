"""Symbolic identities in the rank-difference proof."""
from sympy import symbols, cancel, diff

s, c, x = symbols("s c x", nonzero=True)
t = s**2
D = t*c
P = x*(x*x-1)*(x*x-t*t)
U = x+t/x
for sign in (1, -1):
    Z2 = D*P*(x+sign*s)**2/x**4
    assert cancel(Z2-D*(U+sign*2*s)*(U**2-(t+1)**2)) == 0
    assert cancel(diff(U, x)*x*x/(x+sign*s)-(x-sign*s)) == 0
    V = (U+sign*2*s)/(sign*s)
    f = V*(V*V-4*V-(t-1)**2/t)
    assert cancel(Z2/t**2-c*sign*s*f) == 0
assert cancel(t**4*D*P/x**6-t*D*P.subs(x, t/x)) == 0
print("Checked conjugate elliptic maps, differential independence, twist factors and the H_c -> H_tc isomorphism.")
