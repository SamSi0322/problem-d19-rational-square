"""Check the reduction tables and scaled disc formula in all_signs.tex."""
from itertools import product
import sympy as sp

s, Z, l, b = sp.symbols("s Z l b")
q = (s - 2) ** 2
A = 8*s*q-4-2*s
B = q*(2*s-1)**2*(4*s**2-12*s+1)
for name, a, c in (("unit", A.subs(s,1), B.subs(s,1)),
                   ("small", A.subs(s,0), B.subs(s,0)),
                   ("pole", sp.expand(A).coeff(s,3),
                    sp.expand(B).coeff(s,6))):
    points=[(x,y) for x,y in product(range(3),repeat=2)
            if (y*y-x*(x*x+a*x+c))%3==0]
    if name=="unit":
        assert (a%3,c%3)==(2,2) and points==[(0,0)]
    else:
        assert (a%3,c%3)==(2,1) and points==[(0,0),(1,1),(1,2),(2,0)]
        assert all((x*x+1)%3 for x in range(3))
    print(name, "A,B mod 3",int(a%3),int(c%3),"affine points",points)
G = ((1-(b-Z)/2)**2-2*b)*(1-b+(b-Z)**2/4)
G0 = ((1-b/2+Z)**2-2*b)*(1-b+(b/2-Z)**2)
assert sp.expand(G.subs(Z,b*l)-G0.subs(Z,b*l/2))==0
assert G0.subs({b:0,Z:0})==1
for z in (1,-1):
    assert any(((2*xx-1)*(2-(xx-1)**2))%3==2 for xx in (z,-z))
print("Polar disc scaling and the two unit residues at t = 1 verified.")
