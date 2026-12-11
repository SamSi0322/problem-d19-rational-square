"""Exact polynomial checks for the reduction-at-three argument."""
from itertools import product
import sympy as s

x,y,u,v,z,w,eps,c,t=s.symbols('x y u v z w eps c t', real=True)
i=s.I
A=x*x+y*y
B=(x-1)**2+y*y
C=(x-1)**2+(y-1)**2
D=x*x+(y-1)**2
corner=[0,1,1+i,i]
U=[x+i*y-a for a in corner]
center=x+i*y-(1+i)/2
P=s.prod(U)
F=U[0]*U[2]*s.conjugate(U[1]*U[3])
assert s.expand(P-center**4-s.Rational(1,4))==0
assert s.expand(F+s.conjugate(F)-A*C-B*D+1)==0
assert s.expand(F*s.conjugate(F)-A*B*C*D)==0
assert s.cancel(P/F-(U[1]*U[3])**2/(B*D))==0
assert s.expand(A*C-B*D+(2*x-1)*(2*y-1))==0
assert s.expand((A*C+B*D-1)**2-4*A*B*C*D+4*(x-y)**2*(x+y-1)**2)==0
T=i*U[0]/U[2]
assert s.cancel(T**3-T-(1-i)**2*P/U[2]**4)==0
print("Characteristic-zero identities for the common cover, the two signed products and the elliptic map verified.")

def reduce3(expr):
    return s.Poly(s.expand(expr),u,modulus=3)

for delta in (-1,1):
    for a,b in product((-1,1),repeat=2):
        f=(u-a)**2*u**2+(delta-b*u)**2
        expected=(u-a)**2*(u**2+1) if a*b==delta else (u**2-a*u-1)**2
        assert reduce3(f-expected).is_zero
    pair1=(u**2-1)*(u**2+1)
    pair2=(u**2+u-1)*(u**2-u-1)
    assert reduce3(pair1+pair2+u**4).is_zero
    assert reduce3(pair1-pair2-1).is_zero
for e in (-1,1):
    expr=(z**4+1)*((e*z**2+c)**2+1)-e*z**2*(e*z**2+c)*(z**2-e*c)**2
    assert s.Poly(s.rem(expr,c**2+1,c),z,c,modulus=3).is_zero
for a,b in product((1,-1),repeat=2):
    r=(u-a)**2+1
    t=(u-b)**2+1
    if a!=b:
        assert reduce3(r*t).is_sqf
print("Characteristic-three hyperbola, opposite pairs, midlines and both conic identities verified.")
for genus in (2,3):
    for a in ((0,) if genus==2 else range(-3,4)):
        n3=4-a
        n9=22+(6-a*a if genus==3 else 0)
        assert n9>20 or n3%2==1
print("No allowed trace remains for a sole genus-2 or genus-3 contributor.")
