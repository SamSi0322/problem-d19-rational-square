"""Symbolic checks for the uniform fibration, reciprocal classes and the infinite family."""
from sympy import Poly, Rational, cancel, expand, factor, primerange, prod, symbols

a, b, s, z, u, v, x = symbols("a b s z u v x", nonzero=True)
def same(expr):
    assert cancel(expr) == 0, factor(expr)

g, h = a/b+b/a, a*b+1/(a*b)
F = 2*s**4-(1+a*a)*(1+b*b)*s*s+a*a*(1-b*b)**2+b*b*(1-a*a)**2
same(F/(a*b)**2 - (2*z*z-z*(g+h)+g*h-4).subs(z,s*s/(a*b)))
same((g-z)*(h-z) - (4-z*z) - (2*z*z-z*(g+h)+g*h-4))
for U in (u, v):
    for sign in (-1,1):
        same((U + sign/(z*U))**2 - ((z*U**2 + 1/(z*U**2)) + 2*sign)/z)
for sig in (1,-1):
    w=2*sig
    h0=z+(4-z*z)/w
    same((h0-2*sig)/z - (1-sig*z/2))
    same((h0+2*sig)/z - (1+4*sig/z-sig*z/2))

m=x*x+1
ell=2*x
d=x*x-1
same(m*m-ell*ell-d*d)
Z=d*d/(m*ell)
nf=expand((m*m-ell*ell)**2-4*m*m*ell*ell)
same((Z**2+4)-((m*m+ell*ell)/(m*ell))**2)
same((Z**2-4)-nf/(m*ell)**2)
same(nf-(x**8-20*x**6-26*x**4-20*x**2+1))
P=x**4-10*x**2-63
same(nf-P**2+1280*x**2+3968)
same(nf-(P-1)**2-(2*x**4-1300*x**2-4095))
assert Poly(nf,x).gcd(Poly(nf,x).diff()).degree()==0
t=(Z+2)/(Z-2)
q=(m*m+ell*ell)/(m*ell*(Z-2))
for T,H in ((t,q),(1/t,q/t)):
    D=T*(1+T)
    X=T*T
    same(2*H*H-(1+T*T))
    same(X-D+T)
    same(X-D*(1+T)/2+T*H*H)
    same((X*H)**2-X*(X-D)*(X-D*(1+T)/2))
# Numerical audit of inequalities at the exact starting value and at the
# actual CRT modulus. The general proof is polynomial, not numerical.
for r in (26, prod(primerange(2,419))):
    assert 0 < (P.subs(x,r)-1)**2 < nf.subs(x,r) < P.subs(x,r)**2
print("Scale identity, inverse construction and numerator-prime formulas verified.")
print("Reciprocal Kummer points and all infinite-family polynomial identities verified.")
print("Degree of the squarefree kernel polynomial: 8. Its gcd with its derivative is 1.")

# Direct whole-plane return. Formal square roots are reduced modulo their
# squares. Substituting t = T/H and k = K/H matches Si's existing four-root pencil.
from sympy import rem
t,k,rr,cc,mm,bb=symbols('t k rr cc mm bb', nonzero=True)
subsquares=[(rr,1+t+k),(cc,1+t-k),(mm,(1-k)*(t-1-k)/t),(bb,(1+k)*(t-1+k)/t)]
uu=(rr*mm-bb*cc)/2
vv=(rr*mm+bb*cc)/2
xx=(1-uu)/2
yy=(1-vv)/2
corners=[(0,0,(rr-mm)/2),(1,0,(bb-cc)/2),(0,1,(bb+cc)/2),(1,1,(rr+mm)/2)]
for X,Y,dist in corners:
    val=expand((xx-X)**2+(yy-Y)**2-dist**2)
    for root,rad in subsquares:
        val=rem(val,root**2-rad,root)
    same(val)
print("All four direct Euclidean distances verified on the whole-plane signed return map.")
