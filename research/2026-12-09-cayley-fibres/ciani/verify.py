"""Exact identities for the physical Ciani quartic. Requires SymPy."""
from itertools import combinations
import sympy as S

a,b,s,v,w,x,y = S.symbols("a b s v w x y")
d = a**4-6*a**2+1
F = 2*s**4-(1+a**2)*(1+b**2)*s**2+a**2*(1-b**2)**2+b**2*(1-a**2)**2
def zero(q):
    assert S.cancel(q) == 0, q
def y0(B,Z):
    return 2*a**2*B**2+1-4*a**2+a**4-(1+a**2)*Z**2
def B4(z):
    return ((z-1)**2-a**2)*((z+1)**2-a**2)
def X(z):
    return -a*(z+1+a)/(z-1-a)
zero(y0(b,s)**2-d*B4(s)-4*a**2*F)
zero(F.subs({b:1/b,s:s/b},simultaneous=True)*b**4-F)
zero(B4(s)/(s-1-a)**4
    +X(s)*(X(s)-1)*(X(s)-a**2)/(a**2*(1+a)**2))
c = 2*v**2-(1+a**2)*w*v+a**2*w**2+d
zero(c.subs({w:b+1/b,v:s**2/b},simultaneous=True)*b**2-F)
zero((4*v-(1+a*a)*w)**2-d*(w*w-8)-8*c)
zero(c.subs({w:a+1/a,v:(1-a*a)**2/(2*a)},simultaneous=True))
M = S.Matrix([[a*a,-(1+a*a)/2,(a**4-4*a*a+1)/2],
              [-(1+a*a)/2,2,-(1+a*a)/2],
              [(a**4-4*a*a+1)/2,-(1+a*a)/2,a*a]])
zero(M.det()+d**2/4)
for I,minor in [([0,1],-d/4),([0,2],-(1-a*a)**2*d/4),([1,2],-d/4)]:
    zero(M.extract(I,I).det()-minor)
A = S.Matrix([[a*a,-(1+a*a)/2,0],[-(1+a*a)/2,2,0],[0,0,d]])
zero(A.det()+d**2/4)
for Z,T in [(1+a,a*a-a*b*b+3*a+1),(1-a,a*a+a*b*b-3*a+1),
            (b*(1+a),a*a*b*b+3*a*b*b-a+b*b),
            (b*(1-a),a*a*b*b-3*a*b*b+a+b*b)]:
    zero(F.subs(s,Z)-T**2)
zero(F.subs(s**2,b*(1-a*a))-
    (a*a*b+b*b-3*b+1)*(a*a*b*b+3*a*a*b+a*a-b))
for eps in [-1,1]:
    A=(1-eps*b)**2-s**2
    B=s**2-a*a*(1+eps*b)**2
    Z=s**2-eps*b*(1-a*a)
    zero(A*B-Z**2+F)
branches = [1+a,-1-a,1-a,-1+a]
def simple(t):
    return S.factor(t)
for f,i in [(lambda t:-t,(1,0,3,2)),
            (lambda t:(1-a*a)/t,(2,3,0,1)),
            (lambda t:-(1-a*a)/t,(3,2,1,0))]:
    for j,t in enumerate(branches):
        zero(f(t)-branches[i[j]])
print("PASS quartic cover, its swap, Legendre model, fixed conic, smoothness determinants")
print("PASS four branch exclusions, torsion orbit factorization and three branch permutations")
