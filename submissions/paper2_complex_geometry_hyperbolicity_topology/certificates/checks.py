"""Exact local sign, plane curves, branch counts and finite tables."""
from itertools import combinations
import sympy as sp
a,b,s,r,t,u,v,H=sp.symbols("a b s r t u v H")
half=sp.Rational(1,2)
quart=half**2
P1=(u**2+v**2)**3+4*u**2*v**2+quart*(u**2+v**2)
P2=(u**2+v**2)**3-3*half*u**4+3*u**2*v**2-3*quart*u**2+half*v**4+quart*v**2-sp.Rational(1,8)
A=2*u*v*P2/(u**2-quart)
C=2*u*v*P2.xreplace({u:v,v:u})/(v**2-quart)
at={u:-half+3*half*sp.I,v:1}
assert sp.simplify((-A+4*sp.I*P1+C).subs(at))==60-20*sp.I
assert sp.simplify((-A-4*sp.I*P1+C).subs(at))==0

def on_conic(f):
    return sp.rem(sp.expand(f),b*b+a*a-3,b).expand()==0

U=a*(a*a-2);V=b*(2-b*b);T=U**2+V**2
D=(T-1)**2*(T-3)+U**2*V**2
assert on_conic(D) and on_conic(T-3+a*a*b*b)
assert on_conic((1-V**2)*a-U*(T-2))
assert on_conic((U**2-1)*b-V*(T-2))
roots=[a*a-a-2,a*a+a-2,b*b+b-2,b*b-b-2]
for numerator,linear in zip(roots,[-2*U,2*U,-2*V,2*V]):
    assert on_conic(numerator**2-(T+linear+1))
assert on_conic(sum(roots)+2)
s0=a+b;r0=a-b
assert on_conic(U**2-V**2-s0*r0*(5-s0**2)*(5-r0**2)/4)
assert on_conic(((U-V)**2-1)*((U+V)**2-1)-(s0**2-4)*(r0**2-4)*(s0**4-6*s0**2+1)**2/16)
N=(2-(s-t)**2)*(2*t*s-1);D0=s*s+t*t-1
up,um=2*t*t+4*t+1,2*t*t-4*t+1
assert sp.expand(sp.discriminant(N,s)-8*up**2*um**2)==0
assert sp.expand(sp.discriminant(D0,s)+4*(t**2-1))==0
assert sp.expand(sp.resultant(N,D0,s)-(2*t*t-1)**4)==0
assert sp.expand(sp.resultant(N,N.subs(s,-s),s)+64*t**3*(t*t-2)*(2*t*t-1)**4)==0
for p in sp.primerange(7,113):
    plane=sum(((x*x+y*y-1)**2*(x*x+y*y-3)+x*x*y*y)%p==0 for x in range(p) for y in range(p))
    infinity=1+sp.legendre_symbol(-1,p)
    assert plane+infinity==p+1-4*sp.legendre_symbol(2,p)-4*sp.legendre_symbol(5,p)
X=(2*r-1)*(3*r+1)/(4*(r-1))
Y=-(2*r+1)*(3*r-1)/(4*(r+1))
def sextic(X,Y):
    return X*Y*(X+Y)+3*quart*(X**2+Y**2)-X*Y-(X+Y)/16-sp.Rational(1,32)
assert sp.cancel(sextic(X,Y))==0
assert sp.cancel(2*(X-Y)/(2*(X+Y)+1)-r)==0
for p,i,tr in [(5,3,2),(13,8,2)]:
    assert -sum(sp.legendre_symbol(((x-1)*(x-i)*(x-1-i))%p,p) for x in range(p))==tr
assert 4*(8+96+16+64)==736 and 4*176-2*64+128==704
assert (736+704)//12==120 and 2*48+3*32==192
for m,n,total in [(3,24,4),(4,32,1)]:
    assert sp.binomial(4,m)==total and 8*m==n
print("PASS: polar sign, D normalization, signed roots, genus-17 identities, all four pencil eliminants, Fp counts (7..109), S6 genus parametrization, elliptic traces, Chern arithmetic, node tallies.")
