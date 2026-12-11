"""Identity and finite case checks for the two forced half-sums."""
from itertools import product
import sympy as sp


x, t, z, s, u, b, X, Y, W = sp.symbols("x t z s u b X Y W")


def zero(expr):
    assert sp.cancel(expr) == 0


def N(x):
    return (2*t*x-1)*(2-(x-t)**2)


def D(x):
    return x**2+t**2-1


def F(u):
    return (1-4*s*u)*(u**2-(4+2*s)*u+(s-2)**2)


zero(N(z)*N(-z)-F(z**2).subs(s, t**2))
zero(N(-z)-N(z)-4*t*z*D(z))
zero(2*((z+t)**2*D(z)+N(z))-(z+t)**2*N(z)-(z-t)**2*N(-z)-4*D(z))
zero(sp.rem(N(z),D(z),z)+(2*t**2-1)**2)
fac = (2*s-1)**2*(4*s**2-12*s+1)
q = (s-2)**2
A = 8*s*q-4-2*s
B = q*fac
zero(A**2-4*B-32*s)
X1 = q*(1/u-4*s)
zero(q**2*u*F(u)/u**4 - X1*(X1**2+A*X1+B))
A = 8*s*(s+2)-2
B = fac
X2 = 1-4*s*u
zero(16*s**2*F(u)-X2*(X2**2+A*X2+B))
y = 4*s*(2-s)
zero(y**2-(1+A+B))
slope = sp.cancel((3+2*A+B)/(2*y))
x2 = sp.cancel(slope**2-A-2)
y2 = sp.cancel(-y+slope*(1-x2))
slope2 = sp.cancel((y2-y)/(x2-1))
x3 = sp.cancel(slope2**2-A-1-x2)
num = 3*s**5-24*s**4+71*s**3-94*s**2+52*s-10
den = (s-3)*(s-1)*(s**3-4*s**2+4*s-2)
zero(x3-(num/den)**2)
print("Signed distance identities, both elliptic models and section tripling verified.")

G = ((1-(b-X)/2)**2-2*b)*(1-b+(b-X)**2/4)
zero(N((1-X)/(2*t))*D((1-X)/(2*t))/t**4-X*G.subs(X,b*X).subs(b,t**-2))
zero(G.subs({b:0,X:0})-1)
for r in (1,-1):
    f = sp.expand(N(x)*D(x))
    assert f.subs({t:0,x:r})%3==0
    assert sp.diff(f,x).subs({t:0,x:r})%3
for a,c in product((1,-1),repeat=2):
    assert sorted([(a-c)%3==0,(a+c)%3==0])==[False,True]
print("Two smooth branch residues and the polar analytic coordinate identity verified.")

for a,c in product(range(16),repeat=2):
    if a%2 or c%2:
        assert (2*a**4-12*a*a*c*c+2*c**4)%16 not in {0,1,4,9}
for p in (3,5):
    assert 1+sum((v*v-u*(u*u-12*u+4))%p==0 for u,v in product(range(p),repeat=2))==4
for a in (2,-2):
    assert a*(a*a-12*a+4)<0
zero(4*s*((4*s)**2-12*4*s+4)-16*s*(4*s**2-12*s+1))
print("Auxiliary two-isogeny parity sieve and both good-reduction counts verified.")
