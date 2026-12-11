"""Rational-function certificate for the half and its rational Kummer classes."""
from sympy import symbols, cancel, fraction, rem, expand

a,b,q,z,W,c = symbols("a b q z W c")
p,u = a+1/a,b+1/b
F = 2*z*z-p*u*z+p*p+u*u-8
g,h = a/b+b/a,a*b+1/(a*b)
A=z-2
s=W/A
w=g-z
x=w/A
D1=w*(a*b-1/(a*b))/(z*z-4)
D2=(a/b-b/a)/A

def check(expr):
    num = fraction(cancel(expr))[0]
    num = rem(num,W**2-z**2+4,W)
    assert cancel(rem(num,F,z)) == 0

check((g-z)*(h-z)+z*z-4)
check(D1**2-(x-1)*(x-s*s)/(s*s))
check(D2**2-(x+1)*(x+s*s))
X=c/x*(x+s*(1+D1))*(x+D2+s)
target=2*c/A/b*(a-1/a+(p*z-2*u)/W)
check(X-target)
for root, norm, halftrace in [
    (0,4,a-1/a),
    (c*(s+1)**2,4*b*z/a,a-1/a-b*z),
    (-c*(s-1)**2,4*a*b*z,a-1/a+b*z)
]:
    v=(target-root)*A*b/(2*c)
    vc=v.subs(W,-W)
    check(v*vc-norm)
    check(v+vc-2*halftrace)
print("Half, three norms and three half-traces verified on the symmetric scale equation.")
G=2*q**4-(1+a*a)*(1+b*b)*q*q+a*a*(1-b*b)**2+b*b*(1-a*a)**2
for e in (-1,1):
    assert expand(G.subs(q,a+e)-(a*a-e*a*b*b+3*e*a+1)**2)==0
points=[(i,j) for i in range(3) for j in range(3) if (j*j-i*(i*i+3*i+1))%3==0]
assert len(points)==3
print("Both exceptional factorizations and the order-four reduction at 3 verified.")
