"""Character identities and the two 3-adic reduction types."""
from itertools import combinations
from sympy import cancel, symbols, Matrix

x,t,q,h=symbols("x t q h")
r=(1+t)/2
f=[(x+1)/r,(x+t)/r,t*(x-1)/(r*x),(x-t)/(r*x)]
extra=x/q
xp=-t/x
for i in range(4):
    assert cancel(f[i].subs(x,xp)-f[3-i])==0
assert cancel((xp/(-t*q))*x**2-extra)==0
# Base equation y^2 = e(x-j)(x+1)(x+t). The right side divided
# by the character product has the indicated rational square root.
for j,e,a,b,character,ratio in [
    (0,q,q,q*t,extra*f[0]*f[1],q*r),
    (1,q*t/r,2*q*t/r,2*q*t,extra*f[0]*f[1]*f[2],q*r),
    (t,q/r,2*q*t/r,2*q,extra*f[0]*f[1]*f[3],q*r),
]:
    X=e*(x-j)
    rhs=e*(x-j)*(x+1)*(x+t)
    assert cancel(rhs-character*ratio**2)==0
    assert cancel(X*(X+a)*(X+b)-e**2*rhs)==0

# Genus-two character and its elliptic quotient.
Y2=t*q*x*(x**2-1)*(x**2-t**2)
assert cancel(Y2-f[0]*f[1]*f[2]*f[3]*extra*(r**2*x*q)**2)==0
U=x+t/x
assert cancel((Y2*(x+h)**2/x**4-t*q*(U+2*h)*(U**2-(1+t)**2)).subs(t,h**2))==0

# The complement of each old four-point character uses one point
# from each branch triple. The six new ones exhaust the rest.
left={-1,-t,"inf"}
right={0,1,t}
new={frozenset(left | {j}) for j in right} | {frozenset(right | {j}) for j in left}
old={frozenset((left|right)-{i,j}) for i in left for j in right}
assert len(new)==6 and len(old)==9 and old.isdisjoint(new)
assert new | old == {frozenset(S) for S in combinations(left|right,4)}

# With t=r=1 and q=-1 in F_3 the j=1,t monic models
# specialize to y^2=X(X+1)^2, with a nonsplit node at X=-1.
good={(u,v) for u in range(3) for v in range(3)
      if (v*v-u*(u+1)**2)%3==0 and u!=2}
assert good=={(0,0),(1,1),(1,2)}
print("Verified all six extra elliptic characters and both monic coordinate changes.")
print("Verified the genus-two character, its elliptic quotient, and the branch partition.")
print("Smooth affine points of the nodal reduction at 3:", sorted(good))

# The Gram identity used in the elementary reciprocity rule.
a,b,c=symbols("a b c")
assert Matrix([[0,a,b],[a,0,c],[b,c,0]]).det()==2*a*b*c
print("Verified the isotropic Gram determinant identity.")
