"""The identities, base-point factors and reciprocity signs for the tangent family."""
from fractions import Fraction as F
from math import gcd, lcm
from sympy import symbols, cancel, factorint, jacobi_symbol, Poly

u,v,s=302817,120008,2257
K=2*s
C=u*u+v*v
D=v*v-u*u
assert K==67**2+5**2
j=symbols("j")
p=(j**2-1)**2
Q=2*j*(j**2+1)
a,b=p-2*Q,p+2*Q
H=u*u*a+v*v*b
for f in (a*b,H):
    assert Poly(f,j).is_sqf
x=j+1/j
assert cancel(H/j**2-(C*(x*x-4)+4*D*x))==0
Z=1/(x-2)
assert cancel(s*H/j**2*(j-1/j)**2*Z**4-s*(4*Z+1)*(C*(4*Z+1)+4*D*Z*(2*Z+1)))==0
d=j**2-1
R1=(4*u*v*d*d-2*H)/(2*D*a)
R2sq=4*(v-u)**2*d**2*(H/s)/(2*D*a)**2
assert cancel(R1**2-K*R2sq+b/a)==0
assert cancel(2*D*b-(2*H-4*u**2*d**2))==0
print("Squarefree quartic and octic, elliptic map, companion norm and moving Jacobi identities verified.")
m,n,W=171,10,181788457
d=m*m-n*n
Q=2*m*n*(m*m+n*n)
a,b=d*d-2*Q,d*d+2*Q
assert s*W**2==u*u*a+v*v*b
assert gcd(a*b,2*5*67*K*u*v*D)==1
assert Q%s==0 and Q%4==0
X=F(32*s*D*m*n,(m-n)**2)
assert X.denominator==25921
print("Nonintegral monic abscissa at the base point:",X)
R1=F(4*u*v*d*d-K*W*W,2*D*a)
R2=F(2*(v-u)*d*W,2*D*a)
assert R1*R1-K*R2*R2==-F(b,a)
M=5*lcm(R1.denominator,R2.denominator)
correction=1
for p,e in factorint(M).items():
    if p%2==1 and b%p:
        correction*=int(jacobi_symbol(b,p))**e
assert correction==-1
print("Tangent denominators including the factor 5:",factorint(M),"correction",correction)
N=67*W+2*u*d
assert gcd(W*N,b)==1
jacobi=int(jacobi_symbol(2*u*5*(u+v)*N*W,b))
assert jacobi==1
factors=[]
for p,e in factorint(b).items():
    root=2*u*d*pow(W,-1,p)%p
    assert (root**2-K)%p==0
    q1=(R1+root*R2)-F(2*u,u+v)
    assert q1.numerator%p==0 and q1.denominator%p
    factors.append((p,int(jacobi_symbol(2*u*5*(u+v)*N*W,p))**e))
assert jacobi*correction==-1
print("Factors at b:",factors,"product",jacobi)
print("Full pairing sign",jacobi*correction)
