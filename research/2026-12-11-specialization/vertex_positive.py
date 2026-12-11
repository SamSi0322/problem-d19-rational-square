"""Exact local witnesses, vertex obstruction and nontorsion points at c=113/720."""
from fractions import Fraction as F
from math import isqrt

def prime(p):
    return p>1 and all(p%q for q in range(2,isqrt(p)+1))

def chi(a,p):
    z=pow(a,(p-1)//2,p)
    return -1 if z==p-1 else z

A,B=113,720
assert all(prime(p) for p in (113,7,17,607,1024031))
assert B==16*9*5 and A*A-B*B==-7**2*17*607
assert A*A-2*B*B==-1024031 and 1024031%16==15
assert all(chi(2,p)==1 for p in (7,17,607))
assert [[chi(x,p) for x in (5,113)] for p in (7,17)]==[[-1,1],[-1,-1]]
assert (15**2+1)%113==0 and [chi(x,113) for x in (16,B,1024031)]==[1,-1,1]
print("Prime factorizations and vertex obstruction verified.")

def forms(u,v):
    f=u*u+v*v
    return (f,(A+B)**2*u*u+(A-B)**2*v*v,(A*A+B*B)*f-4*A*B*u*v,
            (A*A+2*B*B)*f+2*A*B*(u*u-v*v-2*u*v))

def local_square(z,p):
    assert z>0
    while z%(p*p)==0:
        z//=p*p
    return chi(z,p)==1

exception={7:(6,1),11:(1,0),29:(638,1),41:(2059,1)}
print("p u v")
for p in range(3,1601,2):
    if not prime(p):
        continue
    if p in exception:
        u,v=exception[p]
    else:
        v=1
        u=next(x for x in range(p) if all(chi(z,p)==1 for z in forms(x,1)))
    assert all(local_square(z,p) for z in forms(u,v))
    print(p,u,v)
assert all(z%8==1 for z in forms(0,1))
print("All small primes verified.")
points=[(F(106481761,49),F(1364883212498,343)),
        (F(-1108511737803301929409,1330993601356225),
         F(3428703376598096799770223792864,48558353394654865086625))]
for j,(x,y) in enumerate(points,1):
    a=2*(A*A+j*B*B)
    b=(A*A-j*B*B)**2
    assert b and a*a!=4*b and y*y==x*(x*x+a*x+b)
    X,Y=9*x+3*a,27*y
    assert Y*Y==X**3+(81*b-27*a*a)*X+54*a**3-243*a*b
    assert X.denominator%(7 if j==1 else 5)==0
    print("Exact point and Nagell-Lutz nonintegrality verified for j =",j)
