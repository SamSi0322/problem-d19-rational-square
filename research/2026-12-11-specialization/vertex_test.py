"""Trial-division and local witnesses for two genuine-radius Hasse failures."""
from math import isqrt, gcd

def prime(p):
    return p>1 and all(p%q for q in range(2,isqrt(p)+1))

def chi(a,p):
    z=pow(a,(p-1)//2,p)
    return -1 if z==p-1 else z

assert all(prime(p) for p in (353,359,31,47,79,97,22454591,7,17,599,13681))
assert 353**2-3360**2==-31*47*79*97
assert 353**2-2*3360**2==-22454591 and 22454591%16==15
assert 359**2-240**2==7*17*599
assert 359**2-2*240**2==13681 and 13681%16==1
assert 3360==32*3*5*7 and 240==16*3*5
assert (42*42+1)%353==0
assert [[chi(a,p) for a in (5,353)] for p in (31,47)]==[[1,-1],[-1,1]]
assert [chi(a,353) for a in (3360,43,22454591)]==[-1,1,1]
assert all(chi(2,p)==1 for p in (31,47,79,97,7,17,599))
print("Prime factorizations and residue symbols verified.")

def forms(A,B,u,v):
    f=u*u+v*v
    return (f,(A+B)**2*u*u+(A-B)**2*v*v,(A*A+B*B)*f-4*A*B*u*v,
            (A*A+2*B*B)*f+2*A*B*(u*u-v*v-2*u*v))

def local_square(z,p):
    assert z>0
    while z%(p*p)==0:
        z//=p*p
    return chi(z,p)==1

exception={(353,13):(481,1),(353,19):(1,0),(359,7):(0,1)}
for A,B in ((353,3360),(359,240)):
    assert gcd(A,B)==1 and B%48==0
    print("A B",A,B)
    print("p u v")
    for p in range(3,1601,2):
        if not prime(p):
            continue
        if (A,p) in exception:
            u,v=exception[A,p]
        else:
            v=1
            u=next(x for x in range(p) if all(chi(z,p)==1 for z in forms(A,B,x,1)))
        assert all(local_square(z,p) for z in forms(A,B,u,v))
        print(p,u,v)
print("All small odd prime witnesses verified.")
