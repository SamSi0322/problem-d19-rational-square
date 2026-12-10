"""Exact polynomial identities for the moving reflection Jacobian."""
from sympy import I, symbols, simplify, factor

r, lam = symbols("r lam")
D = lambda z: z*z - 6*z + 1
L = r*(1-r)/(r+1)
def same(a, b):
    assert factor(a-b)==0, factor(a-b)
def twice(x,l):
    return (x*x-l)**2/(4*x*(x-1)*(x-l))
same(D(L),((r*r+2*r-1)/(r+1))**2)
same(L,-(r**3-r)/(r+1)**2)
same(twice(r,L),-D(L)/(8*L))
same(twice(2*r/(r+1)**2,L),-D(L)/8)
same((r-1)*(-(r+1)/r),-(r**3-r)/r**2)
xx=-D(lam)/8
same(D(lam)*xx*(xx-1)*(xx-lam),-D(lam)**2*(lam-3)**2*(lam+1)**2/512)
same((lam-1)*(lam+1),lam**2-1)
print("Biquadratic base, scaling twist and both doubled abscissae verified.")
print("D-twist section has nonzero generic ordinate and doubles to the identity at lambda=3.")

# Clearing the universal twist and its reciprocal over the parameter line.
m, n, z = symbols("m n z")
same(-D(lam)*xx*(xx-1)*(xx-lam), D(lam)**2*(lam-3)**2*(lam+1)**2/512)
same(-lam*D(lam)*(lam*z)*(lam*z-1)*(lam*z-lam),
     lam**6*(-D(1/lam))*z*(z-1)*(z-1/lam))
qx = n*m
same(qx*(qx+n)*(qx+n*m*m), n**3*m*m*(1+m)**2)
same(qx*qx - n*n*m*m, 0)
print("Universal reciprocal twist and rational-origin coboundary verified.")
