"""Exact symbolic checks and an independent cyclotomic character check."""
from sympy import I, conjugate, expand, im, re, symbols, primerange, sqrt_mod

X, Y, L = symbols("X Y L", real=True)
U = [X+I*Y-L*c for c in [0, 1, I, 1+I]]
V, W, C = X-Y, X+Y-L, X**2+Y**2-L*(X+Y)
A2 = [expand(z*conjugate(z)) for z in U]


def equal(x, y):
    assert expand(x-y) == 0


equal(U[1]*U[2], U[0]*U[3]+I*L**2)
equal(re(U[0]*U[3]), V*W)
equal(im(U[0]*U[3]*conjugate(U[1]*U[2])), -L**2*V*W)
equal(U[0]*conjugate(U[3]), C+I*L*V)
equal(U[1]*conjugate(U[2]), C+I*L*W)
for sign in (-1, 1):
    equal(re((C+I*L*V)*(C+sign*I*L*W)), C**2-sign*L**2*V*W)
equal(V**2+W**2, 2*C+L**2)
equal(A2[0]*A2[1]*A2[2]*A2[3], C**2*(C+L**2)**2+L**4*V**2*W**2)
equal(A2[0]+A2[3], 2*(C+L**2))
equal(4*(1-X)*(1-Y)-2*(1-X-Y)**2, 2*(1-X**2-Y**2))
print("Verified Gaussian products, the mark polynomial and the unit-circle identity.")

count = 0
for p in primerange(3, 20000):
    if p % 8 not in (1, 7):
        continue
    chi = 1 if p % 16 in (1, 15) else -1
    for r in sqrt_mod(2, p, all_roots=True):
        for j in [1+r, -1+r]:
            assert pow(j*j+1, (p-1)//2, p) == chi % p
    count += 1
print(f"Verified all four conductor residues at each of {count} split primes below 20000.")
