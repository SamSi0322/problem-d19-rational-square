"""Check the Cayley parametrization, the obstruction and the branch directions."""
from itertools import permutations, product
from sympy import cancel, sqrt, symbols

a, b, s, U, V = symbols('a b s U V', nonzero=True)
p, q, z = a+1/a, b+1/b, s**2/(a*b)
def cubic(p, q, z):
    return p*p+q*q+2*z*z-p*q*z-8
quartic = 2*s**4-(1+a*a)*(1+b*b)*s*s+a*a*(1-b*b)**2+b*b*(1-a*a)**2
assert cancel(cubic(p, q, z)*a*a*b*b - quartic) == 0
P, Q, Z = sqrt(2)*(U+1/U), sqrt(2)*(V+1/V), U*V+1/(U*V)
assert cancel(cubic(P, Q, Z)) == 0
assert cancel(P**2-4-2*(U**4+1)/U**2) == 0
assert cancel(Q**2-4-2*(V**4+1)/V**2) == 0
assert cancel(Z-((U*V)**2+1)/(U*V)) == 0
print('Cayley cubic, torus parametrization and branch divisors verified.')
prime = 17
sq = {j*j % prime for j in range(prime)}
vals = {a: 2, b: 3, s: 1}
def mod(expr):
    n, d = expr.subs(vals).as_numer_denom()
    return int(n)*pow(int(d), -1, prime) % prime
assert mod(quartic) == 0 and mod(quartic.diff(s)) == 10
residues = [mod((q*z-p)**2-4), mod((p*z-q)**2-4), mod(a*b*(p*q/2-z))]
assert residues == [14,11,7] and all(t not in sq for t in residues)
print('Smooth residue point (2,3,1) mod 17: Vieta obstructions', residues)
rows = [(1, 0), (0, 1)]
stabilizer = []
for x, y in permutations(rows):
    for i,j in product([-1,1],repeat=2):
        f,g = tuple(i*k for k in x),tuple(j*k for k in y)
        if tuple(f[h]+g[h] for h in range(2)) in [(1,1),(-1,-1)]:
            stabilizer.append((f,g))
assert len(stabilizer)==4
print('Four signed matrices preserve the weighted branch directions.')
