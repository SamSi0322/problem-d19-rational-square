"""Exact algebra, small-field and parity checks used by kernel_families.md."""
from itertools import product

import sympy as sp

u = sp.symbols("u")
d = u**4 - 6*u**2 + 1
assert sp.expand((u**2 - 2*u - 1)*(u**2 + 2*u - 1) - d) == 0
x = (1 + u**2)**2
y = 4*u*(1 - u**4)
assert sp.expand(x - d - 8*u**2) == 0
assert sp.expand(x + d - 2*(1 - u**2)**2) == 0
assert sp.expand(y**2 - x*(x-d)*(x+d)) == 0
print("Quartic factorization and marked section identity verified over Q[u].")

# F_9 = F_3[i] with i^2 = -1. Use a+bi as ordered pair (a,b).
def add(a, b):
    return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3)


def neg(a):
    return ((-a[0]) % 3, (-a[1]) % 3)


def mul(a, b):
    return ((a[0]*b[0] - a[1]*b[1]) % 3, (a[0]*b[1] + a[1]*b[0]) % 3)


def sq(a):
    return mul(a, a)


def groupsize(field):
    return 1 + sum(sq(v) == add(mul(sq(w), w), neg(w)) for w in field for v in field)


f3 = [(i, 0) for i in range(3)]
f9 = list(product(range(3), repeat=2))
assert groupsize(f3) == 4 and groupsize(f9) == 16
roots = [w for w in f9 if add(sq(sq(w)), (1, 0)) == (0, 0)]
assert len(roots) == 4 and not set(f3).intersection(roots)
print(f"E1(F3)={groupsize(f3)}, E1(F9)={groupsize(f9)}; all four quartic roots are in F9 minus F3.")
traces = list(range(-3, 4))
assert [s for s in traces if 28-s*s <= 20] == [-3, 3]
assert not [s for s in traces if (28-s*s <= 20 and (4-s) % 2 == 0)]
print("No Hasse-admissible residual trace satisfies both genus-three point-count constraints.")
