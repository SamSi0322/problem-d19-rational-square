"""An explicit pure-inert anchored point and two independent elliptic points."""

from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod


def square(q):
    q = F(q)
    return q >= 0 and all(isqrt(k) ** 2 == k for k in (q.numerator, q.denominator))


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


s = F(50623, 49727)
x, y = (s*s+s)/(1+s*s), (s*s-s)/(1+s*s)
L = lcm(x.denominator, y.denominator)
X, Y = int(L*x), int(L*y)
assert gcd(gcd(X, Y), L) == 1 and L % 2 == 1
assert X*X+Y*Y == L*(X+Y)
for j, k, squareclass, numerator in [(0, 0, 1, 50623), (1, 0, 2, 448),
                                      (1, 1, 1, 49727), (0, 1, 2, 50175)]:
    assert (x-j)**2+(y-k)**2 == squareclass*F(numerator, 50177)**2
factors = [7, 23, 31, 71, 223, 49727]
n = prod(factors)
assert n == 3929552006681
assert all(p % 8 == 7 and prime(p) for p in factors)
assert s**3-s and square((s**3-s)/n)

points = [(F(4000356169369), F(1498693435292402160), 1561),
          (F(-2693278997820319128470348648590775, 1328916070439267663376),
           F(232182413409951416622321016968816623053396315617605,
             48444706600315858354744570434624), -71)]
for xx, yy, cls in points:
    assert yy**2 == xx**3-n**2*xx and square(xx/cls)
assert 1561 == 7*223
for cls in [1561, -71, -71*1561]:
    assert not any(square(F(cls,t)) for t in [1,-1,n,-n])
print(f"Primitive plane point ({X},{Y})/{L}; denominator odd.")
print(f"Anchored squared-distance classes 1,2,1,2; pure inert kernel {n}.")
print("Two on-curve points have independent x-squareclasses modulo all torsion.")
