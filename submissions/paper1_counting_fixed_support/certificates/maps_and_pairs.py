"""Exact normalization checks for the two genus-one maps and the density witness."""
from fractions import Fraction as F
from math import isqrt
from sympy import symbols, fraction, together, rem, Poly

u, v = symbols("u v")


def verify_curve_identity(expr, defining_equation):
    numerator = fraction(together(expr))[0]
    assert rem(Poly(numerator, v), Poly(defining_equation, v)).is_zero


X = (v + 2)/u**2
Y = 2*(v + 2)/u**3
verify_curve_identity(Y**2-X**3+X, v**2-u**4-4)
verify_curve_identity(2*X/Y-u, v**2-u**4-4)
verify_curve_identity(4*X**3/Y**2-2-v, v**2-u**4-4)

X = (v+u**2+1)/2
Y = u*(X+1)
verify_curve_identity(Y**2-(X+1)*(X+2)*(X-3), v**2-u**4-6*u**2-25)
for w, target in [(5, 3), (-5, -2)]:
    assert X.subs({u: 0, v: w}) == target and Y.subs({u: 0, v: w}) == 0
print("Corrected midline and edge maps verified as function-field identities.")

a, b = F(3, 4), F(5, 4)
x = (1+a*a-b*b)/2
assert x == 0 and a*a-x*x == F(9, 16)
for y, pair in [(a, (1,17)), (-a,(49,65))]:
    assert (16*(x*x+(y-1)**2),16*((x-1)**2+(y-1)**2)) == pair
assert all(isqrt(m)**2 != m for m in [17,65,17*65])
print("Independent squareclasses 17 and 65 certify the sharp quarter-density witness.")
