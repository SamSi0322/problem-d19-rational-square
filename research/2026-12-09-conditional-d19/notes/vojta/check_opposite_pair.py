"""Exact identities for the opposite-corner quotient pencil and its six branches."""

from itertools import combinations
from sympy import I, cancel, conjugate, discriminant, factor, resultant, symbols

a, b, s = symbols("a b s", real=True)
c = a**2 + b**2
k = a + I * b
z = (1 + I) * k * s / (k * s - 1)
base = 1 - 2 * a * s + c * s**2
plus = 1 + 2 * b * s + c * s**2
minus = 1 - 2 * b * s + c * s**2
for j, expected in ((0, 2*c*s**2), (1, minus), (1+I, 2), (I, plus)):
    assert cancel((z - j) * conjugate(z - j) * base - expected) == 0
polynomials = [base, plus, minus]
for poly, disc in zip(polynomials, [-4*b**2, -4*a**2, -4*a**2]):
    assert factor(discriminant(poly, s) - disc) == 0
for (f, g), diff in zip(combinations(polynomials, 2), [2*(a+b), 2*(a-b), -4*b]):
    assert factor(resultant(f, g, s) - c * diff**2) == 0
print("Verified 4 distance identities, 3 discriminants, 3 pairwise resultants.")

z = k * s / (k * s - 1)
J = 1 + 2*(b-a)*s + 2*c*s**2
K = 2 + 2*(b-a)*s + c*s**2
for j, expected in ((0, c*s**2), (1, 1), (1+I, K), (I, J)):
    assert cancel((z - j) * conjugate(z - j) * base - expected) == 0
for poly in [J, K]:
    assert factor(discriminant(poly, s) + 4*(a+b)**2) == 0
print("Verified 4 adjacent-pencil distance identities and both remaining discriminants.")
