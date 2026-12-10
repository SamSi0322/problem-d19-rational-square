"""Exact checks for the conditional uniform-in-direction height specialization."""

import math
import sys

from sympy import Poly, Symbol, ZZ, gcd

t = Symbol("t")


def check_direction(a, b, d):
    assert d > 0 and a * a + b * b == d * d
    assert a * b and math.gcd(math.gcd(a, b), d) == 1
    factors = [
        Poly(d * t**2 - 2 * a * t + d, t, domain=ZZ),
        Poly(d * t**2 - 2 * b * t + d, t, domain=ZZ),
        Poly(d * t**2 - 2 * (a + b) * t + 2 * d, t, domain=ZZ),
    ]
    f = d * factors[0] * factors[1] * factors[2]
    assert f.degree() == 6 and gcd(f, f.diff()).degree() == 0
    assert max(abs(c) for c in f.all_coeffs()) <= 96 * d**4
    x, y = a * t / d, b * t / d
    product = ((x - 1)**2 + y**2) * (x**2 + (y - 1)**2)
    product *= (x - 1)**2 + (y - 1)**2
    assert Poly(f.as_expr() - d**4 * product, t).is_zero
    print(f"A={a} B={b} D={d} degree=6 squarefree=yes coefficient_bound=yes identity=yes")


if __name__ == "__main__":
    if len(sys.argv) == 4:
        check_direction(*(int(arg) for arg in sys.argv[1:]))
    elif len(sys.argv) == 1:
        for direction in [(3, 4, 5), (-4, 3, 5), (20, 21, 29), (-60, -11, 61)]:
            check_direction(*direction)
    else:
        sys.exit("usage: python3 check_direction_height.py [A B D]")
