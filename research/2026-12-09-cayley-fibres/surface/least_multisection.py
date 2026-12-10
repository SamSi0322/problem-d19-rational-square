"""Exact Mobius comparisons over Q(t)[x] used for the minimum degree."""
from itertools import product

import sympy as sp

x, t = sp.symbols("x t")
field = sp.QQ.frac_field(t)


def translations(scale, roots):
    result = []
    for root in roots:
        left, right = [a for a in roots if a != root]
        # Write x = scale * X for the original abscissa X.
        image = scale*root + scale**2*(root-left)*(root-right)/(x-scale*root)
        result.append(sp.cancel(image))
    return result


tables = [
    translations(1, (0, -1, t)), translations(t, (0, -1, 1/t)),
    translations(1, (0, -1, 1)), translations(t, (0, -1, 1)),
]
survivors = []
for choice in product(*tables):
    differences = [
        sp.Poly(sp.together(a-choice[0]).as_numer_denom()[0], x, domain=field)
        for a in choice[1:]
    ]
    common = sp.gcd(sp.gcd(*differences[:2]), differences[2])
    assert not common.is_zero
    if common.degree() >= 2:
        poly = sp.expand(common.monic().as_expr())
        survivors.append(poly)
        assert sp.cancel(choice[0]+t/x) == 0
        print("quadratic coincidence:", poly)
expected = [x**2-(1+t)*x-t, x**2+(1+t)*x-t]
assert sorted(map(str, survivors)) == sorted(str(sp.expand(f)) for f in expected)
assert sp.discriminant(expected[0], x) == sp.expand((1+t)**2+4*t)
assert sp.discriminant(expected[1], x) == sp.expand((1+t)**2+4*t)
for trace, norm_numerator in ((1+t, 2), (-1-t, -2*t)):
    assert sp.expand(1+trace-t-norm_numerator) == 0
print("All 81 triples of nonidentity comparisons checked for four quotient maps.")
print("The two norm numerators for x+1 are 2 and -2*t.")
assert 1 + sum(1 for X in range(5) for Y in range(5)
               if (Y**2-X*(X+3)*(X+12)) % 5 == 0) == 4
print("The good J specialization y^2=x(x+3)(x+12) has 4 points modulo 5.")
