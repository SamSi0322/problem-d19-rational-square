"""Certify the rational identities in the trace-slope prime-support proof."""
from sympy import cancel, symbols

a, b, s = symbols("a b s")


def quartic(a, b, s):
    return (2*s**4 - (1+a**2)*(1+b**2)*s**2
            + a**2*(1-b**2)**2 + b**2*(1-a**2)**2)


def slope_ratio(a, b):
    return (a-b)*(1+a*b)/((a+b)*(1-a*b))


base = quartic(a, b, s)
ratio = slope_ratio(a, b)
u = a*(1-b**2)/(b*(1-a**2))
assert cancel((u-1)/(u+1) - ratio) == 0
assert cancel(quartic(a, a, s) - (s**2-2*a**2)*(2*s**2-(1-a**2)**2)) == 0
checks = [
    ((a, -b, s), 1, 1/ratio),
    ((1/a, b, s/a), 1/a**4, 1/ratio),
    ((b, a, s), 1, -ratio),
    (((1-a)/(1+a), (1-b)/(1+b), 2*s/((1+a)*(1+b))),
     16/((1+a)**4*(1+b)**4), -ratio),
]
for (x, y, z), multiplier, transformed_ratio in checks:
    assert cancel(quartic(x, y, z) - multiplier*base) == 0
    assert cancel(slope_ratio(x, y) - transformed_ratio) == 0
print("Verified the diagonal factorization, slope identity, and four exact coordinate changes.")
