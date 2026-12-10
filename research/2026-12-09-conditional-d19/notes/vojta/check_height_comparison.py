"""Check primitive Gaussian height and corner-content comparison with integers."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def coprime(a, b):
    while b != (0, 0):
        x, y = a
        u, v = b
        d = u * u + v * v
        m = (2 * (x * u + y * v) + d) // (2 * d)
        n = (2 * (y * u - x * v) + d) // (2 * d)
        a, b = b, (x - m * u + n * v, y - m * v - n * u)
    return sum(t * t for t in a) == 1


def square_ratio(n, d):
    q = Fraction(n, d)
    return all(isqrt(k) ** 2 == k for k in (q.numerator, q.denominator))


total = two_distances = 0
for x, y, u, v in product(range(-7, 8), repeat=4):
    g = gcd(u, v)
    if not g or not coprime((x, y), (u, v)):
        continue
    total += 1
    s, t = u // g, v // g
    N = s * s + t * t
    X, Y, L = x * s + y * t, y * s - x * t, g * N
    assert gcd(gcd(X, Y), L) == 1
    lhs = N * max(x * x + y * y, u * u + v * v)
    rhs = max(abs(X), abs(Y), L) ** 2
    assert rhs <= lhs <= 2 * rhs
    for j, k in product(range(2), repeat=2):
        assert gcd(X - j * L, Y - k * L) == gcd(x - j * u + k * v, y - j * v - k * u)
    if all(square_ratio((x - j * u) ** 2 + (y - j * v) ** 2, u * u + v * v) for j in range(2)):
        two_distances += 1
        assert isqrt(N) ** 2 == N
print(f"Primitive Gaussian ratios checked: {total}")
print(f"Ratios with both adjacent distances rational checked: {two_distances}")
