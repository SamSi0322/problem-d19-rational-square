"""Exact finite-precision cross-checks for the 3-adic logarithm test."""
from fractions import Fraction as F
from math import comb, isqrt


def v3(n):
    assert n
    v = 0
    while not n % 3:
        n //= 3
        v += 1
    return v


def residue(q, modulus):
    return q.numerator * pow(q.denominator, -1, modulus) % modulus


def theta(t, x, precision):
    modulus = 3**precision
    denominator = F(0)
    numerator = F(0)
    for j in range(precision):
        coeff = sum(F(comb(2*k, k) * comb(2*(j-k), j-k), 4**j) / t**(2*k)
                    for k in range(j+1))
        denominator += coeff * x**(2*j) / (4*j+1)
        numerator += 3*coeff * x**(2*j) / (4*j+3)
    # For j>=precision>=4 the omitted terms have valuation >=4j-j>=precision.
    # In fact 4j+3 < 3^j for j>=4.
    return residue(x*numerator/denominator, modulus)


def main():
    precision = 7
    for t in (F(7), F(27409, 13489), F(-161), F(28, 19)):
        assert residue(t, 3) == 1
        values = [theta(t, x, precision) for x in range(0, 3**precision, 9)]
        assert sorted(values) == list(range(0, 3**precision, 9))
        for i, a in enumerate(values):
            x = 9*i
            if x:
                assert (a-x) % 3**min(precision, 4+v3(x)) == 0
            for j, b in enumerate(values[:i]):
                assert v3(a-b) == v3(9*(i-j))
        print(f"t={t}: isometric permutation of 9 Z / 3^{precision} Z.")
    t = F(127)
    c = -1105027
    assert residue(t, 3) == 1 and c % 3 == 2
    slopes = []
    for x in (F(99), F(-225)):
        y2 = t*c*x*(x*x-1)*(x*x-t*t)
        y = isqrt(y2.numerator)
        assert y*y == y2
        q = theta(t, x, 12)
        assert v3(q) == 2 and q//9 % 3 == 2
        print(f"At t=127, c={c}, P=({x},{y}), 3R(P-W0) = {q} modulo 3^12.")
        slopes.append(q)
    assert slopes[0] != slopes[1]
    print("The two near-zero divisor classes are independent.")


if __name__ == "__main__":
    main()
