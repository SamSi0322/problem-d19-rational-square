"""Verify exact norm-quotient defect identities in primitive integer coordinates."""

from collections import Counter
from itertools import product
from math import gcd, isqrt, lcm

from sympy import factorint


def squarefree_part(n):
    assert n > 0
    radical = 1
    for p, exponent in factorint(n).items():
        if exponent % 2:
            radical *= int(p)
    return radical


def gaussian_product(values):
    u, v = 1, 0
    for a, b in values:
        u, v = u * a - v * b, u * b + v * a
    return u, v


def check_point(x, y, side):
    if side <= 0 or gcd(gcd(x, y), side) != 1:
        return
    values = [(x, y), (x - side, y), (x - side, y - side), (x, y - side)]
    sa, sb, sc, sd = [a*a + b*b for a, b in values]
    if not min(sa, sb, sc, sd) or isqrt(sc)**2 != sc:
        return
    product_three = sa * sb * sd
    if isqrt(product_three)**2 != product_three:
        return

    real, imaginary = gaussian_product(values)
    r = isqrt(sc) * isqrt(product_three)
    assert real**2 + imaginary**2 == r*r
    plus = r + real != 0
    n = squarefree_part(2 * (r + real if plus else r - real))
    n_odd = n // gcd(n, 2)
    t = x*x + y*y - side*(x+y)
    n_defect = (1 + (side % 2)) * n_odd // gcd(n_odd, abs(t))
    sf_a, sf_b, sf_d = (squarefree_part(s) for s in (sa, sb, sd))
    assert lcm(sf_a, sf_b, sf_d) == n_defect
    assert sf_a * sf_b * sf_d == n_defect**2
    d_ab, d_ad, d_bd = gcd(sf_a, sf_b), gcd(sf_a, sf_d), gcd(sf_b, sf_d)
    assert (d_ab*d_ad, d_ab*d_bd, d_ad*d_bd) == (sf_a, sf_b, sf_d)
    assert d_ab * d_ad * d_bd == n_defect
    if side % 2 == 0:
        assert gcd(n, side) == 1 and n % 2 == 1
    for p in factorint(n_odd):
        if p % 4 == 3:
            assert t % p == 0
    return (n, t, n_defect, d_ab, d_ad, d_bd, plus)


def main():
    examples = [
        ((57, 176, 200), (561, -12375, 17, 1, 1, 17)),
        ((-8, -31, 25), (41, 2000, 82, 41, 1, 2)),
    ]
    for coordinates, expected in examples:
        result = check_point(*coordinates)
        assert result[:6] == expected
        print(f"{coordinates}: n,T,total,d_AB,d_AD,d_BD={result[:6]}")
    stats = Counter()
    candidates = list(product(range(-8, 9), range(-8, 9), range(1, 13)))
    candidates.append((4, -3, 25))
    for coordinates in candidates:
        result = check_point(*coordinates)
        if result is None:
            continue
        n, t, _, _, _, _, plus = result
        stats['applicable'] += 1
        stats['plus_chart' if plus else 'minus_chart'] += 1
        stats['T_zero'] += int(t == 0)
        stats['n_one'] += int(n == 1)
    assert all(stats[k] > 0 for k in ('plus_chart', 'minus_chart', 'T_zero'))
    print(f"Exact test counts: {dict(sorted(stats.items()))}")


if __name__ == "__main__":
    main()
