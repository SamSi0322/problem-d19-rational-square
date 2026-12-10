"""A nondegenerate interior point on the kernel norm model with two irrational distances."""

from sympy import I, Rational, conjugate, expand_complex, factorint, re, simplify, sqrt


def main():
    z = (57 + 176 * I) / 200
    centers = (0, 1, 1 + I, I)
    distances = (Rational(37, 40), 11 * sqrt(17) / 40, Rational(29, 40), 3 * sqrt(17) / 40)
    for c, r in zip(centers, distances):
        assert simplify((z - c) * conjugate(z - c) - r**2) == 0
    x, y = z.as_real_imag()
    assert 0 < x < 1 and 0 < y < 1 and x != y and x+y != 1
    assert 2*x != 1 and 2*y != 1 and x*x+y*y != x+y
    t = simplify(I * z / (z - 1 - I))
    f = expand_complex(t**3 - t)
    a, b, c, d = distances
    r = simplify(2 * a * b * d / c**3)
    delta = simplify(2 * (r + re(f)))
    n = 1
    for p, exponent in factorint(delta.p * delta.q).items():
        if exponent % 2:
            n *= p
    assert n == 561
    w = simplify((f+r) / sqrt(delta/n))
    assert simplify(f - w*w/n) == 0
    assert simplify((t-I)*(conjugate(t)+I) - 2/c**2) == 0
    print(f"point=({x}, {y})")
    print(f"distances={distances}")
    print(f"t={t}, R={r}")
    print(f"plus_chart={delta}, squareclass={n}")
    print("Two irrational distances and the fixed-surface quadratic lift verified.")


if __name__ == "__main__":
    main()
