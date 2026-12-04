"""Exact good-reduction certificates for the elliptic curves on the chosen rays."""

from math import gcd


def count_points(prime):
    """Count [r:u:v:s] in the charts s=1 and s=0."""
    h = pow(2, -1, prime)
    scale = pow(1 + h * h, -1, prime)
    a = ((1 - h * h) * scale) % prime
    b = (2 * h * scale) % prime
    assert (5 * a - 3) % prime == 0
    assert (5 * b - 4) % prime == 0
    assert (a * a + b * b) % prime == 1
    assert a and b and a != b
    # The discriminants -4b², -4a² are units. The sole root of the
    # difference is r=0, where both quadratics equal 1.
    affine_count = 0
    for r in range(prime):
        us = [u for u in range(prime) if (u*u-r*r+2*a*r-1) % prime == 0]
        vs = [v for v in range(prime) if (v*v-r*r+2*b*r-1) % prime == 0]
        affine_count += len(us) * len(vs)
    at_infinity = sum(u*u % prime == 1 and v*v % prime == 1
                      for u in range(prime) for v in range(prime))
    return affine_count, at_infinity


def main():
    counts = []
    for prime, expected in [(11, (4, 4)), (13, (16, 4))]:
        observed = count_points(prime)
        assert expected == observed
        counts.append(sum(observed))
        print(f"p={prime}, affine={observed[0]}, infinity={observed[1]}, total={sum(observed)}")
    assert gcd(*counts) == 4
    # Intersection of independent double covers, all branch inertia = 2.
    def genus(degree, branch_points):
        return 1 + (-2 * degree + branch_points * (degree // 2)) // 2
    assert genus(4, 4) == 1
    assert genus(8, 6) == 5
    print("Torsion order bound = 4. Cover genera = 1 and 5.")


if __name__ == "__main__":
    main()
