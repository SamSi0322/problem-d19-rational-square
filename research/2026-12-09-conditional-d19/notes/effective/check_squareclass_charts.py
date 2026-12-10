"""Symbolic identities for the two rational equations detecting the D19 kernel."""

from sympy import I, conjugate, expand, symbols


def main():
    a, b, n = symbols("a b n", real=True)
    gaussian_square = n * (a + I * b)**2
    radius_product = n * (a**2 + b**2)
    real_part = (gaussian_square + conjugate(gaussian_square)) / 2
    plus = 2 * (radius_product + real_part)
    minus = 2 * (radius_product - real_part)
    checks = {
        "Gaussian norm": gaussian_square * conjugate(gaussian_square) - radius_product**2,
        "plus chart": plus - 4 * n * a**2,
        "minus chart": minus - 4 * n * b**2,
        "plus lift": (gaussian_square + radius_product)**2 - plus * gaussian_square,
        "minus lift": (gaussian_square - radius_product)**2 + minus * gaussian_square,
    }
    for name, residual in checks.items():
        assert expand(residual) == 0, name
        print(f"{name}: verified")


if __name__ == "__main__":
    main()
