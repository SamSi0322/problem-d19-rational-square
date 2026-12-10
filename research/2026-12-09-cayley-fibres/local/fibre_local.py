"""Exact local certificates for two fibers of the four-radical cover.

No third-party packages.  Python 3.8+ is sufficient.  Fraction arithmetic
keeps the witnesses independent of finite-precision p-adic approximations.
"""
from fractions import Fraction as F
from math import isqrt

FIBRES = (F(7225, 948), F(841, 60))
CUTOFF = 419


def factor_primes(n):
    n = abs(n)
    assert n != 0
    divisors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            divisors.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        divisors.append(n)
    return divisors


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def radicands(z, t):
    k = 2 / z
    h = 1 - (1 - k*k) / t
    return (1+t+k, 1+t-k, h+k, h-k)


def valuation(n, p):
    assert n
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v, n


def square_in_Qp(x, p):
    if x == 0:
        return False  # Require an ordinary affine point with all coordinates nonzero.
    a, u = valuation(x.numerator, p)
    b, v = valuation(x.denominator, p)
    if (a-b) % 2:
        return False
    mod = 8 if p == 2 else p
    residue = u * pow(v, -1, mod) % mod
    return residue == 1 if p == 2 else pow(residue, (p-1)//2, p) == 1


def find_witness(z, p):
    # Include the infinity disk and the disks adjoining all four finite roots.
    k = 2/z
    candidates = [F(1, p**4), F(-2), F(-1), F(1), F(2)]
    candidates.extend(F(i) for i in range(1, p))
    for root in (-(1+k), -(1-k), 1-k, 1+k):
        for j in (1, 2):
            for u in (1, -1, 2, -2):
                candidates.append(root + u * p**j)
    for t in candidates:
        if t and all(square_in_Qp(x, p) for x in radicands(z, t)):
            return t
    raise ValueError((z, p, "missing witness"))


def main():
    # For p>=419, p+1-18*sqrt(p)>48.  After squaring the difference is
    # p^2-418p+2209, increasing there. Hence at least one non-branch point.
    assert (CUTOFF - 47)**2 > 324 * CUTOFF and 2*CUTOFF > 418
    for z in FIBRES:
        P, Q = z.as_integer_ratio()
        bad = set(factor_primes(2 * P * Q * (P-2*Q) * (P+2*Q)))
        assert all(is_prime(p) for p in bad)
        small = {p for p in range(2, CUTOFF) if is_prime(p)}
        print(f"z={z}  bad primes={','.join(map(str, sorted(bad)))}")
        assert all(x > 0 for x in radicands(z, F(4)))
        print("real witness t=4")
        for p in sorted(bad | small):
            t = find_witness(z, p)
            assert all(square_in_Qp(x, p) for x in radicands(z, t))
            print(f"p={p} t={t}")
        print(f"verified {len(small | bad)} finite primes explicitly; all other primes by genus-9 bound")
    print("PASS")


if __name__ == "__main__":
    main()
