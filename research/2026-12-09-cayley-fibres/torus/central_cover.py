"""Elementary exact local descent on w, and genus-17 local-solubility checks."""
from fractions import Fraction as F
from math import isqrt


def primes(bound):
    return [n for n in range(2, bound + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def prime_divisors(n):
    n = abs(n)
    result = set()
    for p in primes(isqrt(n)):
        if n % p == 0:
            result.add(p)
            while n % p == 0:
                n //= p
    if n > 1:
        result.add(n)
    return result


def support(z):
    a, b = z.as_integer_ratio()
    return set.union(*(prime_divisors(c) for c in (2, a, b, a-2*b, a+2*b)))


def squareclass(x, p):
    """Return valuation parity and odd part mod 8 or quadratic residue sign."""
    a, b = x.as_integer_ratio()
    if not a:
        raise ValueError("zero has no squareclass")
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    while b % p == 0:
        v -= 1
        b //= p
    mod = 8 if p == 2 else p
    unit = a * pow(b, -1, mod) % mod
    return (v % 2, unit if p == 2 else pow(unit, (p-1)//2, p))


def valuation(x, p):
    a, b = x.as_integer_ratio()
    assert a
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def radicands(z, w):
    a, b = z-2, z+2
    return ((w+a)/z, (w+b)/z, b*(w-a)/(z*w), a*(w-b)/(z*w))


def exact_local_classes(z, p):
    a, b = z-2, z+2
    centres = [F(0), a, b, -a, -b]
    distances = [valuation(c-e, p) for j, c in enumerate(centres)
                 for e in centres[j+1:]]
    precision = 3 if p == 2 else 1
    residues = range(1, 8, 2) if p == 2 else range(1, p)
    result = set()
    for j in range(min(distances)-precision-2, max(distances)+precision+3):
        step = F(p)**j
        for c in centres:
            for u in residues:
                w = c + step*u
                if w not in centres and all(squareclass(v,p) == (0,1)
                                            for v in radicands(z,w)):
                    result.add(squareclass(w,p))
    return result


def squareclass_sieve(z, bound, expected):
    opts = [1, -1]
    for p in sorted(support(z)):
        opts += [p*c for c in opts]
    for p in primes(bound):
        allowed = exact_local_classes(z, p)
        previous = len(opts)
        opts = [d for d in opts if squareclass(d,p) in allowed]
        if previous != len(opts):
            print(f"z={z} p={p} local={sorted(allowed)} remaining={len(opts)}")
        if not opts:
            break
    assert set(opts) == expected
    print(f"z={z} final={sorted(opts)}")


def test_good_prime(z, d, p):
    """Construct a smooth F_p point on the lifted curve, possibly at a branch."""
    zz = z.numerator * pow(z.denominator, -1, p) % p
    a, b = zz-2, zz+2
    squares = {i*i % p for i in range(p)}
    assert 0 not in {zz%p, a%p, b%p, d%p} and p != 2
    if {a*zz % p, b*zz % p} <= squares:
        # At infinity or at zero the two polar factors share the same inertia.
        if d*zz % p in squares or -a*b*d*zz % p in squares:
            return True
    return any(all(v % p in squares for v in
                   ((w+a)*zz, (w+b)*zz, b*(w-a)*zz*w, a*(w-b)*zz*w, w*d))
               for w in range(1, p))


def everywhere_lift():
    z = F(20449,3480)
    d = 23845830
    w_bad = {2:F(3,524288),3:F(2,243),5:F(1,3125),7:F(51769,3480),
             11:F(407591,3480),13:F(601609,3480),29:F(1,20511149),
             41:F(170089,3480),47:F(845209,3480),27409:F(2614361390471,3480)}
    assert set(w_bad) == support(z) and set(prime_divisors(d)) <= set(w_bad)
    for p, w in w_bad.items():
        assert all(squareclass(v,p) == (0,1) for v in (*radicands(z,w),w/d))
    good = [p for p in primes(1156) if p not in w_bad]
    assert all(test_good_prime(z,d,p) for p in good)
    real_w = F(1000)
    assert all(v>0 for v in (*radicands(z,real_w),real_w/d))
    print(f"z={z} lift={d} real and {len(w_bad)} bad and {len(good)} good primes checked; remaining good primes >1156 by genus 17 Hasse-Weil")


if __name__ == "__main__":
    squareclass_sieve(F(7225,948),17,set())
    squareclass_sieve(F(37173409,12105960),37,set())
    squareclass_sieve(F(62173225,8498076),89,set())
    squareclass_sieve(F(20449,3480),23,{-11735430,23845830})
    everywhere_lift()
