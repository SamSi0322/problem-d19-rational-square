"""Exact local certificates for the specified genus-nine fixed-radius fibers."""
import sys
from itertools import combinations, permutations
from math import isqrt

A, B = tuple(map(int, sys.argv[1:])) if len(sys.argv)==3 else (257,360)
forms = [
    (1, 0, 1),
    ((A+B)**2, 0, (A-B)**2),
    (A*A+B*B, -4*A*B, A*A+B*B),
    (A*A+2*B*B+2*A*B, -4*A*B, A*A+2*B*B-2*A*B),
]


def determinant(matrix):
    total = 0
    for perm in permutations(range(len(matrix))):
        inversions = sum(i > j for i, j in combinations(perm, 2))
        term = (-1)**inversions
        for i, j in enumerate(perm):
            term *= matrix[i][j]
        total += term
    return total


def resultant(f, g):
    a, b, c = f
    d, e, h = g
    return determinant(((a,b,c,0), (0,a,b,c), (d,e,h,0), (0,d,e,h)))


def prime_factors(n):
    n = abs(n)
    assert n > 0
    result = set()
    d = 2
    while d*d <= n:
        if n % d == 0:
            result.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.add(n)
    return result


def square_in_qp(n, p):
    if n == 0:
        return False  # Certificates must give nonzero distances.
    valuation = 0
    while n % p == 0:
        n //= p
        valuation += 1
    if valuation % 2:
        return False
    return n % 8 == 1 if p == 2 else pow(n % p, (p-1)//2, p) == 1


def test_parameter(t, s, p):
    values = [a*t*t+b*t*s+c*s*s for a,b,c in forms]
    return all(square_in_qp(values[0]*n, p) for n in values[1:])


def witness(p):
    choices = [(1,0)] + [(t,1) for t in range(501)]
    return next((ts for ts in choices if test_parameter(*ts,p)), None)


if __name__ == "__main__":
    discriminants = [b*b-4*a*c for a,b,c in forms]
    resultants = [resultant(f,g) for f,g in combinations(forms,2)]
    bad = set().union(*(prime_factors(v) for v in [2*A*B,*discriminants,*resultants]))
    expected = {(71,120): {2,3,5,7,23,71,191,1033,13249,17569,294950881},
                (257,360): {2,3,5,7,29,41,103,257,617,673,718444469,21158630401}}
    if (A,B) in expected:
        assert bad == expected[A,B]
    print(f"Radius {A}/{B}")
    small = {p for p in range(2,501) if all(p % d for d in range(2,isqrt(p)+1))}
    print("Quadratic forms (leading, middle, constant):", forms)
    print("Discriminants:", discriminants)
    print("Pairwise resultants:", resultants)
    print("Possible bad primes:", sorted(bad))
    print("Exact local witnesses (p, homogeneous t:s):")
    for p in sorted(small | bad):
        pair = witness(p)
        assert pair is not None, p
        print(f"{p} {pair[0]}:{pair[1]}")
    assert 8*(-2)+8*4 == 2*9-2
    assert 500+1-18*23 > 40  # sqrt(500)<23; Weil lower bound increases thereafter.
    print(f"Passed for all {len(small | bad)} exceptional-or-small primes.")
