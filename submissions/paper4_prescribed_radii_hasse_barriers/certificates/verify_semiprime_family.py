"""Finite tables for the two-prime obstruction; run with Python and SymPy."""

from itertools import product
from math import prod
from check_norm_coset import N, P, add
from verify_kernel_161 import cm, local_pair, negative, residue, span


def selmer_table():
    """7,23 stand for symbolic l,p with the signatures specified in the proof."""
    generators = [(-1, -N), (N, 2)]
    candidate_factors = [-1, 2, 7, 23]
    images = {v: span(local_pair(t, v) for t in generators) for v in [-1, 7, 23]}
    images[2] = span(local_pair(t, 2) for t in generators + [(41*N, 40*N)])
    assert [len(images[v]) for v in [-1, 2, 7, 23]] == [2, 8, 4, 4]
    ds = [prod(f for f, e in zip(candidate_factors, bits) if e)
          for bits in product(range(2), repeat=4)]
    survivors = [(x, y) for x, y in product(ds, repeat=2)
                 if all(local_pair((x, y), v) in image for v, image in images.items())]
    assert len(survivors) == 16
    local_torsion = {}
    for v in [2, 11]:
        A, B = [local_pair(t, v) for t in generators]
        local_torsion[v] = {
            tuple(c*a ^ d*b for a, b in zip(A, B)): d
            for c, d in product(range(2), repeat=2)}
        assert len(local_torsion[v]) == 4
    for pair in survivors:
        assert local_torsion[2][local_pair(pair, 2)] == local_torsion[11][local_pair(pair, 11)]
    print("16/256 abstract Kummer pairs survive. All have equal T_n bit at 2 and 11.")


def residue_table():
    prime = 11
    assert sum((y*y - x*(x*x-N*N)) % prime == 0
               for x, y in product(range(prime), repeat=2)) + 1 == 12
    # Coordinates reduced at 11 from the reference E_161.
    twice_p = add(P, P)
    assert all(int(c.x.denominator) % prime != 0 for c in twice_p)
    small = [None, twice_p, negative(twice_p)]
    shifts = [add(A, cm(B)) for A, B in product(small, repeat=2)]

    # Finite-field arithmetic, with pairs denoting a+bi (i²=-1).
    def pair(x, y=0):
        return x % prime, y % prime

    def subtract(a, b):
        return pair(a[0]-b[0], a[1]-b[1])

    def multiply(a, b):
        return pair(a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

    def divide(a, b):
        scale = pow(b[0]**2+b[1]**2, -1, prime)
        return multiply(a, pair(b[0]*scale, -b[1]*scale))

    def elliptic_add(A, B):
        if A is None:
            return B
        if B is None:
            return A
        x, y = A
        X, Y = B
        if x == X and y == pair(-Y[0], -Y[1]):
            return None
        if A == B:
            slope = divide(subtract(multiply(pair(3), multiply(x, x)), pair(N*N)),
                           multiply(pair(2), y))
        else:
            slope = divide(subtract(Y, y), subtract(X, x))
        z = subtract(subtract(multiply(slope, slope), x), X)
        return z, subtract(multiply(slope, subtract(x, z)), y)

    def reduce_point(V):
        if V is None:
            return None
        return tuple(pair(residue(c.x, prime), residue(c.y, prime)) for c in V)

    shifts = {reduce_point(s) for s in shifts}
    assert len(shifts) == 9
    T0 = (pair(0), pair(0))
    triples = 0
    tested = 0
    for u, v, rho in product(range(prime), repeat=3):
        if (v*v-u*u-N) % prime or (rho*rho-u*u-v*v) % prime:
            continue
        triples += 1
        k = (u+v)**2
        W0 = pair(0, k), pair(-rho*k, rho*k)
        for T in [None, T0]:
            for shift in shifts:
                W = elliptic_add(elliptic_add(W0, T), shift)
                assert W is not None
                a, b = W[0]
                half_norm = (a*a + (b-N)**2)*pow(2, -1, prime) % prime
                assert pow(half_norm, 5, prime) == 10
                tested += 1
    assert (triples, tested) == (12, 216)
    print("12 local base triples, 2 torsion translates and 9 doubles: all 216 fail at 11.")


if __name__ == "__main__":
    selmer_table()
    residue_table()
