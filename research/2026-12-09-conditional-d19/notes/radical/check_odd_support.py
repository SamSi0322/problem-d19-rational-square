"""Local checks on the exact conductor identity. All operations are integral."""
from collections import Counter
from math import gcd

corners = [(0, 0), (1, 0), (1, 1), (0, 1)]
images = [(-1, 0), (0, -1), (1, 0), (0, 1)]
primes = {2: [(1, 1)], 3: [(3, 0)], 5: [(2, 1), (2, -1)],
          7: [(7, 0)], 13: [(3, 2), (3, -2)], 17: [(4, 1), (4, -1)],
          29: [(5, 2), (5, -2)], 37: [(6, 1), (6, -1)]}


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def norm(z):
    return z[0]**2+z[1]**2


def div_components(a, b):
    return (*mul(a, (b[0], -b[1])), norm(b))


def quotient(a, b):
    x, y, n = div_components(a, b)
    assert x % n == 0 and y % n == 0
    return x//n, y//n


def ggcd(a, b):
    while b != (0, 0):
        x, y, n = div_components(a, b)
        q = ((2*x+n)//(2*n), (2*y+n)//(2*n))
        a, b = b, sub(a, mul(q, b))
    return a


def gv(a, pi):
    assert a != (0, 0)
    v = 0
    x, y, n = div_components(a, pi)
    while x % n == 0 and y % n == 0:
        a = x//n, y//n
        v += 1
        x, y, n = div_components(a, pi)
    return v


def valuation(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def local_square(n, p):
    v = valuation(n, p)
    unit = n//p**v
    return v % 2 == 0 and (unit % 8 == 1 if p == 2 else pow(unit, (p-1)//2, p) == 1)


def check(X, Y, L, counts, events):
    if X % 2 != 1 or Y % 2 != 0 or L % 2 or gcd(gcd(X, Y), L) != 1:
        return
    U = [(X-L*i, Y-L*j) for i,j in corners]
    if (0, 0) in U:
        return
    raw = (X+Y-L, Y-X)
    g = ggcd(raw, (L, 0))
    A, B = quotient(raw, g), quotient((L, 0), g)
    assert norm(ggcd(A, B)) == 1
    numer = [sub(A, mul(e, B)) for e in images]
    for j, z in enumerate(numer):
        assert mul(g, z) == mul((1, -1), U[j])
        for w in numer[:j]:
            assert norm(ggcd(z, w)) == 1
    for p, generators in primes.items():
        if not all(local_square(norm(w), p) for w in U):
            continue
        counts[p] += 1
        content = [valuation(gcd(*w), p) for w in U]
        for pi in generators:
            vb = gv(B, pi)
            assert vb % 2 == (1 if p == 2 else valuation(L, p) % 2)
            assert [gv(z,pi) % 2 for z in numer] == [k % 2 for k in content]
            if p != 2 and gv(g,pi)>0 and L % p == 0:
                events.add((valuation(L,p)%2, vb>0))
    assert norm(g) <= 2*L


def main():
    counts, events = Counter(), set()
    for L in range(2, 24, 2):
        for X in range(-15, 16, 2):
            for Y in range(-14, 15, 2):
                check(X,Y,L,counts,events)
    for p in (5,13,17,29,37):
        pi=primes[p][0]
        for power in (2,4):
            z=(1,0)
            for _ in range(power):
                z=mul(z,pi)
            for e in (2,3,4,5):
                for j in range(1,20,2):
                    for k in range(0,9,2):
                        check(*mul(z,(j,k)),8*p**e,counts,events)
    assert set(counts)==set(primes)
    assert (0,False) in events and (1,True) in events and (0,True) in events
    print("Local all-four-square samples per rational prime:", dict(sorted(counts.items())))
    print("Split cancellation cases (denominator exponent parity, remaining pole):", sorted(events))
    print("All exact parity, coprimality and denominator-norm checks passed.")


if __name__ == "__main__":
    main()
