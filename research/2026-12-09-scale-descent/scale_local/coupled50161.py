"""Exact enumeration of ordered global classes and their forced Gaussian labels."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "split"))
from marked_split import classify

n, a, b = 50161, 29767, 23863
m = isqrt(a*b // n)
s = isqrt((a*a+b*b) // 2)
assert a*b == n*m*m and a*a+b*b == 2*s*s
k, v, rho = Fraction(a,m), Fraction(a+b,2*m), Fraction(s,m)
assert 2*k*(v+rho) == 103*Fraction(328,7)**2
# Low bits are the generators G1,G2; the high bits are T0,Tn.
descent = [(1,2), (103,206), (-1,-n), (n,2)]

def qbit(z, p):
    assert z % p
    return int(pow(z % p, (p-1)//2, p) != 1)

def parity(q, mask):
    return (q & mask).bit_count() % 2

def code(q, p):
    result = 0
    for j,(x,y) in enumerate(descent):
        if q >> j & 1:
            result ^= 2*qbit(x,p) + qbit(y,p)
    return result

pairs = list(product(range(16), repeat=2))
# e=0 imposes parity on G1,G2 and Tn. Only G2 has minimal formal depth.
pairs = [(r,t) for r,t in pairs if not parity(r^t, 11) and (r|t)&2]
assert len(pairs) == 96
print("p=2:", len(pairs), "pairs")
for p in (3,7,11):
    def ok(r,t):
        value = code(r^t,p)
        if qbit(n,p):
            return value%2 == int(p != 7)
        return value in (0,3)
    pairs = [(r,t) for r,t in pairs if ok(r,t)]
    print("p=" + str(p) + ":", len(pairs), "pairs")
for p in (5,13,17,37,41):
    i = next(j for j in range(p) if j*j%p == p-1)
    if m%p:
        kp, rhop = a*pow(m,-1,p)%p, s*pow(m,-1,p)%p
        U = (i*kp*kp%p, (i-1)*rhop*kp*kp%p)
    else:
        U = (0,0) if a%p == 0 else None
    bad = classify(p,n%p)[2][U]
    pairs = [(r,t) for r,t in pairs if (code(r,p),code(t,p)) not in bad]
    print("p=" + str(p) + ":", len(pairs), "pairs")

def support(q, coordinate):
    mask = 0
    for j,row in enumerate(descent):
        if q >> j & 1:
            mask ^= int(row[coordinate]%103 == 0) + 2*int(row[coordinate]%487 == 0)
    return mask

hist = Counter()
for r,t in pairs:
    # The support mask of 2k(v+rho) is 1, corresponding to 103.
    y = 3 ^ 1 ^ support(r^t,1) ^ support(t,0)
    x = y ^ support(r^t,0)
    hist[x,y] += 1
assert hist == {(0,0):8,(0,3):8,(3,0):8,(3,3):8}
for (x,y), count in sorted(hist.items()):
    print(f"prime-label coordinates x={x}, y={y}: {count} pairs")
print("In each surviving class both prime factors occupy one corner.")
