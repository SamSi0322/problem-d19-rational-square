"""Exact projective incidence, cover inertia and character arithmetic."""
from collections import Counter
from functools import reduce
from itertools import combinations
from math import gcd
from operator import xor

lines = [
    ((0, 0, 1), 15), ((0, 1, 0), 12), ((1, 0, 1), 4),
    ((-1, 0, 1), 8), ((1, 1, 1), 1), ((-1, 1, 1), 2),
    ((1, 1, -1), 4), ((-1, 1, -1), 8),
]


def meet(a, b):
    c = tuple(a[(i+1) % 3]*b[(i+2) % 3] - a[(i+2) % 3]*b[(i+1) % 3]
              for i in range(3))
    d = gcd(*c)
    if next(v for v in c if v) < 0:
        d = -d
    return tuple(v//d for v in c)


points = {meet(a[0], b[0]) for a, b in combinations(lines, 2)}
through = {p: [i for i, (l, _) in enumerate(lines)
               if sum(x*y for x, y in zip(p, l)) == 0] for p in points}
counts = Counter(map(len, through.values()))
assert counts == {2: 7, 3: 3, 4: 2}
nodes = []
for p, incident in sorted(through.items()):
    inertia = [lines[i][1] for i in incident]
    if len(inertia) == 2:
        nodes.append(inertia)
    else:
        new = reduce(xor, inertia)
        assert new
        nodes.extend((new, i) for i in inertia)
        print("blowup", p, "multiplicity", len(inertia), "exceptional inertia", new)
assert len(nodes) == 24
equal = sum(a == b for a, b in nodes)
assert equal == 4
char_degrees = []
for c in range(1, 16):
    active = {i for i, (_, label) in enumerate(lines)
              if (label & c).bit_count() % 2}
    assert all(len(active.intersection(v)) <= 3 for v in through.values())
    char_degrees.append(len(active))
assert Counter(char_degrees) == {2: 3, 4: 7, 6: 5}
print("character branch degrees", char_degrees)
print("SNC crossings:", equal, "equal and", len(nodes)-equal, "distinct")
# Topological Euler characteristic after resolution of the A1 points.
base_euler = 3 + 5
components = 8 + 5
open_euler = base_euler - (2*components - len(nodes))
branch_open_euler = 2*components - 2*len(nodes)
resolution_euler = (16*open_euler + 8*branch_open_euler
                    + 4*(len(nodes)-equal) + 8*2*equal)
chi = 1 + char_degrees.count(6)
assert (chi, resolution_euler, 12*chi-resolution_euler) == (6, 64, 8)
print("chi(O), c2, K^2 =", chi, resolution_euler, 12*chi-resolution_euler)

# A new quadratic radical on the plane supported on these eight lines
# gives an even-cardinality mask. Resolve all equal-inertia crossings.
def unramified(mask):
    c = [(mask >> i) & 1 for i in range(8)]
    return (sum(c) % 2 == 0 and c[2] == c[6] and c[3] == c[7]
            and (c[1]+c[2]+c[7]) % 2 == 0 and (c[1]+c[3]+c[6]) % 2 == 0)


kernel = {k for k in range(256) if unramified(k)}
span = {sum(1 << i for i, (_, label) in enumerate(lines)
            if (label & c).bit_count() % 2) for c in range(16)}
assert kernel == span and len(span) == 16
central_mask = (1 << 0) | (1 << 1)
assert central_mask not in kernel
print("line-supported unramified masks: exactly the 16 existing products.")
