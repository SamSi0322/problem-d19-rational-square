"""Classify plane centers for the normalization of the resolved D19 bidouble cover."""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations
from operator import xor
from sympy import I, Matrix, simplify

# A plane line is stored as (name, inertia bitmask, homogeneous linear form).
corners = [(-1, -1), (1, -1), (-1, 1), (1, 1)]
lines = []
for j, (x, y) in enumerate(corners):
    for sign in (1, -1):
        form = Matrix([2, sign * 2 * I, -x - sign * I * y])
        lines.append((f"isotropic {j}/{sign}", 1 << j, form))
for axis, (a, b) in enumerate(((2, 0), (0, 2))):
    for c in (-1, 1):
        lines.append((f"edge {axis}/{c}", 16, Matrix([a, b, c])))
    lines.append((f"midline {axis}", 32, Matrix([a, b, 0])))
lines.append(("infinity", 0, Matrix([0, 0, 1])))

crossings = defaultdict(dict)
for (name_a, inertia_a, form_a), (name_b, inertia_b, form_b) in combinations(lines, 2):
    point = form_a.cross(form_b)
    normalizer = next(entry for entry in reversed(list(point)) if entry != 0)
    key = tuple(simplify(x / normalizer) for x in point)
    crossings[key].update({name_a: inertia_a, name_b: inertia_b})

counts = Counter()
for point, lines_through in crossings.items():
    labels = list(lines_through.values())
    if len(labels) == 2 and len(set(labels)) == 2:
        continue
    if 0 in labels:
        kind = "axis at infinity" if 32 in labels else "circular point"
    elif len(labels) == 4:
        kind = "corner"
    elif len(labels) == 3:
        kind = "affine triple"
    else:
        assert labels == [32, 32]
        kind = "center"
    exceptional = reduce(xor, labels)
    # A repeated nonzero label is exactly the residual singular crossing
    # of the exceptional curve with the strict transform of that line.
    if exceptional and exceptional in labels:
        assert kind == "axis at infinity" and exceptional == 32
    counts[kind] += 1
    print(point, kind, sorted(labels), "exceptional", exceptional)
assert counts == {"corner": 4, "circular point": 2, "axis at infinity": 2,
                  "affine triple": 8, "center": 1}
