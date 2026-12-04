"""Exact check of the finite group and its quotient involution classes.

The argument that this group exhausts all dominant maps is in the proof.
Only the Python standard library is required.
"""

from collections import Counter
from itertools import permutations, product
from math import prod


IDENTITY = (1, 2, 3, 4)
CORNERS = ((0, 0), (1, 0), (1, 1), (0, 1))


def compose(left, right):
    """Compose signed permutations, as transformations on a coordinate tuple."""
    return tuple(right[abs(i) - 1] * (1 if i > 0 else -1) for i in left)


def isometry_orientation(permutation):
    a, b, _, d = (CORNERS[abs(i) - 1] for i in permutation)
    determinant = (b[0] - a[0]) * (d[1] - a[1]) - (b[1] - a[1]) * (d[0] - a[0])
    assert abs(determinant) == 1
    return determinant


def canonical_trace(permutation):
    # The common canonical form is dx ∧ dy / (a b c d).
    common_sign = isometry_orientation(permutation) * prod(1 if i > 0 else -1 for i in permutation)
    signed_trace = sum((1 if i > 0 else -1) for j, i in enumerate(permutation, 1) if abs(i) == j)
    return common_sign * (1 + signed_trace)


def main():
    group = set()
    for perm in permutations(range(1, 5)):
        if abs(perm[2] - perm[0]) == abs(perm[3] - perm[1]) == 2:
            for signs in product((1, -1), repeat=4):
                group.add(tuple(i * s for i, s in zip(perm, signs)))
    assert len(group) == 128
    assert all(compose(a, b) in group for a in group for b in group)
    inverses = {a: next(b for b in group if compose(a, b) == IDENTITY) for a in group}
    pending = {a for a in group if a != IDENTITY and compose(a, a) == IDENTITY}
    print(f"group order = {len(group)}; nonidentity involutions = {len(pending)}")

    classes = []
    while pending:
        a = min(pending)
        orbit = {compose(compose(b, a), inverses[b]) for b in group}
        assert orbit <= pending
        pending -= orbit
        trace = canonical_trace(a)
        assert (5 + trace) % 2 == 0 and all(canonical_trace(b) == trace for b in orbit)
        classes.append(((5 + trace) // 2, len(orbit)))

    assert len(classes) == 10
    assert sorted(size for dimension, size in classes if dimension == 1) == [1, 4, 4]
    print(f"involution conjugacy classes = {len(classes)}")
    for dimension, count in sorted(Counter(dimension for dimension, _ in classes).items()):
        sizes = sorted(size for dim, size in classes if dim == dimension)
        print(f"invariant canonical dimension {dimension}: {count} class(es), sizes {sizes}")


if __name__ == "__main__":
    main()
