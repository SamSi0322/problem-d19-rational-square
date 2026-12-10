"""Check conjugate elliptic factors at two primes of Q(i), using integer arithmetic."""
from itertools import combinations, product
from math import prod


def cardinality(roots, p):
    assert len(set(roots)) == 3
    return 1 + sum(
        (y*y - prod(x - root for root in roots)) % p == 0
        for x, y in product(range(p), repeat=2)
    )


def main():
    for p, i in [(5, 2), (13, 5)]:
        assert (i*i + 1) % p == 0
        corners = (0, 1, i, (1 + i) % p)
        conjugates = (0, 1, -i % p, (1 - i) % p)
        differences = []
        for indices in combinations(range(4), 3):
            one = cardinality(tuple(corners[k] for k in indices), p)
            two = cardinality(tuple(conjugates[k] for k in indices), p)
            differences.append(one - two)
            print(p, indices, one, two)
        assert differences == [4, -4, -4, 4]


if __name__ == "__main__":
    main()
