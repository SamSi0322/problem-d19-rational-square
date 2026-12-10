"""Exact profiles at split primes and an independent norm-pair check at 37."""
from itertools import product
from math import isqrt

CORNERS = ((0, 0), (1, 0), (1, 1), (0, 1))
SIGNS = tuple(product((1, -1), repeat=4))


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def leg(a, p):
    value = pow(a % p, (p - 1) // 2, p)
    return -1 if value == p - 1 else value


def completions(p, unit, signature):
    """One Boolean for each p-adic embedding of i."""
    i = next(j for j in range(1, p) if j*j % p == p-1)
    # At infinity the ratios of all four leading coefficients must be squares.
    if len(set(signature)) == 1:
        return True, True
    result = []
    for root in (i, -i):
        corners = [(a + root*b) % p for a,b in CORNERS]
        works = False
        for z in range(p):
            # A zero is permitted: move off a branch point by Hensel.
            residues = [leg(z-c, p) for c in corners]
            if all(r in (0, unit*s) for r,s in zip(residues, signature)):
                works = True
                break
        result.append(works)
    return tuple(result)


def alternating(s):
    return s[0] == s[2] and s[1] == s[3] and s[0] != s[1]


def check_profiles():
    for p in range(5, 101, 4):
        if not prime(p):
            continue
        good = set()
        for s in SIGNS:
            answers = [all(completions(p, unit, s)) for unit in (1, -1)]
            assert answers[0] == answers[1]
            expected = not (alternating(s) and p in (5, 13, 37))
            if p == 5 and s.count(-1) % 2:
                expected = False
            assert expected == answers[0], (p, s, answers)
            if answers[0]:
                good.add(s)
        print(f"p={p:2d}: {len(good)} of 16 ordered signatures, independently of the common multiplier")


def check_mod37():
    # Direct integer-coordinate enumeration, independent of the two z-line loops.
    p = 37
    i = 6
    assert i*i % p == p-1
    for unit in (1, -1):
        found = set()
        for x in range(p):
            for y in range(p):
                signs = []
                for a, b in CORNERS:
                    entries = {leg(x-a+i*(y-b), p), leg(x-a-i*(y-b), p)} - {0}
                    if len(entries) > 1:
                        break
                    signs.append(entries or {1, -1})
                if len(signs) == 4:
                    for s in product(*signs):
                        found.add(tuple(unit*v for v in s))
        # All-infinite reduction can only give a uniform profile.
        found.update({(1,)*4, (-1,)*4})
        assert found == {s for s in SIGNS if not alternating(s)}
    print("p=37: direct 37^2 affine plane test plus pole profiles agrees")


def verify_affine_lemma():
    # Exhaust all affine subspaces of F2^3, identified as subsets size 1,2,4,8.
    seen = set()
    for generator_mask in range(1 << 8):
        space = {0}
        for j in range(8):
            if generator_mask >> j & 1:
                space |= {a ^ j for a in space}
        for shift in range(8):
            seen.add(frozenset(a ^ shift for a in space))
    for affine in seen:
        no_forced_one = all(any(not (a >> j & 1) for a in affine) for j in range(3))
        disjoint = any((a & b) == 0 for a,b in product(affine,repeat=2))
        assert disjoint == no_forced_one
    print(f"Affine separation: all {len(seen)} nonempty affine subspaces of F2^3")


if __name__ == "__main__":
    check_profiles()
    check_mod37()
    verify_affine_lemma()
