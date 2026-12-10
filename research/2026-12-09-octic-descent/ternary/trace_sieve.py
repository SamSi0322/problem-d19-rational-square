"""Apply the local 3-adic trace law together with the certified joint reductions."""
from itertools import product
from scale_sieve import get_profile

# P and the seed have local ternary digit zero. Q has nonzero digit.
# In W = B + R + [i]S the signed traces differ from the seed by 2R and -2S.
# The sign used for B does not affect vanishing.
alive = {
    row for row in product(range(6), range(6), range(6), range(6), range(4))
    if row[1] % 3 == 0 or row[3] % 3 == 0
}
print("after 3-adic trace condition", len(alive))
for prime in (11, 61, 157, 313):
    alive.intersection_update(get_profile(prime, 6))
    print("p", prime, "remaining", len(alive))
assert not alive
