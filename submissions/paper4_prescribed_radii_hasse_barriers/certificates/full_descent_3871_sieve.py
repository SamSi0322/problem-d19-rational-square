"""Two adjacent elliptic projections exclude all rational points for c=3871/3960."""
from fractions import Fraction as F
from itertools import product
from adjacent_sieve import linear_image
from fixed_radius_sieve import Reduction

A, B = 3871, 3960
G1 = (36481,315268802)
G2 = (F(1155864004,116281),F(4137811085739370,39651821))
T = (-696959,5395856578)
S = (-7921,0)

if __name__ == '__main__':
    basis = [G1,G2,T,S]
    for x,y in basis:
        assert y*y == x*(x+(A+B)**2)*(x+(A-B)**2)
    rows = list(product(range(4),range(4),range(4),range(2)))
    remaining = set(product(rows,repeat=2))
    nonzero = set(product(range(2),repeat=4)) - {(0,0,0,0)}
    for p in (13,17,19,31,37):
        E = Reduction(p,(A,B))
        gen = list(map(E.reduce,basis))
        mod2 = E.cosets(2)
        nonzero = {v for v in nonzero if linear_image(E,gen,v,mod2) == mod2[None]}
        mod4 = E.cosets(4)
        joint = {(mod4[P],mod4[Q]) for P,Q in E.joint_images()}
        image = {r:linear_image(E,gen,r,mod4) for r in rows}
        remaining = {(r,s) for r,s in remaining if (image[r],image[s]) in joint}
        print(p,'elliptic group order',len(E.points),'unresolved 2-dependencies',len(nonzero),
              'remaining coefficient pairs',len(remaining))
    assert not nonzero and not remaining
