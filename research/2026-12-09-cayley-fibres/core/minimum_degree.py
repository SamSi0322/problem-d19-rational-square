"""Projective-line incidence certificate for the quadratic-point obstruction."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from sympy import cancel, symbols


def cross(x,y):
    a,b,c=x
    d,e,f=y
    result=(b*f-c*e,c*d-a*f,a*e-b*d)
    divisor=gcd(*result)
    if divisor==0:
        return None
    sign=1 if next(n for n in result if n)>0 else -1
    return tuple(sign*n//divisor for n in result)


def pair_coordinates(p,q):
    if p is None:
        return (q,1,0)
    if q is None:
        return (p,1,0)
    return (p*q,p+q,1)


def translation_lines(quadruple):
    a,b,c,d=quadruple
    pairings=(((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))
    return [cross(pair_coordinates(*p),pair_coordinates(*q)) for p,q in pairings]


lam=3
left=[(-1,None),(-lam,None),(-1,-lam)]
right=[(0,1),(0,lam),(1,lam)]
families=[translation_lines(i+j) for i,j in product(left,right)]
assert all(None not in lines and len(set(lines))==3 for lines in families)
assert not set.intersection(*(set(lines) for lines in families))
all_lines=sorted(set(sum(families,[])))
points={cross(a,b) for a,b in combinations(all_lines,2)}
assert None not in points
for family in families:
    points={p for p in points if any(sum(a*b for a,b in zip(p,line))==0 for line in family)}
assert not points
z=symbols("z")
k=2/z
u=k**2/4
assert cancel(1+u+k-(1+1/z)**2)==0
assert cancel(1+u-k-(1-1/z)**2)==0
assert cancel(1-(1-k*k)/u-(5-z*z))==0
print("At lambda=3 the nine unions of three rational projective lines have empty intersection.")
print("Checked every crossing of",len(all_lines),"distinct lines, including points at infinity.")
print("Ordinary quartic point at t=1/z^2 verified identically.")
