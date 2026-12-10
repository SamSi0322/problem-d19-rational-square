"""Mordell-Weil residue sieve for t=23/16, using only integer arithmetic."""
from fractions import Fraction

p = 89
def reduce(value):
    return value.numerator * pow(value.denominator, -1, p) % p

t = reduce(Fraction(23,16))
c = (t*t-2) % p
roots = [0, 4*c % p, t*t*c % p]
a2, a4 = -sum(roots) % p, roots[1]*roots[2] % p
def cubic(x):
    return x*(x-roots[1])*(x-roots[2]) % p

def add(P,Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P
    z,w=Q
    if x==z:
        if (y+w)%p==0:
            return None
        slope = (3*x*x+2*a2*x+a4)*pow(2*y,-1,p) % p
    else:
        slope = (w-y)*pow(z-x,-1,p) % p
    u=(slope*slope-a2-x-z)%p
    return (u,(slope*(x-u)-y)%p)

def multiply(P,k):
    R=None
    for _ in range(k):
        R=add(R,P)
    return R

def abscissa(P):
    return None if P is None else P[0]

squares = {a*a % p for a in range(p)}
group = [None] + [(x,y) for x in range(p) for y in range(p) if (y*y-cubic(x))%p==0]
H=(2*c%p,2*c*c%p)
four_group={multiply(Q,4) for Q in group}
allowed={abscissa(add(multiply(H,k),Q)) for k in (1,3) for Q in four_group}
assert len(group)==96 and len(four_group)==6 and allowed=={5,21,57}
pairs=set()
for s in range(p):
    v_squared=(2-4*s*s*pow(c,-1,p))%p
    four_A=(v_squared+t*t+4*s)%p
    four_C=(v_squared+t*t-4*s)%p
    if any(w not in squares for w in (v_squared,four_A,four_C)):
        continue
    assert v_squared or (four_A and four_C)
    def image(four_radius_squared):
        if not four_radius_squared:
            return None
        return 2*c*t*t*v_squared*pow(four_radius_squared,-1,p)%p
    pairs.add((image(four_A),image(four_C)))
if -c%p in squares:
    x_infinity=2*c*t*t%p
    pairs.add((x_infinity,x_infinity))
assert len(pairs)==14
assert any(x in allowed for x,y in pairs) and any(y in allowed for x,y in pairs)
assert not any(x in allowed and y in allowed for x,y in pairs)
print('W(F89) order 96, four-multiple subgroup order 6, allowed abscissas',sorted(allowed))
print('confocal abscissa pairs, with None for the elliptic origin', sorted(pairs,key=str))
print('compatible pairs 0')
