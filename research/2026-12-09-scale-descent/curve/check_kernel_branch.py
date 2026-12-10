"""Exact checks of the Kummer chart and the point-count inputs at three."""
from itertools import product
from sympy import I, cancel, symbols

z = symbols("z")
c = 1 + I
t = I*z/(z-c)
assert cancel(t**3-t-(1-I)**2*z*(z-1)*(z-I)/(z-c)**3) == 0
p = 3
k = list(product(range(p), repeat=2))
zero, one, ii = (0,0), (1,0), (0,1)


def sub(a, b):
    return tuple((x-y) % p for x,y in zip(a,b))


def mul(a, b):
    x,y = a
    u,v = b
    return (x*u-y*v) % p,(x*v+y*u) % p


def rhs(x, m):
    return sub(mul(mul(x,x),x),mul(mul(m,m),x))


for n in [one, (2,0)]:
    prime = [a for a in k if a[1] == 0]
    e3 = 1+sum(rhs(x,n)==mul(y,y) for x in prime for y in prime)
    e9 = 1+sum(rhs(x,n)==mul(y,y) for x in k for y in k)
    assert (e3,e9) == (4,16)
    x = mul(n,ii)
    assert rhs(x,n) != zero
    assert sum(rhs(x,n)==mul(y,y) for y in k) == 2
    print(f"m={n[0]} mod 3: #E(F3)={e3}, #E(F9)={e9}, n*i is a nonbranch abscissa")
corners = [(0,0),(1,0),(1,1),(0,1)]
for x,y in product(range(p), repeat=2):
    assert any(((x-a)**2+(y-b)**2)%3 == 2 for a,b in corners)
assert p*p+1-2*(p*p+1-e9)==22>2*(p*p+1)
for a in range(-3,4):
    c3,c9=4-a,28-a*a
    assert c3%2 or c9>20
print("Integral plane residues excluded: 9/9; smooth genus-two count would be 22 > 20")
print("Genus-three good reduction: all seven complementary elliptic traces excluded with no rational branch")
