"""Exact odd-orientation checks and complete Selmer enumeration at D=375130."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod
import sympy as S


def check_identities():
    a, b, z, v = S.symbols("a b z v")
    sqrt2 = S.sqrt(2)
    d = lambda t: t**4 - 6*t**2 + 1
    def rem(poly):
        return S.rem(S.rem(S.expand(poly), v**2-d(b), v), z**2-d(a), z).expand().simplify()
    x, y, A, B, c = 1+a*a, 1+b*b, 1+(a*b)**2, a*a+b*b, 2*a*b
    unit = 1+sqrt2
    X = (unit**2-a*a)*(unit**2-b*b)/unit**2
    Y = (x+2*sqrt2*a)*(y+2*sqrt2*b)
    m = (x*y+z*v)/4
    q = z*v
    for expr in ((m*m-c*c)-(x*v+y*z)**2/16,
                 (A-m)*(m-B)-(m*m-c*c),
                 8*X*(A-m)-(X-q)**2, 8*Y*(m+c)-(Y+q)**2):
        assert rem(expr) == 0
    s = S.Symbol("s")
    def quartic(a, b, s):
        return 2*s**4-(1+a*a)*(1+b*b)*s*s+a*a*(1-b*b)**2+b*b*(1-a*a)**2
    den = (1+a)*(1+b)
    assert S.factor(den**4*quartic((1-a)/(1+a),(1-b)/(1+b),2*s/den)-16*quartic(a,b,s)) == 0
    print("Symbolic norm identities, recovered products, and Cayley transformation passed.")


def exact_root(x):
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    assert Q(a,b)**2 == x
    return Q(a,b)


def orientation():
    n = 161
    marks = [Q(1,4), Q(8,25), Q(80,233)]
    def d(t):
        return t**4 - 6*t*t + 1
    def odd_part(t):
        return {int(p) for p,e in S.factorint(t.numerator*t.denominator).items() if p!=2 and e%2}
    def prime_types(t, p, root):
        h = t.numerator*pow(t.denominator,-1,p)%p
        # At each split p dividing n, exactly one embedding vanishes in each factor.
        orientations = []
        for fun in (lambda r: (1+r)**2-h*h,lambda r: 1+h*h+2*r*h):
            zero = [r for r in (root,-root) if fun(r)%p == 0]
            assert len(zero) == 1
            orientations.append(zero[0])
        return orientations
    for a,b in combinations(marks,2):
        predicted = [set(),set()]
        for p in (7,23):
            root = int(S.sqrt_mod(2,p))
            for i, (u,v) in enumerate(zip(prime_types(a,p,root),prime_types(b,p,root))):
                if u!=v:
                    predicted[i].add(p)
        for sign in (-1,1):
            m=((1+a*a)*(1+b*b)+sign*exact_root(d(a)*d(b)))/4
            A,B=1+a*a*b*b,a*a+b*b
            c=2*a*b
            factors=[odd_part(u) for u in (A-m,m-B,m+c,m-c)]
            assert factors==[predicted[0],{7,23}-predicted[0],predicted[1],{7,23}-predicted[1]]
    print("Six sign/mark evaluations satisfy all four predicted odd prime partitions.")


def local_class(value,p):
    x=Q(value)
    v=0
    while x.numerator%p==0:
        x/=p
        v+=1
    while x.denominator%p==0:
        x*=p
        v-=1
    modulus=8 if p==2 else p
    u=x.numerator*pow(x.denominator,-1,modulus)%modulus
    return (v%2, u if p==2 else int(pow(u,(p-1)//2,p)!=1))


def full_selmer():
    D=375130
    primes=(2,5,7,23,233)
    torsion=((1,1),(-1,-D),(D,2),(-D,-2*D))
    def pair(a,b,p):
        return local_class(a,p),local_class(b,p)
    images={p:{pair(a,b,p) for a,b in torsion} for p in primes}
    assert local_class(-3*(9-D*D),2)==(0,1)
    images[2]|={pair(-3*a,(-3-D)*b,2) for a,b in torsion}
    assert [len(images[p]) for p in primes]==[8,4,4,4,4]
    divisors=sorted(prod(ps) for i in range(len(primes)+1) for ps in combinations(primes,i))
    pairs=[(a,b) for a,b in product(divisors,repeat=2) if all(pair(a,b,p) in images[p] for p in primes)]
    assert pairs==[(1,1),(14,161),(46,1),(161,161),(2330,322),(8155,2),(26795,322),(375130,2)]
    print("Positive Selmer pairs:",pairs)
    print("Positive torsion pairs: (1,1) and (375130,2). Pure 2-Selmer dimension: 2.")


if __name__=="__main__":
    check_identities()
    orientation()
    full_selmer()
