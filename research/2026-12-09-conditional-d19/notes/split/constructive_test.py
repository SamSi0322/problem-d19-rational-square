"""Both global tests on two exact product-square configurations."""
from math import gcd, isqrt, prod
from sympy import factorint


def sf(value):
    return int(prod(p for p, e in factorint(value).items() if e % 2))


def evaluate(x, y, side):
    assert gcd(gcd(x, y), side) == 1 and side % 2 == 0 and (x+y) % 2 == 1
    vectors = [(x, y), (x-side, y), (x-side, y-side), (x, y-side)]
    norms = [a*a+b*b for a,b in vectors]
    u,v=1,0
    for a,b in vectors:
        u,v=u*a-v*b, u*b+v*a
    r=isqrt(prod(norms))
    assert r*r==prod(norms)==u*u+v*v
    n=sf(2*(r+u if r+u else r-u))
    t=x*x+y*y-side*(x+y)
    common=gcd(norms[0],side)
    labels=list(map(sf,norms))
    b=n//gcd(n,t)
    assert gcd(*labels)==sf(common)
    assert prod(labels)==sf(common)**4*b*b
    print(f"({x},{y},{side}): n={n}, T={t}, gcd(L,N_A)={common}, defect away from L={b}, classes={labels}")
    return (n,t,common,b,labels)


if __name__=="__main__":
    n,t,c,b,classes=evaluate(57,176,200)
    assert (n,t,b,classes)==(561,-12375,17,[1,17,1,17]) and isqrt(c)**2==c
    n,t,c,b,classes=evaluate(-9752,-2415,27096)
    assert (n,t,c,b,classes)==(161,430610761,1129,1,[1129]*4)
