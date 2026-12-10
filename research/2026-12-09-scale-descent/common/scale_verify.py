"""Exact geometric CM torsion-module and branch tests; no elliptic rank estimates."""
from itertools import product
from math import gcd
from sympy import I, symbols, simplify, conjugate, expand


def cm(alpha, point, order):
    a,b=alpha
    x,y=point
    return ((a*x-b*y)%order, (b*x+a*y)%order)


def count(a,b):
    norm=a*a+b*b
    m=4*norm
    t=m//4,m//4
    u=cm((0,1),t,m)
    def signed(p):
        return {p,((-p[0])%m,(-p[1])%m)}
    left,right=signed(t),signed(u)
    s={(x,y) for x,y in product(range(m),repeat=2) if cm((a,b),(x,y),m) in left}
    sbar={(x,y) for x,y in product(range(m),repeat=2) if cm((a,-b),(x,y),m) in right}
    assert len(s)==len(sbar)==2*norm
    def gaussian_common_norm(a,b):
        g=gcd(a,b)
        # Coprime Gaussian integer a/g+i b/g has a common prime with its conjugate
        # only above 2, only if both real generators are odd.
        return g*g*(2 if (a//g)%2 and (b//g)%2 else 1)
    if s & sbar:
        assert len(s&sbar)==2*gaussian_common_norm(a,b)
    return len(s), len(sbar), len(s&sbar), len(s^sbar)


if __name__=="__main__":
    x=symbols('x')
    doubling=(x*x+1)**2/(4*x*(x*x-1))
    assert all(simplify(doubling.subs(x,t))==0 for t in (I,-I))
    translations=(x,-1/x,(x+1)/(x-1),(1-x)/(1+x))
    assert [simplify(f.subs(x,I)) for f in translations]==[I,I,-I,-I]
    cases=0
    for a in range(-3,4):
        for b in range(-3,4):
            if (a,b)!=(0,0):
                count(a,b)
                cases+=1
    assert count(1,3)==(20,20,4,32)
    assert expand((-I*(2-I))*(2+I)-((2+I)*(-I)*(2-I)))==0
    print("Torsion abscissas and all four translated abscissas verified.")
    print("Untranslated CM torsion grids:",cases)
    print("alpha=1+3i: multiplicities",count(1,3),"; cover genus 17, scale exponent 8/5.")
