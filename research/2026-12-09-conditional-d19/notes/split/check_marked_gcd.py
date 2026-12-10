"""Check the residue classification and direct gcd formulas by integer arithmetic."""
from math import gcd, isqrt, prod
from sympy import factorint, primerange, sqrt_mod


def kernel(value):
    return int(prod(p for p, e in factorint(value).items() if e % 2))


def verify_local():
    count = 0
    for p in primerange(5, 1000):
        if p % 4 != 1:
            continue
        inv2 = pow(2, -1, p)
        for i in sqrt_mod(-1, p, all_roots=True):
            z = {"A":0, "B":1, "C":1+i, "D":i}
            w = {"A":0, "B":1, "C":1-i, "D":-i}
            for j in z:
                for k in w:
                    if j != k and "C" in (j, k):
                        continue
                    x = ((z[j] + w[k])*inv2) % p
                    y = ((z[j] - w[k])*pow(2*i,-1,p)) % p
                    t = (x*x+y*y-x-y) % p
                    pair = {j,k}
                    observed = [v % p == 0 for v in (t,2*x-1,2*y-1,t+1)]
                    assert observed == [j==k,pair=={"A","B"},pair=={"A","D"},pair=={"B","D"}]
                    count += 1
    print("Matched and anchored mismatched residue tests:", count)


def verify_integer(X,Y,L):
    assert L%2==0 and gcd(gcd(X,Y),L)==1
    corners = [(X,Y),(X-L,Y),(X-L,Y-L),(X,Y-L)]
    norms = [a*a+b*b for a,b in corners]
    u,v = 1,0
    for a,b in corners:
        u,v = u*a-v*b,u*b+v*a
    r = isqrt(u*u+v*v)
    assert r*r==u*u+v*v and isqrt(norms[2])**2 == norms[2]
    n = kernel(2*(r+u if r+u else r-u))
    T=X*X+Y*Y-L*(X+Y)
    a,b,c = gcd(n,2*X-L),gcd(n,2*Y-L),gcd(n,T+L*L)
    assert [kernel(s) for s in norms] == [a*b,a*c,1,b*c]
    assert n == gcd(n,T)*a*b*c
    return a,b,c


if __name__ == "__main__":
    verify_local()
    points = [(57,176,200),(3,2,6),(2,3,6)]
    results = [verify_integer(*point) for point in points]
    assert all(any(row[j]>1 for row in results) for j in range(3))
    print("Marked gcds at three primitive points:", results)
