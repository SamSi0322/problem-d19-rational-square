"""Independent finite cross-checks of primitive formulas, using integer arithmetic."""
from math import gcd, isqrt


def factors(n):
    assert n > 0
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def legendre(a, p):
    t = pow(a, (p-1)//2, p)
    return t if t <= 1 else -1


def jacobi(a, odd):
    # Factorization version independent of reciprocity.
    assert odd % 2
    value = 1
    for p, e in factors(odd).items():
        value *= legendre(a, p)**e
    return value


def chi(n):
    residue = n % 16
    assert residue in (1, 7, 9, 15)
    return 1 if residue in (1, 15) else -1


def check(n, d, h, k, r):
    assert h*h + k*k == r*r and k*k-h*h == n*d*d
    assert gcd(h,k) == 1 and gcd(r,n*d)==1 and d%2
    for p in factors(n*d):
        assert legendre(r, p) == chi(p)
    assert jacobi(d,r)==jacobi(r,d)==chi(d)
    assert jacobi(2,r)==chi(n)


def main():
    count = 0
    for u in range(2, 101):
        for v in range(1, u):
            if (u-v)%2 == 0 or gcd(u,v)!=1:
                continue
            h,k = sorted((u*u-v*v, 2*u*v))
            r = u*u+v*v
            N = k*k-h*h
            n = 1
            for p,e in factors(N).items():
                if e%2:
                    n *= p
            d = isqrt(N//n)
            check(n,d,h,k,r)
            count += 1
    print(f"Primitive conductor-16 identities checked on {count} triples.")
    n = 161
    first = (1,8,15,17)
    second = (2369,37280,47889,60689)
    for tr in (first, second):
        check(n,*tr)
    d,h,k,r = first
    e,j,l,b = second
    A,B = r*b, n*d*e
    for sign in (-1,1):
        T = A+sign*B
        assert T*T - 4*(h*j)**2 == n*(r*e+sign*b*d)**2
        assert 4*(k*l)**2 - T*T == n*(r*e-sign*b*d)**2
        assert isqrt(T)**2!=T
    assert A==1031713 and B==381409
    T=A-B
    v2=0
    t=T
    while t%2==0:
        t//=2
        v2+=1
    assert v2%2==0 and t%8==1
    t=T
    v3=0
    while t%3==0:
        t//=3
        v3+=1
    assert v3%2==0 and t%3==1
    assert legendre(T,17)==-1
    print(f"n={n}, A={A}, B={B}, T={T}; square in Q_2,Q_3, nonsquare in Q_17.")
    print("PASS")


if __name__ == '__main__':
    main()
