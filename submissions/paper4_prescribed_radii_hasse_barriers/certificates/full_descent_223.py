"""Everywhere-local certificate for d=1 on the genus-17 fiber at c=223/840."""
from itertools import combinations, permutations
from math import gcd, isqrt

A, B = 223, 840
FORMS = ((1, 0, 1), ((A+B)**2, 0, (A-B)**2),
         (A*A+B*B, -4*A*B, A*A+B*B),
         (A*A+2*B*B+2*A*B, -4*A*B, A*A+2*B*B-2*A*B))
BAD = (2, 3, 5, 7, 13, 223, 617, 1063, 1361471, 71387548357, 500344333441)


def prime(p):
    return p >= 2 and all(p % t for t in range(2,isqrt(p)+1))


def resultant(f,g):
    a,b,c = f
    x,y,z = g
    matrix = ((a,b,c,0),(0,a,b,c),(x,y,z,0),(0,x,y,z))
    value = 0
    for order in permutations(range(4)):
        sign = (-1)**sum(order[i]>order[j] for i,j in combinations(range(4),2))
        term = sign
        for row,column in enumerate(order):
            term *= matrix[row][column]
        value += term
    return value


def support(values,bad):
    out = set()
    assert all(prime(p) for p in bad)
    for value in values:
        v = abs(value)
        assert v > 0
        for p in bad:
            if v % p == 0:
                out.add(p)
                while v % p == 0:
                    v //= p
        assert v == 1, value
    return out


def local_parameter(p,forms):
    for t,s in [(1,0)] + [(t,1) for t in range(301)]:
        values = [x*t*t+y*t*s+z*s*s for x,y,z in forms]
        if p == 2:
            passed = all(v % 8 == 1 for v in values)
        else:
            passed = all(pow(v % p,(p-1)//2,p) == 1 for v in values)
        if passed:
            return t,s
    raise AssertionError(('missing local witness',p))


def verify_full_local(a,b,forms,bad):
    assert gcd(a,b) == 1
    ds = [mid*mid-4*lead*const for lead,mid,const in forms]
    rs = [resultant(f,g) for f,g in combinations(forms,2)]
    assert support([2*a*b,*ds,*rs],bad) == set(bad)
    print('possible bad primes',bad)
    places = sorted(set(bad) | {p for p in range(2,1601) if prime(p)})
    for p in places:
        t,s = local_parameter(p,forms)
        print(p,t,s)
    assert 2*17-2 == -2*16 + 8*8
    assert 1600+1-34*isqrt(1600) > 8*8+16
    print(len(places),'explicit finite-place witnesses. Genus 17 covers larger good primes.')


if __name__ == '__main__':
    verify_full_local(A,B,FORMS,BAD)
    M = 2*B*B-A*A
    assert 1166**2 < M < 1167**2
