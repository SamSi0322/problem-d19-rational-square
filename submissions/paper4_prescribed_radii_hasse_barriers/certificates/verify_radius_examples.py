"""Exact additional Hasse failures on fixed-radius fibers, including R>1."""
from math import gcd, isqrt
from radius_descent import forms, survivors


def primes_of(n):
    found=set()
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            found.add(p)
            while n%p==0:
                n//=p
    if n>1:
        found.add(n)
    return found


def local_square(z,p):
    if not z:
        return False
    k=0
    while z%p==0:
        z//=p
        k+=1
    return k%2==0 and (z%8==1 if p==2 else pow(z,(p-1)//2,p)==1)


def small_witness(A,B,p):
    for u,v in [(1,0)]+[(k,1) for k in range(501)]:
        vals=[a*u*u+b*u*v+c*v*v for a,b,c in forms(A,B)]
        if all(local_square(vals[0]*z,p) for z in vals[1:]):
            return u,v
    raise RuntimeError((A,B,p))


if __name__=='__main__':
    small=[p for p in range(2,501) if primes_of(p)=={p}]
    for A,B in [(71,120),(10223,7560),(12119,13680),(71,1311120)]:
        assert gcd(A,B)==1
        assert all(p%8==7 for p in primes_of(A))
        assert all(p%4!=1 or p==5 for p in primes_of(B))
        assert all(p==2 or p%8 in (1,7) for p in primes_of(abs(A-B))|primes_of(A+B))
        for d,p,k in [(1,23,1),(2,23,1),(5,5,3),(10,5,3)]:
            assert survivors(A,B,d,p,k)[-1]==0
        witnesses=[small_witness(A,B,p) for p in small]
        print(A,B,'all four global classes impossible, small local completions',len(witnesses),
              'and uniform large prime hypotheses true')
