"""Check Wang's all-1-mod-8 subfamily against signed Tunnell counts."""
from itertools import combinations
from math import isqrt, prod

def primes_to(limit):
    sieve = bytearray([1]) * (limit+1)
    sieve[:2] = b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(17,limit+1,8) if sieve[p]]

def corank_one(factors):
    rows = []
    for i,p in enumerate(factors):
        row = 0
        for j,q in enumerate(factors):
            if i != j and pow(q,(p-1)//2,p) == p-1:
                row ^= (1<<j) | (1<<i)
        rows.append(row)
    pivots = {}
    for row in rows:
        while row:
            j=row.bit_length()-1
            if j not in pivots:
                pivots[j]=row
                break
            row ^= pivots[j]
    return len(pivots) == len(factors)-1

def check(bound=160000):
    r=[0]*(bound+1)
    for y in range(1,isqrt(bound)+1,2):
        for x in range(isqrt((bound-y*y)//2)+1):
            r[y*y+2*x*x] += 4 if x else 2
    counts=[0]*4
    primes=primes_to(bound)
    def visit(n,factors,start):
        if factors and corank_one(factors):
            symbol=prod(1 if pow(2,(p-1)//4,p)==1 else -1 for p in factors)
            # Wang fourth-power symbol splits into the individual ones.
            sign=(-1)**(((n-1)//8 + (n-5)//4)%2)
            if symbol==sign:
                T=r[n]+2*sum((-1)**j*r[n-8*j*j] for j in range(1,isqrt(n//8)+1))
                assert T%(1<<(len(factors)+3)) == 1<<(len(factors)+2), (n,T)
                counts[len(factors)] += 1
        if len(factors)<3:
            for i in range(start,len(primes)):
                new=n*primes[i]
                if new>bound:
                    break
                visit(new,factors+[primes[i]],i+1)
    visit(1,[],0)
    print('Bound',bound,'counts in the three certified subclasses',counts[1:])
if __name__=='__main__':
    check()
