"""Exhaust all transverse branch pairs at 7, via the Hasse--Witt matrix."""
from itertools import permutations, product
from collections import Counter
from math import prod

P=7


def reduce_poly(a):
    a=[v%P for v in a]
    while a and a[-1]==0:
        a.pop()
    return a


def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            z[i+j]+=u*v
    return reduce_poly(z)


def poly_gcd(a,b):
    a,b=reduce_poly(a),reduce_poly(b)
    while b:
        while len(a)>=len(b):
            k=len(a)-len(b)
            t=a[-1]*pow(b[-1],-1,P)%P
            for j in range(len(b)):
                a[j+k]-=t*b[j]
            a=reduce_poly(a)
        a,b=b,a
    return reduce_poly([v*pow(a[-1],-1,P) for v in a])


def det(matrix):
    n=len(matrix)
    out=0
    for t in permutations(range(n)):
        inversions=sum(t[i]>t[j] for i in range(n) for j in range(i+1,n))
        out+=(-1)**inversions*prod(matrix[i][t[i]] for i in range(n))
    return out%P


F=[1,0,-20,0,-26,0,-20,0,1]
counts=Counter()
for g in [[c,1] for c in range(P)]+[[c,b,1] for b,c in product(range(P),repeat=2)]:
    f=mul(F,g)
    if len(poly_gcd(f,[i*f[i] for i in range(1,len(f))]))>1:
        continue
    h=mul(f,mul(f,f))
    H=[[h[P*i-j] if 0<=P*i-j<len(h) else 0 for j in range(1,5)] for i in range(1,5)]
    counts[det(H)]+=1
assert sum(counts.values())==25 and counts[0]==0
print("Smooth, transverse branch pairs over F7:",sum(counts.values()))
print("Hasse--Witt determinants modulo 7 and multiplicities:",sorted(counts.items()))
print("All twenty-five genus-four reductions are ordinary.")
