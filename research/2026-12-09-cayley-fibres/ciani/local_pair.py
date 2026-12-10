"""Exact local witnesses on the explicitly parametrized two-class family."""
from fractions import Fraction as F
from sympy import factorint, primerange

z = F(20449, 3480)
lamb = (z+2)/(z-2)
r = F(21601, 13489)
assert lamb == F(27409,13489)
assert 2*r*r == 1 + lamb*lamb
for t,k in [(lamb,r),(1/lamb,r/lamb)]:
    D = t*(1+t)
    X,Y = t*t,t*t*k
    assert X-D == -t and X-D*(1+t)/2 == -t*k**2
    assert Y*Y == X*(X-D)*(X-D*(1+t)/2)

def square_local(x,p):
    if x == 0: return False
    m,n = x.as_integer_ratio()
    v=0
    while m%p == 0: m//=p; v+=1
    while n%p == 0: n//=p; v-=1
    mod=8 if p==2 else p
    u=(m*pow(n,-1,mod))%mod
    return v%2 == 0 and (u==1 if p==2 else pow(u,(p-1)//2,p)==1)

def values(u):
    k=2/z
    h=1-(1-k*k)/u
    return (1+u+k,1+u-k,h+k,h-k)

def find(p):
    k=2/z
    trials=[F(i) for i in (-2,-1,2,3,4,8,16)]+[F(1,p**4),k,-k]
    trials.extend(F(i) for i in range(1,180))
    for u in trials:
        if all(square_local(v,p) for v in values(u)): return u
    raise AssertionError(p)

P,Q = z.as_integer_ratio()
bad=sorted(factorint(2*P*Q*(P*P-4*Q*Q)))
ps=sorted(set(primerange(2,332))|set(bad))
assert all(v>0 for v in values(F(3)))
print("z",z,"lambda",lamb,"r",r,"two reciprocal classes verified")
print("geometric bad primes",bad)
for p in ps: print(p,find(p))
print("All small and bad places checked, remaining p>331 by genus-nine Hasse-Weil.")
