"""Exact arithmetic for the marked involution fiber z=20449/3480."""
from fractions import Fraction as Q
from math import isqrt

def primes(m):
    return [d for d in range(2,m+1) if all(d%j for j in range(2,isqrt(d)+1))]
def factor(m):
    m=abs(m); fs=[]
    for d in range(2,isqrt(m)+1):
        if d*d>m:break
        if m%d:continue
        fs.append(d)
        while m%d==0:m//=d
    if m>1:fs.append(m)
    return fs
def square(q,p):
    if q==0:return False
    a,b=q.as_integer_ratio();v=0
    while a%p==0:a//=p;v+=1
    while b%p==0:b//=p;v-=1
    mod=8 if p==2 else p
    u=a*pow(b,-1,mod)%mod
    return v%2==0 and (u==1 if p==2 else pow(u,(p-1)//2,p)==1)
def test(t,p):
    if not t:return False
    h=1-(1-k*k)/t
    return all(square(x,p) for x in (1+t+k,1+t-k,h+k,h-k))
def find(p):
    seeds=[Q(1,p**4),Q(1,p*p),k,-k]+[Q(i) for i in range(-32,32)]
    for i in (1,-1,k-1,-k-1,k+1,1-k):
        for j in (1,2,3,4,5):
            for w in (-5,-3,-2,-1,1,2,3,5):seeds.append(i+w*p**j)
    for t in seeds:
        t=Q(t)
        if test(t,p):return t
    for j in range(1,p):
        if test(Q(j),p):return Q(j)
    raise ValueError(p)
for u,v,n0 in ((145,24,369720001),(6385,1896,795645266594881),(7957,1068,3576640724093521)):
    H,K=sorted([u*u-v*v,2*u*v]); R=u*u+v*v
    n=K*K-H*H
    z=Q(2*K,H);k=2/z
    l=Q(K+H,K-H);r=Q(R,K-H)
    assert H*H+K*K==R*R and n==n0 and l*l+1==2*r*r
    assert l==(z+2)/(z-2) and l*n==Q(K+H)**2
    for m in (l,1/l):
        d=m*(1+m)
        r0=r if m==l else r/l
        x=m*m;y=m*m*r0
        assert x*(x-d)*(x-d*(1+m)/2)==y*y
        assert x-d==-m and x-d*(1+m)/2==-m*r0*r0
    assert all(n%(q*q) for q in factor(K-H)+factor(K+H))
    exc=set([2]+factor(z.numerator)+factor(z.denominator)+factor(z.numerator-2*z.denominator)+factor(z.numerator+2*z.denominator))
    print("z =",z,"lambda =",l,"marked kernel =",n,"exceptional primes =",sorted(exc))
    ps=set(primes(331))|exc
    for p in sorted(ps):
        print(p,find(p))
    print("Verified nonsingular open-torus local lifts at all",len(ps),"listed primes.")
