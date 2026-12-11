"""Everywhere-local genus-17 lift, both global marked classes, and a Jacobi contradiction."""
from fractions import Fraction as F
from math import gcd, isqrt, prod

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def chi(v,p):
    residue=pow(v,(p-1)//2,p)
    return residue if residue<2 else -1

P,Q=849197881,100346220
a,b=P-2*Q,P+2*Q
n=a*b
m,l=171**2+10**2,2*171*10
assert P==m*m-l*l==(171**2-10**2)**2 and Q==m*l
assert (m*m+l*l)**2==P*P+4*Q*Q
assert (m*m+l*l)**2==P**2+(2*Q)**2 and P**2-(2*Q)**2==n
pa=[8369,77489]
pb=[41,137,409,457]
pp=[7,23,181]
pq=[2,3,5,13,19,37,61]
assert a==prod(pa) and b==prod(pb)
assert prod(pp)**2==P and prod(pq)*6==Q
bad=pa+pb+pp+pq
assert all(map(prime,bad)) and len(bad)==len(set(bad))
assert all(chi(2,p)==1 for p in pa+pb)
assert all(chi(-1,p)==1 for p in pb)
assert Q%4==0 and Q%3==0
assert all(chi(Q,p)==1 for p in pp)
print("Marked kernel",n,"at z =",F(P,Q))
t=F(b,a)
for u,H in [(t,F(m*m+l*l,a)),(1/t,F(m*m+l*l,b))]:
    X,Y,D=u*u,u*u*H,u*(1+u)
    assert 1+u*u==2*H*H and X-D==-u
    assert Y**2==X*(X-D)*(X-D*(1+u)/2)
print("Both prescribed reciprocal Kummer classes have global points.")

def good_prime_signs(p):
    """Possible signs of [w/z] on the smooth F_p lift, including the boundary."""
    z=P*pow(Q,-1,p)%p
    A=z-2
    B=z+2
    assert z*A*B%p
    squares={x*x%p for x in range(p)}
    out=set()
    if A*z%p in squares and B*z%p in squares:
        out.update([1,chi(-1,p)])
    for w in range(1,p):
        if all(v%p in squares for v in [(w+A)*z,(w+B)*z,B*(w-A)*z*w,A*(w-B)*z*w]):
            out.add(chi(w*z,p))
    return out

good=[p for p in range(3,1157) if prime(p) and p not in bad]
for p in good:
    assert chi(-a,p) in good_prime_signs(p)
print("Genus-17 local checks:",len(bad),"bad primes,",len(good),"good primes <= 1156.")
assert good_prime_signs(11)=={-1}
assert P%7**2==0 and P//7**2%7==4 and Q%7==2
dlist=[-1,1]
for p in pa+pb:
    dlist+=[d*p for d in dlist]
for p in pa+pb:
    dlist=[d for d in dlist if chi(d if d%p else -d//p*(n//p),p)==1]
assert set(dlist)=={1,-1,a,-a,b,-b,n,-n}
print("After the six branch-prime conditions:",sorted(dlist))
dlist=[d for d in dlist if chi(d,7)==1 and chi(d,11)==-1]
assert set(dlist)=={-a,b}
print("After 7 and 11:",sorted(dlist))

R=(-5786995449352,577965857,-13997989943985)
S=(-28311,-1,-15760)
assert gcd(*R)==gcd(*S)==1
assert a*(R[0]**2-b*R[1]**2)+b*R[2]**2==0
assert S[0]**2-b*S[1]**2+S[2]**2==0
s=37*61
assert s%8==1 and Q%s==0
assert all(chi(s,p)==1 for p in pa+pb)
product=1
for p,c in [(37,15),(61,17)]:
    assert p%4==1 and (c*c-b)%p==0 and R[2]*S[2]%p
    value=chi((R[0]-c*R[1])*(S[0]-c*S[1]),p)
    assert value!=0
    for e in [1,-1]:
        for f in [1,-1]:
            assert chi((R[0]+e*c*R[1])*(S[0]+f*c*S[1]),p)==value
    product*=value
    print("At",p,"the tangent product has quadratic character",value)
assert product==-1
print("Jacobi product =",product)
