"""Independent finite and symbolic arithmetic for Paper 1. Run with Python 3 and SymPy."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations, product
from collections import Counter
import sympy as sp

def jet_weight(n,a,b):
    # Count the first K filtered jet constraints column by column without looping to K.
    # For fixed row u, each v with au+bv < K contributes K-au-bv.
    K=(a+4*b)*n
    cost=0
    for u in range((K-1)//a+1):
        count=min(8*n,(K-1-a*u)//b+1)
        cost+=count*(K-a*u)-b*count*(count-1)//2
    h=8*n*n+2
    return K*h-cost-(a+b)*n*h

# lambda in the narrow interval newly covered by the row improvement.
a,b=10000,2035
assert F(1,2)+4*F(b,a)-F(8,3)*F(b,a)**2>1+F(b,a)
assert 64*a*b<9*(a+b)**2  # old untruncated leading term fails
for n in [1000,5000,10000]:
    print("weighted-row surplus",n,jet_weight(n,a,b))
assert jet_weight(10000,a,b)>0
t,z=sp.symbols('t z')
N=(2-(z-t)**2)*(2*t*z-1)
D=z*z+t*t-1
assert sp.factor(sp.discriminant(N,z)-8*(2*t*t-4*t+1)**2*(2*t*t+4*t+1)**2)==0
assert sp.factor(sp.resultant(N,D,z)-(2*t*t-1)**4)==0
assert sp.factor(sp.resultant(N,N.subs(z,-z),z)+64*t**3*(t*t-2)*(2*t*t-1)**4)==0
for p in list(sp.primerange(7,100)):
    count=sum(1 for u in range(p) for v in range(p) if (((u*u+v*v-1)**2*(u*u+v*v-3)+u*u*v*v)%p)==0)
    count+=1+sp.legendre_symbol(-1,p)
    assert count==p+1-4*sp.legendre_symbol(2,p)-4*sp.legendre_symbol(5,p)
rows=[(1,)+x for x in product([1,-1],repeat=3)]
vects=[]
for i,j in combinations(range(4),2):
    v=[0]*4
    v[i],v[j]=1,-1
    vects.append(v)
    vects.append([1 if k in (i,j) else -1 for k in range(4)])
for trip in combinations(rows,3):
    v=sp.Matrix(trip).nullspace()[0]
    nz=[abs(a) for a in v if a]
    assert len(set(nz))==1 and len(nz) in (2,4)
for subset in range(1<<7):
    r=[rows[0]]+[row for i,row in enumerate(rows[1:]) if subset>>i&1]
    if sp.Matrix(r).rank()<4:
        assert any(all(sum(a*b for a,b in zip(row,v))==0 for row in r) for v in vects)
target=F(7,12)
bb=F(1,6)
scale=10**8
def bracket(q):
    q=F(q)
    lo=F(isqrt(scale**2*q.numerator//q.denominator),scale)
    return lo,lo if lo*lo==q else lo+F(1,scale)
sl,sh=bracket(2)
hh=sl-1
kk=1-1/sh-bb
paira=3/(2*bracket(32)[0])
def classify(lo,hi):
    if sum(hi)<target:
        return "small"
    delta=sum(hi[2:])
    du=max(0,paira-delta/2)
    if delta<1 and delta+max(2*du,du+bb*(1-delta))<=target:
        return "pair"
    for k,a in [(1,F(3,2)),(2,F(1)),(3,F(3,2))]:
        v=16+16*k*a+4*k*(k-1)*a*a
        assert v/(2+k*a)**2>F(175,54)
        low=max(sum(lo[:k]),target-sum(hi[k:]))
        A=3*(1+k*a/2-a*low/2)/(2*bracket(v)[0])
        low_u=(2*A-target)/hh
        if low_u<=0:
            if A+bb<=target:
                return f"global{k}"
            continue
        up_u=min((target-A-bb)/kk,(target-bb)/(1-bb))
        for sz in range(1,5-k):
            for ix in combinations(range(k,4),sz):
                hi_sum=sum(hi[i] for i in ix)
                lo_sum=max(sum(lo[i] for i in ix),target-(sum(hi)-hi_sum))
                if lo_sum>=low_u:
                    top=hi[ix[0]]
                    if max(top,min(hi_sum,low_u+min(low_u,top)))<=up_u:
                        return f"node{k}"
    return ""
stack=[([F(0)]*4,[F(7,10)]*4,0)]
vis=branch=maxdep=0
cnt=Counter()
while stack:
    lo,hi,d=stack.pop()
    lo=[max(lo[i:]) for i in range(4)]
    hi=[min(hi[:i+1]) for i in range(4)]
    assert all(x<=y for x,y in zip(lo,hi))
    vis+=1
    maxdep=max(maxdep,d)
    label=classify(lo,hi)
    if label:
        cnt[label]+=1
        continue
    j=max(range(4),key=lambda i:hi[i]-lo[i])
    m=(lo[j]+hi[j])/2
    assert lo[j]<m<hi[j] and d<50
    l2,h1=lo.copy(),hi.copy()
    l2[j]=h1[j]=m
    stack.extend([(lo,h1,d+1),(l2,hi,d+1)])
    branch+=1
assert (vis,branch,maxdep)==(217,108,18)
assert cnt=={'pair':27,'global3':8,'node1':16,'node2':43,'node3':15}
print("interval certificate", vis,branch,maxdep,dict(cnt))
print("Sextic resultant and counts through p=97 and all 128 sign subsets passed.")
# Generic British-flag quartic and confocal discriminant.
ell,u,v,z0,A,B=S=sp.symbols('ell u v z0 A B')
xx=(1+ell*u*v)/2
yy=(1+(1-ell**2)*(u*u-v*v)/4)/2
rr=(u+ell*v)/2
quartic=(ell*ell-1)**2*(u**4+v**4)+(-2*ell**4+20*ell**2-2)*u**2*v**2-8*(1+ell**2)*(u*u+v*v)+32
assert sp.expand(64*(xx*xx+yy*yy-rr*rr)-quartic)==0
mat=sp.Matrix([[9,23,-20],[23,9,-20],[-20,-20,32]])
for k in (1,2,3):
    for ix in combinations(range(3),k):
        assert mat.extract(ix,ix).det()!=0
cf=(t*t+B*u+A*v-A*B)**2-4*t*t*u*v
assert sp.factor(sp.discriminant(cf,v)-16*t*t*u*(u-A)*(t*t-A*B))==0
print("British-flag quartic, smooth witness, and confocal pencil discriminant verified.")
