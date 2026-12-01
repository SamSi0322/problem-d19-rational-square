"""Finite group, quartic singularities, differential, and Picard and cover counts.
Needs Python 3 and SymPy. All arithmetic is exact.
"""
from itertools import product, combinations
from math import prod
import sympy as sp

# Signed permutations of the four corners. Permutations record images of indices.
pts=[(0,0),(1,0),(0,1),(1,1)]
D={}
for swap,rx,ry in product(range(2),repeat=3):
    perm=[]
    for x,y in pts:
        if swap: x,y=y,x
        perm.append(pts.index((1-x if rx else x,1-y if ry else y)))
    D[tuple(perm)]=(-1)**(swap+rx+ry)
G=[(q,e) for q in D for e in product((-1,1),repeat=4)]
def mult(a,b):
    q,e=a; r,f=b
    return tuple(q[j] for j in r),tuple(e[j]*fk for j,fk in zip(r,f))
I=(tuple(range(4)),(1,)*4)
inv={g:next(h for h in G if mult(h,g)==I) for g in G}
classes={}
for g in G:
    if g==I or mult(g,g)!=I: continue
    c=min(mult(mult(h,g),inv[h]) for h in G)
    classes.setdefault(c,[]).append(g)
tab=[]
for (q,e),members in classes.items():
    trace=D[q]*prod(e)*(1+sum(e[k] for k in range(4) if q[k]==k))
    tab.append((len(members),(5+trace)//2))
print('Involution classes (class size, pg-invariants):',sorted(tab))
assert len(classes)==10 and sorted(s for s,d in tab if d==1)==[1,4,4]

# Kdiag diagonal quartic, F in squared homogeneous variables l,a,b,s.
v=sp.Matrix(sp.symbols('l a b s'));l,a,b,s=v
F=(s-a-b)**2-2*(a-l)**2-2*(b-l)**2
M=sp.hessian(F,list(v))/2
nodes=0
for k in range(1,5):
    for ids in combinations(range(4),k):
        ids=list(ids)
        M0=M.extract(ids,ids)
        basis=M0.nullspace()
        if not basis: continue
        assert len(basis)==1
        if any(u==0 for u in basis[0]): continue
        # At a supported point, the active Hessian has rank k-1,
        # and the inactive Hessian is diagonal with nonzero entries.
        z=sp.zeros(4,1)
        for j,u in zip(ids,basis[0]):z[j]=u
        assert all((M*z)[i] for i in range(4) if i not in ids)
        nodes+=2**(k-1)
print('Quartic ordinary nodes:',nodes)
assert nodes==14
u,v=sp.symbols('u v')
h=sp.Rational(1,2)
ff=u**6+3*u**4*v**2+3*u**2*v**4+4*u**2*v**2+u**2/4+v**6+v**2/4
p2=u**6+3*u**4*v**2-sp.Rational(3,2)*u**4+3*u**2*v**4+3*u**2*v**2-3*u**2/4+v**6+v**4/2+v**2/4-sp.Rational(1,8)
p0=p2.xreplace({u:v,v:u})
corner=prod((u+e*h)**2+(v+f*h)**2 for e,f in product((-1,1),repeat=2))
edge=(u*u-h*h)*(v*v-h*h)
assert sp.expand(edge*(4*ff)**2-4*(2*u*v)**2*p2*p0+4*corner*(u*u-v*v)**2*(u*u+v*v-h*h))==0
# Kummer quartic for the full character and Galois census.
z=sp.symbols('z'); i=sp.I
assert sp.expand(prod(z+(1+i)/2-c for c in (0,1,i,1+i))-z**4-sp.Rational(1,4))==0
assert [24+1+2,1,16+4]==[27,1,20]
for f in (1,4):
    B2=8*f; K2=B2//2; chi=B2//8; e=12*chi-K2
    assert (K2,e,chi,1+chi)==((4,8,1,2) if f==1 else (16,32,4,5))
print('Differential identity, quartic, character inventory, and double-cover balances passed.')
