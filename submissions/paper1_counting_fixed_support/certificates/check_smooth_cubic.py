"""Exact Macaulay row-span checks for the eight corner tangency quadrics."""
from itertools import product
import sympy as S
from sympy.polys.matrices import DomainMatrix
a,b,c,d,e,f=S.symbols('a b c d e f')
V=(a,b,c,d,e,f)
gens=[]
for h,k in product([-1,1],repeat=2):
    U=a*h+b*k+c; W=d*h+e*k+f
    A=a-d; Ai=b-e
    B=U+2*h*a-W-2*k*e; Bi=2*h*b+2*k*d
    C=2*h*U; Ci=2*k*W
    gens.extend([S.Poly(B*B-Bi*Bi-4*(A*C-Ai*Ci),*V),
                 S.Poly(2*B*Bi-4*(A*Ci+Ai*C),*V)])
def mons(d,n=6):
    if n==1:
        yield (d,)
        return
    for j in range(d+1):
        for tail in mons(d-j,n-1):
            yield (j,)+tail
for deg,targets in [(3,[(c-f)**3]),(5,[a**5,b**5,d**5,e**5])]:
    cols={v:i for i,v in enumerate(mons(deg))}
    data={}
    for g in gens:
        for m in mons(deg-2):
            data[len(data)]={cols[tuple(x+y for x,y in zip(t,m))]: int(k) for t,k in g.terms()}
    def rank(rows):
        return DomainMatrix.from_dict_sympy(len(rows),len(cols),rows).to_field().rank()
    r=rank(data)
    for q in targets:
        data[len(data)]={cols[t]:int(k) for t,k in S.Poly(q,*V).terms()}
    assert rank(data)==r
    print("degree",deg,"Macaulay rank",r,"membership verified for",targets,flush=True)
