"""Recompute the 16 half-sum cubic-support ideals over Q(t); no sampling."""
import sympy as S
from itertools import product
z,t,c,d=S.symbols("z t c d")
K=S.QQ.frac_field(t)
def p(x): return S.Poly(x,z,domain=K)
D=p(z*z+t*t-1)
G=p((z-t)**2-2)
F=-p(2*t*z-1)*G*D
u=[D,G,p(z*z-t*t+2*t-1/t),p(z*z-t*t-2*t+1/t)]
v=[p(0),p(0),(D*p(t*z/(t-1)-(t-1))).rem(u[2]),(D*p(-t*z/(t+1)+(t+1))).rem(u[3])]
base=[(F-vv**2).exquo(uu) for uu,vv in zip(u,v)]
def co(i,j,T):
    # -2t*g column
    return base[i].nth(j)-T*T*u[i].nth(j)+2*T*v[i].nth(j)
for i,j in product(range(4),repeat=2):
    eqs=[co(i,k,c)+(-1)**k*co(j,k,d) for k in range(3)]
    basis=S.groebner(eqs,c,d,domain=K)
    got=list(basis)
    if (i,j)==(2,3):
        expected=[c-2*t+1,d+2*t+1]
    elif (i,j)==(3,2):
        expected=[c+2*t+1,d-2*t+1]
    else:
        expected=[1]
    assert got==expected,(i,j,got,expected)
    print('support',i+1,j+1,got,flush=True)
# A nontrivial factorization in Q(t)[z] of a monic polynomial in Q[t,z]
# specializes at t=1 to a monic factorization of the same degrees.
assert S.Poly(z**3-2*z*z-z+1,z).is_irreducible
print("all 16 support ideals verified; cubic irreducible")
