from math import gcd, prod
from sympy import factorint

def bit(a,p):
    assert a%p
    return int(pow(a%p,(p-1)//2,p)!=1)
def dot(a,b):
    return (a&b).bit_count()%2
def mask(bits):
    return sum(v<<j for j,v in enumerate(bits))
def matrix(ps):
    out=[]
    for i,p in enumerate(ps):
        r=mask(int(j!=i) and bit(q,p) for j,q in enumerate(ps))
        r^=((r.bit_count()+bit(-1,p))%2)<<i
        out.append(r)
    return out
def candidates(n):
    ps=sorted(factorint(n))
    M=matrix(ps)
    ker=[v for v in range(1<<len(ps)) if not any(dot(r,v) for r in M)]
    tests={}
    for p in [3,11]:
        h=mask(bit(q,p) for q in ps)
        tests[p]=[v for v in ker if bit(n,p)==0 or dot(h,v)]
    return ps,ker,tests
if __name__=='__main__':
    for n in (161,721,1057,1393,1633,50161,79009,190001):
        print(n,candidates(n))

def check_signed(n):
    ps=sorted(factorint(n))
    assert n>1 and len(ps) and prod(ps)==n and all(p%8 in (1,7) for p in ps)
    m=matrix(ps)
    a=[row^(bit(-1,p)<<j) for j,(row,p) in enumerate(zip(m,ps))]
    eps=int(n%8==7)
    beta=[v for v in range(1<<len(ps)) if not any(dot(row,v) for row in m)]
    gamma=[v for v in range(1<<len(ps)) if not any(dot(row,v) for row in a)]
    for l in [3,11]:
        h=mask(bit(p,l) for p in ps)
        if bit(n,l):beta=[v for v in beta if dot(h,v)==1-eps]
        else:gamma=[v for v in gamma if dot(h,v)==eps]
    return beta,gamma

if __name__=='__main__':
    classes=[q for q in range(2640) if gcd(q,2640)==1 and q%80 in (31,79)]
    kept=[q for q in classes if bit(q,3) and bit(q,11)]
    assert (len(classes),len(kept))==(40,10)
    print("prime residue classes mod 2640 remaining:",len(kept),"of",len(classes))
    for n in [156401,324911,50161,79009]:
        b,g=check_signed(n)
        print('signed',n,'beta masks',b,'gamma masks',g)
        assert bool(b and g)==(n in (50161,79009))
