"""Coupled Kummer and four-corner labels for complete odd-support kernels."""
from math import gcd,isqrt,prod
from sympy import factorint, sqrt_mod

def bit(a,p):
    assert a%p
    return int(pow(a%p,(p-1)//2,p)==p-1)
def dot(a,b): return (a&b).bit_count()%2
def mask(bits): return sum(int(v)<<j for j,v in enumerate(bits))
def parity(n,p):
    v=0
    while n%p==0: v^=1;n//=p
    return v
def local_system(n,omega):
    ps=tuple(sorted(factorint(n)))
    assert prod(ps)==n and n%80 in (1,31,49,79) and all(p%8 in (1,7) for p in ps)
    k=len(ps); one=(1<<k)-1; inputs=range(1<<k)
    A=[]; AD=[]; split=[]
    for j,p in enumerate(ps):
        row=mask(i!=j and bit(q,p) for i,q in enumerate(ps))
        row ^= (row.bit_count()%2)<<j
        A.append(row); AD.append(row^(bit(-1,p)<<j))
        if p%8==1: split.append((row,bit(1+int(sqrt_mod(-1,p)),p)))
    bker=[v for v in inputs if not any(dot(r,v) for r in AD)]
    gker=[v for v in inputs if not any(dot(r,v) for r in A)]
    eps=int(n%8==7)
    h={p:mask(bit(q,p) for q in ps) for p in [3,5,11,13,37]}
    sig=mask(p%16 in (7,9) for p in ps)
    ell=[h[p] for p in [5,13,37] if bit(n,p)==0]
    def admissible(x,y):
        return (all(dot(row,x)==rhs and dot(row,y)==rhs for row,rhs in split)
               and not any(dot(z,x) and dot(z,y) for z in ell)
               and not dot(sig,x^y))
    # The V-coordinates and all h evaluations are invariant under flipping x or y by one.
    assert all(dot(row,one)==0 for row,rhs in split) and not dot(sig,one) and all(not dot(z,one) for z in ell)
    bs=[v for v in bker if all(not bit(n,p) or dot(h[p],v)==1-eps for p in [3,11])]
    gs=[v for v in gker if all(bit(n,p) or dot(h[p],v)==eps for p in [3,11])]
    qs=[(b,g) for b in bs for g in gs if all(not(dot(h[p],b^g) and dot(h[p],b)==eps) for p in [5,13] if not bit(n,p))]
    hs=sorted({b^g for b in bker for g in gker})
    doubled=len(bker)*len(gker)
    separate=bool(qs) and any(admissible(x,y) for x in inputs for y in inputs)
    candidates=[(b,g,s,omega^b^s,omega^g^s) for b,g in qs for s in hs if admissible(omega^b^s,omega^g^s)]
    return separate,candidates,doubled, (ps,A,AD,split,sig,h,bs,gs,hs)

def check():
    examples = [
        (44801, 631, 71, 0),
        (95921, 497, 193, 0),
        (5484241, 3937, 1393, 0),
        (50161, 29767, 23863, 4),
    ]
    for n,a,b,expected in examples:
        m=isqrt(a*b//n);rho=isqrt((a*a+b*b)//2)
        assert a*b==n*m*m and a*a+b*b==2*rho*rho
        ps=sorted(factorint(n))
        omega=mask(parity(a,p) for p in ps)
        separate,joint,normalized_pairs,data=local_system(n,omega)
        ps,A,AD,split,sig,h,bs,gs,hs=data
        assert separate and len(joint)==expected
        if n==5484241:
            assert omega==6 and h[5]==5 and not any(dot(5,s) for s in hs)
            assert dot(5,omega)==1 and bs==[0,10] and gs==[0,15]
        if n==44801:
            assert bs==[1] and gs==[0,3] and sig==3
            assert all(dot(sig,beta^gamma) for beta in bs for gamma in gs)
        print('n=', n, 'primes=', ps, 'a,b,m,rho*m=', (a,b,m,rho))
        print(' omega=',omega,'A=',A,'A+D=',AD,'sigma=',sig,'h5=',h[5])
        print(' signed beta=',bs,'signed gamma=',gs,'possible alpha_S=',hs)
        print(' separate tests=',separate,'coupled projective mask triples=',len(joint))
    modulus=16*3*5*11*71
    assert modulus==187440 and gcd(631,modulus)==1
    assert 71%16==631%16==7 and bit(631,71) and not bit(71,631)
    assert (bit(71,3),bit(631,3),bit(71,5),bit(631,5),bit(71,11),bit(631,11))==(1,0,0,0,0,0)
    print('71*q progression: q = 631 mod',modulus)

if __name__=='__main__': check()
