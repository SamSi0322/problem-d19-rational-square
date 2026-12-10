"""Mixed scale sieve using the certified mod-3 image, the dyadic image, and arbitrary prime-to-6 shifts."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

a,b,n = 29767,23863,50161
s = isqrt((a*a+b*b)//2)
m = isqrt(a*b//n)
P=(Q(727758529,14161),Q(4270884257520,1685159))
Qgen=(Q(1646270877797503,6553388209),Q(65451054046957156597368,530516435683177))

def get_profile(p,M):
    def red(x): return x.numerator*pow(x.denominator,-1,p)%p
    inv=[0]+[pow(k,-1,p) for k in range(1,p)]
    roots={a*a%p:a for a in range(p)}
    def add(A,B):
        if A is None:return B
        if B is None:return A
        x,y=A;u,v=B
        if x==u and (y+v)%p==0:return None
        slope=((3*x*x-n*n)*inv[2*y%p] if x==u else (v-y)*inv[(u-x)%p])%p
        X=(slope*slope-x-u)%p
        return X,(slope*(x-X)-y)%p
    def mul(A,k):
        S=None
        while k:
            if k%2:S=add(S,A)
            A=add(A,A);k//=2
        return S
    real=[None]
    for x in range(p):
        y=roots.get((x**3-n*n*x)%p)
        if y is not None:
            real.append((x,y))
            if y: real.append((x,-y%p))
    pgen,qgen=[None if g[0].denominator%p==0 else tuple(map(red,g)) for g in [P,Qgen]]
    H={None}
    # Permit the full local subgroup of order coprime to 6, independently at each prime.
    primary_exponent = 1
    for ell in (2, 3):
        ell_power = 1
        while len(real) % (ell_power * ell) == 0:
            ell_power *= ell
        primary_exponent *= ell_power
    for D in [mul(pgen,M),mul(qgen,M)] + [mul(V,primary_exponent) for V in real]:
        old=set(H); V=D
        while V not in old:
            H.update(add(V,A) for A in old); V=add(V,D)
    reps={}; count=0
    for A in real:
        if A in reps:continue
        for B0 in H:reps[add(A,B0)]=count
        count+=1
    T=[None,(0,0),(n%p,0),(-n%p,0)]
    grid={(i,j,k):reps[add(add(mul(pgen,i),mul(qgen,j)),T[k])] for i,j,k in product(range(M),range(M),range(4))}
    bden= b%p==0
    def B_at(v):
        return None if bden else (red(Q(n*a,b))*v%p,red(Q(n*n*s*m,b*b))*(1-v)%p)
    def char(f):return 0 if not f else (1 if f in roots else -1)
    allowed=set()
    if p in (2,103,487):raise ValueError(p)
    # Between split embeddings the rational shift is fixed and i changes sign.
    if p%4==1:
        i=roots[p-1]
        Aplus,Aminus=B_at(i), B_at(-i)
        def cm(C,sgn):
            return None if C is None else ((-C[0])%p,sgn*i*C[1]%p)
        for A in real:
            Z=add(A,Aplus); Zc=add(A,Aminus)
            for C in real:
                label=(reps[A],reps[C])
                if label in allowed:continue
                U,V=add(Z,cm(C,1)),add(Zc,cm(C,-1))
                # At O the Laurent expansion starts with tau^(-2), a square.
                up=1 if U is None else U[0]-n*i
                vp=1 if V is None else V[0]+n*i
                f=up*vp*inv[2]%p
                if char(f)>=0:allowed.add(label)
    else:
        def enc(x,y): return x%p + p*(y%p)
        def plus(x,y):return enc(x%p+y%p,x//p+y//p)
        def minus(x,y):return enc(x%p-y%p,x//p-y//p)
        def times(x,y):return enc((x%p)*(y%p)-(x//p)*(y//p),(x//p)*(y%p)+(x%p)*(y//p))
        def norm(x):return ((x%p)**2+(x//p)**2)%p
        def divide(x,y):return times(x,times(enc(y%p,-(y//p)),inv[norm(y)]))
        def ga(A,B):
            if A is None:return B
            if B is None:return A
            x,y=A;u,v=B
            if x==u and not plus(y,v):return None
            sl = divide(minus(times(3%p,times(x,x)),n*n%p),plus(y,y)) if x==u else divide(minus(v,y),minus(u,x))
            X=minus(minus(times(sl,sl),x),u)
            return X,minus(times(sl,minus(x,X)),y)
        B0=None if bden else (enc(0,red(Q(n*a,b))),enc(red(Q(n*n*s*m,b*b)),-red(Q(n*n*s*m,b*b))))
        def cm(C):return None if C is None else ((-C[0])%p,enc(0,C[1]))
        for A in real:
            Z=ga(A,B0)
            for C in real:
                label=(reps[A],reps[C])
                if label in allowed:continue
                U=ga(Z,cm(C))
                f=inv[2] if U is None else norm(minus(U[0],enc(0,n)))*inv[2]%p
                if char(f)>=0:allowed.add(label)
    return {(i,j,k,l,t) for i,j,k,l,t in product(range(M),range(M),range(M),range(M),range(4))
            if (grid[i,j,t],grid[k,l,0]) in allowed}

def run():
    modulus = 6
    alive = set(product(range(modulus),range(modulus),range(modulus),range(modulus),range(4)))
    print("initial classes",len(alive))
    for p in (5,7,11,23,61,157,313):
        alive.intersection_update(get_profile(p,modulus))
        print("p",p,"remaining",len(alive))
    assert not alive

if __name__ == "__main__":
    run()
