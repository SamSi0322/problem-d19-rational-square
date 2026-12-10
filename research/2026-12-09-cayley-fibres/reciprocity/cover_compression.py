"""Exact tests of the support argument and the independent infinite family."""
from fractions import Fraction as F
from math import gcd,isqrt,prod

def primes(bound):
    return [p for p in range(2,bound+1) if all(p%d for d in range(2,isqrt(p)+1))]
def squareclass(q,p):
    q=F(q);a,b=q.as_integer_ratio();v=0
    assert a
    while a%p==0:a//=p;v+=1
    while b%p==0:b//=p;v-=1
    m=8 if p==2 else p
    unit=a*pow(b,-1,m)%m
    return v%2, unit if p==2 else pow(unit,(p-1)//2,p)
def four(z,w):
    A=z-2;B=z+2
    return ((w+A)/z,(w+B)/z,B*(w-A)/(z*w),A*(w-B)/(z*w))
small=primes(1156)
M=prod(small)
for j in (6,7):
    t=j*M;s=t+M;a=1+2*(t*t+s*s);b=2*(s*s-t*t)
    assert a-b==1+4*t*t and a+b==1+4*s*s
    g=gcd(a,b);a//=g;b//=g
    H=2*a*a*b*b;K=a**4-b**4;R=a**4+b**4;z=F(2*K*K,H*H)
    assert K>H and H*H+K*K==R*R and gcd(H,K)==1
    assert z*z-4==(K*K-H*H)*F(2*R,H*H)**2
    for p in small:
        assert H%p==0 and K%p
        u=F(-p**4);w=u*z
        for val in (*four(z,w),w/(2-z)):
            assert squareclass(val,p)==(0,1)
print('Constructed two marked parameters and verified five squareclasses at every prime <= 1156;',len(small),'primes each.')
# Exercise all branch cases of the compression for modest local neighborhoods.
hits=0
for p in (2,3,5,7,11,13,17):
    for z in [F(i,j) for i,j in ((25,12),(49,4),(121,30),(8,3),(81,8),(36,7),(289,12),(16,3),(20,3),(49,10),(5,21))]:
        A=z-2;B=z+2
        if not A or not B:continue
        for c in (F(0),-A,A,-B,B):
            for e in range(-3,5):
                for h in (-3,-2,-1,1,2,3):
                    w=c+h*F(p)**e
                    if w in (0,A,B,-A,-B):continue
                    if not all(squareclass(y,p)==(0,1) for y in four(z,w)):continue
                    d=w/z;dc=squareclass(d,p);zp=z.numerator%p==0;zq=z.denominator%p==0
                    if p==2:assert dc[0]==zp
                    elif zp:
                        expected=2*z if p%4==1 else 2
                        assert dc==squareclass(expected,p)
                    elif zq:assert dc[0]==0
                    elif (z.numerator**2-4*z.denominator**2)%p==0:
                        assert dc in ((0,1),squareclass(-A*B,p))
                    else:assert dc[0]==0
                    hits+=1
print('Verified all asserted local squareclass branches on',hits,'actual open local sample witnesses.')
