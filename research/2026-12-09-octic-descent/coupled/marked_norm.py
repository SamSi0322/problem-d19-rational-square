"""Exact finite specializations and local rows for the Chatelet family."""
from fractions import Fraction
from math import gcd, isqrt, prod
from sympy import factorint, legendre_symbol

def squareclass(z):
    return int(prod(p for p,e in factorint(z.numerator*z.denominator).items() if e%2))

def F(s):
    return s**4-6*s*s+1

def bit(a,p):
    assert a%p
    return (1-int(legendre_symbol(a,p)))//2

def main():
    base=3458321
    s=Fraction(44,5)
    assert F(s)==Fraction(base,625)
    assert F(s)/base==Fraction(1,25)**2
    print("base:",s,"F(s) =",F(s),"norm point (1/25,0)")
    # These four direct marked examples acquire explicit norm witnesses
    # in the companion PARI verification.
    rows=[]
    for den in range(1,21):
        for a in range(4*den,70*den,4):
            if gcd(a,den)!=1 or den%2==0:continue
            s=Fraction(a,den)
            if s.numerator%8==0 or F(s)<=0:continue
            n=squareclass(F(s))
            if n in [r[2] for r in rows] or n%16!=1 or n%5 not in (1,4) or n%3!=2 or n%7 not in (3,5,6):continue
            ps=tuple(map(int,factorint(n)))
            if not all(bit(p,3)==bit(p,7) for p in ps):continue
            rows.append((a,den,n,ps))
            if len(rows)==4:break
        if len(rows)==4:break
    for a,b,n,ps in rows:
        t=Fraction(a,b);q=F(t)/n
        c=Fraction(isqrt(q.numerator),isqrt(q.denominator));assert c*c==q
        u=2*t/c;v=(t*t-1)/c;rho=(t*t+1)/c
        assert v*v-u*u==n and u*u+v*v==rho*rho
        assert all(p%8 in (1,7) for p in ps) and bit(n,3)==bit(n,7)==1
        print("s=%s n=%d support=%s shared 3/7 row=%s" %(t,n,ps,tuple(bit(p,3) for p in ps)))
    assert len(rows)==4
    for r in (97,193):
        if bit(2,r) or bit(21,r):continue
        z=next(z for z in range(r) if F(z)%r==0)
        fprime=(4*z**3-12*z)%r;assert fprime
        x=next(z+r*k for k in range(r) if F(z+r*k)%r**2!=0)
        print("simple split prime",r,"F root",z,"lift of exact valuation one",x)
if __name__=="__main__":main()
