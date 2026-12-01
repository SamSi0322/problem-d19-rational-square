"""Finite counterexamples to the t=3 application in Theorem 4.2(2)."""
from fractions import Fraction as F
from math import isqrt
from verify_redei import ker,gp
from verify_binary import direct
n=67609
pts=[(F(-6969600,169),F(23902768560,2197)),(F(52635329710441,739459249),F(119447671844484405240,20108115358057))]
for (x,y),(a,b) in zip(pts,[(-1,-1),(1,2)]):
    assert y*y==x*x*x-n*n*x
    for z in (x/a,(x-n)/b):
        assert isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
assert ker((17,41,97))==[0,7]
for n in (50881,67609):
    h,k=map(int,gp([f'print(qfbclassno(-4*{n})," ",qfbclassno(-8*{n}))'])[0].split())
    a,b=direct(n); v=2*sum(direct(n-m*m)[0] for m in range(4,isqrt(n-1)+1,4))
    def ternary(d):
        count=0
        for x in range(0,isqrt(n//2)+1):
            for z in range(0,isqrt((n-2*x*x)//d)+1):
                w=n-2*x*x-d*z*z; y=isqrt(w)
                if w==y*y: count+=(1+(x>0))*(1+(y>0))*(1+(z>0))
        return count
    T=2*ternary(32)-ternary(8)
    assert (2*T-4*h-8*k-a-b-v)%256==0
    print(n,'h4,h8=',h,k,'Bpure,B256,cross mod 256=',a%256,b%256,v%256,'exact T=',T)
