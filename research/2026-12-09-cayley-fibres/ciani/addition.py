"""Exact polynomial-division certificates for the two elliptic sums."""
from sympy.polys.rings import ring
from sympy import QQ
R,s,a,b=ring("s,a,b",QQ)
q=1+a
d=a**4-6*a*a+1
c0=a**4-4*a*a+1
F=2*s**4-(1+a*a)*(1+b*b)*s*s+a*a*(1-b*b)**2+b*b*(1-a*a)**2
f,g=s-q,s-b*q
I=2*a*a*b*b+c0-(1+a*a)*s*s
J=2*a*a+c0*b*b-(1+a*a)*s*s
V=(1+a*a)*f*g+a*(s+q)*g+a*(s+b*q)*f
U=4*d*s*s*(1-b)**2
for sign,num,den in [(1,a*a*(1+b)**2,s*s),(-1,s*s,(1-b)**2)]:
    residue=(-(I*g**2-sign*J*f**2)**2*den
             +U*f*g*V*den-U*f**2*g**2*num)
    quotient,rem=residue.div(F)
    assert rem==0
    print("sign",sign,"F divides cleared addition identity; terms in quotient",len(quotient))
